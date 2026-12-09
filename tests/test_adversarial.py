#!/usr/bin/env python3
"""
Adversarial numerical & 50-digit mpmath test suite (Layer 3) for:
  "Unitary Finite Free Information Theory on the Circle: Universal Score Transport,
   Exact Logarithmic Log-Sobolev & Isoperimetric Inequalities, Sharp Haar Symmetry
   Breaking at n = 3, and the Circular Calogero-Sutherland Hierarchy"
"""

import math
import numpy as np
import pytest
import mpmath as mp


def boxtimes_n(p, q):
    n = len(p) - 1
    return np.array([((-1) ** k) * p[k] * q[k] / math.comb(n, k) for k in range(n + 1)], dtype=np.complex128)


def poly_from_angles(angles):
    return np.poly(np.exp(1j * np.asarray(angles, dtype=np.float64)))


def unitary_angles(coeffs):
    r = np.roots(coeffs)
    return np.sort(np.angle(r)), float(np.max(np.abs(np.abs(r) - 1.0)))


def score_T(ang):
    ang = np.asarray(ang, dtype=np.float64)
    diff = ang[:, None] - ang[None, :]
    np.fill_diagonal(diff, 1.0)
    M = 0.5 / np.tan(0.5 * diff)
    np.fill_diagonal(M, 0.0)
    return np.sum(M, axis=1)


def chi_T(ang):
    ang = np.asarray(ang, dtype=np.float64)
    i, j = np.triu_indices(len(ang), k=1)
    return float(np.sum(np.log(np.abs(2.0 * np.sin(0.5 * (ang[i] - ang[j]))))))


def D_haar(ang):
    n = len(ang)
    return 0.5 * n * math.log(n) - chi_T(ang)


def lap_T(ang):
    ang = np.asarray(ang, dtype=np.float64)
    diff = ang[:, None] - ang[None, :]
    np.fill_diagonal(diff, 1.0)
    L = -1.0 / (4.0 * np.sin(0.5 * diff) ** 2)
    np.fill_diagonal(L, 0.0)
    np.fill_diagonal(L, -np.sum(L, axis=1))
    return L


def U_kernel(n, t):
    return np.array([((-1) ** k) * math.comb(n, k) * math.exp(-0.5 * t * k * (n - k)) for k in range(n + 1)],
                    dtype=np.complex128)


def jac_T_exact(a, Q):
    n = len(a)
    z = np.exp(1j * a)
    P = np.poly(z)
    R = boxtimes_n(P, Q)
    w = np.roots(R)
    c = np.angle(w)
    idx = np.argsort(c)
    w = w[idx]
    c = c[idx]
    Rp_w = np.polyval(np.polyder(R), w)
    K = np.zeros((n, n), dtype=np.float64)
    for i in range(n):
        Si = np.concatenate(([0.0 + 0.0j], np.poly(np.delete(z, i))))
        TSi = boxtimes_n(Si, Q)
        K[:, i] = np.real((z[i] / w) * np.polyval(TSi, w) / Rp_w)
    return K, c


def test_T01_universal_unitary_score_transport_and_lp_monotonicity():
    """Theorem 1.1: v^T(P x Q) = K_P^T v^T(P) = K_Q^T v^T(Q), K_P^T > 0 doubly stochastic, l^p monotonicity."""
    rng = np.random.default_rng(101)
    for n in [2, 3, 4, 5, 6]:
        for _ in range(15):
            a = np.sort(rng.uniform(-math.pi, math.pi, size=n))
            b = np.sort(rng.uniform(-math.pi, math.pi, size=n))
            if np.min(np.diff(np.append(a, a[0] + 2 * math.pi))) < 0.08 or \
               np.min(np.diff(np.append(b, b[0] + 2 * math.pi))) < 0.08:
                continue
            P = poly_from_angles(a)
            Q = poly_from_angles(b)
            KP, c = jac_T_exact(a, Q)
            KQ, _ = jac_T_exact(b, P)
            assert np.min(KP) > 0.0 and np.min(KQ) > 0.0
            assert np.max(np.abs(np.sum(KP, axis=1) - 1.0)) < 1e-8
            assert np.max(np.abs(np.sum(KP, axis=0) - 1.0)) < 1e-8
            vP, vQ, vR = score_T(a), score_T(b), score_T(c)
            assert np.linalg.norm(vR - KP @ vP) < 1e-7
            assert np.linalg.norm(vR - KQ @ vQ) < 1e-7
            for p in [1, 2, 4, np.inf]:
                assert np.linalg.norm(vR, ord=p) <= min(np.linalg.norm(vP, ord=p), np.linalg.norm(vQ, ord=p)) + 1e-8
            # Exact Blaschke-product formula & Poisson-kernel bounds for K_P^T
            z = np.exp(1j * a)
            w = np.exp(1j * c)
            Q_der = np.polyder(Q) / n
            rQ = float(np.max(np.abs(np.roots(Q_der))))
            assert rQ < 1.0 - 1e-12
            lo_b = (1.0 - rQ) / (n + (n - 2) * rQ)
            hi_b = (1.0 + rQ) / (n - (n - 2) * rQ)
            for i in range(n):
                Si = np.poly(np.delete(z, i))
                Ai = boxtimes_n(Si, Q_der)
                zeta = np.roots(Ai)
                assert np.max(np.abs(zeta)) <= rQ + 1e-9
                poisson_sum = 1.0 + np.sum((1.0 - np.abs(zeta)[None, :] ** 2) / (np.abs(w[:, None] - zeta[None, :]) ** 2), axis=1)
                K_blaschke = 1.0 / poisson_sum
                assert np.max(np.abs(KP[:, i] - K_blaschke)) < 1e-8
                assert np.min(KP[:, i]) >= lo_b - 1e-9
                assert np.max(KP[:, i]) <= hi_b + 1e-9


def test_T02_unitary_heat_semigroup_and_de_bruijn():
    """Theorem 1.2(i)-(ii): U_n^(t) in P_n(T), exact gradient flow d(alpha)/dt = v^T, d(chi)/dt = Phi, d(Phi)/dt = -2 v^T L v."""
    rng = np.random.default_rng(102)
    for n in [2, 3, 4, 5, 6]:
        for t in [0.05, 0.25, 1.0, 2.5]:
            ang, err = unitary_angles(U_kernel(n, t))
            assert err < 1e-10
        a = np.sort(rng.uniform(-math.pi, math.pi, size=n))
        while np.min(np.diff(np.append(a, a[0] + 2 * math.pi))) < 0.15:
            a = np.sort(rng.uniform(-math.pi, math.pi, size=n))
        P = poly_from_angles(a)
        t0, dt = 0.2, 1e-5
        c0, _ = unitary_angles(boxtimes_n(P, U_kernel(n, t0)))
        cp, _ = unitary_angles(boxtimes_n(P, U_kernel(n, t0 + dt)))
        cm, _ = unitary_angles(boxtimes_n(P, U_kernel(n, t0 - dt)))
        dchi = (chi_T(cp) - chi_T(cm)) / (2 * dt)
        v0 = score_T(c0)
        phi0 = float(np.dot(v0, v0))
        assert abs(dchi - phi0) / (phi0 + 1e-12) < 1e-7
        dphi = (float(np.sum(score_T(cp) ** 2)) - float(np.sum(score_T(cm) ** 2))) / (2 * dt)
        L0 = lap_T(c0)
        pred_dphi = -2.0 * float(v0 @ (L0 @ v0))
        assert abs(dphi - pred_dphi) / (abs(pred_dphi) + 1e-12) < 1e-7


def test_T03_nonlinear_bakry_emery_costa_and_compact_isoperimetric():
    """Theorem 1.2(iii)-(v): Nonlinear Bakry-Emery, Unitary Costa concavity, and 1/E_n <= 1 + 8/(n^2(n-1)) Phi_n."""
    rng = np.random.default_rng(103)
    for n in [2, 3, 4, 5, 6, 8]:
        for trial in range(40):
            sc = 10.0 ** rng.uniform(-1.5, 0.4)
            a = np.sort((rng.normal(0, sc, size=n) + math.pi) % (2 * math.pi) - math.pi) if trial < 20 else \
                np.sort(rng.uniform(-math.pi, math.pi, size=n))
            if np.min(np.diff(np.append(a, a[0] + 2 * math.pi))) < 1e-3:
                continue
            v = score_T(a)
            phi = float(np.dot(v, v))
            L = lap_T(a)
            vLv = float(v @ (L @ v))
            m1_sq = abs(np.mean(np.exp(1j * a))) ** 2
            lb1 = 0.25 * n * phi + (2.0 / (n * (n - 1))) * phi * phi
            lb2 = (4.0 / (n * (n - 2) + n * n * m1_sq)) * phi * phi
            assert vLv >= lb1 - 1e-9 * (1 + lb1)
            assert vLv >= lb2 - 1e-9 * (1 + lb2)
            # Compact isoperimetric inequality & logarithmic LSI
            D = D_haar(a)
            E = math.exp(-4.0 / (n * (n - 1)) * D)
            assert 1.0 / E <= 1.0 + (8.0 / (n * n * (n - 1))) * phi + 1e-9 * (1 + phi)
            assert D <= (n * (n - 1) / 4.0) * math.log(1.0 + 8.0 * phi / (n * n * (n - 1))) + 1e-10
            assert D <= (2.0 / n) * phi + 1e-10
            if n == 2:
                assert abs(1.0 / E - (1.0 + 2.0 * phi)) < 1e-9


def test_T04_circular_calogero_sutherland_L2_L4_and_dft_semigroup():
    """Theorem 1.3: DFT spectrum of L^T(omega), 12 L_4^T = 2 L^T(L^T + I), and K_n(Haar, t) = exp(-t L^T(omega))."""
    for n in [2, 3, 4, 5, 6, 8]:
        # Small generic rotation (+0.13) avoids the +-pi branch cut for even n (Haar is rotation-invariant)
        base = np.sort(((np.array([2 * math.pi * j / n + 0.13 for j in range(n)]) + math.pi) % (2 * math.pi)) - math.pi)
        L2 = lap_T(base)
        diff = base[:, None] - base[None, :]
        np.fill_diagonal(diff, 1.0)
        L4 = -1.0 / (16.0 * np.sin(0.5 * diff) ** 4)
        np.fill_diagonal(L4, 0.0)
        np.fill_diagonal(L4, -np.sum(L4, axis=1))
        # Exact matrix identity 12 L4 == 2 L2 (L2 + I)
        assert np.max(np.abs(12.0 * L4 - 2.0 * (L2 @ L2 + L2))) < 1e-10
        # Exact DFT eigenvalues k(n-k)/2
        e2 = np.real(np.fft.fft(L2[0]))
        pred_e2 = np.array([k * (n - k) / 2.0 for k in range(n)])
        assert np.max(np.abs(e2 - pred_e2)) < 1e-10
        # Exact traces
        assert abs(np.trace(L2) - n * (n * n - 1) / 12.0) < 1e-10
        assert abs(np.trace(12.0 * L4) - n * (n * n - 1) * (n * n + 11) / 60.0) < 1e-10
        # Linearized heat-kernel coupling at Haar == exp(-t L2)
        t = 0.65
        K_haar, _ = jac_T_exact(base, U_kernel(n, t))
        # exp(-t L2) via DFT
        F = np.fft.fft(np.eye(n)) / math.sqrt(n)
        K_pred = np.real(F.conj().T @ np.diag(np.exp(-t * pred_e2)) @ F)
        assert np.max(np.abs(K_haar - K_pred)) < 1e-9


def test_T05_exact_rothaus_quartic_symmetry_breaking_all_n():
    """Theorem 1.4: Sharp Haar symmetry breaking for all n >= 3 (cubic at n=3, Q4*(4)=-63/8, Q4*(n)=-n(n-1)^2(n+1)/(64(n-3)))."""
    # n=3 cubic instability along sin(2pi j/3)
    base3 = np.array([0.0, 2 * math.pi / 3, 4 * math.pi / 3])
    u3 = np.sin(base3)
    eps = 1e-4
    val_neg = float(np.sum(score_T(base3 - eps * u3) ** 2)) - 2.0 * D_haar(base3 - eps * u3)
    assert abs(val_neg / (eps ** 3) - (-0.5)) < 1e-2
    assert val_neg < 0.0
    # n=4 quartic instability Q4*(4) = -63/8 along cos(base4 - pi/4) + (7/4)*eps*u2
    base4 = np.array([0.0, math.pi / 2, math.pi, 3 * math.pi / 2])
    u1_4 = np.cos(base4 - math.pi / 4)
    u2_4 = np.array([1.0, -1.0, 1.0, -1.0])
    eps4 = 1e-3
    a4 = base4 + eps4 * u1_4 + 1.75 * (eps4 ** 2) * u2_4
    q4_4 = (float(np.sum(score_T(a4) ** 2)) - 3.0 * D_haar(a4)) / (eps4 ** 4)
    assert abs(q4_4 - (-63.0 / 8.0)) < 1e-2
    # n >= 5 exact universal quartic formula -n(n-1)^2(n+1)/(64(n-3))
    for n in [5, 6, 7, 8, 10, 12]:
        base = np.array([2 * math.pi * j / n for j in range(n)])
        u1 = np.sin(base)
        u2 = np.sin(2 * base)
        c_star = (3 * n - 5) / (4.0 * (n - 3))
        eps_n = 3e-3
        ap = base + eps_n * u1 + c_star * (eps_n ** 2) * u2
        am = base - eps_n * u1 + c_star * (eps_n ** 2) * u2
        fp = (float(np.sum(score_T(ap) ** 2)) - (n - 1) * D_haar(ap)) / (eps_n ** 4)
        fm = (float(np.sum(score_T(am) ** 2)) - (n - 1) * D_haar(am)) / (eps_n ** 4)
        q4 = 0.5 * (fp + fm)
        pred = -n * ((n - 1) ** 2) * (n + 1) / (64.0 * (n - 3))
        assert abs(q4 - pred) / abs(pred) < 2e-3
        assert fp < 0.0 and fm < 0.0


def test_T06_50digit_mpmath_n3_global_extremizer_and_fubm_limit():
    """Theorem 1.4 (50-digit mpmath): Exact c_3^* = 0.940046944829... and U_n^(2/n) FUBM LSI < 0.913."""
    mp.mp.dps = 50
    # 50-digit check of rational witness delta = pi/2: Phi_3 = 1/2, D_3 = (1/2) log(729/256)
    c3_rat = mp.mpf(1) / mp.log(mp.mpf(729) / mp.mpf(256))
    assert c3_rat < mp.mpf("0.95557")
    assert c3_rat > mp.mpf("0.95556")
    # 50-digit exact minimization at n=3
    def lsi3_mp(delta):
        u = mp.cot(delta / 2)
        phi3 = (3 * u * u - 1) ** 2 / (8 * u * u)
        D3 = mp.mpf("1.5") * mp.log(3) - mp.log(16 * (mp.sin(delta / 2) ** 3) * mp.cos(delta / 2))
        return phi3 / (2 * D3)
    # Golden-section / ternary refinement on [1.75, 1.76]
    lo, hi = mp.mpf("1.75"), mp.mpf("1.76")
    for _ in range(120):
        m1 = lo + (hi - lo) / 3
        m2 = hi - (hi - lo) / 3
        if lsi3_mp(m1) < lsi3_mp(m2):
            hi = m2
        else:
            lo = m1
    c3_star = lsi3_mp((lo + hi) / 2)
    assert abs(c3_star - mp.mpf("0.940046944829")) < mp.mpf("1e-11")
    # Check U_n^(tau/n) at n = 10 (tau=2.4) and n = 20 (tau=2.1) gives c_n < 0.911
    for n, tau in [(10, 2.4), (20, 2.1)]:
        ang, err = unitary_angles(U_kernel(n, tau / n))
        assert err < 1e-6
        ratio = float(np.sum(score_T(ang) ** 2)) / ((n - 1) * D_haar(ang))
        assert ratio < 0.911


def test_T07_strict_unitary_entropy_monotonicity_all_n():
    """Theorem 1.5(i): Strict unitary entropy gain chi_n^T(P x Q) > max(chi_n^T(P), chi_n^T(Q)) for all P, Q in P_n(T)."""
    rng = np.random.default_rng(107)
    for n in [2, 3, 4, 5, 6]:
        for _ in range(25):
            a = np.sort(rng.uniform(-math.pi, math.pi, size=n))
            b = np.sort(rng.uniform(-math.pi, math.pi, size=n))
            if np.min(np.diff(np.append(a, a[0] + 2 * math.pi))) < 0.05 or \
               np.min(np.diff(np.append(b, b[0] + 2 * math.pi))) < 0.05:
                continue
            c, err = unitary_angles(boxtimes_n(poly_from_angles(a), poly_from_angles(b)))
            assert err < 1e-6
            assert chi_T(c) > max(chi_T(a), chi_T(b)) + 1e-9


def test_T08_exact_n2_unitary_stam_epi_and_gram_identities():
    """Theorem 1.5(ii): Exact n = 2 identities verified to 1e-12."""
    for a, b in [(0.2, 0.3), (0.7, 1.1), (1.3, 1.4), (0.05, 1.5)]:
        P = poly_from_angles([-a, a])
        Q = poly_from_angles([-b, b])
        KP, c = jac_T_exact(np.array([-a, a]), Q)
        KQ, _ = jac_T_exact(np.array([-b, b]), P)
        g = c[1]
        assert abs(math.cos(g) - math.cos(a) * math.cos(b)) < 1e-12
        phiP = float(np.sum(score_T([-a, a]) ** 2))
        phiQ = float(np.sum(score_T([-b, b]) ** 2))
        phiR = float(np.sum(score_T(c) ** 2))
        assert abs(1.0 / phiR - (1.0 / phiP + 1.0 / phiQ + 1.0 / (2 * phiP * phiQ))) < 1e-10
        EP = math.exp(-2.0 * D_haar([-a, a]))
        EQ = math.exp(-2.0 * D_haar([-b, b]))
        ER = math.exp(-2.0 * D_haar(c))
        assert abs((1.0 - ER) - (1.0 - EP) * (1.0 - EQ)) < 1e-12
        Proj = np.eye(2) - 0.5 * np.ones((2, 2))
        e_gram = float(np.max(np.linalg.eigvalsh(Proj @ (KP @ KP.T + KQ @ KQ.T) @ Proj)))
        assert abs(e_gram - (1.0 - (math.sin(a) ** 2 * math.sin(b) ** 2) / (math.sin(g) ** 2))) < 1e-11


def test_T09_conjecture_unitary_gram_contraction_stam_and_epi():
    """Conjecture 1.6 empirical verification: Gram contraction, Unitary Stam, and Compact EPI across n = 3..6."""
    rng = np.random.default_rng(109)
    for n in [3, 4, 5, 6]:
        Proj = np.eye(n) - np.ones((n, n)) / n
        for _ in range(30):
            a = np.sort(rng.uniform(-math.pi, math.pi, size=n))
            b = np.sort(rng.uniform(-math.pi, math.pi, size=n))
            if np.min(np.diff(np.append(a, a[0] + 2 * math.pi))) < 0.08 or \
               np.min(np.diff(np.append(b, b[0] + 2 * math.pi))) < 0.08:
                continue
            P, Q = poly_from_angles(a), poly_from_angles(b)
            KP, c = jac_T_exact(a, Q)
            KQ, _ = jac_T_exact(b, P)
            e_max = float(np.max(np.linalg.eigvalsh(Proj @ (KP @ KP.T + KQ @ KQ.T) @ Proj)))
            assert e_max <= 1.0 + 1e-7
            phiP = float(np.sum(score_T(a) ** 2))
            phiQ = float(np.sum(score_T(b) ** 2))
            phiR = float(np.sum(score_T(c) ** 2))
            assert 1.0 / phiR >= 1.0 / phiP + 1.0 / phiQ - 1e-8
            EP = math.exp(-4.0 / (n * (n - 1)) * D_haar(a))
            EQ = math.exp(-4.0 / (n * (n - 1)) * D_haar(b))
            ER = math.exp(-4.0 / (n * (n - 1)) * D_haar(c))
            assert (1.0 - ER) <= (1.0 - EP) * (1.0 - EQ) + 1e-9


def test_T10_conjecture_tri_geometry_inverse_laplacian_and_psi_stam():
    """Conjecture 1.7 empirical verification: K_P L_P^+ K_P^T + K_Q L_Q^+ K_Q^T <= L_R^+ on T and Psi_n Stam."""
    rng = np.random.default_rng(110)
    for n in [3, 4, 5]:
        for _ in range(25):
            a = np.sort(rng.uniform(-math.pi, math.pi, size=n))
            b = np.sort(rng.uniform(-math.pi, math.pi, size=n))
            if np.min(np.diff(np.append(a, a[0] + 2 * math.pi))) < 0.1 or \
               np.min(np.diff(np.append(b, b[0] + 2 * math.pi))) < 0.1:
                continue
            P, Q = poly_from_angles(a), poly_from_angles(b)
            KP, c = jac_T_exact(a, Q)
            KQ, _ = jac_T_exact(b, P)
            LP, LQ, LR = lap_T(a), lap_T(b), lap_T(c)
            D_inv = KP @ np.linalg.pinv(LP) @ KP.T + KQ @ np.linalg.pinv(LQ) @ KQ.T - np.linalg.pinv(LR)
            assert float(np.max(np.linalg.eigvalsh(D_inv))) <= 1e-7
            vP, vQ, vR = score_T(a), score_T(b), score_T(c)
            psiP = float(vP @ (LP @ vP))
            psiQ = float(vQ @ (LQ @ vQ))
            psiR = float(vR @ (LR @ vR))
            assert 1.0 / psiR >= 1.0 / psiP + 1.0 / psiQ - 1e-8
