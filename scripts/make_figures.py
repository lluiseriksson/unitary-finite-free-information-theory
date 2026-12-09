#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI STIX figures for Cycle #11:
  - paper/figures/fig1_unitary_lsi_and_isoperimetric.png
  - paper/figures/fig2_rothaus_symmetry_breaking.png
  - paper/figures/fig3_unitary_stam_epi_and_gram.png
"""

import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "mathtext.fontset": "stix",
    "font.family": "STIXGeneral",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.linewidth": 0.9,
})


def boxtimes_n(p, q):
    n = len(p) - 1
    return np.array([((-1) ** k) * p[k] * q[k] / math.comb(n, k) for k in range(n + 1)], dtype=np.complex128)


def poly_from_angles(angles):
    return np.poly(np.exp(1j * np.asarray(angles, dtype=np.float64)))


def unitary_angles(coeffs):
    r = np.roots(coeffs)
    return np.sort(np.angle(r))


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
        K[:, i] = np.real((z[i] / w) * np.polyval(boxtimes_n(Si, Q), w) / Rp_w)
    return K, c


def make_fig1(outdir):
    """Fig 1: (a) Compact Unitary Isoperimetric & Logarithmic LSI envelope vs linear LSI;
              (b) Unitary Costa concavity E_n(P_t) along U_n^(t)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.89, bottom=0.14)

    # Panel (a): Rescaled variables X = 8 Phi / (n^2 (n-1)), Y = 4 D / (n(n-1))
    # Our Logarithmic LSI: Y <= log(1 + X); Linear LSI: Y <= X!
    X_grid = np.linspace(0.0, 8.0, 400)
    ax1.plot(X_grid, np.log1p(X_grid), color="#0B4F6C", lw=2.3,
             label=r"Exact Logarithmic LSI: $Y \leq \ln(1+X)$ (sharp at $n=2$)")
    ax1.plot(X_grid, X_grid, color="#B23A48", lw=1.6, ls="--",
             label=r"Linear Bakry-Émery LSI: $Y \leq X$ ($D \leq \frac{2}{n}\Phi$)")
    rng = np.random.default_rng(42)
    colors = {2: "#1B998B", 3: "#E76F51", 5: "#6A4C93"}
    for n in [2, 3, 5]:
        xs, ys = [], []
        for _ in range(140):
            sc = 10.0 ** rng.uniform(-0.9, 0.3)
            a = np.sort((rng.normal(0, sc, size=n) + math.pi) % (2 * math.pi) - math.pi)
            if np.min(np.diff(np.append(a, a[0] + 2 * math.pi))) < 0.04:
                continue
            phi = float(np.sum(score_T(a) ** 2))
            D = D_haar(a)
            X = 8.0 * phi / (n * n * (n - 1))
            Y = 4.0 * D / (n * (n - 1))
            if X <= 8.0:
                xs.append(X)
                ys.append(Y)
        ax1.scatter(xs, ys, s=16, alpha=0.62, color=colors[n], label=rf"Random $\mathcal{{P}}_{n}(\mathbb{{T}})$")
    ax1.set_xlim(0, 8.0)
    ax1.set_ylim(0, 3.0)
    ax1.set_xlabel(r"Normalized Fisher information $X = \frac{8}{n^2(n-1)}\,\Phi_n^{\mathbb{T}}(P)$")
    ax1.set_ylabel(r"Normalized entropy deficit $Y = \frac{4}{n(n-1)}\,D_n^{\mathbb{T}}(P\|\mathrm{Haar})$")
    ax1.set_title(r"(a) Universal Logarithmic LSI & Isoperimetric Envelope")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): Unitary Costa Concavity E_n(P_t) along U_n^(t)
    t_grid = np.linspace(0.0, 2.5, 100)
    seeds = [
        (3, np.array([-0.35, 0.0, 0.35]), "#0B4F6C", r"$n=3$ symmetric arc"),
        (4, np.array([-0.5, -0.1, 0.25, 0.8]), "#E76F51", r"$n=4$ asymmetric cluster"),
        (6, np.array([-0.7, -0.4, -0.1, 0.2, 0.55, 0.9]), "#6A4C93", r"$n=6$ clustered ensemble"),
    ]
    for n, a0, col, lbl in seeds:
        P0 = poly_from_angles(a0)
        es = []
        for t in t_grid:
            c = unitary_angles(boxtimes_n(P0, U_kernel(n, t))) if t > 0 else a0
            es.append(math.exp(-4.0 / (n * (n - 1)) * D_haar(c)))
        ax2.plot(t_grid, es, lw=2.2, color=col, label=lbl)
    ax2.axhline(1.0, color="#444444", ls=":", lw=1.2, label=r"Haar equilibrium $\mathcal{E}_n^{\mathbb{T}} = 1$")
    ax2.set_xlim(0, 2.5)
    ax2.set_ylim(0, 1.08)
    ax2.set_xlabel(r"Unitary heat-flow time $t$ in $P_t = P \boxtimes_n^{\mathbb{T}} U_n^{(t)}$")
    ax2.set_ylabel(r"Normalized unitary entropy power $\mathcal{E}_n^{\mathbb{T}}(P_t)$")
    ax2.set_title(r"(b) Universal Unitary Costa Concavity ($\frac{d^2}{dt^2}\mathcal{E}_n^{\mathbb{T}}(P_t) \leq 0$)")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.savefig(os.path.join(outdir, "fig1_unitary_lsi_and_isoperimetric.png"))
    plt.close(fig)


def make_fig2(outdir):
    """Fig 2: (a) Sharp Finite-n Unitary LSI Symmetry Breaking c_n^T vs n (n=2..20) & FUBM curve;
              (b) Exact Rothaus Quartic Instability Q4*(n) = -n(n-1)^2(n+1)/(64(n-3))."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.89, bottom=0.14)

    # Panel (a): LSI constant c_n^T along U_n^(tau/n) vs tau for n=2,3,4,6,12,24
    taus = np.linspace(0.25, 5.0, 90)
    styles = [
        (2, "#1B998B", "-", r"$n=2$ (exact min $c_2^* = 1$)"),
        (3, "#E76F51", "-", r"$n=3$ ($c_3^* = 0.94005 < 1$)"),
        (4, "#0B4F6C", "--", r"$n=4$ ($c_4 \leq 0.9222$)"),
        (8, "#6A4C93", "-.", r"$n=8$ ($c_8 \leq 0.9098$)"),
        (20, "#222222", ":", r"$n=20$ ($U_{20}^{(\tau/20)}$, min $0.9103$)"),
    ]
    for n, col, ls, lbl in styles:
        vals = []
        for tau in taus:
            c = unitary_angles(U_kernel(n, tau / n))
            d = D_haar(c)
            phi = float(np.sum(score_T(c) ** 2))
            vals.append(phi / ((n - 1) * d))
        ax1.plot(taus, vals, color=col, ls=ls, lw=2.0, label=lbl)
    ax1.axhline(1.0, color="#B23A48", ls="--", lw=1.2, alpha=0.85, label=r"Haar spectral-gap wall $c = 1$")
    ax1.set_xlim(0.25, 5.0)
    ax1.set_ylim(0.88, 1.18)
    ax1.set_xlabel(r"Rescaled unitary heat time $\tau = n t$ in $U_n^{(\tau/n)}$")
    ax1.set_ylabel(r"LSI quotient $\Phi_n^{\mathbb{T}}(U_n^{(\tau/n)}) / ((n-1)\,D_n^{\mathbb{T}})$")
    ax1.set_title(r"(a) Sharp Unitary LSI Symmetry Breaking at $n^* = 3$")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.2)

    # Panel (b): Exact Rothaus quartic Q4*(n) / n^3 = -(n-1)^2(n+1)/(64 n^2 (n-3)) vs numerical checks
    ns_cont = np.linspace(5.0, 20.0, 200)
    q4_cont = -((ns_cont - 1) ** 2) * (ns_cont + 1) / (64.0 * (ns_cont ** 2) * (ns_cont - 3))
    ax2.plot(ns_cont, q4_cont, color="#0B4F6C", lw=2.3,
             label=r"Exact formula $Q_4^*(n)/n^3 = -\frac{(n-1)^2(n+1)}{64\,n^2(n-3)}$")
    ns_disc = [5, 6, 7, 8, 10, 12, 15, 18]
    q4_num = []
    for n in ns_disc:
        base = np.array([2 * math.pi * j / n for j in range(n)])
        u1 = np.sin(base)
        u2 = np.sin(2 * base)
        c_star = (3 * n - 5) / (4.0 * (n - 3))
        eps = 3e-3
        ap = base + eps * u1 + c_star * (eps ** 2) * u2
        am = base - eps * u1 + c_star * (eps ** 2) * u2
        fp = (float(np.sum(score_T(ap) ** 2)) - (n - 1) * D_haar(ap)) / (eps ** 4)
        fm = (float(np.sum(score_T(am) ** 2)) - (n - 1) * D_haar(am)) / (eps ** 4)
        q4_num.append((0.5 * (fp + fm)) / (n ** 3))
    ax2.scatter(ns_disc, q4_num, color="#E76F51", s=42, zorder=5, label=r"Direct numerical evaluation ($n=5\dots 18$)")
    ax2.axhline(0.0, color="#333333", lw=1.0, ls=":")
    ax2.axhline(-1.0 / 64.0, color="#6A4C93", lw=1.4, ls="--", label=r"Large-$n$ asymptote $-1/64 \approx -0.0156$")
    ax2.set_xlim(4.5, 20.2)
    ax2.set_ylim(-0.034, 0.003)
    ax2.set_xlabel(r"Degree $n \geq 5$")
    ax2.set_ylabel(r"Normalized Rothaus quartic $Q_4^*(n) / n^3$")
    ax2.set_title(r"(b) Universal Quartic Instability $Q_4^*(n) < 0$ for All $n \geq 5$")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.savefig(os.path.join(outdir, "fig2_rothaus_symmetry_breaking.png"))
    plt.close(fig)


def make_fig3(outdir):
    """Fig 3: (a) Conjecture 1.6 Unitary Gram Contraction & Unitary Stam across n=2..5;
              (b) Conjecture 1.6 Compact Unitary EPI (1-E_R) <= (1-E_P)(1-E_Q) & Conjecture 1.7 Psi-Stam."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.89, bottom=0.14)

    rng = np.random.default_rng(77)
    colors = {2: "#1B998B", 3: "#0B4F6C", 4: "#E76F51", 5: "#6A4C93"}
    for n in [2, 3, 4, 5]:
        Proj = np.eye(n) - np.ones((n, n)) / n
        g_vals, s_vals = [], []
        ep_prod, er_def = [], []
        for trial in range(70):
            sc = 10.0 ** rng.uniform(-0.8, 0.35)
            a = np.sort((rng.normal(0, sc, size=n) + math.pi) % (2 * math.pi) - math.pi) if trial < 35 else \
                np.sort(rng.uniform(-math.pi, math.pi, size=n))
            b = np.sort((rng.normal(0, sc, size=n) + math.pi) % (2 * math.pi) - math.pi) if trial < 35 else \
                np.sort(rng.uniform(-math.pi, math.pi, size=n))
            if np.min(np.diff(np.append(a, a[0] + 2 * math.pi))) < 0.07 or \
               np.min(np.diff(np.append(b, b[0] + 2 * math.pi))) < 0.07:
                continue
            P, Q = poly_from_angles(a), poly_from_angles(b)
            KP, c = jac_T_exact(a, Q)
            KQ, _ = jac_T_exact(b, P)
            e_max = float(np.max(np.linalg.eigvalsh(Proj @ (KP @ KP.T + KQ @ KQ.T) @ Proj)))
            phiP = float(np.sum(score_T(a) ** 2))
            phiQ = float(np.sum(score_T(b) ** 2))
            phiR = float(np.sum(score_T(c) ** 2))
            g_vals.append(e_max)
            s_vals.append(phiR * (1.0 / phiP + 1.0 / phiQ))
            EP = math.exp(-4.0 / (n * (n - 1)) * D_haar(a))
            EQ = math.exp(-4.0 / (n * (n - 1)) * D_haar(b))
            ER = math.exp(-4.0 / (n * (n - 1)) * D_haar(c))
            ep_prod.append((1.0 - EP) * (1.0 - EQ))
            er_def.append(1.0 - ER)
        ax1.scatter(g_vals, s_vals, s=22, alpha=0.72, color=colors[n], label=rf"$n={n}$")
        ax2.scatter(ep_prod, er_def, s=22, alpha=0.72, color=colors[n], label=rf"$n={n}$")

    ax1.axvline(1.0, color="#B23A48", ls="--", lw=1.4, label=r"Gram barrier $\lambda_{\max} = 1$")
    ax1.axhline(1.0, color="#333333", ls=":", lw=1.2, label=r"Stam barrier $= 1$")
    ax1.set_xlim(0.0, 1.06)
    ax1.set_ylim(0.0, 1.06)
    ax1.set_xlabel(r"$\lambda_{\max}((K_P^{\mathbb{T}}(K_P^{\mathbb{T}})^\top + K_Q^{\mathbb{T}}(K_Q^{\mathbb{T}})^\top)|_{\mathbf{1}^{\perp}})$")
    ax1.set_ylabel(r"Unitary Stam ratio $\Phi_n^{\mathbb{T}}(R)(\Phi_n^{\mathbb{T}}(P)^{-1} + \Phi_n^{\mathbb{T}}(Q)^{-1})$")
    ax1.set_title(r"(a) Unitary Gram Contraction & Stam Superadditivity")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, ncol=2)

    diag = np.linspace(0, 1, 100)
    ax2.plot(diag, diag, color="#B23A48", ls="--", lw=1.5, label=r"Exact $n=2$ identity $1-\mathcal{E}_R = (1-\mathcal{E}_P)(1-\mathcal{E}_Q)$")
    ax2.set_xlim(0.0, 1.02)
    ax2.set_ylim(0.0, 1.02)
    ax2.set_xlabel(r"Product deficit $(1 - \mathcal{E}_n^{\mathbb{T}}(P))(1 - \mathcal{E}_n^{\mathbb{T}}(Q))$")
    ax2.set_ylabel(r"Convolution deficit $1 - \mathcal{E}_n^{\mathbb{T}}(P \boxtimes_n^{\mathbb{T}} Q)$")
    ax2.set_title(r"(b) Compact Unitary Entropy Power Inequality on $\mathbb{T}$")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.savefig(os.path.join(outdir, "fig3_unitary_stam_epi_and_gram.png"))
    plt.close(fig)


def main():
    outdir = os.path.join("paper", "figures")
    os.makedirs(outdir, exist_ok=True)
    make_fig1(outdir)
    make_fig2(outdir)
    make_fig3(outdir)
    print("FIGURES_OK: fig1, fig2, fig3 written to paper/figures/")


if __name__ == "__main__":
    main()
