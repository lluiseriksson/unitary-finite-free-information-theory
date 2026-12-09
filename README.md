# Unitary Finite Free Information Theory on the Circle

**Universal Score Transport, Exact Logarithmic Log-Sobolev & Isoperimetric Inequalities, Sharp Haar Symmetry Breaking at $n = 3$, and the Circular Calogero–Sutherland Hierarchy**

**Author:** Lluis Eriksson  
**License:** MIT

---

## Overview

This repository accompanies the research paper *Unitary Finite Free Information Theory on the Circle: Universal Score Transport, Exact Logarithmic Log-Sobolev & Isoperimetric Inequalities, Sharp Haar Symmetry Breaking at $n = 3$, and the Circular Calogero–Sutherland Hierarchy*.

While finite free probability on the real line $\mathbb{R}$ (additive convolution $\boxplus_n$, Hermite heat flow) and the positive half-line $\mathbb{R}_+$ (multiplicative convolution $\boxtimes_n$, Laguerre heat flow) has recently seen rapid development in finite free information theory, the **compact unitary sector on the unit circle $\mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$** — governed by Szegő's circular multiplicative convolution $\boxtimes_n^{\mathbb{T}}$ and the Haar equilibrium $z^n - e^{i\phi}$ — remained completely unexplored.

We establish the first complete finite free information theory on $\mathbb{T}$, centered on five self-contained main theorems and two sharp structural conjectures:

1. **Theorem 1.1 (Universal Unitary Score Transport, Blaschke-Product Positivity, $\ell^p$-Monotonicity, & Calogero–Sutherland Floor):**
   - Exact Euler-operator ($\Theta = z\frac{d}{dz}$) score transport $v^{\mathbb{T}}(P \boxtimes_n^{\mathbb{T}} Q) = K_P^{\mathbb{T}} v^{\mathbb{T}}(P) = K_Q^{\mathbb{T}} v^{\mathbb{T}}(Q)$.
   - Elementary 5-line finite Blaschke-product proof of root simplicity of $P \boxtimes_n^{\mathbb{T}} Q$ and strict positive doubly stochasticity of $K_P^{\mathbb{T}}$, with explicit quantitative Poisson-kernel bounds in terms of the Gauss–Lucas critical radius $r_Q < 1$.
   - Universal $\ell^p$-monotonicity $\|v^{\mathbb{T}}(P\boxtimes_n^{\mathbb{T}} Q)\|_p \le \min(\|v^{\mathbb{T}}(P)\|_p, \|v^{\mathbb{T}}(Q)\|_p)$ for all $p \in [1, \infty]$, and exact circular Calogero–Sutherland floor $\operatorname{Tr}(L^{\mathbb{T}}(P)) = \Phi_n^{\mathbb{T}}(P) + \frac{n(n^2-1)}{12}$.

2. **Theorem 1.2 (Finite Free Unitary Heat Semigroup $U_n^{(t)}$, Unitary de Bruijn Identity, Nonlinear Bakry–Émery, Universal Unitary Costa Concavity, & Logarithmic Unitary LSI):**
   - Self-contained proof that $U_n^{(t)}(z) = \sum_{k=0}^n (-1)^k \binom{n}{k} e^{-\frac{t}{2}k(n-k)} z^{n-k} \in \mathcal{P}_n(\mathbb{T})$ for all $t > 0$ via exact Gaussian/Weierstrass integral representation and semigroup closure.
   - Exact circular de Bruijn identities $\frac{d}{dt}\chi_n^{\mathbb{T}}(P_t) = \Phi_n^{\mathbb{T}}(P_t)$ and $\frac{d}{dt}\Phi_n^{\mathbb{T}}(P_t) = -2\langle v^{\mathbb{T}}(P_t), L^{\mathbb{T}}(P_t) v^{\mathbb{T}}(P_t) \rangle$.
   - Two-line Pythagorean nonlinear Bakry–Émery inequality $\langle v^{\mathbb{T}}, L^{\mathbb{T}} v^{\mathbb{T}} \rangle \ge \frac{n}{4}\Phi_n^{\mathbb{T}} + \frac{2}{n(n-1)}(\Phi_n^{\mathbb{T}})^2$ (plus moment-sharpened bound), universal Unitary Costa concavity $\frac{d^2}{dt^2}\mathcal{E}_n^{\mathbb{T}}(P_t) \le 0$, and closed-form Bernoulli integration yielding the universal compact isoperimetric / logarithmic log-Sobolev inequality
     $$\frac{1}{\mathcal{E}_n^{\mathbb{T}}(P)} = \exp\!\left(\frac{4}{n(n-1)}D_n^{\mathbb{T}}(P\|\mathrm{Haar})\right) \le 1 + \frac{8}{n^2(n-1)}\Phi_n^{\mathbb{T}}(P),$$
     exact for all $P \in \mathcal{P}_2(\mathbb{T})$, strictly strengthening the linear Bakry–Émery bound $D_n^{\mathbb{T}} \le \frac{2}{n}\Phi_n^{\mathbb{T}}$, and implying a strictly stronger logarithmic Free Unitary LSI on $S^1$ in the $n \to \infty$ limit.

3. **Theorem 1.3 (Circular Calogero–Sutherland Spectral Theory, Fourth-Order Identity, & DFT Semigroup at Haar):**
   - Complete DFT diagonalization of $L^{\mathbb{T}}(\omega)$ with eigenvalues $\frac{k(n-k)}{2}$ ($k=0,\dots,n-1$), spectral gap $\lambda_1 = \frac{n-1}{2}$, exact fourth-order matrix identity $12 L_4^{\mathbb{T}}(\omega) = 2 L^{\mathbb{T}}(\omega)(L^{\mathbb{T}}(\omega) + I_n)$ with $\operatorname{Tr}(12 L_4^{\mathbb{T}}(\omega)) = \frac{n(n^2-1)(n^2+11)}{60}$, and linearized heat-kernel coupling $K_n^{\mathbb{T}}(\mathrm{Haar}, t) = \exp(-t L^{\mathbb{T}}(\omega))$.

4. **Theorem 1.4 (Sharp Finite-$n$ Unitary Log-Sobolev Symmetry Breaking at $n^* = 3$ & Exact Rational Rothaus Quartic Law):**
   - Exact phase transition at $n^* = 3$: global Haar rigidity $c_2^{\mathbb{T}} = 1$, whereas $\frac{n}{2(n-1)} \le c_n^{\mathbb{T}} < 1$ for **every** $n \ge 3$.
   - Explicit rational witness $P_3(z) = z^3 - z^2 + z - 1$ giving $c_3^{\mathbb{T}} \le 1/\log(729/256) < 0.9556 < 1$ (global minimum $c_3^* = 0.940046944829\dots$), exact $n=4$ quartic instability $Q_4^*(4) = -\frac{63}{8} < 0$, and denominator-free Book Proof for all $n \ge 5$ giving
     $$Q_4^*(n) = -\frac{n(n-1)^2(n+1)}{64(n-3)} < 0.$$

5. **Theorem 1.5 (Strict All-$n$ Unitary Entropy Monotonicity & Exact $n=2$ Identities) + Conjectures 1.6–1.7:**
   - Strict all-$n$ entropy increase $\chi_n^{\mathbb{T}}(P\boxtimes_n^{\mathbb{T}} Q) > \max(\chi_n^{\mathbb{T}}(P), \chi_n^{\mathbb{T}}(Q))$.
   - Exact $n = 2$ unitary Stam, compact unitary EPI, Gram contraction, and Tri-Geometry Inverse-Laplacian identities, motivating Conjecture 1.6 (all-$n$ unitary Gram contraction $\implies$ Unitary Stam & Compact EPI) and Conjecture 1.7 (Universal Tri-Geometry Inverse-Laplacian Inequality on $\mathbb{T}, \mathbb{R}, \mathbb{R}_+$ $\implies$ $\Psi_n$-Stam).

---

## Repository Structure & Three-Layer Verification

```
.
├── paper/
│   ├── paper.tex              # Complete LaTeX manuscript (0 warnings, 0 overfulls)
│   ├── paper.pdf              # Compiled publication PDF
│   └── figures/               # 300-DPI STIX publication figures (fig1..fig3)
├── scripts/
│   ├── verify_zero_float.py   # Layer 1: AST-pure zero-float exact-Q verification (12/12 PASS, 133 cases)
│   └── make_figures.py        # Reproducible STIX figure generator
├── lean/
│   ├── UnitaryFiniteFreeInfo.lean  # Layer 2: Constructive Init-only Lean 4.36.0 formalization
│   └── AuditAxioms.lean            # Axiom & warning audit (138 theorems, 0 bad axioms)
├── tests/
│   └── test_adversarial.py    # Layer 3: 10/10 adversarial pytest + 50-digit mpmath + Blaschke checks
├── certificates/
│   └── zero_float_certificate.json # Machine-verified Layer 1 SHA-256 certificate
└── LICENSE                    # MIT License
```

### Reproducing All Three Verification Layers

```bash
# Layer 1: AST-pure zero-float exact-Q verification (12/12 PASS, 133 cases)
python3 scripts/verify_zero_float.py

# Layer 2: Constructive Init-only Lean 4.36.0 build + axiom audit (138 audited theorems, 0 bad axioms)
cd lean && lean -DwarningAsError=true -o UnitaryFiniteFreeInfo.olean UnitaryFiniteFreeInfo.lean && LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# Layer 3: Adversarial numerical & 50-digit mpmath test suite (10/10 PASS)
pytest -v tests/test_adversarial.py

# Regenerate figures & compile PDF
python3 scripts/make_figures.py
cd paper && pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
```
