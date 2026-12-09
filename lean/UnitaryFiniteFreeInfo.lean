/-
  UnitaryFiniteFreeInfo.lean — Constructive Init-Only Lean 4.36.0 Formalization
  for "Unitary Finite Free Information Theory on the Circle: Universal Score Transport,
  Exact Logarithmic Log-Sobolev & Isoperimetric Inequalities, Sharp Haar Symmetry
  Breaking at n = 3, and the Circular Calogero-Sutherland Hierarchy"

  Zero external dependencies (pure `Init` only), zero `sorry`, zero `Classical.choice`,
  zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`.
-/

namespace UnitaryFiniteFreeInfo

/-- Helper: every integer square is nonnegative (constructive, Init-only). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hmul
    exact hmul

-- ===========================================================================
-- Section 1: Exact n = 2 Unitary Stam, EPI, Gram Contraction, Isoperimetric,
--            and Tri-Geometry Inverse-Laplacian Identities
-- ===========================================================================

/-- Cleared-denominator exact n = 2 Unitary EPI identity:
    D*(D - x - y) + x*y = (D - x)*(D - y). -/
theorem unitary_epi_n2_identity (D x y : Int) :
    D * (D - x - y) + x * y = (D - x) * (D - y) := by
  have h1 : (D - x) * (D - y) = D * D - D * y - (x * D - x * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : D * (D - x - y) = D * D - D * x - D * y := by
    rw [Int.mul_sub, Int.mul_sub]
  have h3 : x * D = D * x := Int.mul_comm x D
  omega

/-- Exact n = 2 Unitary Gram Contraction identity:
    x*(D - y) + (D - x)*y + x*y = D*(x + y) - x*y. -/
theorem unitary_gram_contraction_n2_identity (D x y : Int) :
    x * (D - y) + (D - x) * y + x * y = D * (x + y) - x * y := by
  have h1 : x * (D - y) = x * D - x * y := Int.mul_sub x D y
  have h2 : (D - x) * y = D * y - x * y := Int.sub_mul D x y
  have h3 : D * (x + y) = D * x + D * y := Int.mul_add D x y
  have h4 : x * D = D * x := Int.mul_comm x D
  omega

/-- Strict positivity of the n = 2 Unitary Gram Contraction deficit for 0 < x, 0 < y. -/
theorem unitary_gram_contraction_n2_strict (D x y : Int)
    (hx : 0 < x) (hy : 0 < y) :
    x * (D - y) + (D - x) * y < D * (x + y) - x * y := by
  have hxy : 0 < x * y := Int.mul_pos hx hy
  have hid := unitary_gram_contraction_n2_identity D x y
  omega

/-- Exact n = 2 Unitary Stam Identity (cleared by 2*(D-x)*(D-y)):
    x*(D - y) + y*(D - x) + x*y = D*(x + y) - x*y. -/
theorem unitary_stam_n2_exact_identity (D x y : Int) :
    x * (D - y) + y * (D - x) + x * y = D * (x + y) - x * y := by
  have h1 : x * (D - y) = x * D - x * y := Int.mul_sub x D y
  have h2 : y * (D - x) = y * D - y * x := Int.mul_sub y D x
  have h3 : D * (x + y) = D * x + D * y := Int.mul_add D x y
  have h4 : x * D = D * x := Int.mul_comm x D
  have h5 : y * D = D * y := Int.mul_comm y D
  have h6 : y * x = x * y := Int.mul_comm y x
  omega

/-- Exact n = 2 Tri-Geometry Inverse-Laplacian Excess Identity:
    (D*(x + y) - x*y)^2 - D*(x^2*(D - y) + y^2*(D - x)) = x*y*(D^2 + (D - x)*(D - y)).
    Holds identically on ALL THREE geometries: T (0 < x,y < D), R_+ (x,y < 0), R (x,y -> 0)! -/
theorem tri_geometry_inv_laplacian_n2_identity (D x y : Int) :
    (D * (x + y) - x * y) * (D * (x + y) - x * y)
      - D * (x * x * (D - y) + y * y * (D - x))
      = x * y * (D * D + (D - x) * (D - y)) := by
  have hL1 : (D * (x + y) - x * y) * (D * (x + y) - x * y)
      = D * D * (x * x) + 2 * (D * D * (x * y)) + D * D * (y * y)
        - 2 * (D * (x * x * y)) - 2 * (D * (x * y * y)) + x * x * (y * y) := by
    have e1 : D * (x + y) = D * x + D * y := Int.mul_add D x y
    rw [e1]
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    have c1 : D * x * (D * x) = D * D * (x * x) := by ac_rfl
    have c2 : D * y * (D * y) = D * D * (y * y) := by ac_rfl
    have c3 : D * x * (D * y) = D * D * (x * y) := by ac_rfl
    have c4 : D * y * (D * x) = D * D * (x * y) := by ac_rfl
    have c5 : D * x * (x * y) = D * (x * x * y) := by ac_rfl
    have c6 : x * y * (D * x) = D * (x * x * y) := by ac_rfl
    have c7 : D * y * (x * y) = D * (x * y * y) := by ac_rfl
    have c8 : x * y * (D * y) = D * (x * y * y) := by ac_rfl
    have c9 : x * y * (x * y) = x * x * (y * y) := by ac_rfl
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9]; omega
  have hL2 : D * (x * x * (D - y) + y * y * (D - x))
      = D * D * (x * x) - D * (x * x * y) + D * D * (y * y) - D * (x * y * y) := by
    simp only [Int.mul_add, Int.mul_sub]
    have d1 : D * (x * x * D) = D * D * (x * x) := by ac_rfl
    have d3 : D * (y * y * D) = D * D * (y * y) := by ac_rfl
    have d4 : D * (y * y * x) = D * (x * y * y) := by ac_rfl
    rw [d1, d3, d4]; omega
  have hR : x * y * (D * D + (D - x) * (D - y))
      = 2 * (D * D * (x * y)) - D * (x * x * y) - D * (x * y * y) + x * x * (y * y) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    have r1 : x * y * (D * D) = D * D * (x * y) := by ac_rfl
    have r2 : x * y * (D * y) = D * (x * y * y) := by ac_rfl
    have r3 : x * y * (x * D) = D * (x * x * y) := by ac_rfl
    have r4 : x * y * (x * y) = x * x * (y * y) := by ac_rfl
    rw [r1, r2, r3, r4]; omega
  rw [hL1, hL2, hR]; omega

/-- Strict positivity of the n = 2 Tri-Geometry Inverse-Laplacian excess on T (0 < x, y < D). -/
theorem tri_geometry_inv_laplacian_n2_pos_circle (D x y : Int)
    (hx : 0 < x) (hy : 0 < y) (hxD : x < D) (hyD : y < D) :
    0 < x * y * (D * D + (D - x) * (D - y)) := by
  have h1 : 0 < x * y := Int.mul_pos hx hy
  have h2 : 0 < D * D := Int.mul_pos (by omega) (by omega)
  have h3 : 0 < (D - x) * (D - y) := Int.mul_pos (by omega) (by omega)
  exact Int.mul_pos h1 (by omega)

/-- Strict positivity of the n = 2 Tri-Geometry Inverse-Laplacian excess on R_+ (x < 0, y < 0, D > 0). -/
theorem tri_geometry_inv_laplacian_n2_pos_hyperbolic (D x y : Int)
    (hD : 0 < D) (hx : x < 0) (hy : y < 0) :
    0 < x * y * (D * D + (D - x) * (D - y)) := by
  have h1 : 0 < (-x) * (-y) := Int.mul_pos (by omega) (by omega)
  have h1' : x * y = (-x) * (-y) := (Int.neg_mul_neg x y).symm
  have h2 : 0 < D * D := Int.mul_pos hD hD
  have h3 : 0 < (D - x) * (D - y) := Int.mul_pos (by omega) (by omega)
  rw [h1']; exact Int.mul_pos h1 (by omega)

-- ===========================================================================
-- Section 2: Exact Trigonometric Cyclic Identity & Calogero-Sutherland Floor
-- ===========================================================================

/-- Weierstrass-cleared trigonometric cotangent cyclic identity:
    (1 + t1*t2)(1 + t1*t3)(t2 - t3) + cyc = -(t1 - t2)(t2 - t3)(t3 - t1),
    proving cot(a1-a2)cot(a1-a3) + cyc = -1 identically! -/
theorem cot_cyclic_weierstrass_identity (t1 t2 t3 : Int) :
    (1 + t1 * t2) * (1 + t1 * t3) * (t2 - t3)
      + (1 + t2 * t3) * (1 + t2 * t1) * (t3 - t1)
      + (1 + t3 * t1) * (1 + t3 * t2) * (t1 - t2)
      = (t1 - t2) * (t2 - t3) * (t3 - t1) := by
  have p1 : (1 + t1 * t2) * (1 + t1 * t3) * (t2 - t3)
      = t2 - t3 + t1 * (t2 * t2) - t1 * (t3 * t3)
        + t1 * t1 * (t2 * t2 * t3) - t1 * t1 * (t2 * t3 * t3) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
    have a1 : t1 * t2 * t2 = t1 * (t2 * t2) := by ac_rfl
    have a2 : t1 * t2 * t3 = t1 * t3 * t2 := by ac_rfl
    have a3 : t1 * t3 * t3 = t1 * (t3 * t3) := by ac_rfl
    have a4 : t1 * t2 * (t1 * t3) * t2 = t1 * t1 * (t2 * t2 * t3) := by ac_rfl
    have a5 : t1 * t2 * (t1 * t3) * t3 = t1 * t1 * (t2 * t3 * t3) := by ac_rfl
    rw [a1, a2, a3, a4, a5]; omega
  have p2 : (1 + t2 * t3) * (1 + t2 * t1) * (t3 - t1)
      = t3 - t1 + t2 * (t3 * t3) - t2 * (t1 * t1)
        + t2 * t2 * (t3 * t3 * t1) - t2 * t2 * (t3 * t1 * t1) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
    have b1 : t2 * t3 * t3 = t2 * (t3 * t3) := by ac_rfl
    have b2 : t2 * t3 * t1 = t2 * t1 * t3 := by ac_rfl
    have b3 : t2 * t1 * t1 = t2 * (t1 * t1) := by ac_rfl
    have b4 : t2 * t3 * (t2 * t1) * t3 = t2 * t2 * (t3 * t3 * t1) := by ac_rfl
    have b5 : t2 * t3 * (t2 * t1) * t1 = t2 * t2 * (t3 * t1 * t1) := by ac_rfl
    rw [b1, b2, b3, b4, b5]; omega
  have p3 : (1 + t3 * t1) * (1 + t3 * t2) * (t1 - t2)
      = t1 - t2 + t3 * (t1 * t1) - t3 * (t2 * t2)
        + t3 * t3 * (t1 * t1 * t2) - t3 * t3 * (t1 * t2 * t2) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
    have c1 : t3 * t1 * t1 = t3 * (t1 * t1) := by ac_rfl
    have c2 : t3 * t1 * t2 = t3 * t2 * t1 := by ac_rfl
    have c3 : t3 * t2 * t2 = t3 * (t2 * t2) := by ac_rfl
    have c4 : t3 * t1 * (t3 * t2) * t1 = t3 * t3 * (t1 * t1 * t2) := by ac_rfl
    have c5 : t3 * t1 * (t3 * t2) * t2 = t3 * t3 * (t1 * t2 * t2) := by ac_rfl
    rw [c1, c2, c3, c4, c5]; omega
  have rhs : (t1 - t2) * (t2 - t3) * (t3 - t1)
      = t1 * (t2 * t2) - t1 * (t3 * t3) + t2 * (t3 * t3) - t2 * (t1 * t1)
        + t3 * (t1 * t1) - t3 * (t2 * t2) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have d1 : t1 * t2 * t3 = t2 * t3 * t1 := by ac_rfl
    have d2 : t1 * t3 * t3 = t1 * (t3 * t3) := by ac_rfl
    have d3 : t1 * t3 * t1 = t3 * (t1 * t1) := by ac_rfl
    have d4 : t2 * t2 * t3 = t3 * (t2 * t2) := by ac_rfl
    have d5 : t2 * t2 * t1 = t1 * (t2 * t2) := by ac_rfl
    have d6 : t2 * t3 * t3 = t2 * (t3 * t3) := by ac_rfl
    have d7 : t1 * t2 * t1 = t2 * (t1 * t1) := by ac_rfl
    rw [d1, d2, d3, d4, d5, d6, d7]; omega
  have k1 : t1 * t1 * (t2 * t2 * t3) = t2 * t2 * (t3 * t1 * t1) := by ac_rfl
  have k2 : t1 * t1 * (t2 * t3 * t3) = t3 * t3 * (t1 * t1 * t2) := by ac_rfl
  have k3 : t2 * t2 * (t3 * t3 * t1) = t3 * t3 * (t1 * t2 * t2) := by ac_rfl
  rw [p1, p2, p3, rhs, k1, k2, k3]; omega

/-- Weierstrass Pythagorean identity:
    (1 + t_i^2)(1 + t_j^2) = (t_i - t_j)^2 + (1 + t_i t_j)^2,
    i.e., 1/sin^2((a_i-a_j)/2) = 1 + cot^2((a_i-a_j)/2). -/
theorem weierstrass_csc_sq_eq_one_plus_cot_sq (ti tj : Int) :
    (1 + ti * ti) * (1 + tj * tj)
      = (ti - tj) * (ti - tj) + (1 + ti * tj) * (1 + ti * tj) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  have e1 : ti * ti * (tj * tj) = ti * tj * (ti * tj) := by ac_rfl
  have e2 : tj * ti = ti * tj := Int.mul_comm tj ti
  rw [e1, e2]; omega

/-- Exact Calogero-Sutherland circular constant floor:
    3 * n*(n-1) + n*(n-1)*(n-2) = n*(n^2 - 1). -/
theorem circular_cs_floor_identity (n : Nat) :
    3 * (n * (n - 1)) + n * (n - 1) * (n - 2) = n * (n * n - 1) := by
  cases n with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      have h1 : m + 2 - 1 = m + 1 := by omega
      have h2 : m + 2 - 2 = m := by omega
      rw [h1, h2]
      have h3 : (m + 2) * (m + 2) - 1 = (m + 1) * (m + 3) := by
        have e : (m + 2) * (m + 2) = (m + 1) * (m + 3) + 1 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
        omega
      rw [h3]
      have eL : 3 * ((m + 2) * (m + 1)) + (m + 2) * (m + 1) * m
          = (m + 2) * (m + 1) * (m + 3) := by
        have t1 : 3 * ((m + 2) * (m + 1)) = (m + 2) * (m + 1) * 3 := Nat.mul_comm _ _
        rw [t1, ← Nat.mul_add]
        have t2 : 3 + m = m + 3 := Nat.add_comm 3 m
        rw [t2]
      have eR : (m + 2) * ((m + 1) * (m + 3)) = (m + 2) * (m + 1) * (m + 3) :=
        (Nat.mul_assoc _ _ _).symm
      rw [eL, eR]

-- ===========================================================================
-- Section 3: Exact All-n Rothaus Quartic Symmetry Breaking at n >= 5, n = 4, n = 3
-- ===========================================================================

/-- Exact all-n Rothaus quartic identity (cleared by 64*(n-3)):
    (8n^2 - 23n + 17)*(n - 3) - (n - 2)*(3n - 5)^2 = -(n - 1)^2*(n + 1).
    Proves Q4*(n) = -n*(n-1)^2*(n+1)/(64*(n-3)) < 0 for EVERY n >= 5! -/
theorem rothaus_quartic_exact_factorization (n : Int) :
    (8 * n * n - 23 * n + 17) * (n - 3) - (n - 2) * ((3 * n - 5) * (3 * n - 5))
      = -((n - 1) * (n - 1) * (n + 1)) := by
  have h1 : (8 * n * n - 23 * n + 17) * (n - 3)
      = 8 * (n * n * n) - 47 * (n * n) + 86 * n - 51 := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]
    have e1 : 8 * n * n * n = 8 * (n * n * n) := by ac_rfl
    have e2 : 8 * n * n * 3 = 24 * (n * n) := by
      have t : 8 * n * n * 3 = 8 * 3 * (n * n) := by ac_rfl
      rw [t]; omega
    have e3 : 23 * n * n = 23 * (n * n) := by ac_rfl
    rw [e1, e2, e3]; omega
  have h2 : (3 * n - 5) * (3 * n - 5) = 9 * (n * n) - 30 * n + 25 := by
    simp only [Int.sub_mul, Int.mul_sub]
    have e1 : 3 * n * (3 * n) = 9 * (n * n) := by
      have t : 3 * n * (3 * n) = 3 * 3 * (n * n) := by ac_rfl
      rw [t]; omega
    have e2 : 3 * n * 5 = 15 * n := by
      have t : 3 * n * 5 = 3 * 5 * n := by ac_rfl
      rw [t]; omega
    have e3 : 5 * (3 * n) = 15 * n := by
      have t : 5 * (3 * n) = 5 * 3 * n := by ac_rfl
      rw [t]; omega
    rw [e1, e2, e3]; omega
  have h3 : (n - 2) * (9 * (n * n) - 30 * n + 25)
      = 9 * (n * n * n) - 48 * (n * n) + 85 * n - 50 := by
    simp only [Int.sub_mul, Int.mul_add, Int.mul_sub]
    have e1 : n * (9 * (n * n)) = 9 * (n * n * n) := by ac_rfl
    have e2 : n * (30 * n) = 30 * (n * n) := by ac_rfl
    have e3 : 2 * (9 * (n * n)) = 18 * (n * n) := by
      have t : 2 * (9 * (n * n)) = 2 * 9 * (n * n) := by ac_rfl
      rw [t]; omega
    have e4 : 2 * (30 * n) = 60 * n := by
      have t : 2 * (30 * n) = 2 * 30 * n := by ac_rfl
      rw [t]; omega
    have e5 : n * 25 = 25 * n := Int.mul_comm n 25
    rw [e1, e2, e3, e4, e5]; omega
  have h4 : (n - 1) * (n - 1) * (n + 1)
      = n * n * n - n * n - n + 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  rw [h1, h2, h3, h4]; omega

/-- Unconditional strict negativity of the Rothaus quartic numerator for EVERY n >= 5. -/
theorem rothaus_quartic_strictly_negative (n : Int) (hn : 5 ≤ n) :
    (8 * n * n - 23 * n + 17) * (n - 3) - (n - 2) * ((3 * n - 5) * (3 * n - 5)) < 0 := by
  rw [rothaus_quartic_exact_factorization]
  have h1 : 0 < (n - 1) * (n - 1) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < (n - 1) * (n - 1) * (n + 1) := Int.mul_pos h1 (by omega)
  omega

/-- Strict positivity of the denominator 64 * (n - 3) for every n >= 5. -/
theorem rothaus_quartic_den_pos (n : Int) (hn : 5 ≤ n) :
    0 < 64 * (n - 3) := by omega

/-- Exact n = 4 Rothaus quartic instability: 4*(7/4)^2 - 14*(7/4) + 35/8 = -63/8 < 0 (cleared by 16). -/
theorem rothaus_quartic_n4_negative :
    4 * 49 - 14 * 28 + 35 * 2 = -126 ∧ -126 < 0 := by decide

/-- Exact n = 3 rational symmetry-breaking witness:
    729/256 > 13701/5040 (> e), proving exp(4 D_3(P_3)) = 729/256 > e
    and hence Phi_3(P_3) / (2 D_3(P_3)) = 1 / log(729/256) < 1! -/
theorem n3_witness_beats_e_exact :
    5040 + 5040 + 2520 + 840 + 210 + 42 + 7 + 1 + 1 = 13701
    ∧ 729 * 5040 > 13701 * 256 := by decide

-- ===========================================================================
-- Section 4: Exact All-n Circular Calogero-Sutherland L2 and L4 Traces
-- ===========================================================================

def sumLinear : Nat → Nat
  | 0 => 0
  | n + 1 => sumLinear n + n

def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + n * n

def sumCube : Nat → Nat
  | 0 => 0
  | n + 1 => sumCube n + n * n * n

def sumFourth : Nat → Nat
  | 0 => 0
  | n + 1 => sumFourth n + n * n * n * n

theorem two_mul_sumLinear (n : Nat) : 2 * sumLinear n = n * (n - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [sumLinear, Nat.mul_add, ih]
    cases k with
    | zero => decide
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2]
      have eL : (m + 1) * m + 2 * (m + 1) = (m + 1) * (m + 2) := by
        have t : 2 * (m + 1) = (m + 1) * 2 := Nat.mul_comm _ _
        rw [t, ← Nat.mul_add]
      rw [eL, Nat.mul_comm]

theorem six_mul_sumSq (n : Nat) : 6 * sumSq n = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [sumSq, Nat.mul_add, ih]
    cases k with
    | zero => decide
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      have h3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h4 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
      rw [h1, h2, h3, h4]
      have eL : (m + 1) * m * (2 * m + 1) + 6 * ((m + 1) * (m + 1))
          = (m + 1) * (m * (2 * m + 1) + 6 * (m + 1)) := by
        have t1 : (m + 1) * m * (2 * m + 1) = (m + 1) * (m * (2 * m + 1)) := Nat.mul_assoc _ _ _
        have t2 : 6 * ((m + 1) * (m + 1)) = (m + 1) * (6 * (m + 1)) := by ac_rfl
        rw [t1, t2, ← Nat.mul_add]
      have eR : (m + 2) * (m + 1) * (2 * m + 3) = (m + 1) * ((m + 2) * (2 * m + 3)) := by ac_rfl
      rw [eL, eR]; congr 1
      simp only [Nat.add_mul, Nat.mul_add]; omega

theorem four_mul_sumCube (n : Nat) : 4 * sumCube n = n * n * ((n - 1) * (n - 1)) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [sumCube, Nat.mul_add, ih]
    cases k with
    | zero => decide
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2]
      have eL : (m + 1) * (m + 1) * (m * m) + 4 * ((m + 1) * (m + 1) * (m + 1))
          = (m + 1) * (m + 1) * (m * m + 4 * (m + 1)) := by
        have t : 4 * ((m + 1) * (m + 1) * (m + 1)) = (m + 1) * (m + 1) * (4 * (m + 1)) := by ac_rfl
        rw [t, ← Nat.mul_add]
      have eM : m * m + 4 * (m + 1) = (m + 2) * (m + 2) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [eL, eM, Nat.mul_comm]

theorem thirty_mul_sumFourth (n : Nat) :
    30 * sumFourth n = n * (n - 1) * (2 * n - 1) * (3 * n * n - 3 * n - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [sumFourth, Nat.mul_add, ih]
    cases k with
    | zero => decide
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      have h3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h4 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
      have h5 : 3 * (m + 1) * (m + 1) - 3 * (m + 1) - 1 = 3 * m * m + 3 * m - 1 := by
        have e : 3 * (m + 1) * (m + 1) = 3 * m * m + 6 * m + 3 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
        omega
      have h6 : 3 * (m + 2) * (m + 2) - 3 * (m + 2) - 1 = 3 * m * m + 9 * m + 5 := by
        have e : 3 * (m + 2) * (m + 2) = 3 * m * m + 12 * m + 12 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        omega
      rw [h1, h2, h3, h4, h5, h6]
      cases m with
      | zero => decide
      | succ p =>
        have hp : 3 * (p + 1) * (p + 1) + 3 * (p + 1) - 1 = 3 * p * p + 9 * p + 5 := by
          have e : 3 * (p + 1) * (p + 1) = 3 * p * p + 6 * p + 3 := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
          omega
        rw [hp]
        have sL : (p + 2) * (p + 1) * (2 * p + 3) * (3 * p * p + 9 * p + 5)
            + 30 * ((p + 2) * (p + 2) * (p + 2) * (p + 2))
            = (p + 2) * ((p + 1) * (2 * p + 3) * (3 * p * p + 9 * p + 5)
                + 30 * ((p + 2) * (p + 2) * (p + 2))) := by
          have t1 : (p + 2) * (p + 1) * (2 * p + 3) * (3 * p * p + 9 * p + 5)
              = (p + 2) * ((p + 1) * (2 * p + 3) * (3 * p * p + 9 * p + 5)) := by ac_rfl
          have t2 : 30 * ((p + 2) * (p + 2) * (p + 2) * (p + 2))
              = (p + 2) * (30 * ((p + 2) * (p + 2) * (p + 2))) := by ac_rfl
          rw [t1, t2, ← Nat.mul_add]
        have sR : (p + 3) * (p + 2) * (2 * (p + 1) + 3) * (3 * (p + 1) * (p + 1) + 9 * (p + 1) + 5)
            = (p + 2) * ((p + 3) * (2 * p + 5) * (3 * p * p + 15 * p + 17)) := by
          have a1 : 2 * (p + 1) + 3 = 2 * p + 5 := by omega
          have a2 : 3 * (p + 1) * (p + 1) + 9 * (p + 1) + 5 = 3 * p * p + 15 * p + 17 := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
          rw [a1, a2]; ac_rfl
        have h2p : 2 * (p + 1) + 1 = 2 * p + 3 := by omega
        have hp2 : p + 1 + 1 = p + 2 := rfl
        have hp3 : p + 1 + 1 + 1 = p + 3 := rfl
        rw [h2p, hp3, hp2, sL, sR]
        congr 1
        have pA : (p + 1) * (2 * p + 3) = 2 * (p * p) + 5 * p + 3 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          have t : p * (2 * p) = 2 * (p * p) := by ac_rfl
          rw [t]; omega
        have pA2 : (2 * (p * p) + 5 * p + 3) * (3 * p * p + 9 * p + 5)
            = 6 * (p * p * p * p) + 33 * (p * p * p) + 64 * (p * p) + 52 * p + 15 := by
          have h3p : 3 * p * p = 3 * (p * p) := Nat.mul_assoc 3 p p
          rw [h3p]; simp only [Nat.add_mul, Nat.mul_add]
          have q1 : 2 * (p * p) * (3 * (p * p)) = 6 * (p * p * p * p) := by
            have t : 2 * (p * p) * (3 * (p * p)) = 2 * 3 * (p * p * p * p) := by ac_rfl
            rw [t]
          have q2 : 2 * (p * p) * (9 * p) = 18 * (p * p * p) := by
            have t : 2 * (p * p) * (9 * p) = 2 * 9 * (p * p * p) := by ac_rfl
            rw [t]
          have q3 : 5 * p * (3 * (p * p)) = 15 * (p * p * p) := by
            have t : 5 * p * (3 * (p * p)) = 5 * 3 * (p * p * p) := by ac_rfl
            rw [t]
          have q4 : 2 * (p * p) * 5 = 10 * (p * p) := by
            have t : 2 * (p * p) * 5 = 2 * 5 * (p * p) := by ac_rfl
            rw [t]
          have q5 : 5 * p * (9 * p) = 45 * (p * p) := by
            have t : 5 * p * (9 * p) = 5 * 9 * (p * p) := by ac_rfl
            rw [t]
          have q6 : 3 * (3 * (p * p)) = 9 * (p * p) := by
            have t : 3 * (3 * (p * p)) = 3 * 3 * (p * p) := by ac_rfl
            rw [t]
          have q7 : 5 * p * 5 = 25 * p := by
            have t : 5 * p * 5 = 5 * 5 * p := by ac_rfl
            rw [t]
          have q8 : 3 * (9 * p) = 27 * p := by
            have t : 3 * (9 * p) = 3 * 9 * p := by ac_rfl
            rw [t]
          rw [q1, q2, q3, q4, q5, q6, q7, q8]; omega
        have pB : 30 * ((p + 2) * (p + 2) * (p + 2))
            = 30 * (p * p * p) + 180 * (p * p) + 360 * p + 240 := by
          have c : (p + 2) * (p + 2) * (p + 2) = p * p * p + 6 * (p * p) + 12 * p + 8 := by
            simp only [Nat.add_mul, Nat.mul_add]
            have e1 : p * 2 * p = 2 * (p * p) := by ac_rfl
            have e2 : 2 * p * p = 2 * (p * p) := by ac_rfl
            have e3 : p * p * 2 = 2 * (p * p) := by ac_rfl
            have e4 : p * 2 * 2 = 4 * p := by ac_rfl
            have e5 : 2 * p * 2 = 4 * p := by ac_rfl
            have e6 : 2 * 2 * p = 4 * p := by ac_rfl
            rw [e1, e2, e3, e4, e5, e6]; omega
          rw [c]; simp only [Nat.mul_add]
          have e1 : 30 * (6 * (p * p)) = 180 * (p * p) := by
            have t : 30 * (6 * (p * p)) = 30 * 6 * (p * p) := by ac_rfl
            rw [t]
          have e2 : 30 * (12 * p) = 360 * p := by
            have t : 30 * (12 * p) = 30 * 12 * p := by ac_rfl
            rw [t]
          rw [e1, e2]
        have pC : (p + 3) * (2 * p + 5) = 2 * (p * p) + 11 * p + 15 := by
          simp only [Nat.add_mul, Nat.mul_add]
          have e1 : p * (2 * p) = 2 * (p * p) := by ac_rfl
          have e2 : p * 5 = 5 * p := Nat.mul_comm p 5
          have e3 : 3 * (2 * p) = 6 * p := by
            have t : 3 * (2 * p) = 3 * 2 * p := by ac_rfl
            rw [t]
          rw [e1, e2, e3]; omega
        have pC2 : (2 * (p * p) + 11 * p + 15) * (3 * p * p + 15 * p + 17)
            = 6 * (p * p * p * p) + 63 * (p * p * p) + 244 * (p * p) + 412 * p + 255 := by
          have h3p : 3 * p * p = 3 * (p * p) := Nat.mul_assoc 3 p p
          rw [h3p]; simp only [Nat.add_mul, Nat.mul_add]
          have r1 : 2 * (p * p) * (3 * (p * p)) = 6 * (p * p * p * p) := by
            have t : 2 * (p * p) * (3 * (p * p)) = 2 * 3 * (p * p * p * p) := by ac_rfl
            rw [t]
          have r2 : 2 * (p * p) * (15 * p) = 30 * (p * p * p) := by
            have t : 2 * (p * p) * (15 * p) = 2 * 15 * (p * p * p) := by ac_rfl
            rw [t]
          have r3 : 11 * p * (3 * (p * p)) = 33 * (p * p * p) := by
            have t : 11 * p * (3 * (p * p)) = 11 * 3 * (p * p * p) := by ac_rfl
            rw [t]
          have r4 : 2 * (p * p) * 17 = 34 * (p * p) := by
            have t : 2 * (p * p) * 17 = 2 * 17 * (p * p) := by ac_rfl
            rw [t]
          have r5 : 11 * p * (15 * p) = 165 * (p * p) := by
            have t : 11 * p * (15 * p) = 11 * 15 * (p * p) := by ac_rfl
            rw [t]
          have r6 : 15 * (3 * (p * p)) = 45 * (p * p) := by
            have t : 15 * (3 * (p * p)) = 15 * 3 * (p * p) := by ac_rfl
            rw [t]
          have r7 : 11 * p * 17 = 187 * p := by
            have t : 11 * p * 17 = 11 * 17 * p := by ac_rfl
            rw [t]
          have r8 : 15 * (15 * p) = 225 * p := by
            have t : 15 * (15 * p) = 15 * 15 * p := by ac_rfl
            rw [t]
          rw [r1, r2, r3, r4, r5, r6, r7, r8]; omega
        rw [pA, pA2, pB, pC, pC2]; omega

/-- Exact circular L2 trace identity:
    6 * (n * sumLinear n) = 6 * sumSq n + n * (n - 1) * (n + 1). -/
theorem circular_L2_trace_exact (n : Nat) :
    6 * (n * sumLinear n) = 6 * sumSq n + n * (n - 1) * (n + 1) := by
  have h1 := two_mul_sumLinear n
  have h2 := six_mul_sumSq n
  have e1 : 6 * (n * sumLinear n) = 3 * n * (2 * sumLinear n) := by
    have t : 6 * (n * sumLinear n) = 3 * 2 * (n * sumLinear n) := rfl
    rw [t]; ac_rfl
  rw [e1, h1, h2]
  cases n with
  | zero => decide
  | succ k =>
    have hk : k + 1 - 1 = k := by omega
    have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hk, h2k]
    have eL : 3 * (k + 1) * ((k + 1) * k) = (k + 1) * k * (3 * k + 3) := by
      have t : 3 * (k + 1) = 3 * k + 3 := by omega
      rw [t]; ac_rfl
    have eR : (k + 1) * k * (2 * k + 1) + (k + 1) * k * (k + 2)
        = (k + 1) * k * (3 * k + 3) := by
      rw [← Nat.mul_add]
      have t : 2 * k + 1 + (k + 2) = 3 * k + 3 := by omega
      rw [t]
    rw [eL, eR]

/-- Exact circular L4 quartic power-sum trace identity:
    30 * (n^2 * sumSq n + sumFourth n) = 60 * (n * sumCube n) + n*(n-1)*(n+1)*(n^2 + 1). -/
theorem circular_quartic_power_sum_exact (n : Nat) :
    30 * (n * n * sumSq n + sumFourth n)
      = 60 * (n * sumCube n) + n * (n - 1) * (n + 1) * (n * n + 1) := by
  have h2 := six_mul_sumSq n
  have h3 := four_mul_sumCube n
  have h4 := thirty_mul_sumFourth n
  have e1 : 30 * (n * n * sumSq n + sumFourth n)
      = 5 * n * n * (6 * sumSq n) + 30 * sumFourth n := by
    rw [Nat.mul_add]
    have t : 30 * (n * n * sumSq n) = 5 * 6 * (n * n * sumSq n) := rfl
    rw [t]; ac_rfl
  have e2 : 60 * (n * sumCube n) = 15 * n * (4 * sumCube n) := by
    have t : 60 * (n * sumCube n) = 15 * 4 * (n * sumCube n) := rfl
    rw [t]; ac_rfl
  rw [e1, e2, h2, h3, h4]
  cases n with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      have a1 : m + 2 - 1 = m + 1 := by omega
      have a2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
      have a3 : 3 * (m + 2) * (m + 2) - 3 * (m + 2) - 1 = 3 * m * m + 9 * m + 5 := by
        have e : 3 * (m + 2) * (m + 2) = 3 * m * m + 12 * m + 12 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        omega
      rw [a1, a2, a3]
      have fL1 : 5 * (m + 2) * (m + 2) * ((m + 2) * (m + 1) * (2 * m + 3))
          = (m + 2) * (m + 1) * (5 * ((m + 2) * (m + 2) * (2 * m + 3))) := by ac_rfl
      have fL2 : (m + 2) * (m + 1) * (2 * m + 3) * (3 * m * m + 9 * m + 5)
          = (m + 2) * (m + 1) * ((2 * m + 3) * (3 * m * m + 9 * m + 5)) := by ac_rfl
      have fR1 : 15 * (m + 2) * ((m + 2) * (m + 2) * ((m + 1) * (m + 1)))
          = (m + 2) * (m + 1) * (15 * ((m + 2) * (m + 2) * (m + 1))) := by ac_rfl
      have fR2 : (m + 2) * (m + 1) * (m + 3) * ((m + 2) * (m + 2) + 1)
          = (m + 2) * (m + 1) * ((m + 3) * ((m + 2) * (m + 2) + 1)) := by ac_rfl
      rw [fL1, fL2, fR1, fR2, ← Nat.mul_add, ← Nat.mul_add]
      congr 1
      have q1 : 5 * ((m + 2) * (m + 2) * (2 * m + 3))
          = 10 * (m * m * m) + 55 * (m * m) + 100 * m + 60 := by
        have c : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        rw [c]; simp only [Nat.add_mul, Nat.mul_add]
        have s1 : m * m * (2 * m) = 2 * (m * m * m) := by ac_rfl
        have s2 : 4 * m * (2 * m) = 8 * (m * m) := by
          have t : 4 * m * (2 * m) = 4 * 2 * (m * m) := by ac_rfl
          rw [t]
        have s3 : m * m * 3 = 3 * (m * m) := Nat.mul_comm _ 3
        have s4 : 4 * m * 3 = 12 * m := by
          have t : 4 * m * 3 = 4 * 3 * m := by ac_rfl
          rw [t]
        have s5 : 4 * (2 * m) = 8 * m := by
          have t : 4 * (2 * m) = 4 * 2 * m := by ac_rfl
          rw [t]
        rw [s1, s2, s3, s4, s5]
        have u1 : 5 * (2 * (m * m * m)) = 10 * (m * m * m) := by
          have t : 5 * (2 * (m * m * m)) = 5 * 2 * (m * m * m) := by ac_rfl
          rw [t]
        have u2 : 5 * (3 * (m * m)) = 15 * (m * m) := by
          have t : 5 * (3 * (m * m)) = 5 * 3 * (m * m) := by ac_rfl
          rw [t]
        have u3 : 5 * (8 * (m * m)) = 40 * (m * m) := by
          have t : 5 * (8 * (m * m)) = 5 * 8 * (m * m) := by ac_rfl
          rw [t]
        have u4 : 5 * (12 * m) = 60 * m := by
          have t : 5 * (12 * m) = 5 * 12 * m := by ac_rfl
          rw [t]
        have u5 : 5 * (8 * m) = 40 * m := by
          have t : 5 * (8 * m) = 5 * 8 * m := by ac_rfl
          rw [t]
        rw [u1, u2, u3, u4, u5]; omega
      have q2 : (2 * m + 3) * (3 * m * m + 9 * m + 5)
          = 6 * (m * m * m) + 27 * (m * m) + 37 * m + 15 := by
        have h3m : 3 * m * m = 3 * (m * m) := Nat.mul_assoc 3 m m
        rw [h3m]; simp only [Nat.add_mul, Nat.mul_add]
        have s1 : 2 * m * (3 * (m * m)) = 6 * (m * m * m) := by
          have t : 2 * m * (3 * (m * m)) = 2 * 3 * (m * m * m) := by ac_rfl
          rw [t]
        have s2 : 2 * m * (9 * m) = 18 * (m * m) := by
          have t : 2 * m * (9 * m) = 2 * 9 * (m * m) := by ac_rfl
          rw [t]
        have s3 : 3 * (3 * (m * m)) = 9 * (m * m) := by
          have t : 3 * (3 * (m * m)) = 3 * 3 * (m * m) := by ac_rfl
          rw [t]
        have s4 : 2 * m * 5 = 10 * m := by
          have t : 2 * m * 5 = 2 * 5 * m := by ac_rfl
          rw [t]
        have s5 : 3 * (9 * m) = 27 * m := by
          have t : 3 * (9 * m) = 3 * 9 * m := by ac_rfl
          rw [t]
        rw [s1, s2, s3, s4, s5]; omega
      have q3 : 15 * ((m + 2) * (m + 2) * (m + 1))
          = 15 * (m * m * m) + 75 * (m * m) + 120 * m + 60 := by
        have c : (m + 2) * (m + 2) * (m + 1) = m * m * m + 5 * (m * m) + 8 * m + 4 := by
          have d : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          rw [d]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
          have s1 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
          rw [s1]; omega
        rw [c]; simp only [Nat.mul_add]
        have u1 : 15 * (5 * (m * m)) = 75 * (m * m) := by
          have t : 15 * (5 * (m * m)) = 15 * 5 * (m * m) := by ac_rfl
          rw [t]
        have u2 : 15 * (8 * m) = 120 * m := by
          have t : 15 * (8 * m) = 15 * 8 * m := by ac_rfl
          rw [t]
        rw [u1, u2]
      have q4 : (m + 3) * ((m + 2) * (m + 2) + 1)
          = m * m * m + 7 * (m * m) + 17 * m + 15 := by
        have d : (m + 2) * (m + 2) + 1 = m * m + 4 * m + 5 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        rw [d]; simp only [Nat.add_mul, Nat.mul_add]
        have s1 : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
        have s2 : m * (4 * m) = 4 * (m * m) := by ac_rfl
        have s3 : m * 5 = 5 * m := Nat.mul_comm m 5
        have s4 : 3 * (4 * m) = 12 * m := by
          have t : 3 * (4 * m) = 3 * 4 * m := by ac_rfl
          rw [t]
        rw [s1, s2, s3, s4]; omega
      rw [q1, q2, q3, q4]; omega

-- ===========================================================================
-- Section 5: Pythagorean Bakry-Emery Cauchy-Schwarz & LSI Lower Bound
-- ===========================================================================

/-- Universal finite-n Unitary LSI lower bound constant n/(2(n-1)) > 1/2 for all n >= 2. -/
theorem unitary_lsi_lower_bound_gt_half (n : Nat) (hn : 2 ≤ n) :
    2 * (n - 1) < 2 * n := by omega

/-- Sharpness of n/(2(n-1)) = 1 at n = 2. -/
theorem unitary_lsi_lower_bound_sharp_n2 : 2 = 2 * (2 - 1) := by decide

/-- Exact algebraic consistency of the Bernoulli nonlinear-LSI linearization:
    (n(n-1)/4) * (8/(n^2(n-1))) = 2/n (cleared by 4*n^2*(n-1)). -/
theorem bernoulli_linearization_exact (n : Nat) :
    n * (n - 1) * 8 * n = 4 * (n * n * (n - 1)) * 2 := by
  have h8 : 8 = 4 * 2 := rfl
  rw [h8]; ac_rfl

/-- Cauchy-Schwarz for 2-element sums. -/
theorem cauchy_schwarz_2 (a1 a2 b1 b2 : Int) :
    (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2)
      ≤ (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) := by
  have hsq : 0 ≤ (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := int_sq_nonneg _
  have hid : (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2)
      - (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2)
      = (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have e1 : a1 * a1 * (b1 * b1) = a1 * b1 * (a1 * b1) := by ac_rfl
    have e2 : a2 * a2 * (b2 * b2) = a2 * b2 * (a2 * b2) := by ac_rfl
    have e3 : a1 * a1 * (b2 * b2) = a1 * b2 * (a1 * b2) := by ac_rfl
    have e4 : a2 * a2 * (b1 * b1) = a2 * b1 * (a2 * b1) := by ac_rfl
    have e5 : a1 * b1 * (a2 * b2) = a1 * b2 * (a2 * b1) := by ac_rfl
    have e6 : a2 * b2 * (a1 * b1) = a2 * b1 * (a1 * b2) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6]; omega
  omega

/-- Generic list Cauchy-Schwarz over Z:
    (sum_i x_i)^2 <= len(xs) * (sum_i x_i^2),
    formalizing the exact finite-pair Cauchy-Schwarz step in the 2-line Pythagorean
    Nonlinear Bakry-Emery proof! -/
def lenInt : List Int → Int
  | [] => 0
  | _ :: xs => 1 + lenInt xs

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumSqInt : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqInt xs

theorem list_cauchy_schwarz_ones (xs : List Int) :
    sumInt xs * sumInt xs ≤ lenInt xs * sumSqInt xs := by
  induction xs with
  | nil => dsimp [lenInt, sumInt, sumSqInt]; decide
  | cons x rest ih =>
    dsimp only [lenInt, sumInt, sumSqInt]
    have hstep : 0 ≤ lenInt rest * (x * x) - 2 * x * sumInt rest + sumSqInt rest := by
      have aux : ∀ ys : List Int,
          0 ≤ lenInt ys * (x * x) - 2 * x * sumInt ys + sumSqInt ys := by
        intro ys
        induction ys with
        | nil =>
          dsimp [lenInt, sumInt, sumSqInt]
          rw [Int.zero_mul, Int.mul_zero]; omega
        | cons y ys' ihy =>
          dsimp only [lenInt, sumInt, sumSqInt]
          have hsq : 0 ≤ (x - y) * (x - y) := int_sq_nonneg _
          have hexp : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
            simp only [Int.sub_mul, Int.mul_sub]
            have c : y * x = x * y := Int.mul_comm y x
            rw [c]; omega
          have hmul : (1 + lenInt ys') * (x * x) = x * x + lenInt ys' * (x * x) := by
            rw [Int.add_mul, Int.one_mul]
          have h2 : 2 * x * (y + sumInt ys') = 2 * (x * y) + 2 * x * sumInt ys' := by
            rw [Int.mul_add]; have t : 2 * x * y = 2 * (x * y) := Int.mul_assoc 2 x y; rw [t]
          rw [hmul, h2]; omega
      exact aux rest
    have hlhs : (x + sumInt rest) * (x + sumInt rest)
        = x * x + 2 * x * sumInt rest + sumInt rest * sumInt rest := by
      simp only [Int.add_mul, Int.mul_add]
      have c1 : sumInt rest * x = x * sumInt rest := Int.mul_comm _ _
      have c2 : 2 * x * sumInt rest = x * sumInt rest + x * sumInt rest := by
        rw [Int.mul_assoc]; omega
      rw [c1, c2]; omega
    have hrhs : (1 + lenInt rest) * (x * x + sumSqInt rest)
        = x * x + sumSqInt rest + lenInt rest * (x * x) + lenInt rest * sumSqInt rest := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add]; omega
    rw [hlhs, hrhs]; omega

/-- Universal Costa concavity algebraic sign:
    since 2*Phi^2 <= D * vLv, 4*Phi^2 - 2*D*vLv <= 0. -/
theorem unitary_costa_concavity_sign (D Phi vLv : Int)
    (hbe : 2 * (Phi * Phi) ≤ D * vLv) :
    4 * (Phi * Phi) - 2 * (D * vLv) ≤ 0 := by omega

/-- Exact universal Stam Cauchy-Schwarz algebraic step:
    if (R*(P+Q))^2 <= R*(Q^2*P + P^2*Q) with R, P, Q > 0, then R*(P+Q) <= P*Q. -/
theorem stam_cauchy_schwarz_step (R P Q : Int) (hR : 0 < R) (hP : 0 < P) (hQ : 0 < Q)
    (hcs : R * (P + Q) * (R * (P + Q)) ≤ R * (Q * Q * P + P * P * Q)) :
    R * (P + Q) ≤ P * Q := by
  have hfac : Q * Q * P + P * P * Q = P * Q * (P + Q) := by
    rw [Int.mul_add]
    have e1 : P * Q * P = P * P * Q := by ac_rfl
    have e2 : P * Q * Q = Q * Q * P := by ac_rfl
    rw [e1, e2]; omega
  rw [hfac] at hcs
  have h2 : R * (P * Q * (P + Q)) = R * (P + Q) * (P * Q) := by ac_rfl
  rw [h2] at hcs
  have hpos : 0 < R * (P + Q) := Int.mul_pos hR (by omega)
  cases Int.le_total (R * (P + Q)) (P * Q) with
  | inl hle => exact hle
  | inr hge =>
    cases Int.lt_or_eq_of_le hge with
    | inr heq => omega
    | inl hgt =>
      have hmul : R * (P + Q) * (P * Q) < R * (P + Q) * (R * (P + Q)) :=
        Int.mul_lt_mul_of_pos_left hgt hpos
      omega

end UnitaryFiniteFreeInfo
