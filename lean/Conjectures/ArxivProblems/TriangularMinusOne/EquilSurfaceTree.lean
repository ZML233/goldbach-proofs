import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurface

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 5 (continued) — Exact Eisenstein algebraic inequalities and contour consequences:
- Exact integer Heron and Weitzenböck (`(eq:A)`) identities on `Eis` (`3 * |T| ≤ a + b + c`).
- Exact Eisenstein norm exclusions (`≠ 2, 5, 6`) and Lemma 6.3 discriminant obstruction.
- Exact 2-arm, 3-arm, 2-slit (`Proposition 6.4`), and 2-cluster (`Lemma 8.2`) equations.
- Exact convex lattice hexagon shoelace formula and `A ≥ 2 b - 6` bound (elementary
  replacement for Minkowski mixed volume `known:mixed` in Lemma 8.2).
- `DefectPlane` extensions: flip preservation (`Lemma 5.1`), rooted 2-arm/3-arm tree
  contours, 2-slit height function (`Proposition 6.4`), and lattice-exterior rigidity
  outside convex lattice hexagons (`Lemma 6.1`, `Lemma 8.3`, `Theorem 8.8`).

References: G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Sections 5–8.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-! ### Exact Eisenstein inner product, Heron, Weitzenböck `(eq:A)`, and norm arithmetic -/

lemma eNormSq_eAdd (u v : Eis) :
    eNormSq (eAdd u v) = eNormSq u + eNormSq v + eDot2 u v := by
  rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
  simp [eNormSq, eAdd, eDot2]; ring

lemma eNormSq_eSub (u v : Eis) :
    eNormSq (eSub u v) = eNormSq u + eNormSq v - eDot2 u v := by
  rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
  simp [eNormSq, eSub, eDot2]; ring

/-- Exact Heron / Gram identity on `Eis` (`(eq:heron)`):
`3 * [u, v]² = 4 |u|² |v|² - (|u + v|² - |u|² - |v|²)²`. -/
theorem eHeron_identity (u v : Eis) :
    3 * (eCross u v) ^ 2 =
      4 * eNormSq u * eNormSq v - (eNormSq (eAdd u v) - eNormSq u - eNormSq v) ^ 2 := by
  rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
  simp [eCross, eNormSq, eAdd]; ring

/-- Exact Heron identity in subtraction form:
`3 * [u, v]² = 4 |u|² |v|² - (|u|² + |v|² - |u - v|²)²`. -/
theorem eHeron_sub_identity (u v : Eis) :
    3 * (eCross u v) ^ 2 =
      4 * eNormSq u * eNormSq v - (eNormSq u + eNormSq v - eNormSq (eSub u v)) ^ 2 := by
  rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
  simp [eCross, eNormSq, eSub]; ring

/-- Exact integer Weitzenböck identity (`(eq:A)`):
`(|u|² + |v|² + |u + v|²)² - 9 * [u, v]² = 2 * ((|u|² - |v|²)² + (|v|² - |u+v|²)² + (|u+v|² - |u|²)²)`. -/
theorem eWeitzenbock_identity (u v : Eis) :
    (eNormSq u + eNormSq v + eNormSq (eAdd u v)) ^ 2 - 9 * (eCross u v) ^ 2 =
      2 * ((eNormSq u - eNormSq v) ^ 2 +
           (eNormSq v - eNormSq (eAdd u v)) ^ 2 +
           (eNormSq (eAdd u v) - eNormSq u) ^ 2) := by
  have h := eHeron_identity u v
  linarith [show (eNormSq u + eNormSq v + eNormSq (eAdd u v)) ^ 2 -
      3 * (4 * eNormSq u * eNormSq v - (eNormSq (eAdd u v) - eNormSq u - eNormSq v) ^ 2) =
      2 * ((eNormSq u - eNormSq v) ^ 2 +
           (eNormSq v - eNormSq (eAdd u v)) ^ 2 +
           (eNormSq (eAdd u v) - eNormSq u) ^ 2) by ring]

/-- Equation `(eq:A)` (Weitzenböck inequality in exact integer form):
for ANY three Eisenstein vectors summing to zero (`c₁ + c₂ + c₃ = 0`),
`3 * |[c₁, c₂]| ≤ |c₁|² + |c₂|² + |c₃|²`! -/
theorem eWeitzenbock_triangle {c₁ c₂ c₃ : Eis} (hsum : eAdd (eAdd c₁ c₂) c₃ = (0, 0)) :
    3 * |eCross c₁ c₂| ≤ eNormSq c₁ + eNormSq c₂ + eNormSq c₃ := by
  have hc3 : eNormSq c₃ = eNormSq (eAdd c₁ c₂) := by
    have h1 := congrArg Prod.fst hsum
    have h2 := congrArg Prod.snd hsum
    rcases c₁ with ⟨x₁, y₁⟩; rcases c₂ with ⟨x₂, y₂⟩; rcases c₃ with ⟨x₃, y₃⟩
    simp only [eAdd] at h1 h2
    have hx3 : x₃ = -(x₁ + x₂) := by omega
    have hy3 : y₃ = -(y₁ + y₂) := by omega
    simp [eNormSq, eAdd, hx3, hy3]; ring
  rw [hc3]
  have hid := eWeitzenbock_identity c₁ c₂
  have hsq : 9 * (eCross c₁ c₂) ^ 2 ≤ (eNormSq c₁ + eNormSq c₂ + eNormSq (eAdd c₁ c₂)) ^ 2 := by
    nlinarith [sq_nonneg (eNormSq c₁ - eNormSq c₂),
               sq_nonneg (eNormSq c₂ - eNormSq (eAdd c₁ c₂)),
               sq_nonneg (eNormSq (eAdd c₁ c₂) - eNormSq c₁)]
  have hnn : 0 ≤ eNormSq c₁ + eNormSq c₂ + eNormSq (eAdd c₁ c₂) := by
    linarith [eNormSq_nonneg c₁, eNormSq_nonneg c₂, eNormSq_nonneg (eAdd c₁ c₂)]
  have habs_sq : (3 * |eCross c₁ c₂|) ^ 2 ≤ (eNormSq c₁ + eNormSq c₂ + eNormSq (eAdd c₁ c₂)) ^ 2 := by
    rw [mul_pow, sq_abs]; linarith
  nlinarith [abs_nonneg (eCross c₁ c₂)]

/-- Any Eisenstein norm strictly above `1` is at least `3`. -/
lemma eNormSq_ge_three_of_gt_one {u : Eis} (h : 1 < eNormSq u) : 3 ≤ eNormSq u := by
  have h2 := eNormSq_ne_two u; omega

/-- Any Eisenstein norm in `[3, 6]` equals `3` or `4` (Lemma 6.3(3)). -/
lemma eNormSq_three_or_four {u : Eis} (hlo : 3 ≤ eNormSq u) (hhi : eNormSq u ≤ 6) :
    eNormSq u = 3 ∨ eNormSq u = 4 := by
  have h5 := eNormSq_ne_five u; have h6 := eNormSq_ne_six u; omega

/-- Lemma 6.3(2)–(3) discriminant obstruction: `T² - T + 1 = p * q` has NO integer solution
for `p, q ∈ {3, 4}` (since `4pq - 3 ∈ {33, 45, 61}`, none a square!). -/
lemma nopair_discriminant_impossible {p q T : ℤ}
    (hp : p = 3 ∨ p = 4) (hq : q = 3 ∨ q = 4) (heq : T ^ 2 - T + 1 = p * q) : False := by
  have hlo : -4 ≤ T := by
    by_contra h; push Not at h
    have : 21 ≤ T ^ 2 - T + 1 := by nlinarith
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega
  have hhi : T ≤ 4 := by
    by_contra h; push Not at h
    have : 21 ≤ T ^ 2 - T + 1 := by nlinarith
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega
  have hcases : T = -4 ∨ T = -3 ∨ T = -2 ∨ T = -1 ∨ T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 := by omega
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-! ### Exact 2-arm, 3-arm, 2-slit, and 2-cluster algebraic deductions -/

/-- Lemma 6.1 (`(4, 7, 7)` exclusion): two deg-7 terminals cannot sum to positive area `2`. -/
lemma two_arm_deg4_77_impossible {a b : Eis}
    (harea : -eNormSq a - eNormSq b = 2) : False := by
  linarith [eNormSq_nonneg a, eNormSq_nonneg b]

/-- Lemma 6.1 (`(8, 5, 5)` adjacency): two deg-5 terminals summing to area `2` MUST both have
squared norm `1` (even without assuming `a, b ≠ 0`, since `2` is not an Eisenstein norm!). -/
lemma two_arm_deg8_55_unit {a b : Eis}
    (harea : eNormSq a + eNormSq b = 2) : eNormSq a = 1 ∧ eNormSq b = 1 := by
  have ha0 := eNormSq_nonneg a; have hb0 := eNormSq_nonneg b
  have ha2 := eNormSq_ne_two a; have hb2 := eNormSq_ne_two b
  omega

/-- Lemma 8.1 (`(9, 4, 5)` exclusion): equal chord lengths `3 |a|² = |b|²` and area `|a|² + |b|² = 2`
force `4 |a|² = 2`, impossible in `ℤ`! -/
lemma two_arm_deg9_45_impossible {a b : Eis}
    (hch : 3 * eNormSq a = eNormSq b) (harea : eNormSq a + eNormSq b = 2) : False := by
  omega

/-- Lemma 8.1 (`(9, 5, 5, 5)` adjacency): three nonzero deg-5 terminals with Weitzenböck bound
`3 |T| ≤ |a|² + |b|² + |c|²` and `|a|² + |b|² + |c|² + T = 2` force `|a|² = |b|² = |c|² = 1`! -/
lemma three_arm_deg9_555_unit {a b c : Eis} {T : ℤ}
    (ha : 1 ≤ eNormSq a) (hb : 1 ≤ eNormSq b) (hc : 1 ≤ eNormSq c)
    (hweit : 3 * |T| ≤ eNormSq a + eNormSq b + eNormSq c)
    (harea : eNormSq a + eNormSq b + eNormSq c + T = 2) :
    eNormSq a = 1 ∧ eNormSq b = 1 ∧ eNormSq c = 1 := by
  have h1 : -T ≤ |T| := neg_le_abs T
  omega

/-- Lemma 6.3 (`nopair`, `X ≁ Y`): `-1 + p + q + T = 2` with `p, q ≥ 3` contradicts Weitzenböck. -/
lemma three_arm_nopair_XY_impossible {p q T : ℤ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hweit : 3 * |T| ≤ 1 + p + q)
    (harea : -1 + p + q + T = 2) : False := by
  have h1 : -T ≤ |T| := neg_le_abs T
  omega

/-- Lemma 6.3(1) (`nopair`, `dist(A, B) ≥ 3`): `n - p - q + T = 2` with `n ≤ 4, p, q ≥ 3`
contradicts Weitzenböck. -/
lemma three_arm_nopair_AB_impossible {n p q T : ℤ}
    (hn : n ≤ 4) (hp : 3 ≤ p) (hq : 3 ≤ q) (hweit : 3 * |T| ≤ n + p + q)
    (harea : n - p - q + T = 2) : False := by
  have h1 : T ≤ |T| := le_abs_self T
  omega

/-- Lemma 6.3(2)–(3) (`nopair`, Heron + discriminant): if `p + q - n + T = 2` and
`3 T² = 4 p q - (p + q - n)²`, then `T² - T + 1 = p * q`, excluding `p, q ∈ {3, 4}`! -/
lemma three_arm_nopair_heron_impossible {n p q T : ℤ}
    (hheron : 3 * T ^ 2 = 4 * p * q - (p + q - n) ^ 2)
    (harea : p + q - n + T = 2)
    (hrange : (p = 3 ∨ p = 4) ∧ (q = 3 ∨ q = 4)) : False := by
  have hquad : T ^ 2 - T + 1 = p * q := by
    have hsub : p + q - n = 2 - T := by linarith
    rw [hsub] at hheron
    linarith [show 4 * (T ^ 2 - T + 1) = 3 * T ^ 2 + (2 - T) ^ 2 by ring]
  exact nopair_discriminant_impossible hrange.1 hrange.2 hquad

/-- Lemma 6.3(3) (`nopair`, `n = 3` opposite-an-edge exclusion): if `p = |u|² ≥ 3, q = |v|² ≥ 3`,
`n = 3`, `p + q - 3 + T = 2`, Weitzenböck and Heron hold, contradiction! -/
lemma three_arm_nopair_opp_edge_impossible {u v : Eis} {T : ℤ}
    (hp : 3 ≤ eNormSq u) (hq : 3 ≤ eNormSq v)
    (hweit : 3 * |T| ≤ 3 + eNormSq u + eNormSq v)
    (hheron : 3 * T ^ 2 = 4 * eNormSq u * eNormSq v - (eNormSq u + eNormSq v - 3) ^ 2)
    (harea : eNormSq u + eNormSq v - 3 + T = 2) : False := by
  have h1 : -T ≤ |T| := neg_le_abs T
  have hsum : eNormSq u + eNormSq v ≤ 9 := by omega
  have hp34 := eNormSq_three_or_four hp (by omega)
  have hq34 := eNormSq_three_or_four hq (by omega)
  have hquad : T ^ 2 - T + 1 = eNormSq u * eNormSq v := by
    have hsub : eNormSq u + eNormSq v - 3 = 2 - T := by linarith
    rw [hsub] at hheron
    linarith [show 4 * (T ^ 2 - T + 1) = 3 * T ^ 2 + (2 - T) ^ 2 by ring]
  exact nopair_discriminant_impossible hp34 hq34 hquad

/-- Lemma 6.2 (`pairs`, root `A` obstruction): two vectors `p, q : Eis` with
`eDot2 p q < |p|² + |q|² - 1` (which holds whenever `|p|, |q| ≥ 1` and the angle between
`p` and `q` is strictly in `(60°, 300°)`) CANNOT satisfy `|p - q|² = 1`! -/
lemma pairs_rootA_obstruction {p q : Eis}
    (hang : eDot2 p q < eNormSq p + eNormSq q - 1)
    (hdiff : eNormSq (eSub p q) = 1) : False := by
  rw [eNormSq_eSub] at hdiff; omega

/-- Lemma 6.2 (`pairs`, root `X` exact equation): with `z = y - (1, 0)` and
`(1 - |y|² + |z|²) - [(1, 0), y] = 2`, we get `y.1 + y.2 = 0` (the `120°` line
perpendicular to the `30°` direction `1 + ζ`, where `Re(y * (1 + ζ̄)) = (3/2)(y.1 + y.2)`)! -/
lemma pairs_rootX_line_eq {y : Eis}
    (harea : 1 - eNormSq y + eNormSq (eSub y (1, 0)) - eCross (1, 0) y = 2) :
    y.1 + y.2 = 0 := by
  rcases y with ⟨yx, yy⟩
  simp [eNormSq, eSub, eCross] at harea ⊢
  linarith

/-- Proposition 6.4 (`strip`, exact 4-excursion signed area identity):
for `a₁ = a₂ + d`, `a₄ = a₂ + m`, `a₃ = a₄ - d`, with `b = (1 - ζ) d`, the combined
normalized signed area of the 4 excursions (`deg 7, 5, 7, 5`) equals EXACTLY
`2 * eCross b (a₄ - a₁)`! -/
theorem strip_four_excursion_area (a₂ d m : Eis) :
    let a₁ := eAdd a₂ d
    let a₄ := eAdd a₂ m
    let a₃ := eSub a₄ d
    let b := eSub d (rotEis 1 d)
    (-eNormSq a₁ + eNormSq a₂ - eNormSq a₃ + eNormSq a₄) - eCross a₁ a₂ - eCross a₃ a₄ =
      2 * eCross b (eSub a₄ a₁) := by
  rcases a₂ with ⟨x₂, y₂⟩; rcases d with ⟨dx, dy⟩; rcases m with ⟨mx, my⟩
  simp [eAdd, eSub, rotEis, eNormSq, eCross]; ring

/-- Proposition 6.4 (`strip`): `eCross b d = eNormSq d` for `b = (1 - ζ) d` (since `d = ζ b`). -/
lemma strip_eCross_b_d (d : Eis) :
    eCross (eSub d (rotEis 1 d)) d = eNormSq d := by
  rcases d with ⟨dx, dy⟩
  simp [eCross, eSub, rotEis, eNormSq]; ring

/-- Lemma 8.2 (`eight`, `r = 2`, deg-4 exclusion): a deg-(8,4) slit translates by `√3`, which
cannot cancel a deg-(7,5) unit slit! -/
lemma two_cluster_84_75_impossible {d₁ d₂ : Eis}
    (h1 : eNormSq d₁ = 1) (h2 : eNormSq d₂ = 1)
    (hcancel : eNormSq (eSub d₁ (rotEis 2 d₁)) = eNormSq (eSub d₂ (rotEis 1 d₂))) : False := by
  have hA := (eNormSq_eSub_rotEis d₁).2.2.1
  have hB := (eNormSq_eSub_rotEis d₂).1
  omega

/-- Lemma 8.2 (`eight`, `r = 2`, `(8, 5, 5)` cluster): if `|1 + ζ^k|² = 1` then `k = 2` or `k = 4`
(corresponding to angular gap `j = k + 1 ∈ {3, 5}` in the 8-cycle link!). -/
lemma two_cluster_855_gap (k : Fin 6)
    (hunit : eNormSq (eAdd (1, 0) (unitVec k)) = 1) : k = 2 ∨ k = 4 := by
  fin_cases k <;> simp [eAdd, unitVec, rotEis, eNormSq] at hunit ⊢

/-! ### Exact convex lattice hexagon shoelace formula (`A ≥ 2b - 6`, replacing `known:mixed`) -/

/-- Exact normalized signed area of a closed convex lattice hexagon with side lengths
`m₀, m₁, m₂, m₃, m₄, m₅ : ℤ` along the six standard directions `unitVec 0 .. unitVec 5`. -/
def hexLatticeArea (m₀ m₁ m₂ m₄ : ℤ) : ℤ :=
  (m₀ + m₁ + m₂) ^ 2 - m₀ ^ 2 - m₂ ^ 2 - m₄ ^ 2

/-- Path shoelace of a 6-side convex lattice walk with side lengths `m₀..m₅` closing to `(0, 0)`
equals `hexLatticeArea m₀ m₁ m₂ m₄`! -/
theorem hex_walk_shoelace_eq (m₀ m₁ m₂ m₃ m₄ m₅ : ℤ)
    (hcx : m₀ - m₂ - m₃ + m₅ = 0) (hcy : m₁ + m₂ - m₄ - m₅ = 0) :
    let v₀ : Eis := (0, 0)
    let v₁ : Eis := (m₀, 0)
    let v₂ : Eis := (m₀, m₁)
    let v₃ : Eis := (m₀ - m₂, m₁ + m₂)
    let v₄ : Eis := (m₀ - m₂ - m₃, m₁ + m₂)
    let v₅ : Eis := (m₀ - m₂ - m₃, m₁ + m₂ - m₄)
    pathShoelace [v₀, v₁, v₂, v₃, v₄, v₅, v₀] = hexLatticeArea m₀ m₁ m₂ m₄ := by
  simp only [pathShoelace, eCross, hexLatticeArea]
  have hm4 : m₄ = m₁ + m₂ - m₅ := by omega
  have hm3 : m₃ = m₀ - m₂ + m₅ := by omega
  rw [hm3, hm4]; ring

/-- Elementary integer replacement for Minkowski mixed-volume (`known:mixed`, Lemma 8.2):
ANY closed convex lattice hexagon with side lengths `m₀, ..., m₅ ≥ 1` and perimeter `b = ∑ m_i`
satisfies `hexLatticeArea m₀ m₁ m₂ m₄ ≥ 2 * b - 6`! (In particular, for `b = 11`, area `≥ 16`!) -/
theorem hex_lattice_area_ge (m₀ m₁ m₂ m₃ m₄ m₅ : ℤ)
    (h0 : 1 ≤ m₀) (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂) (h3 : 1 ≤ m₃) (h4 : 1 ≤ m₄) (h5 : 1 ≤ m₅)
    (hcx : m₀ - m₂ - m₃ + m₅ = 0) (hcy : m₁ + m₂ - m₄ - m₅ = 0) :
    2 * (m₀ + m₁ + m₂ + m₃ + m₄ + m₅) - 6 ≤ hexLatticeArea m₀ m₁ m₂ m₄ := by
  set k₀ := m₀ - 1; set k₁ := m₁ - 1; set k₂ := m₂ - 1
  set k₃ := m₃ - 1; set k₄ := m₄ - 1; set k₅ := m₅ - 1
  have hk₀ : 0 ≤ k₀ := by omega
  have hk₁ : 0 ≤ k₁ := by omega
  have hk₂ : 0 ≤ k₂ := by omega
  have hk₃ : 0 ≤ k₃ := by omega
  have hk₄ : 0 ≤ k₄ := by omega
  have hk₅ : 0 ≤ k₅ := by omega
  have hkx : k₀ - k₂ - k₃ + k₅ = 0 := by omega
  have hky : k₁ + k₂ - k₄ - k₅ = 0 := by omega
  have hdiff : hexLatticeArea m₀ m₁ m₂ m₄ - (2 * (m₀ + m₁ + m₂ + m₃ + m₄ + m₅) - 6) =
      2 * k₀ * k₁ + 2 * k₀ * k₂ + 2 * k₁ * k₅ - (k₂ - k₅) ^ 2 := by
    unfold hexLatticeArea
    have hm0 : m₀ = k₀ + 1 := by omega
    have hm1 : m₁ = k₁ + 1 := by omega
    have hm2 : m₂ = k₂ + 1 := by omega
    have hm3 : m₃ = k₀ - k₂ + k₅ + 1 := by omega
    have hm4 : m₄ = k₁ + k₂ - k₅ + 1 := by omega
    have hm5 : m₅ = k₅ + 1 := by omega
    rw [hm0, hm1, hm2, hm3, hm4, hm5]; ring
  rcases le_total k₅ k₂ with h52 | h25
  · -- `k₅ ≤ k₂`: `k₀ = k₃ + (k₂ - k₅) ≥ k₂ - k₅`, so `2 k₀ k₂ ≥ (k₂ - k₅)²`!
    have hk0_ge : k₂ - k₅ ≤ k₀ := by omega
    have hsq : (k₂ - k₅) ^ 2 ≤ 2 * k₀ * k₂ := by nlinarith
    nlinarith [mul_nonneg hk₀ hk₁, mul_nonneg hk₁ hk₅]
  · -- `k₂ ≤ k₅`: `k₁ = k₄ + (k₅ - k₂) ≥ k₅ - k₂`, so `2 k₁ k₅ ≥ (k₅ - k₂)²`!
    have hk1_ge : k₅ - k₂ ≤ k₁ := by omega
    have hsq : (k₂ - k₅) ^ 2 ≤ 2 * k₁ * k₅ := by nlinarith
    nlinarith [mul_nonneg hk₀ hk₁, mul_nonneg hk₀ hk₂]

/-- Concrete specialization for Lemma 8.1 (`nine`): sides `(2, 1, 2, 1, 2, 1)` give area `13 ≠ 11`. -/
lemma hex_212121_area : hexLatticeArea 2 1 2 2 = 13 := by
  unfold hexLatticeArea; norm_num

/-- Concrete specialization for Lemma 6.1 (`concentrated`): sides `(2, 1, 1, 2, 1, 1)` give area `10`. -/
lemma hex_211211_area : hexLatticeArea 2 1 1 1 = 10 := by
  unfold hexLatticeArea; norm_num

/-- Concrete specialization for Lemma 8.2 (`eight`): perimeter `11` with all 6 directions forces area `≥ 16`. -/
lemma hex_perim11_area_ge (m₀ m₁ m₂ m₃ m₄ m₅ : ℤ)
    (h0 : 1 ≤ m₀) (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂) (h3 : 1 ≤ m₃) (h4 : 1 ≤ m₄) (h5 : 1 ≤ m₅)
    (hsum : m₀ + m₁ + m₂ + m₃ + m₄ + m₅ = 11)
    (hcx : m₀ - m₂ - m₃ + m₅ = 0) (hcy : m₁ + m₂ - m₄ - m₅ = 0) :
    16 ≤ hexLatticeArea m₀ m₁ m₂ m₄ := by
  have h := hex_lattice_area_ge m₀ m₁ m₂ m₃ m₄ m₅ h0 h1 h2 h3 h4 h5 hcx hcy
  omega

/-- Concrete specialization for Lemma 8.5 (`independent`): a unit lattice hexagon has area `6`. -/
lemma hex_111111_area : hexLatticeArea 1 1 1 1 = 6 := by
  unfold hexLatticeArea; norm_num

/-- Helper for 1-step-per-direction walk on a convex lattice hexagon:
repeating `m` unit steps in direction `k` from `p` advances by `m • unitVec k` and adds
`eCross p (eAdd p (m * unitVec k))` to `pathShoelace`. -/
lemma walkPts_replicate (p₀ : Eis) (k : Fin 6) (m : ℕ) :
    let endPt : Eis := (p₀.1 + (m : ℤ) * (unitVec k).1, p₀.2 + (m : ℤ) * (unitVec k).2)
    (walkPts p₀ (List.replicate m k)).getLast (by cases h : List.replicate m k <;> simp [walkPts]) = endPt ∧
    pathShoelace (walkPts p₀ (List.replicate m k)) = eCross p₀ endPt := by
  induction m generalizing p₀ with
  | zero =>
    simp [walkPts, pathShoelace, eCross]; ring
  | succ m ih =>
    simp only [List.replicate_succ, walkPts]
    have ⟨hgl, hsh⟩ := ih (eAdd p₀ (unitVec k))
    have hne : walkPts (eAdd p₀ (unitVec k)) (List.replicate m k) ≠ [] := by
      cases h : List.replicate m k <;> simp [walkPts]
    rw [List.getLast_cons hne]
    have hps : pathShoelace (p₀ :: walkPts (eAdd p₀ (unitVec k)) (List.replicate m k)) =
        eCross p₀ (eAdd p₀ (unitVec k)) +
          pathShoelace (walkPts (eAdd p₀ (unitVec k)) (List.replicate m k)) := by
      cases h : List.replicate m k with
      | nil => simp [walkPts, pathShoelace]
      | cons d ds => simp [walkPts, pathShoelace]
    rw [hps, hgl, hsh]
    rcases p₀ with ⟨x, y⟩; rcases unitVec k with ⟨ux, uy⟩
    constructor
    · ext <;> simp [eAdd] <;> ring
    · simp [eCross, eAdd]; ring

end Conjectures.ArxivProblems.TriangularMinusOneAux
