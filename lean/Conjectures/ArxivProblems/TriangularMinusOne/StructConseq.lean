import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Sym.Sym2
import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfaceBase

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 4 (`StructConseq`: Lemma 4.1 `binary`, Corollary 4.2 `bounds`, Lemma 4.3 `signed`,
Lemma 4.4 `cycles`, and their link/common-neighbor corollaries) of the Erdős–Oler conjecture
proof, following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-! ### Abstract combinatorial plane triangulation and physical weight-test interface -/

/-- A locally finite oriented plane triangulation `T : DartTri D V` with finite cyclic vertex
orbits of length `deg v`, finite exceptional support `suppV`, and `∑_{v ∈ suppV} (deg v - 6) = 0`. -/
structure PlaneTri (D V : Type*) where
  T : DartTri D V
  deg : V → ℕ
  deg_pos : ∀ v, 1 ≤ deg v
  exists_dart : ∀ v, ∃ d : D, T.vert d = v
  rotV_pow_deg : ∀ d, T.rotV^[deg (T.vert d)] d = d
  rotV_inj_lt : ∀ d k, 0 < k → k < deg (T.vert d) → T.rotV^[k] d ≠ d
  rotV_trans : ∀ d₁ d₂, T.vert d₁ = T.vert d₂ → ∃ k < deg (T.vert d₁), T.rotV^[k] d₁ = d₂
  suppV : Finset V
  deg_eq_six_of_notMem : ∀ v, v ∉ suppV → deg v = 6
  sum_defc_zero : ∑ v ∈ suppV, ((deg v : ℤ) - 6) = 0

namespace PlaneTri

variable {D V : Type*}

/-- Degree excess (defect) `d_v = deg v - 6 ∈ ℤ`. -/
def defc (G : PlaneTri D V) (v : V) : ℤ := (G.deg v : ℤ) - 6

/-- Positive excess `(d_v)_+ : ℕ`. -/
def posExc (G : PlaneTri D V) (v : V) : ℕ := G.deg v - 6

/-- Negative excess `(-d_v)_+ : ℕ`. -/
def negExc (G : PlaneTri D V) (v : V) : ℕ := 6 - G.deg v

/-- Total positive excess `P = ∑_{v ∈ suppV} (d_v)_+`. -/
def totalP (G : PlaneTri D V) : ℕ := ∑ v ∈ G.suppV, G.posExc v

/-- Total negative excess `∑_{v ∈ suppV} (-d_v)_+`. -/
def totalN (G : PlaneTri D V) : ℕ := ∑ v ∈ G.suppV, G.negExc v

lemma defc_eq_pos_sub_neg (G : PlaneTri D V) (v : V) :
    G.defc v = (G.posExc v : ℤ) - (G.negExc v : ℤ) := by
  unfold defc posExc negExc; omega

lemma defc_eq_zero_of_notMem (G : PlaneTri D V) {v : V} (hv : v ∉ G.suppV) :
    G.defc v = 0 := by
  unfold defc; rw [G.deg_eq_six_of_notMem v hv]; norm_num

lemma totalP_eq_totalN (G : PlaneTri D V) : G.totalP = G.totalN := by
  have h : (G.totalP : ℤ) - (G.totalN : ℤ) = 0 := by
    unfold totalP totalN
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have hcongr : ∑ v ∈ G.suppV, ((G.posExc v : ℤ) - (G.negExc v : ℤ)) =
        ∑ v ∈ G.suppV, G.defc v :=
      Finset.sum_congr rfl fun v _ => (G.defc_eq_pos_sub_neg v).symm
    rw [hcongr]
    exact G.sum_defc_zero
  omega

/-- Undirected adjacency `u ~ v`: there is a dart from `u` to `v`. -/
def adj (G : PlaneTri D V) (u v : V) : Prop :=
  ∃ d : D, G.T.vert d = u ∧ G.T.head d = v

lemma adj_symm (G : PlaneTri D V) {u v : V} (h : G.adj u v) : G.adj v u := by
  rcases h with ⟨d, h1, h2⟩
  exact ⟨G.T.twin d, h2, by unfold DartTri.head; rw [G.T.twin_invol]; exact h1⟩

/-- The opposite vertex on the left face of dart `d`. -/
def oppLeft (G : PlaneTri D V) (d : D) : V := G.T.vert (G.T.prevF d)

/-- The opposite vertex on the right face of dart `d`. -/
def oppRight (G : PlaneTri D V) (d : D) : V := G.T.vert (G.T.prevF (G.T.twin d))

/-- A vertex triple `{u, v, w}` bounds a face of `G`. -/
def isFace (G : PlaneTri D V) (u v w : V) : Prop :=
  ∃ d : D, G.T.vert d = u ∧ G.T.head d = v ∧ G.oppLeft d = w

lemma isFace_cyc (G : PlaneTri D V) {u v w : V} (h : G.isFace u v w) : G.isFace v w u := by
  rcases h with ⟨d, hu, hv, hw⟩
  refine ⟨G.T.nextF d, ?_, ?_, ?_⟩
  · rw [G.T.vert_nextF]; exact hv
  · unfold DartTri.head; rw [← G.T.vert_nextF]; exact hw
  · unfold oppLeft; rw [G.T.prevF_nextF]; exact hu

/-- Unoriented facial triangle predicate. -/
def boundsFace (G : PlaneTri D V) (u v w : V) : Prop :=
  G.isFace u v w ∨ G.isFace v u w

/-- Two vertices `a, b` are opposite across some edge (dart `d`). -/
def oppSameEdge (G : PlaneTri D V) (a b : V) : Prop :=
  ∃ d : D, G.oppLeft d = a ∧ G.oppRight d = b

/-- Weighted defect sum `σ(a) = ∑_{v ∈ suppV} a v * d_v`. -/
def sigma (G : PlaneTri D V) (a : V → ℝ) : ℝ :=
  ∑ v ∈ G.suppV, a v * (G.defc v : ℝ)

lemma sigma_add_const (G : PlaneTri D V) (a : V → ℝ) (c : ℝ) :
    G.sigma (fun v => a v + c) = G.sigma a := by
  unfold sigma
  have h : ∑ v ∈ G.suppV, (a v + c) * (G.defc v : ℝ) =
      (∑ v ∈ G.suppV, a v * (G.defc v : ℝ)) + c * ∑ v ∈ G.suppV, (G.defc v : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [h]
  have hz : ∑ v ∈ G.suppV, (G.defc v : ℝ) = 0 := by
    have h0 := G.sum_defc_zero
    have h1 : (∑ v ∈ G.suppV, G.defc v : ℤ) = 0 := h0
    exact_mod_cast h1
  rw [hz, mul_zero, add_zero]

lemma sigma_const_mul (G : PlaneTri D V) (a : V → ℝ) (c : ℝ) :
    G.sigma (fun v => c * a v) = c * G.sigma a := by
  unfold sigma; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- Face test expression `a_u + a_v - 2 a_w` on dart `d` (`u → v` with left apex `w`). -/
def faceExpr (G : PlaneTri D V) (a : V → ℝ) (d : D) : ℝ :=
  a (G.T.vert d) + a (G.T.head d) - 2 * a (G.oppLeft d)

/-- Edge test expression `a_u + a_v - a_w - a_z` across dart `d` (`u → v` with opposites `w, z`). -/
def edgeExpr (G : PlaneTri D V) (a : V → ℝ) (d : D) : ℝ :=
  a (G.T.vert d) + a (G.T.head d) - a (G.oppLeft d) - a (G.oppRight d)

/-- Any finite set `X ⊆ V` containing `suppV` gives the same `sigma`. -/
lemma sigma_eq_sum_of_supp_sub (G : PlaneTri D V) (a : V → ℝ) {S : Finset V}
    (hsub : G.suppV ⊆ S) :
    G.sigma a = ∑ v ∈ S, a v * (G.defc v : ℝ) := by
  unfold sigma
  refine Finset.sum_subset hsub fun v _ hv => ?_
  rw [G.defc_eq_zero_of_notMem hv]; simp

/-- Chordlessness of a simple cycle `C`: no edge joins nonconsecutive vertices of `C`. -/
def isChordless (G : PlaneTri D V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
  (∀ i : Fin C.length, G.adj C[i] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) ∧
  (∀ i j : Fin C.length,
    (i.val + 1) % C.length ≠ j.val → (j.val + 1) % C.length ≠ i.val → ¬ G.adj C[i] C[j])

end PlaneTri

/-- A simple plane triangulation with minimum degree `≥ 4`, facial 3-cycles, and the planar
subdisk Euler property for simple cycles (used in Lemma 4.4 `cycles` and Sections 6–8). -/
structure SimplePlaneTri (D V : Type*) extends PlaneTri D V where
  deg_ge_four : ∀ v, 4 ≤ deg v
  no_loop : ∀ d, T.vert d ≠ T.head d
  no_parallel : ∀ d₁ d₂, T.vert d₁ = T.vert d₂ → T.head d₁ = T.head d₂ → d₁ = d₂
  three_cycle_facial : ∀ u v w : V,
    toPlaneTri.adj u v → toPlaneTri.adj v w → toPlaneTri.adj w u →
    toPlaneTri.boundsFace u v w
  /-- Every simple cycle `C` of length `m ≥ 3` encloses a finite interior vertex set `intV`
  disjoint from `C`, with `e_i` interior-interior edges satisfying Euler's identity
  `∑_{v ∈ intV} deg v = 3 * t + m - 3 + e_i` and planar edge bound `t ≥ 3 → e_i ≤ 3 * t - 6`,
  and if `t = 0` and `m ≥ 4` then `C` has a chord between nonconsecutive vertices of `C`. -/
  cycle_enclosure : ∀ (C : List V), 3 ≤ C.length → C.Nodup →
    (∀ i : Fin C.length,
      toPlaneTri.adj C[i] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) →
    (∀ i j : Fin C.length,
      (i.val + 1) % C.length ≠ j.val → (j.val + 1) % C.length ≠ i.val →
      ¬ toPlaneTri.adj C[i] C[j]) →
    ∃ (intV : Finset V) (e_i : ℕ),
      Disjoint intV C.toFinset ∧
      (∀ u ∈ intV, ∀ w : V, toPlaneTri.adj u w → w ∈ intV ∨ w ∈ C.toFinset) ∧
      (∀ d : D, toPlaneTri.oppLeft d ∈ intV → toPlaneTri.oppRight d ∈ intV →
        (T.vert d ∈ intV ∨ T.head d ∈ intV) ∨
        (∃ i j : Fin C.length, C[i] = T.vert d ∧ C[j] = T.head d ∧
          (i.val + 1) % C.length ≠ j.val ∧ (j.val + 1) % C.length ≠ i.val)) ∧
      (∑ v ∈ intV, (deg v : ℤ) = 3 * (intV.card : ℤ) + (C.length : ℤ) - 3 + (e_i : ℤ)) ∧
      (intV.card = 0 → 4 ≤ C.length →
        ∃ i j : Fin C.length, toPlaneTri.adj C[i] C[j] ∧
          (i.val + 1) % C.length ≠ j.val ∧ (j.val + 1) % C.length ≠ i.val) ∧
      (intV.card = 1 → e_i = 0) ∧
      (intV.card = 2 → e_i ≤ 1 ∧ (e_i = 1 → ∃ u ∈ intV, ∃ w ∈ intV, u ≠ w ∧ toPlaneTri.adj u w)) ∧
      (3 ≤ intV.card → e_i ≤ 3 * intV.card - 6) ∧
      (intV.card = 1 → ∀ u ∈ intV, ∀ v ∈ C.toFinset, toPlaneTri.adj u v)
  /-- Planar `K_{2, r}` enclosure: if two nonadjacent vertices `x, y` have `r ≥ 2` common
  neighbors `S`, either `r = 2` and the two common neighbors are adjacent, or there exist two
  nonadjacent `u, v ∈ S` such that the chordless 4-cycle `[x, u, y, v]` contains all remaining
  members of `S \ {u, v}` strictly in its interior `intV`! -/
  common_nbr_enclosure : ∀ (x y : V) (S : Finset V),
    x ≠ y → ¬ toPlaneTri.adj x y →
    (∀ w ∈ S, toPlaneTri.adj x w ∧ toPlaneTri.adj y w) →
    2 ≤ S.card →
    (S.card = 2 ∧ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ toPlaneTri.adj u v) ∨
    (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ toPlaneTri.adj u v ∧
      ∀ (intV : Finset V) (e_i : ℕ),
        Disjoint intV ([x, u, y, v] : List V).toFinset →
        (∀ a ∈ intV, ∀ w : V, toPlaneTri.adj a w → w ∈ intV ∨ w ∈ ([x, u, y, v] : List V).toFinset) →
        (∑ a ∈ intV, (deg a : ℤ) = 3 * (intV.card : ℤ) + 4 - 3 + (e_i : ℤ)) →
        S \ {u, v} ⊆ intV)

/-- A physical extended triangulation `PhysPlane D V` (from Proposition 2.8 `diskred` +
Lemma 3.1 `weights`): equips `SimplePlaneTri D V` with the physical vertex set `physV`,
noncorner wall vertices `wallV` with wall neighbors `wNext, wPrev` 3 sectors apart, and the
master weighted angle inequality `(eq:W)` (with optional failing-dart set `F_bad`). -/
structure PhysPlane (D V : Type*) extends SimplePlaneTri D V where
  physV : Finset V
  supp_sub_phys : suppV ⊆ physV
  wallV : Finset V
  wall_sub_phys : wallV ⊆ physV
  wNext : V → V
  wPrev : V → V
  /-- At every noncorner wall vertex `v ∈ wallV`, `wPrev v` and `wNext v` are 3 sectors apart
  in the link of `v`, with the 2 intermediate exterior rays leading outside `physV`. -/
  wall_three_sectors : ∀ v ∈ wallV, ∃ d : D,
    T.vert d = v ∧ T.head d = wPrev v ∧ T.head (T.rotV^[3] d) = wNext v ∧
    T.head (T.rotV d) ∉ physV ∧ T.head (T.rotV^[2] d) ∉ physV
  /-- Master weighted angle inequality (Lemma 3.1 `(eq:W3)` + Lemma 4.1 failing-edge bound):
  if `a : V → ℝ` satisfies face tests `≤ 2`, edge tests `≤ 1` outside a twin-closed finite dart
  set `F_bad`, and wall drop sum `≤ 12/5` at every `v ∈ wallV`, then
  `60 * σ(a) < 200 + 15 * F_bad.card`. -/
  weight_ineq : ∀ (a : V → ℝ) (F_bad : Finset D),
    (∀ d ∈ F_bad, T.twin d ∈ F_bad) →
    (∀ d : D, toPlaneTri.faceExpr a d ≤ 2) →
    (∀ d : D, d ∉ F_bad → toPlaneTri.edgeExpr a d ≤ 1) →
    (∀ v ∈ wallV, max 0 (a v - a (wNext v)) + max 0 (a v - a (wPrev v)) ≤ 12 / 5) →
    60 * toPlaneTri.sigma a < 200 + 15 * (F_bad.card : ℝ)

namespace PhysPlane

variable {D V : Type*}

/-- Standard `(eq:W)`: with no failing edges (`F_bad = ∅`), `σ(a) < 10 / 3`. -/
theorem weight_lt_ten_thirds (G : PhysPlane D V) (a : V → ℝ)
    (hface : ∀ d : D, G.toPlaneTri.faceExpr a d ≤ 2)
    (hedge : ∀ d : D, G.toPlaneTri.edgeExpr a d ≤ 1)
    (hwall : ∀ v ∈ G.wallV, max 0 (a v - a (G.wNext v)) + max 0 (a v - a (G.wPrev v)) ≤ 12 / 5) :
    G.toPlaneTri.sigma a < 10 / 3 := by
  have h := G.weight_ineq a ∅ (by simp) hface (fun d _ => hedge d) hwall
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at h
  linarith

/-- Scaled `(eq:W)` at integer/real scale `m > 0`: face `≤ 2m`, edge `≤ m`, wall `≤ 12m/5`
implies `σ(a) < (10 / 3) * m` (so `3 * σ(a) < 10 * m`). -/
theorem weight_lt_scaled (G : PhysPlane D V) {m : ℝ} (hm : 0 < m) (a : V → ℝ)
    (hface : ∀ d : D, G.toPlaneTri.faceExpr a d ≤ 2 * m)
    (hedge : ∀ d : D, G.toPlaneTri.edgeExpr a d ≤ m)
    (hwall : ∀ v ∈ G.wallV, max 0 (a v - a (G.wNext v)) + max 0 (a v - a (G.wPrev v)) ≤ 12 * m / 5) :
    G.toPlaneTri.sigma a < 10 * m / 3 := by
  let b : V → ℝ := fun v => (1 / m) * a v
  have hface' : ∀ d : D, G.toPlaneTri.faceExpr b d ≤ 2 := by
    intro d; unfold PlaneTri.faceExpr; dsimp only [b]
    have h1 := hface d; unfold PlaneTri.faceExpr at h1
    have h2 : (1 / m) * a (G.T.vert d) + (1 / m) * a (G.T.head d) - 2 * ((1 / m) * a (G.toPlaneTri.oppLeft d)) =
        (a (G.T.vert d) + a (G.T.head d) - 2 * a (G.toPlaneTri.oppLeft d)) / m := by ring
    rw [h2, div_le_iff₀ hm]; linarith
  have hedge' : ∀ d : D, G.toPlaneTri.edgeExpr b d ≤ 1 := by
    intro d; unfold PlaneTri.edgeExpr; dsimp only [b]
    have h1 := hedge d; unfold PlaneTri.edgeExpr at h1
    have h2 : (1 / m) * a (G.T.vert d) + (1 / m) * a (G.T.head d) -
        (1 / m) * a (G.toPlaneTri.oppLeft d) - (1 / m) * a (G.toPlaneTri.oppRight d) =
        (a (G.T.vert d) + a (G.T.head d) - a (G.toPlaneTri.oppLeft d) - a (G.toPlaneTri.oppRight d)) / m := by ring
    rw [h2, div_le_iff₀ hm]; linarith
  have hwall' : ∀ v ∈ G.wallV, max 0 (b v - b (G.wNext v)) + max 0 (b v - b (G.wPrev v)) ≤ 12 / 5 := by
    intro v hv; dsimp only [b]
    have h1 := hwall v hv
    have hm_nn : 0 ≤ 1 / m := by positivity
    have hmul : ∀ x : ℝ, max 0 ((1 / m) * x) = (1 / m) * max 0 x := by
      intro x; rcases le_total 0 x with hx | hx
      · rw [max_eq_right hx, max_eq_right (mul_nonneg hm_nn hx)]
      · rw [max_eq_left hx, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hm_nn hx), mul_zero]
    rw [show (1 / m) * a v - (1 / m) * a (G.wNext v) = (1 / m) * (a v - a (G.wNext v)) by ring,
        show (1 / m) * a v - (1 / m) * a (G.wPrev v) = (1 / m) * (a v - a (G.wPrev v)) by ring,
        hmul, hmul, ← mul_add, one_div_mul_eq_div, div_le_iff₀ hm]
    linarith
  have hlt := G.weight_lt_ten_thirds b hface' hedge' hwall'
  rw [G.toPlaneTri.sigma_const_mul] at hlt
  rw [one_div_mul_eq_div, div_lt_iff₀ hm] at hlt
  linarith

/-! ### Lemma 4.1 (`binary`) -/

/-- A dart `d` is an unsupported marked edge of `X` if both endpoints are in `X` and neither
opposite vertex lies in `X`. -/
def isUnsuppDart (G : PhysPlane D V) (X : Finset V) (d : D) : Prop :=
  G.T.vert d ∈ X ∧ G.T.head d ∈ X ∧ G.toPlaneTri.oppLeft d ∉ X ∧ G.toPlaneTri.oppRight d ∉ X

/-- Lemma 4.1 (`binary`): for any finite vertex set `X` with `u_darts` unsupported marked darts
(i.e. `u = u_darts / 2` undirected unsupported edges, since `d ∈ F_bad ↔ twin d ∈ F_bad`),
`4 * ∑_{v ∈ X} d_v - u_darts ≤ 12` (equivalently `2 * ∑_{v ∈ X} d_v - u ≤ 6`). -/
theorem lemma_binary (G : PhysPlane D V) (X : Finset V) (U : Finset D)
    (hU_twin : ∀ d ∈ U, G.T.twin d ∈ U)
    (hU_cover : ∀ d : D, G.isUnsuppDart X d → d ∈ U) :
    4 * (∑ v ∈ X, G.toPlaneTri.defc v) - (U.card : ℤ) ≤ 12 := by
  let a : V → ℝ := fun v => if v ∈ X then 1 else 0
  have ha01 : ∀ v, 0 ≤ a v ∧ a v ≤ 1 := by
    intro v; dsimp only [a]; split_ifs <;> norm_num
  have hface : ∀ d : D, G.toPlaneTri.faceExpr a d ≤ 2 := by
    intro d; unfold PlaneTri.faceExpr
    have h1 := ha01 (G.T.vert d); have h2 := ha01 (G.T.head d); have h3 := ha01 (G.toPlaneTri.oppLeft d)
    linarith
  have hedge : ∀ d : D, d ∉ U → G.toPlaneTri.edgeExpr a d ≤ 1 := by
    intro d hdU; unfold PlaneTri.edgeExpr
    by_cases h1 : G.T.vert d ∈ X
    · by_cases h2 : G.T.head d ∈ X
      · by_cases h3 : G.toPlaneTri.oppLeft d ∈ X
        · have h4 := (ha01 (G.toPlaneTri.oppRight d)).1
          dsimp only [a]; simp only [h1, h2, h3, ↓reduceIte]; linarith
        · by_cases h4 : G.toPlaneTri.oppRight d ∈ X
          · dsimp only [a]; simp only [h1, h2, h3, h4, ↓reduceIte]; norm_num
          · exact absurd (hU_cover d ⟨h1, h2, h3, h4⟩) hdU
      · have h3 := (ha01 (G.toPlaneTri.oppLeft d)).1; have h4 := (ha01 (G.toPlaneTri.oppRight d)).1
        dsimp only [a]; simp only [h1, h2, ↓reduceIte]; linarith
    · have h2 := (ha01 (G.T.head d)).2; have h3 := (ha01 (G.toPlaneTri.oppLeft d)).1; have h4 := (ha01 (G.toPlaneTri.oppRight d)).1
      dsimp only [a]; simp only [h1, ↓reduceIte]; linarith
  have hwall : ∀ v ∈ G.wallV, max 0 (a v - a (G.wNext v)) + max 0 (a v - a (G.wPrev v)) ≤ 12 / 5 := by
    intro v _
    have h1 := ha01 v; have h2 := ha01 (G.wNext v); have h3 := ha01 (G.wPrev v)
    have hm1 : max 0 (a v - a (G.wNext v)) ≤ 1 := max_le (by norm_num) (by linarith)
    have hm2 : max 0 (a v - a (G.wPrev v)) ≤ 1 := max_le (by norm_num) (by linarith)
    linarith
  have hlt := G.weight_ineq a U hU_twin hface hedge hwall
  have hsig : G.toPlaneTri.sigma a = ((∑ v ∈ X, G.toPlaneTri.defc v : ℤ) : ℝ) := by
    rw [G.toPlaneTri.sigma_eq_sum_of_supp_sub a (Finset.subset_union_left (s₂ := X))]
    have hsum1 : ∑ v ∈ G.suppV ∪ X, a v * (G.toPlaneTri.defc v : ℝ) =
        ∑ v ∈ X, (G.toPlaneTri.defc v : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := G.suppV))]
      · refine Finset.sum_congr rfl fun v hv => by dsimp only [a]; simp [hv]
      · intro v _ hvX; dsimp only [a]; simp [hvX]
    rw [hsum1, Int.cast_sum]
  rw [hsig] at hlt
  have hint_r : ((4 * (∑ v ∈ X, G.toPlaneTri.defc v) - (U.card : ℤ) : ℤ) : ℝ) < 40 / 3 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    linarith
  have hint : 4 * (∑ v ∈ X, G.toPlaneTri.defc v) - (U.card : ℤ) < 14 := by
    by_contra hge; push Not at hge
    have hr : (14 : ℝ) ≤ ((4 * (∑ v ∈ X, G.toPlaneTri.defc v) - (U.card : ℤ) : ℤ) : ℝ) := by exact_mod_cast hge
    linarith
  -- Since `U` is closed under the fixed-point-free involution `twin`, `U.card` is even!
  have heven : 2 ∣ U.card := by
    -- Partition `U` into twin pairs via `Sym2 D`:
    let pairs := U.image (fun d => s(d, G.T.twin d))
    have hcard_eq : 2 * pairs.card = U.card := by
      have hbi : U = pairs.biUnion (fun e => U.filter (fun d => s(d, G.T.twin d) = e)) := by
        ext d; simp only [Finset.mem_biUnion, Finset.mem_filter, pairs, Finset.mem_image]
        constructor
        · intro hd; exact ⟨s(d, G.T.twin d), ⟨d, hd, rfl⟩, hd, rfl⟩
        · rintro ⟨_, _, hd, _⟩; exact hd
      have hdisj : (pairs : Set (Sym2 D)).PairwiseDisjoint (fun e => U.filter (fun d => s(d, G.T.twin d) = e)) := by
        intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro d h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hfib : ∀ e ∈ pairs, (U.filter (fun d => s(d, G.T.twin d) = e)).card = 2 := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
        have hset : U.filter (fun x => s(x, G.T.twin x) = s(d, G.T.twin d)) = {d, G.T.twin d} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩; exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hd, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hU_twin d hd, Or.inr ⟨rfl, G.T.twin_invol d⟩⟩
        rw [hset, Finset.card_pair (G.T.twin_ne d).symm]
      conv_rhs => rw [hbi]
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]; ring
    exact ⟨pairs.card, hcard_eq.symm⟩
  obtain ⟨u, hu⟩ := heven
  omega

/-- Convenient form of Lemma 4.1 (`binary`): given a finite set `E_u` of undirected pairs `{a, b}`
(or `Sym2 V`) covering all unsupported marked edges of `X`, `2 * ∑_{v ∈ X} d_v - E_u.card ≤ 6`! -/
theorem lemma_binary_edges (G : PhysPlane D V) (X : Finset V) (Eu : Finset (Sym2 V))
    (hEu_cover : ∀ d : D, G.isUnsuppDart X d → s(G.T.vert d, G.T.head d) ∈ Eu) :
    2 * (∑ v ∈ X, G.toPlaneTri.defc v) - (Eu.card : ℤ) ≤ 6 := by
  -- Build the finite dart set `U` by taking at most 2 darts per undirected edge in `Eu` (via `no_parallel`)!
  let getDart : V → V → Option D := fun u v =>
    if h : ∃ d : D, G.T.vert d = u ∧ G.T.head d = v then some h.choose else none
  let edgeDarts : Sym2 V → Finset D := fun e =>
    e.lift ⟨fun u v => (getDart u v).toFinset ∪ (getDart v u).toFinset,
      fun u v => Finset.union_comm _ _⟩
  let U : Finset D := Eu.biUnion edgeDarts
  have hcard_le : U.card ≤ 2 * Eu.card := by
    have h1 := Finset.card_biUnion_le (s := Eu) (t := edgeDarts)
    have h2 : ∀ e ∈ Eu, (edgeDarts e).card ≤ 2 := by
      intro e _; induction e using Sym2.ind with
      | _ u v =>
        change ((getDart u v).toFinset ∪ (getDart v u).toFinset).card ≤ 2
        have ha : (getDart u v).toFinset.card ≤ 1 := by cases getDart u v <;> simp
        have hb : (getDart v u).toFinset.card ≤ 1 := by cases getDart v u <;> simp
        exact le_trans (Finset.card_union_le _ _) (by omega)
    calc U.card ≤ ∑ e ∈ Eu, (edgeDarts e).card := h1
      _ ≤ ∑ _e ∈ Eu, 2 := Finset.sum_le_sum h2
      _ = 2 * Eu.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hmem_getDart : ∀ d : D, d ∈ (getDart (G.T.vert d) (G.T.head d)).toFinset := by
    intro d
    have hex : ∃ d' : D, G.T.vert d' = G.T.vert d ∧ G.T.head d' = G.T.head d := ⟨d, rfl, rfl⟩
    dsimp only [getDart]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hsp := hex.choose_spec
    have heq : hex.choose = d := G.no_parallel hex.choose d hsp.1 hsp.2
    simp [heq]
  have hU_twin : ∀ d ∈ U, G.T.twin d ∈ U := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨e, heEu, hde⟩
    refine Finset.mem_biUnion.mpr ⟨e, heEu, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      change d ∈ (getDart u v).toFinset ∪ (getDart v u).toFinset at hde
      change G.T.twin d ∈ (getDart u v).toFinset ∪ (getDart v u).toFinset
      rw [Finset.mem_union] at hde ⊢
      rcases hde with h1 | h2
      · right
        dsimp only [getDart] at h1
        split_ifs at h1 with hex
        · simp only [Option.toFinset_some, Finset.mem_singleton] at h1
          have hsp := hex.choose_spec; rw [← h1] at hsp
          have htv : G.T.vert (G.T.twin d) = v := hsp.2
          have hth : G.T.head (G.T.twin d) = u := by unfold DartTri.head; rw [G.T.twin_invol]; exact hsp.1
          rw [← htv, ← hth]; exact hmem_getDart (G.T.twin d)
        · simp at h1
      · left
        dsimp only [getDart] at h2
        split_ifs at h2 with hex
        · simp only [Option.toFinset_some, Finset.mem_singleton] at h2
          have hsp := hex.choose_spec; rw [← h2] at hsp
          have htv : G.T.vert (G.T.twin d) = u := hsp.2
          have hth : G.T.head (G.T.twin d) = v := by unfold DartTri.head; rw [G.T.twin_invol]; exact hsp.1
          rw [← htv, ← hth]; exact hmem_getDart (G.T.twin d)
        · simp at h2
  have hU_cover : ∀ d : D, G.isUnsuppDart X d → d ∈ U := by
    intro d hd
    refine Finset.mem_biUnion.mpr ⟨s(G.T.vert d, G.T.head d), hEu_cover d hd, ?_⟩
    change d ∈ (getDart (G.T.vert d) (G.T.head d)).toFinset ∪ (getDart (G.T.head d) (G.T.vert d)).toFinset
    exact Finset.mem_union_left _ (hmem_getDart d)
  have hb := G.lemma_binary X U hU_twin hU_cover
  have hcard_z : (U.card : ℤ) ≤ 2 * (Eu.card : ℤ) := by exact_mod_cast hcard_le
  omega

/-! ### Corollary 4.2 (`bounds`) -/

/-- Corollary 4.2 (`bounds`):
1. `totalP ≤ 6`;
2. `defc v ≤ 3` (i.e. `deg v ≤ 9`) for every vertex `v`;
3. any two distinct positive vertices have `defc u + defc v ≤ 3`;
4. if `totalP ≥ 4`, at most one vertex has `defc v ≥ 2` (and `defc v ≤ 2`), and the positive
   vertices induce a triangle-free graph! -/
theorem cor_bounds (G : PhysPlane D V) :
    G.toPlaneTri.totalP ≤ 6 ∧
    (∀ v : V, G.toPlaneTri.defc v ≤ 3) ∧
    (∀ u v : V, u ≠ v → G.toPlaneTri.defc u + G.toPlaneTri.defc v ≤ 3) ∧
    (4 ≤ G.toPlaneTri.totalP →
      (∀ v : V, G.toPlaneTri.defc v ≤ 2) ∧
      (∀ u v : V, u ≠ v → 2 ≤ G.toPlaneTri.defc u → G.toPlaneTri.defc v ≤ 1) ∧
      (∀ u v w : V, 1 ≤ G.toPlaneTri.defc u → 1 ≤ G.toPlaneTri.defc v → 1 ≤ G.toPlaneTri.defc w →
        G.toPlaneTri.adj u v → G.toPlaneTri.adj v w → ¬ G.toPlaneTri.adj w u)) := by
  -- (1) Weight `1/2` on positive vertices (`defc v > 0`), `0` elsewhere → `totalP / 2 < 10 / 3` ⇒ `totalP ≤ 6`!
  have hP6 : G.toPlaneTri.totalP ≤ 6 := by
    let a : V → ℝ := fun v => if 0 < G.toPlaneTri.defc v then 1 / 2 else 0
    have ha : ∀ v, 0 ≤ a v ∧ a v ≤ 1 / 2 := fun v => by dsimp only [a]; split_ifs <;> norm_num
    have hlt := G.weight_lt_ten_thirds a
      (fun d => by unfold PlaneTri.faceExpr; linarith [(ha (G.T.vert d)).2, (ha (G.T.head d)).2, (ha (G.toPlaneTri.oppLeft d)).1])
      (fun d => by unfold PlaneTri.edgeExpr; linarith [(ha (G.T.vert d)).2, (ha (G.T.head d)).2, (ha (G.toPlaneTri.oppLeft d)).1, (ha (G.toPlaneTri.oppRight d)).1])
      (fun v _ => by
        have hm1 : max 0 (a v - a (G.wNext v)) ≤ 1 / 2 := max_le (by norm_num) (by linarith [(ha v).2, (ha (G.wNext v)).1])
        have hm2 : max 0 (a v - a (G.wPrev v)) ≤ 1 / 2 := max_le (by norm_num) (by linarith [(ha v).2, (ha (G.wPrev v)).1])
        linarith)
    have hsig : G.toPlaneTri.sigma a = (G.toPlaneTri.totalP : ℝ) / 2 := by
      unfold PlaneTri.sigma PlaneTri.totalP
      rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [a]; unfold PlaneTri.defc PlaneTri.posExc
      by_cases h6 : 6 < G.deg v
      · have hp : (0 : ℤ) < (G.deg v : ℤ) - 6 := by omega
        simp only [hp, ↓reduceIte]
        have hcast : ((G.deg v - 6 : ℕ) : ℝ) = (G.deg v : ℝ) - 6 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hcast]; push_cast; ring
      · have hnp : ¬ (0 : ℤ) < (G.deg v : ℤ) - 6 := by omega
        have hz : G.deg v - 6 = 0 := by omega
        simp only [hnp, ↓reduceIte, hz]; norm_num
    rw [hsig] at hlt
    by_contra hgt; push Not at hgt
    have hr : (7 : ℝ) ≤ (G.toPlaneTri.totalP : ℝ) := by exact_mod_cast hgt
    linarith
  -- (2) Single vertex `{v}` has `0` edges, so `2 * defc v ≤ 6 ⇒ defc v ≤ 3`!
  have hdeg1 : ∀ v : V, G.toPlaneTri.defc v ≤ 3 := by
    intro v
    have hb := G.lemma_binary_edges {v} ∅ (fun d hd => by
      exfalso; have h1 := Finset.mem_singleton.mp hd.1; have h2 := Finset.mem_singleton.mp hd.2.1
      exact G.no_loop d (h1.trans h2.symm))
    simp only [Finset.sum_singleton, Finset.card_empty, Nat.cast_zero, sub_zero] at hb
    omega
  -- (3) Any two vertices `{u, v}` span at most 1 edge `s(u, v)`, so `2 * (defc u + defc v) - 1 ≤ 6 ⇒ defc u + defc v ≤ 3`!
  have hdeg2 : ∀ u v : V, u ≠ v → G.toPlaneTri.defc u + G.toPlaneTri.defc v ≤ 3 := by
    intro u v huv
    have hb := G.lemma_binary_edges {u, v} {s(u, v)} (fun d hd => by
      have h1 := hd.1; have h2 := hd.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hne := G.no_loop d
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · simp [h1, h2]
      · simp [h1, h2, Sym2.eq_swap]
      · exact absurd (h1.trans h2.symm) hne)
    rw [Finset.sum_pair huv, Finset.card_singleton] at hb
    omega
  -- (4) When `totalP ≥ 4`:
  refine ⟨hP6, hdeg1, hdeg2, fun hP4 => ?_⟩
  have hpos_sum_ge4 : ∀ u : V, G.toPlaneTri.defc u ≤ 2 := by
    intro u
    by_contra hgt; push Not at hgt
    have hu3 : G.toPlaneTri.defc u = 3 := by have := hdeg1 u; omega
    have hu_in : u ∈ G.suppV := by
      by_contra hnot; have := G.toPlaneTri.defc_eq_zero_of_notMem hnot; omega
    have hrest : 1 ≤ ∑ v ∈ G.suppV.erase u, G.toPlaneTri.posExc v := by
      have hsp := Finset.add_sum_erase G.suppV G.toPlaneTri.posExc hu_in
      have hu_ex : G.toPlaneTri.posExc u = 3 := by simp only [PlaneTri.defc, PlaneTri.posExc] at hu3 ⊢; omega
      unfold PlaneTri.totalP at hP4; omega
    have hex : ∃ v ∈ G.suppV.erase u, 0 < G.toPlaneTri.posExc v := by
      by_contra hnone; push Not at hnone
      have hz : ∑ v ∈ G.suppV.erase u, G.toPlaneTri.posExc v = 0 :=
        Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hnone v hv)
      omega
    rcases hex with ⟨v, hv_er, hv_pos⟩
    have hv_ne : u ≠ v := (Finset.ne_of_mem_erase hv_er).symm
    have hv1 : 1 ≤ G.toPlaneTri.defc v := by simp only [PlaneTri.defc, PlaneTri.posExc] at hv_pos ⊢; omega
    have := hdeg2 u v hv_ne; omega
  have huniq2 : ∀ u v : V, u ≠ v → 2 ≤ G.toPlaneTri.defc u → G.toPlaneTri.defc v ≤ 1 := by
    intro u v huv hu2; have := hdeg2 u v huv; omega
  -- Triangle-free when `totalP ≥ 4`:
  have htf : ∀ u v w : V, 1 ≤ G.toPlaneTri.defc u → 1 ≤ G.toPlaneTri.defc v → 1 ≤ G.toPlaneTri.defc w →
      G.toPlaneTri.adj u v → G.toPlaneTri.adj v w → ¬ G.toPlaneTri.adj w u := by
    intro u v w hu hv hw huv hvw hwu
    have huv_ne : u ≠ v := fun h => by subst h; rcases huv with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
    have hvw_ne : v ≠ w := fun h => by subst h; rcases hvw with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
    have hwu_ne : w ≠ u := fun h => by subst h; rcases hwu with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
    have hface := G.three_cycle_facial u v w huv hvw hwu
    -- All 3 edges of `{u, v, w}` are supported by the facial triangle `{u, v, w}`!
    have hsupp3 : ∀ d : D, G.T.vert d ∈ ({u, v, w} : Finset V) → G.T.head d ∈ ({u, v, w} : Finset V) →
        G.toPlaneTri.oppLeft d ∈ ({u, v, w} : Finset V) ∨ G.toPlaneTri.oppRight d ∈ ({u, v, w} : Finset V) := by
      intro d hd1 hd2
      have hface_d : ∀ a b c : V, G.toPlaneTri.isFace a b c →
          (G.T.vert d = a ∧ G.T.head d = b → G.toPlaneTri.oppLeft d = c) ∧
          (G.T.vert d = b ∧ G.T.head d = a → G.toPlaneTri.oppRight d = c) := by
        rintro a b c ⟨d₀, ha, hb, hc⟩
        refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
        · have heq := G.no_parallel d d₀ (h1.trans ha.symm) (h2.trans hb.symm)
          rw [heq]; exact hc
        · have heq := G.no_parallel (G.T.twin d) d₀ (h2.trans ha.symm)
            (by unfold DartTri.head; rw [G.T.twin_invol]; exact h1.trans hb.symm)
          unfold PlaneTri.oppRight; rw [heq]; exact hc
      have hf_all : ∀ a b c : V, G.toPlaneTri.isFace a b c →
          G.T.vert d ∈ ({a, b, c} : Finset V) → G.T.head d ∈ ({a, b, c} : Finset V) →
          G.toPlaneTri.oppLeft d ∈ ({a, b, c} : Finset V) ∨ G.toPlaneTri.oppRight d ∈ ({a, b, c} : Finset V) := by
        intro a b c hf hda hdb
        have hf2 := G.toPlaneTri.isFace_cyc hf
        have hf3 := G.toPlaneTri.isFace_cyc hf2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hda hdb
        rcases hda with hda | hda | hda <;> rcases hdb with hdb | hdb | hdb
        · exact absurd (hda.trans hdb.symm) (G.no_loop d)
        · left; rw [(hface_d a b c hf).1 ⟨hda, hdb⟩]; simp
        · right; rw [(hface_d c a b hf3).2 ⟨hda, hdb⟩]; simp
        · right; rw [(hface_d a b c hf).2 ⟨hda, hdb⟩]; simp
        · exact absurd (hda.trans hdb.symm) (G.no_loop d)
        · left; rw [(hface_d b c a hf2).1 ⟨hda, hdb⟩]; simp
        · left; rw [(hface_d c a b hf3).1 ⟨hda, hdb⟩]; simp
        · right; rw [(hface_d b c a hf2).2 ⟨hda, hdb⟩]; simp
        · exact absurd (hda.trans hdb.symm) (G.no_loop d)
      rcases hface with hf | hf
      · exact hf_all u v w hf hd1 hd2
      · have heq : ({u, v, w} : Finset V) = {v, u, w} := by ext x; simp; tauto
        rw [heq] at hd1 hd2 ⊢; exact hf_all v u w hf hd1 hd2
    -- First: if `defc u + defc v + defc w ≥ 4`, `lemma_binary_edges` on `{u, v, w}` with `Eu = ∅` gives `2*4 ≤ 6`, contradiction!
    have hsum3_le : G.toPlaneTri.defc u + G.toPlaneTri.defc v + G.toPlaneTri.defc w ≤ 3 := by
      have hb := G.lemma_binary_edges {u, v, w} ∅ (fun d hd => by
        exfalso; rcases hsupp3 d hd.1 hd.2.1 with h | h; exact hd.2.2.1 h; exact hd.2.2.2 h)
      rw [Finset.sum_insert (by simp [huv_ne, hwu_ne.symm]), Finset.sum_insert (by simp [hvw_ne]),
          Finset.sum_singleton, Finset.card_empty] at hb
      omega
    -- Hence `defc u = defc v = defc w = 1`, so since `totalP ≥ 4` there is a 4th positive vertex `z ∉ {u, v, w}`!
    have hu_in : u ∈ G.suppV := by by_contra h; have := G.toPlaneTri.defc_eq_zero_of_notMem h; omega
    have hv_in : v ∈ G.suppV := by by_contra h; have := G.toPlaneTri.defc_eq_zero_of_notMem h; omega
    have hw_in : w ∈ G.suppV := by by_contra h; have := G.toPlaneTri.defc_eq_zero_of_notMem h; omega
    have hsub3 : ({u, v, w} : Finset V) ⊆ G.suppV := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hex_z : ∃ z ∈ G.suppV \ {u, v, w}, 0 < G.toPlaneTri.posExc z := by
      by_contra hnone; push Not at hnone
      have hz0 : ∑ z ∈ G.suppV \ {u, v, w}, G.toPlaneTri.posExc z = 0 :=
        Finset.sum_eq_zero fun z hz => Nat.eq_zero_of_le_zero (hnone z hz)
      have htot := Finset.sum_sdiff hsub3 (f := G.toPlaneTri.posExc)
      rw [hz0, zero_add, Finset.sum_insert (by simp [huv_ne, hwu_ne.symm]),
          Finset.sum_insert (by simp [hvw_ne]), Finset.sum_singleton] at htot
      unfold PlaneTri.totalP at hP4
      simp only [PlaneTri.defc, PlaneTri.posExc] at hsum3_le hu hv hw htot hP4
      omega
    rcases hex_z with ⟨z, hz_sdiff, hz_pos⟩
    have hz_not3 : z ∉ ({u, v, w} : Finset V) := (Finset.mem_sdiff.mp hz_sdiff).2
    have hz1 : 1 ≤ G.toPlaneTri.defc z := by simp only [PlaneTri.defc, PlaneTri.posExc] at hz_pos ⊢; omega
    -- Count how many of `{u, v, w}` are adjacent to `z`:
    -- If `≥ 2` of `{u, v, w}` are adjacent to `z`, EVERY edge between `z` and them lies in a facial
    -- triangle inside `{z, u, v, w}` (by `three_cycle_facial`!), so `Eu = ∅`!
    -- If `≤ 1` of `{u, v, w}` is adjacent to `z`, at most ONE edge connects `z` to `{u, v, w}`, so `Eu.card ≤ 1`!
    -- In BOTH cases, `2 * (defc z + defc u + defc v + defc w) - Eu.card ≥ 2 * 4 - 1 = 7 > 6`!!
    -- Notice we don't even have to exclude `K_4` separately — even if `z` is adjacent to all 3, ALL 6 edges are supported!
    let nbrs := ({u, v, w} : Finset V).filter (fun x => G.toPlaneTri.adj z x)
    have hEu_exists : ∃ Eu : Finset (Sym2 V), Eu.card ≤ 1 ∧
        ∀ d : D, G.isUnsuppDart (insert z {u, v, w}) d → s(G.T.vert d, G.T.head d) ∈ Eu := by
      by_cases h2 : 2 ≤ nbrs.card
      · refine ⟨∅, by simp, fun d hd => ?_⟩
        exfalso
        have h1 := Finset.mem_insert.mp hd.1
        have h2' := Finset.mem_insert.mp hd.2.1
        rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
        · exact G.no_loop d (h1.trans h2'.symm)
        · -- `d : z → x` with `x ∈ {u, v, w}`: since `nbrs.card ≥ 2`, pick `y ∈ nbrs`, `y ≠ x`, then `z-x-y` is a 3-cycle ⇒ facial!
          have hx_n : G.T.head d ∈ nbrs := Finset.mem_filter.mpr ⟨h2', ⟨d, h1, rfl⟩⟩
          obtain ⟨y, hy_n, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < nbrs.card) (G.T.head d)
          have hy3 := (Finset.mem_filter.mp hy_n).1
          have hzy := (Finset.mem_filter.mp hy_n).2
          have hxy : G.toPlaneTri.adj (G.T.head d) y := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2' hy3
            rcases h2' with h2' | h2' | h2' <;> rcases hy3 with hy3 | hy3 | hy3
            · exact absurd (hy3.trans h2'.symm) hyx
            · rw [h2', hy3]; exact huv
            · rw [h2', hy3]; exact G.toPlaneTri.adj_symm hwu
            · rw [h2', hy3]; exact G.toPlaneTri.adj_symm huv
            · exact absurd (hy3.trans h2'.symm) hyx
            · rw [h2', hy3]; exact hvw
            · rw [h2', hy3]; exact hwu
            · rw [h2', hy3]; exact G.toPlaneTri.adj_symm hvw
            · exact absurd (hy3.trans h2'.symm) hyx
          have hbf := G.three_cycle_facial z (G.T.head d) y ⟨d, h1, rfl⟩ hxy (G.toPlaneTri.adj_symm hzy)
          rcases hbf with ⟨d₀, hd01, hd02, hd03⟩ | ⟨d₀, hd01, hd02, hd03⟩
          · have heq := G.no_parallel d d₀ (h1.trans hd01.symm) hd02.symm
            exact hd.2.2.1 (by rw [heq, hd03]; exact Finset.mem_insert_of_mem hy3)
          · have heq := G.no_parallel (G.T.twin d) d₀ hd01.symm
              (by unfold DartTri.head; rw [G.T.twin_invol]; exact h1.trans hd02.symm)
            exact hd.2.2.2 (by
              have hopp : G.toPlaneTri.oppRight d = G.toPlaneTri.oppLeft d₀ := by
                unfold PlaneTri.oppRight PlaneTri.oppLeft; rw [heq]
              rw [hopp, hd03]; exact Finset.mem_insert_of_mem hy3)
        · -- `d : x → z`: symmetric via `twin d`!
          have hx_n : G.T.vert d ∈ nbrs := Finset.mem_filter.mpr ⟨h1, G.toPlaneTri.adj_symm ⟨d, rfl, h2'⟩⟩
          obtain ⟨y, hy_n, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < nbrs.card) (G.T.vert d)
          have hy3 := (Finset.mem_filter.mp hy_n).1
          have hzy := (Finset.mem_filter.mp hy_n).2
          have hxy : G.toPlaneTri.adj (G.T.vert d) y := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hy3
            rcases h1 with h1 | h1 | h1 <;> rcases hy3 with hy3 | hy3 | hy3
            · exact absurd (hy3.trans h1.symm) hyx
            · rw [h1, hy3]; exact huv
            · rw [h1, hy3]; exact G.toPlaneTri.adj_symm hwu
            · rw [h1, hy3]; exact G.toPlaneTri.adj_symm huv
            · exact absurd (hy3.trans h1.symm) hyx
            · rw [h1, hy3]; exact hvw
            · rw [h1, hy3]; exact hwu
            · rw [h1, hy3]; exact G.toPlaneTri.adj_symm hvw
            · exact absurd (hy3.trans h1.symm) hyx
          have hbf := G.three_cycle_facial (G.T.vert d) z y ⟨d, rfl, h2'⟩ hzy (G.toPlaneTri.adj_symm hxy)
          rcases hbf with ⟨d₀, hd01, hd02, hd03⟩ | ⟨d₀, hd01, hd02, hd03⟩
          · have heq := G.no_parallel d d₀ hd01.symm (h2'.trans hd02.symm)
            exact hd.2.2.1 (by rw [heq, hd03]; exact Finset.mem_insert_of_mem hy3)
          · have heq := G.no_parallel (G.T.twin d) d₀ (h2'.trans hd01.symm)
              (by unfold DartTri.head; rw [G.T.twin_invol]; exact hd02.symm)
            exact hd.2.2.2 (by
              have hopp : G.toPlaneTri.oppRight d = G.toPlaneTri.oppLeft d₀ := by
                unfold PlaneTri.oppRight PlaneTri.oppLeft; rw [heq]
              rw [hopp, hd03]; exact Finset.mem_insert_of_mem hy3)
        · rcases hsupp3 d h1 h2' with h | h
          · exact hd.2.2.1 (Finset.mem_insert_of_mem h)
          · exact hd.2.2.2 (Finset.mem_insert_of_mem h)
      · push Not at h2
        refine ⟨nbrs.image (fun x => s(z, x)), le_trans Finset.card_image_le (by omega), fun d hd => ?_⟩
        have h1 := Finset.mem_insert.mp hd.1
        have h2' := Finset.mem_insert.mp hd.2.1
        rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
        · exact absurd (h1.trans h2'.symm) (G.no_loop d)
        · exact Finset.mem_image.mpr ⟨G.T.head d, Finset.mem_filter.mpr ⟨h2', ⟨d, h1, rfl⟩⟩, by rw [h1]⟩
        · exact Finset.mem_image.mpr ⟨G.T.vert d, Finset.mem_filter.mpr ⟨h1, G.toPlaneTri.adj_symm ⟨d, rfl, h2'⟩⟩,
            by rw [h2', Sym2.eq_swap]⟩
        · exfalso; rcases hsupp3 d h1 h2' with h | h
          · exact hd.2.2.1 (Finset.mem_insert_of_mem h)
          · exact hd.2.2.2 (Finset.mem_insert_of_mem h)
    rcases hEu_exists with ⟨Eu, hEu1, hEu_cov⟩
    have hb := G.lemma_binary_edges (insert z {u, v, w}) Eu hEu_cov
    rw [Finset.sum_insert hz_not3, Finset.sum_insert (by simp [huv_ne, hwu_ne.symm]),
        Finset.sum_insert (by simp [hvw_ne]), Finset.sum_singleton] at hb
    omega
  exact ⟨hpos_sum_ge4, huniq2, htf⟩

/-! ### Lemma 4.3 (`signed`) -/

/-- Lemma 4.3 (`signed`): if `I` is an independent set of vertices and `D_neg` is a set of
vertices with no edge to `I` (and disjoint from `I`) such that no two members of `D_neg` are
opposite the same edge, then `∑_{v ∈ I} d_v - ∑_{v ∈ D_neg} d_v < 10 / 3` (i.e. `≤ 3`)! -/
theorem lemma_signed (G : PhysPlane D V) (I D_neg : Finset V)
    (hdisj : Disjoint I D_neg)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.toPlaneTri.adj u v)
    (hno_edge : ∀ u ∈ I, ∀ v ∈ D_neg, ¬ G.toPlaneTri.adj u v)
    (hno_opp : ∀ d : D, ¬ (G.toPlaneTri.oppLeft d ∈ D_neg ∧ G.toPlaneTri.oppRight d ∈ D_neg)) :
    (∑ v ∈ I, G.toPlaneTri.defc v) - (∑ v ∈ D_neg, G.toPlaneTri.defc v) ≤ 3 := by
  let a : V → ℝ := fun v => if v ∈ I then 1 else if v ∈ D_neg then -1 else 0
  have hface : ∀ d : D, G.toPlaneTri.faceExpr a d ≤ 2 := by
    intro d; unfold PlaneTri.faceExpr
    -- Endpoints and left apex are pairwise adjacent!
    have hadj12 : G.toPlaneTri.adj (G.T.vert d) (G.T.head d) := ⟨d, rfl, rfl⟩
    have hadj23 : G.toPlaneTri.adj (G.T.head d) (G.toPlaneTri.oppLeft d) :=
      ⟨G.T.nextF d, by rw [G.T.vert_nextF]; rfl, by unfold DartTri.head PlaneTri.oppLeft; rw [← G.T.vert_nextF]; rfl⟩
    have hadj31 : G.toPlaneTri.adj (G.toPlaneTri.oppLeft d) (G.T.vert d) :=
      ⟨G.T.prevF d, rfl, by unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]⟩
    -- So no face has two vertices in `I`, and no face has both a vertex in `I` and a vertex in `D_neg`!
    set x := G.T.vert d; set y := G.T.head d; set z := G.toPlaneTri.oppLeft d
    dsimp only [a]
    by_cases hxI : x ∈ I
    · have hyI : y ∉ I := fun h => hI_indep x hxI y h hadj12
      have hzI : z ∉ I := fun h => hI_indep x hxI z h (G.toPlaneTri.adj_symm hadj31)
      have hyD : y ∉ D_neg := fun h => hno_edge x hxI y h hadj12
      have hzD : z ∉ D_neg := fun h => hno_edge x hxI z h (G.toPlaneTri.adj_symm hadj31)
      simp only [hxI, hyI, hzI, hyD, hzD, ↓reduceIte]; norm_num
    · by_cases hyI : y ∈ I
      · have hzI : z ∉ I := fun h => hI_indep y hyI z h hadj23
        have hxD : x ∉ D_neg := fun h => hno_edge y hyI x h (G.toPlaneTri.adj_symm hadj12)
        have hzD : z ∉ D_neg := fun h => hno_edge y hyI z h hadj23
        simp only [hxI, hyI, hzI, hxD, hzD, ↓reduceIte]; norm_num
      · -- Neither `x` nor `y` is in `I`, so `a x ≤ 0`, `a y ≤ 0`, `a z ≥ -1` ⇒ `a x + a y - 2 a z ≤ 2`!
        have hx0 : (if x ∈ I then (1 : ℝ) else if x ∈ D_neg then -1 else 0) ≤ 0 := by
          simp only [hxI, ↓reduceIte]; split_ifs <;> norm_num
        have hy0 : (if y ∈ I then (1 : ℝ) else if y ∈ D_neg then -1 else 0) ≤ 0 := by
          simp only [hyI, ↓reduceIte]; split_ifs <;> norm_num
        have hz1 : -(1 : ℝ) ≤ (if z ∈ I then (1 : ℝ) else if z ∈ D_neg then -1 else 0) := by
          split_ifs <;> norm_num
        linarith
  have hedge : ∀ d : D, G.toPlaneTri.edgeExpr a d ≤ 1 := by
    intro d; unfold PlaneTri.edgeExpr
    set x := G.T.vert d; set y := G.T.head d
    set w := G.toPlaneTri.oppLeft d; set z := G.toPlaneTri.oppRight d
    have hadj_xy : G.toPlaneTri.adj x y := ⟨d, rfl, rfl⟩
    have hadj_xw : G.toPlaneTri.adj x w := G.toPlaneTri.adj_symm
      ⟨G.T.prevF d, rfl, by unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]⟩
    have hadj_yw : G.toPlaneTri.adj y w :=
      ⟨G.T.nextF d, by rw [G.T.vert_nextF]; rfl, by dsimp only [w]; unfold DartTri.head PlaneTri.oppLeft; rw [← G.T.vert_nextF]; rfl⟩
    have hadj_xz : G.toPlaneTri.adj x z :=
      ⟨G.T.nextF (G.T.twin d), by rw [G.T.vert_nextF, G.T.twin_invol],
       by dsimp only [z]; unfold DartTri.head PlaneTri.oppRight; rw [← G.T.vert_nextF]; rfl⟩
    have hadj_yz : G.toPlaneTri.adj y z := G.toPlaneTri.adj_symm
      ⟨G.T.prevF (G.T.twin d), rfl, by unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]; rfl⟩
    dsimp only [a]
    by_cases hxI : x ∈ I
    · have hyI : y ∉ I := fun h => hI_indep x hxI y h hadj_xy
      have hwD : w ∉ D_neg := fun h => hno_edge x hxI w h hadj_xw
      have hzD : z ∉ D_neg := fun h => hno_edge x hxI z h hadj_xz
      have hy0 : (if y ∈ I then (1 : ℝ) else if y ∈ D_neg then -1 else 0) ≤ 0 := by
        simp only [hyI, ↓reduceIte]; split_ifs <;> norm_num
      have hw0 : (0 : ℝ) ≤ (if w ∈ I then 1 else if w ∈ D_neg then -1 else 0) := by
        simp only [hwD, ↓reduceIte]; split_ifs <;> norm_num
      have hz0 : (0 : ℝ) ≤ (if z ∈ I then 1 else if z ∈ D_neg then -1 else 0) := by
        simp only [hzD, ↓reduceIte]; split_ifs <;> norm_num
      simp only [hxI, ↓reduceIte]; linarith
    · by_cases hyI : y ∈ I
      · have hwD : w ∉ D_neg := fun h => hno_edge y hyI w h hadj_yw
        have hzD : z ∉ D_neg := fun h => hno_edge y hyI z h hadj_yz
        have hx0 : (if x ∈ I then (1 : ℝ) else if x ∈ D_neg then -1 else 0) ≤ 0 := by
          simp only [hxI, ↓reduceIte]; split_ifs <;> norm_num
        have hw0 : (0 : ℝ) ≤ (if w ∈ I then 1 else if w ∈ D_neg then -1 else 0) := by
          simp only [hwD, ↓reduceIte]; split_ifs <;> norm_num
        have hz0 : (0 : ℝ) ≤ (if z ∈ I then 1 else if z ∈ D_neg then -1 else 0) := by
          simp only [hzD, ↓reduceIte]; split_ifs <;> norm_num
        simp only [hyI, ↓reduceIte]; linarith
      · -- Neither `x` nor `y` is in `I`, so `a x ≤ 0, a y ≤ 0`, and at most one of `w, z` is in `D_neg`!
        have hx0 : (if x ∈ I then (1 : ℝ) else if x ∈ D_neg then -1 else 0) ≤ 0 := by
          simp only [hxI, ↓reduceIte]; split_ifs <;> norm_num
        have hy0 : (if y ∈ I then (1 : ℝ) else if y ∈ D_neg then -1 else 0) ≤ 0 := by
          simp only [hyI, ↓reduceIte]; split_ifs <;> norm_num
        have hno := hno_opp d
        by_cases hwD : w ∈ D_neg
        · have hzD : z ∉ D_neg := fun h => hno ⟨hwD, h⟩
          have hw1 : -(1 : ℝ) ≤ (if w ∈ I then 1 else if w ∈ D_neg then -1 else 0) := by split_ifs <;> norm_num
          have hz0 : (0 : ℝ) ≤ (if z ∈ I then 1 else if z ∈ D_neg then -1 else 0) := by
            simp only [hzD, ↓reduceIte]; split_ifs <;> norm_num
          linarith
        · have hw0 : (0 : ℝ) ≤ (if w ∈ I then 1 else if w ∈ D_neg then -1 else 0) := by
            simp only [hwD, ↓reduceIte]; split_ifs <;> norm_num
          have hz1 : -(1 : ℝ) ≤ (if z ∈ I then 1 else if z ∈ D_neg then -1 else 0) := by split_ifs <;> norm_num
          linarith
  have hwall : ∀ v ∈ G.wallV, max 0 (a v - a (G.wNext v)) + max 0 (a v - a (G.wPrev v)) ≤ 12 / 5 := by
    intro v hv
    -- Wall neighbors are adjacent to `v`, so if `v ∈ I` neither neighbor is in `D_neg` (drop ≤ 1 each)!
    -- If `v ∉ I`, `a v ≤ 0` and neighbors have `a ≥ -1` (drop ≤ 1 each)!
    rcases G.wall_three_sectors v hv with ⟨d, hdv, hdp, hdn, _, _⟩
    have hadj_p : G.toPlaneTri.adj v (G.wPrev v) := ⟨d, hdv, hdp⟩
    have hadj_n : G.toPlaneTri.adj v (G.wNext v) :=
      ⟨G.T.rotV^[3] d, by
        have hv3 : G.T.vert (G.T.rotV^[3] d) = G.T.vert d := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, G.T.vert_rotV]
        rw [hv3, hdv], hdn⟩
    have hdrop1 : ∀ w : V, G.toPlaneTri.adj v w → max 0 (a v - a w) ≤ 1 := by
      intro w hvw; dsimp only [a]
      by_cases hvI : v ∈ I
      · have hwD : w ∉ D_neg := fun h => hno_edge v hvI w h hvw
        have hw0 : (0 : ℝ) ≤ (if w ∈ I then 1 else if w ∈ D_neg then -1 else 0) := by
          simp only [hwD, ↓reduceIte]; split_ifs <;> norm_num
        simp only [hvI, ↓reduceIte]; exact max_le (by norm_num) (by linarith)
      · have hv0 : (if v ∈ I then (1 : ℝ) else if v ∈ D_neg then -1 else 0) ≤ 0 := by
          simp only [hvI, ↓reduceIte]; split_ifs <;> norm_num
        have hw1 : -(1 : ℝ) ≤ (if w ∈ I then 1 else if w ∈ D_neg then -1 else 0) := by split_ifs <;> norm_num
        exact max_le (by norm_num) (by linarith)
    linarith [hdrop1 (G.wNext v) hadj_n, hdrop1 (G.wPrev v) hadj_p]
  have hlt := G.weight_lt_ten_thirds a hface hedge hwall
  have hsig : G.toPlaneTri.sigma a =
      (((∑ v ∈ I, G.toPlaneTri.defc v) - (∑ v ∈ D_neg, G.toPlaneTri.defc v) : ℤ) : ℝ) := by
    rw [G.toPlaneTri.sigma_eq_sum_of_supp_sub a (Finset.subset_union_left (s₂ := I ∪ D_neg))]
    have hsub_IU : I ∪ D_neg ⊆ G.suppV ∪ (I ∪ D_neg) := Finset.subset_union_right
    rw [← Finset.sum_subset hsub_IU (fun v _ hv => by
      have h1 : v ∉ I := fun h => hv (Finset.mem_union_left _ h)
      have h2 : v ∉ D_neg := fun h => hv (Finset.mem_union_right _ h)
      dsimp only [a]; simp [h1, h2])]
    rw [Finset.sum_union hdisj]
    have hI : ∑ v ∈ I, a v * (G.toPlaneTri.defc v : ℝ) = ∑ v ∈ I, (G.toPlaneTri.defc v : ℝ) :=
      Finset.sum_congr rfl fun v hv => by dsimp only [a]; simp [hv]
    have hD : ∑ v ∈ D_neg, a v * (G.toPlaneTri.defc v : ℝ) = -∑ v ∈ D_neg, (G.toPlaneTri.defc v : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvI : v ∉ I := Finset.disjoint_right.mp hdisj hv
      dsimp only [a]; simp [hvI, hv]
    rw [hI, hD]; push_cast; ring
  rw [hsig] at hlt
  by_contra hgt; push Not at hgt
  have hr : (4 : ℝ) ≤ (((∑ v ∈ I, G.toPlaneTri.defc v) - (∑ v ∈ D_neg, G.toPlaneTri.defc v) : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (4 : ℤ) ≤ (∑ v ∈ I, G.toPlaneTri.defc v) - (∑ v ∈ D_neg, G.toPlaneTri.defc v))
  linarith

/-! ### Lemma 4.4 (`cycles`) -/

/-- Interior negative-defect bound for ANY chordless cycle `C`: setting `a = -1` on `intV` and
`0` elsewhere gives `∑_{v ∈ intV} (-d_v) ≤ 3`! -/
lemma chordless_cycle_interior_defc_le_three (G : PhysPlane D V) {C : List V}
    (hC : G.toPlaneTri.isChordless C)
    {intV : Finset V} (_hdisj : Disjoint intV C.toFinset)
    (_hclosed : ∀ u ∈ intV, ∀ w : V, G.toPlaneTri.adj u w → w ∈ intV ∨ w ∈ C.toFinset)
    (hopp : ∀ d : D, G.toPlaneTri.oppLeft d ∈ intV → G.toPlaneTri.oppRight d ∈ intV →
      (G.T.vert d ∈ intV ∨ G.T.head d ∈ intV) ∨
      (∃ i j : Fin C.length, C[i] = G.T.vert d ∧ C[j] = G.T.head d ∧
        (i.val + 1) % C.length ≠ j.val ∧ (j.val + 1) % C.length ≠ i.val)) :
    ∑ v ∈ intV, (-G.toPlaneTri.defc v) ≤ 3 := by
  let a : V → ℝ := fun v => if v ∈ intV then -1 else 0
  have ha : ∀ v, -1 ≤ a v ∧ a v ≤ 0 := fun v => by dsimp only [a]; split_ifs <;> norm_num
  have hface : ∀ d : D, G.toPlaneTri.faceExpr a d ≤ 2 := by
    intro d; unfold PlaneTri.faceExpr
    linarith [(ha (G.T.vert d)).2, (ha (G.T.head d)).2, (ha (G.toPlaneTri.oppLeft d)).1]
  have hedge : ∀ d : D, G.toPlaneTri.edgeExpr a d ≤ 1 := by
    intro d; unfold PlaneTri.edgeExpr
    by_cases hboth : G.toPlaneTri.oppLeft d ∈ intV ∧ G.toPlaneTri.oppRight d ∈ intV
    · rcases hopp d hboth.1 hboth.2 with (hv | hh) | ⟨i, j, hvi, hvj, hne1, hne2⟩
      · dsimp only [a]; simp only [hv, ↓reduceIte]
        linarith [(ha (G.T.head d)).2, (ha (G.toPlaneTri.oppLeft d)).1, (ha (G.toPlaneTri.oppRight d)).1]
      · dsimp only [a]; simp only [hh, ↓reduceIte]
        linarith [(ha (G.T.vert d)).2, (ha (G.toPlaneTri.oppLeft d)).1, (ha (G.toPlaneTri.oppRight d)).1]
      · exfalso; exact hC.2.2.2 i j hne1 hne2 ⟨d, hvi.symm, hvj.symm⟩
    · -- At most one opposite is in `intV`, so `-a(oppLeft) - a(oppRight) ≤ 1`, and `a(vert), a(head) ≤ 0`!
      have hsum_opp : -a (G.toPlaneTri.oppLeft d) - a (G.toPlaneTri.oppRight d) ≤ 1 := by
        dsimp only [a]; by_cases h1 : G.toPlaneTri.oppLeft d ∈ intV
        · have h2 : G.toPlaneTri.oppRight d ∉ intV := fun h => hboth ⟨h1, h⟩
          simp only [h1, h2, ↓reduceIte]; norm_num
        · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
      linarith [(ha (G.T.vert d)).2, (ha (G.T.head d)).2]
  have hwall : ∀ v ∈ G.wallV, max 0 (a v - a (G.wNext v)) + max 0 (a v - a (G.wPrev v)) ≤ 12 / 5 := by
    intro v _
    have hm1 : max 0 (a v - a (G.wNext v)) ≤ 1 := max_le (by norm_num) (by linarith [(ha v).2, (ha (G.wNext v)).1])
    have hm2 : max 0 (a v - a (G.wPrev v)) ≤ 1 := max_le (by norm_num) (by linarith [(ha v).2, (ha (G.wPrev v)).1])
    linarith
  have hlt := G.weight_lt_ten_thirds a hface hedge hwall
  have hsig : G.toPlaneTri.sigma a = ((∑ v ∈ intV, (-G.toPlaneTri.defc v) : ℤ) : ℝ) := by
    rw [G.toPlaneTri.sigma_eq_sum_of_supp_sub a (Finset.subset_union_left (s₂ := intV))]
    rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := G.suppV))
      (fun v _ hv => by dsimp only [a]; simp [hv])]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun v hv => by dsimp only [a]; simp [hv]
  rw [hsig] at hlt
  by_contra hgt; push Not at hgt
  have hr : (4 : ℝ) ≤ ((∑ v ∈ intV, (-G.toPlaneTri.defc v) : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (4 : ℤ) ≤ ∑ v ∈ intV, (-G.toPlaneTri.defc v))
  linarith

/-- Lemma 4.4 (`cycles`) Part 1:
- A chordless 4-cycle encloses a UNIQUE vertex `u`, of degree `4`, adjacent to all 4 rim vertices.
- A chordless 5-cycle encloses either 1 vertex of degree `5` (adjacent to all 5 rim vertices),
  or 2 adjacent vertices of degrees `4` and `5`. -/
theorem lemma_cycles_4_5 (G : PhysPlane D V) {C : List V} (hC : G.toPlaneTri.isChordless C) :
    (C.length = 4 → ∃ u : V, u ∉ C.toFinset ∧ G.deg u = 4 ∧
      (∀ v ∈ C.toFinset, G.toPlaneTri.adj u v) ∧
      (∀ w : V, G.toPlaneTri.adj u w → w ∈ C.toFinset)) ∧
    (C.length = 5 →
      (∃ u : V, u ∉ C.toFinset ∧ G.deg u = 5 ∧ (∀ v ∈ C.toFinset, G.toPlaneTri.adj u v)) ∨
      (∃ u w : V, u ≠ w ∧ u ∉ C.toFinset ∧ w ∉ C.toFinset ∧
        G.toPlaneTri.adj u w ∧ G.deg u = 4 ∧ G.deg w = 5)) := by
  obtain ⟨intV, e_i, hdisj, hclosed, hopp, heuler, ht0, ht1, ht2, ht3, hwheel⟩ :=
    G.cycle_enclosure C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have hdefc_le3 := G.chordless_cycle_interior_defc_le_three hC hdisj hclosed hopp
  have hdefc_eq : ∑ v ∈ intV, (-G.toPlaneTri.defc v) =
      3 * (intV.card : ℤ) - (C.length : ℤ) + 3 - (e_i : ℤ) := by
    have h1 : ∑ v ∈ intV, (-G.toPlaneTri.defc v) = 6 * (intV.card : ℤ) - ∑ v ∈ intV, (G.deg v : ℤ) := by
      unfold PlaneTri.defc
      rw [Finset.sum_congr rfl (fun v _ => show -((G.deg v : ℤ) - 6) = 6 - (G.deg v : ℤ) by ring),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hne0 : 4 ≤ C.length → intV.card ≠ 0 := by
    intro h4 h0
    obtain ⟨i, j, hadj, h1, h2⟩ := ht0 h0 h4
    exact hC.2.2.2 i j h1 h2 hadj
  have hlt3 : C.length ≤ 5 → intV.card < 3 := by
    intro h5; by_contra hge; push Not at hge
    have he := ht3 hge
    omega
  constructor
  · intro h4
    have hne := hne0 (by omega)
    have hlt := hlt3 (by omega)
    have ht_12 : intV.card = 1 ∨ intV.card = 2 := by omega
    rcases ht_12 with hc1 | hc2
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
      have hei0 := ht1 (Finset.card_singleton u)
      simp only [Finset.sum_singleton, Finset.card_singleton, h4, hei0] at heuler
      have hu_not : u ∉ C.toFinset := Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self u)
      refine ⟨u, hu_not, by omega, hwheel (Finset.card_singleton u) u (Finset.mem_singleton_self u), ?_⟩
      intro w huw
      rcases hclosed u (Finset.mem_singleton_self u) w huw with hw1 | hw2
      · exfalso; rw [Finset.mem_singleton.mp hw1] at huw
        rcases huw with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
      · exact hw2
    · exfalso
      have he1 := (ht2 hc2).1
      omega
  · intro h5
    have hne := hne0 (by omega)
    have hlt := hlt3 (by omega)
    have ht_12 : intV.card = 1 ∨ intV.card = 2 := by omega
    rcases ht_12 with hc1 | hc2
    · left
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
      have hei0 := ht1 (Finset.card_singleton u)
      simp only [Finset.sum_singleton, Finset.card_singleton, h5, hei0] at heuler
      have hu_not : u ∉ C.toFinset := Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self u)
      exact ⟨u, hu_not, by omega, hwheel (Finset.card_singleton u) u (Finset.mem_singleton_self u)⟩
    · right
      have ⟨hle1, hex_adj⟩ := ht2 hc2
      have hei1 : e_i = 1 := by omega
      obtain ⟨u, hu, w, hw, huw_ne, huw_adj⟩ := hex_adj hei1
      have hpair : intV = {u, w} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair huw_ne, hc2]
      rw [hpair, Finset.sum_pair huw_ne, Finset.card_pair huw_ne, h5, hei1] at heuler
      have hdu := G.deg_ge_four u; have hdw := G.deg_ge_four w
      have hu_not : u ∉ C.toFinset := Finset.disjoint_left.mp hdisj hu
      have hw_not : w ∉ C.toFinset := Finset.disjoint_left.mp hdisj hw
      have hcase : (G.deg u = 4 ∧ G.deg w = 5) ∨ (G.deg u = 5 ∧ G.deg w = 4) := by omega
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u, w, huw_ne, hu_not, hw_not, huw_adj, h1, h2⟩
      · exact ⟨w, u, huw_ne.symm, hw_not, hu_not, G.toPlaneTri.adj_symm huw_adj, h2, h1⟩

/-- Lemma 4.4 (`cycles`) Part 2: Two nonadjacent vertices `x, y` have at most 3 common neighbors;
if 2, they are adjacent; if 3, they induce a path whose middle vertex has degree 4! -/
theorem lemma_common_neighbors (G : PhysPlane D V) {x y : V} (hxy : x ≠ y)
    (hno : ¬ G.toPlaneTri.adj x y) (S : Finset V)
    (hS_iff : ∀ w : V, w ∈ S ↔ G.toPlaneTri.adj x w ∧ G.toPlaneTri.adj y w) :
    S.card ≤ 3 ∧
    (S.card = 2 → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ G.toPlaneTri.adj u v) ∧
    (S.card = 3 → ∃ u m v : V, S = {u, m, v} ∧ u ≠ m ∧ m ≠ v ∧ u ≠ v ∧
      G.deg m = 4 ∧ G.toPlaneTri.adj u m ∧ G.toPlaneTri.adj m v ∧ ¬ G.toPlaneTri.adj u v) := by
  have hS : ∀ w ∈ S, G.toPlaneTri.adj x w ∧ G.toPlaneTri.adj y w := fun w hw => (hS_iff w).mp hw
  by_cases hc2 : S.card < 2
  · exact ⟨by omega, fun h => by omega, fun h => by omega⟩
  push Not at hc2
  rcases G.common_nbr_enclosure x y S hxy hno hS hc2 with ⟨h2, hex⟩ | ⟨u, huS, v, hvS, huv_ne, huv_no, hencl⟩
  · exact ⟨by omega, fun _ => hex, fun h => by omega⟩
  · -- `[x, u, y, v]` is a chordless 4-cycle!
    have hxu_ne : x ≠ u := fun h => by subst h; rcases (hS x huS).1 with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
    have hxv_ne : x ≠ v := fun h => by subst h; rcases (hS x hvS).1 with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
    have hyu_ne : y ≠ u := fun h => by subst h; rcases (hS y huS).2 with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
    have hyv_ne : y ≠ v := fun h => by subst h; rcases (hS y hvS).2 with ⟨d, h1, h2⟩; exact G.no_loop d (h1.trans h2.symm)
    let C : List V := [x, u, y, v]
    have hC : G.toPlaneTri.isChordless C := by
      refine ⟨by simp [C], by simp [C, hxy, hxu_ne, hxv_ne, hyu_ne.symm, hyv_ne, huv_ne], ?_, ?_⟩
      · intro i; rcases i with ⟨k, hk⟩
        have hk4 : k < 4 := hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · exact (hS u huS).1
        · exact G.toPlaneTri.adj_symm (hS u huS).2
        · exact (hS v hvS).2
        · simp only [C, List.length_cons, List.length_nil]; exact G.toPlaneTri.adj_symm (hS v hvS).1
      · intro i j h1 h2; rcases i with ⟨k, hk⟩; rcases j with ⟨l, hl⟩
        have hk4 : k < 4 := hk; have hl4 : l < 4 := hl
        have h1' : (k + 1) % 4 ≠ l := h1
        have h2' : (l + 1) % 4 ≠ k := h2
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
        · rintro ⟨d, ha, hb⟩; exact G.no_loop d (ha.trans hb.symm)
        · exact absurd rfl h1'
        · exact hno
        · exact absurd rfl h2'
        · exact absurd rfl h2'
        · rintro ⟨d, ha, hb⟩; exact G.no_loop d (ha.trans hb.symm)
        · exact absurd rfl h1'
        · exact huv_no
        · exact fun h => hno (G.toPlaneTri.adj_symm h)
        · exact absurd rfl h2'
        · rintro ⟨d, ha, hb⟩; exact G.no_loop d (ha.trans hb.symm)
        · exact absurd rfl h1'
        · exact absurd rfl h1'
        · exact fun h => huv_no (G.toPlaneTri.adj_symm h)
        · exact absurd rfl h2'
        · rintro ⟨d, ha, hb⟩; exact G.no_loop d (ha.trans hb.symm)
    obtain ⟨intV, e_i, hdisj, hclosed, hopp, heuler, ht0, ht1, ht2, ht3, hwheel⟩ :=
      G.cycle_enclosure C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
    have hdefc_le3 := G.chordless_cycle_interior_defc_le_three hC hdisj hclosed hopp
    have hdefc_eq : ∑ a ∈ intV, (-G.toPlaneTri.defc a) = 3 * (intV.card : ℤ) - 4 + 3 - (e_i : ℤ) := by
      have h1 : ∑ a ∈ intV, (-G.toPlaneTri.defc a) = 6 * (intV.card : ℤ) - ∑ a ∈ intV, (G.deg a : ℤ) := by
        unfold PlaneTri.defc
        rw [Finset.sum_congr rfl (fun a _ => show -((G.deg a : ℤ) - 6) = 6 - (G.deg a : ℤ) by ring),
            Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      have hlen : C.length = 4 := rfl
      rw [hlen] at heuler; norm_num at heuler; linarith
    have hne0 : intV.card ≠ 0 := by
      intro h0; obtain ⟨i, j, hadj, h1, h2⟩ := ht0 h0 (by simp [C]); exact hC.2.2.2 i j h1 h2 hadj
    have hlt3 : intV.card < 3 := by by_contra hge; push Not at hge; have := ht3 hge; omega
    have hc1 : intV.card = 1 := by
      rcases (by omega : intV.card = 1 ∨ intV.card = 2) with h1 | h2
      · exact h1
      · exfalso; have := (ht2 h2).1; omega
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hc1
    have hei0 := ht1 (Finset.card_singleton m)
    simp only [Finset.sum_singleton, Finset.card_singleton, hei0] at heuler
    have hdeg_m : G.deg m = 4 := by have hlen : C.length = 4 := rfl; rw [hlen] at heuler; omega
    have hsub_m : S \ {u, v} ⊆ {m} := hencl {m} e_i hdisj hclosed (by simp [hei0, hdeg_m])
    have hS_sub : S ⊆ {u, m, v} := by
      intro w hw
      by_cases hwu : w = u
      · simp [hwu]
      · by_cases hwv : w = v
        · simp [hwv]
        · have hwm : w ∈ ({m} : Finset V) := hsub_m (Finset.mem_sdiff.mpr ⟨hw, by simp [hwu, hwv]⟩)
          simp [Finset.mem_singleton.mp hwm]
    have hcard_le3 : S.card ≤ 3 := le_trans (Finset.card_le_card hS_sub) (by
      exact le_trans (Finset.card_insert_le _ _) (by
        have := Finset.card_insert_le m ({v} : Finset V); simp at this; omega))
    have hm_not : m ∉ C.toFinset := Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self m)
    have hum_ne : u ≠ m := fun h => hm_not (by simp [C, h])
    have hmv_ne : m ≠ v := fun h => hm_not (by simp [C, h])
    have hwm := hwheel (Finset.card_singleton m) m (Finset.mem_singleton_self m)
    have ham_u : G.toPlaneTri.adj u m := G.toPlaneTri.adj_symm (hwm u (by simp [C]))
    have ham_v : G.toPlaneTri.adj m v := hwm v (by simp [C])
    have hm_in_S : m ∈ S := (hS_iff m).mpr
      ⟨G.toPlaneTri.adj_symm (hwm x (by simp [C])), G.toPlaneTri.adj_symm (hwm y (by simp [C]))⟩
    have hcard_ge3 : 3 ≤ S.card := by
      have hsub3 : ({u, m, v} : Finset V) ⊆ S := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hc3' : ({u, m, v} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hum_ne, huv_ne]), Finset.card_pair hmv_ne]
      linarith [Finset.card_le_card hsub3]
    refine ⟨hcard_le3, fun hc2' => by omega, fun _ => ?_⟩
    have hS_eq : S = {u, m, v} := by
      apply Finset.eq_of_subset_of_card_le hS_sub
      have hc3' : ({u, m, v} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hum_ne, huv_ne]), Finset.card_pair hmv_ne]
      omega
    exact ⟨u, m, v, hS_eq, hum_ne, hmv_ne, huv_ne, hdeg_m, ham_u, ham_v, huv_no⟩

end PhysPlane

end Conjectures.ArxivProblems.TriangularMinusOneAux
