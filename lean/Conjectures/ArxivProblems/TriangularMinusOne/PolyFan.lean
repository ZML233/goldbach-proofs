import Conjectures.ArxivProblems.TriangularMinusOne.PointInsert

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Polygon geometry (`polySignedArea`, `polyPerim`, `polyEdgeSet`), fan triangulation from a
single vertex (`fan_triangulate_from_v0`), ear-gluing onto a `DiskTri`, and zero-topology
triangulation of strictly star-shaped polygons (`triangulate_star_poly`) for Section 2 of
G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Polygon primitives (shoelace area, perimeter, edge set) -/

lemma list_get_eq {L : List Pt} {i j : ℕ} {hi : i < L.length} {hj : j < L.length}
    (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

/-- Next cyclic index `(i + 1) % m` on `Fin m`. -/
def nextFin {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩

/-- Previous cyclic index `(i + m - 1) % m` on `Fin m`. -/
def prevFin {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ i.pos⟩

/-- Signed shoelace area `(1/2) ∑_i (x_i y_{i+1} - y_i x_{i+1})` of a cyclic polygon `P`. -/
noncomputable def polySignedArea (P : List Pt) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin P.length,
    (P[i] 0 * P[nextFin i] 1 - P[i] 1 * P[nextFin i] 0)

/-- Perimeter `∑_i dist P[i] P[i+1]` of a cyclic polygon `P`. -/
noncomputable def polyPerim (P : List Pt) : ℝ :=
  ∑ i : Fin P.length, dist P[i] P[nextFin i]

/-- Set of undirected boundary edges `s(P[i], P[i+1])` of a cyclic polygon `P`. -/
noncomputable def polyEdgeSet (P : List Pt) : Finset (Sym2 Pt) :=
  Finset.univ.image (fun i : Fin P.length => s(P[i], P[nextFin i]))

/-- Shoelace identity relative to any base point `M`:
`∑_i cross2 M P[i] P[i+1] = 2 * polySignedArea P`. -/
lemma sum_cross2_eq_two_polySignedArea (M : Pt) (P : List Pt) :
    ∑ i : Fin P.length, cross2 M P[i] P[nextFin i] = 2 * polySignedArea P := by
  unfold polySignedArea
  rw [show 2 * ((1 / 2 : ℝ) * ∑ i : Fin P.length, (P[i] 0 * P[nextFin i] 1 - P[i] 1 * P[nextFin i] 0)) =
      ∑ i : Fin P.length, (P[i] 0 * P[nextFin i] 1 - P[i] 1 * P[nextFin i] 0) by ring]
  have hterm : ∀ i : Fin P.length,
      cross2 M P[i] P[nextFin i] =
        (P[i] 0 * P[nextFin i] 1 - P[i] 1 * P[nextFin i] 0) +
        ((M 0 * P[i] 1 - M 1 * P[i] 0) - (M 0 * P[nextFin i] 1 - M 1 * P[nextFin i] 0)) := by
    intro i; unfold cross2; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hbij : ∑ i : Fin P.length, (M 0 * P[nextFin i] 1 - M 1 * P[nextFin i] 0) =
      ∑ i : Fin P.length, (M 0 * P[i] 1 - M 1 * P[i] 0) := by
    apply Fintype.sum_equiv
      { toFun := nextFin
        invFun := prevFin
        left_inv := fun i => by
          ext; dsimp only [nextFin, prevFin]
          have hm : 0 < P.length := i.pos
          by_cases h : i.val + 1 < P.length
          · rw [Nat.mod_eq_of_lt h, show i.val + 1 + P.length - 1 = i.val + P.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · have heq : i.val + 1 = P.length := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show P.length - 1 < P.length by omega)]; omega
        right_inv := fun i => by
          ext; dsimp only [nextFin, prevFin]
          have hm : 0 < P.length := i.pos
          by_cases h : i.val = 0
          · rw [h, zero_add, Nat.mod_eq_of_lt (show P.length - 1 < P.length by omega),
                show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
          · rw [show i.val + P.length - 1 = (i.val - 1) + P.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val - 1 < P.length by omega),
                show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt] }
    intro i; rfl
  have hzero : ∑ i : Fin P.length, ((M 0 * P[i] 1 - M 1 * P[i] 0) - (M 0 * P[nextFin i] 1 - M 1 * P[nextFin i] 0)) = 0 := by
    rw [Finset.sum_sub_distrib, hbij, sub_self]
  rw [hzero, add_zero]

/-- For a simple polygon `P` (`3 ≤ P.length`, `P.Nodup`), `nextFin` induces an injection on
edges `i ↦ s(P[i], P[i+1])`, so `(polyEdgeSet P).card = P.length` and `∑_{e ∈ polyEdgeSet P} edgeLen e = polyPerim P`. -/
lemma polyEdgeSet_inj {P : List Pt} (h3 : 3 ≤ P.length) (hnod : P.Nodup) :
    Function.Injective (fun i : Fin P.length => s(P[i], P[nextFin i])) := by
  intro i j hij
  have hinj := List.nodup_iff_injective_getElem.mp hnod
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · exfalso
    have h1' : i = nextFin j := hinj h1
    have h2' : nextFin i = j := hinj h2
    have h1v : i.val = (j.val + 1) % P.length := congrArg Fin.val h1'
    have h2v : (i.val + 1) % P.length = j.val := congrArg Fin.val h2'
    have hstep : (j.val + 2) % P.length = j.val := by
      rw [show j.val + 2 = (j.val + 1) + 1 by omega, ← Nat.mod_add_mod, ← h1v, h2v]
    have hlt := j.isLt
    by_cases hcase : j.val + 2 < P.length
    · rw [Nat.mod_eq_of_lt hcase] at hstep; omega
    · rw [show j.val + 2 = (j.val + 2 - P.length) + P.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep; omega

lemma polyEdgeSet_card {P : List Pt} (h3 : 3 ≤ P.length) (hnod : P.Nodup) :
    (polyEdgeSet P).card = P.length := by
  unfold polyEdgeSet
  rw [Finset.card_image_of_injective _ (polyEdgeSet_inj h3 hnod), Finset.card_fin]

lemma sum_polyEdgeSet_len {P : List Pt} (h3 : 3 ≤ P.length) (hnod : P.Nodup) :
    ∑ e ∈ polyEdgeSet P, edgeLen e = polyPerim P := by
  unfold polyEdgeSet polyPerim
  rw [Finset.sum_image (fun a _ b _ h => polyEdgeSet_inj h3 hnod h)]
  rfl

/-! ### Fan triangulation from `P[0]` (shared by convex polygons and star-polygon base cases) -/

/-- Monotonicity of `cross2` inside an ordered fan of rays from `O`. -/
lemma fan_cross2_left {O u v w q : Pt}
    (huv : 0 < cross2 O u v) (hvw : 0 < cross2 O v w) (huw : 0 < cross2 O u w)
    (hvq : 0 < cross2 O v q) (hqw : 0 < cross2 O q w) :
    0 < cross2 O u q := by
  have hid : cross2 O v w * cross2 O u q =
      cross2 O u w * cross2 O v q + cross2 O u v * cross2 O q w := by
    unfold cross2; ring
  nlinarith only [hid, huv, hvw, huw, hvq, hqw]

/-- Symmetric monotonicity inside an ordered fan of rays from `O`. -/
lemma fan_cross2_right {O u v w q : Pt}
    (huv : 0 < cross2 O u v) (hvw : 0 < cross2 O v w) (huw : 0 < cross2 O u w)
    (huq : 0 < cross2 O u q) (hqv : 0 < cross2 O q v) :
    0 < cross2 O q w := by
  have hid : cross2 O u v * cross2 O q w =
      cross2 O u w * cross2 O q v + cross2 O v w * cross2 O u q := by
    unfold cross2; ring
  nlinarith only [hid, huv, hvw, huw, huq, hqv]

set_option maxHeartbeats 800000 in
/-- Fan triangulation of ANY polygon `P` (`3 ≤ P.length`, `P.Nodup`) whose rays from `P[0]`
are strictly CCW ordered (`∀ 1 ≤ i < j < m, 0 < cross2 P[0] P[i] P[j]`). -/
theorem fan_triangulate_from_v0 {P : List Pt} (h3 : 3 ≤ P.length) (hnod : P.Nodup)
    (hfan : ∀ (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < P.length),
      (0 : ℝ) < cross2 P[0] P[i] P[j]) :
    ∃ K : DiskTri P.toFinset,
      K.bdryEdges = polyEdgeSet P ∧
      K.region = ⋃ (i : Fin (P.length - 2)),
        closedTri ({P[0], P[i.val + 1]'(by omega), P[i.val + 2]'(by omega)} : Finset Pt) ∧
      (∀ v ∈ P.toFinset, v ∈ K.region) ∧
      K.totalNormArea = 4 * polySignedArea P / Real.sqrt 3 ∧
      K.totalPerim = polyPerim P := by
  set m := P.length
  have hinj : ∀ (i j : ℕ) (hi : i < m) (hj : j < m), P[i] = P[j] → i = j := fun i j hi hj heq => by
    have hfin : (⟨i, hi⟩ : Fin m) = ⟨j, hj⟩ := (List.nodup_iff_injective_getElem.mp hnod) heq
    exact congrArg Fin.val hfin
  have hne : ∀ (i j : ℕ) (hi : i < m) (hj : j < m), i ≠ j → P[i] ≠ P[j] :=
    fun i j hi hj h heq => h (hinj i j hi hj heq)
  let C (i : ℕ) (hi : 1 ≤ i) (hi2 : i + 1 < m) : Set Pt :=
    {q : Pt | (0 : ℝ) < cross2 P[0] P[i] q ∧ (0 : ℝ) < cross2 P[0] q P[i + 1]}
  have hC_signs : ∀ (i : ℕ) (hi : 1 ≤ i) (hi2 : i + 1 < m) (q : Pt), q ∈ C i hi hi2 →
      (∀ (s : ℕ) (hs1 : 1 ≤ s) (hsi : s ≤ i), 0 < cross2 P[0] P[s] q) ∧
      (∀ (s : ℕ) (hsi : i + 1 ≤ s) (hsm : s < m), cross2 P[0] P[s] q < 0) := by
    intro i hi hi2 q ⟨h1, h2⟩
    constructor
    · intro s hs1 hsi
      rcases eq_or_lt_of_le hsi with rfl | hlt
      · exact h1
      · exact fan_cross2_left (hfan s i hs1 hlt (by omega)) (hfan i (i + 1) hi (by omega) hi2)
          (hfan s (i + 1) hs1 (by omega) hi2) h1 h2
    · intro s hsi hsm
      rcases eq_or_lt_of_le hsi with rfl | hlt
      · unfold cross2 at h2 ⊢; linarith
      · have hpos := fan_cross2_right (hfan i (i + 1) hi (by omega) hi2)
          (hfan (i + 1) s (by omega) hlt hsm) (hfan i s hi (by omega) hsm) h1 h2
        unfold cross2 at hpos ⊢; linarith
  have hR_signs : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrm : r < m) (q : Pt), q ∈ openSeg P[0] P[r] →
      cross2 P[0] P[r] q = 0 ∧
      (∀ (s : ℕ) (hs1 : 1 ≤ s) (hsr : s < r), 0 < cross2 P[0] P[s] q) ∧
      (∀ (s : ℕ) (hrs : r < s) (hsm : s < m), cross2 P[0] P[s] q < 0) := by
    rintro r hr1 hrm q ⟨t, ht0, _, rfl⟩
    have hcr : ∀ s : Pt, cross2 P[0] s ((1 - t) • P[0] + t • P[r]) = t * cross2 P[0] s P[r] := by
      intro s; unfold cross2
      change (s 0 - P[0] 0) * (((1 - t) * P[0] 1 + t * P[r] 1) - P[0] 1) -
        (s 1 - P[0] 1) * (((1 - t) * P[0] 0 + t * P[r] 0) - P[0] 0) = _
      ring
    refine ⟨by rw [hcr]; unfold cross2; ring,
      fun s hs1 hsr => by rw [hcr]; exact mul_pos ht0 (hfan s r hs1 hsr hrm),
      fun s hrs hsm => by
        rw [hcr]
        have hpos := hfan r s hr1 hrs hsm
        have hneg : cross2 P[0] P[s] P[r] < 0 := by unfold cross2 at hpos ⊢; linarith
        nlinarith only [ht0, hneg]⟩
  have hF_in_C : ∀ (i : ℕ) (hi : 1 ≤ i) (hi2 : i + 1 < m) (q : Pt),
      q ∈ faceInt ({P[0], P[i], P[i + 1]} : Finset Pt) → q ∈ C i hi hi2 := by
    intro i hi hi2 q hq
    have h := (mem_faceInt_iff_cross2 (hfan i (i + 1) hi (by omega) hi2)).mp hq
    have hcyc : cross2 P[0] q P[i + 1] = cross2 P[i + 1] P[0] q := by unfold cross2; ring
    exact ⟨h.2.2, by linarith [h.2.1]⟩
  have hE_in_C : ∀ (i : ℕ) (hi : 1 ≤ i) (hi2 : i + 1 < m) (q : Pt),
      q ∈ openSeg P[i] P[i + 1] → q ∈ C i hi hi2 := by
    rintro i hi hi2 q ⟨t, ht0, ht1, rfl⟩
    have hcr := hfan i (i + 1) hi (by omega) hi2
    constructor
    · have h : cross2 P[0] P[i] ((1 - t) • P[i] + t • P[i + 1]) = t * cross2 P[0] P[i] P[i + 1] := by
        unfold cross2
        change (P[i] 0 - P[0] 0) * (((1 - t) * P[i] 1 + t * P[i + 1] 1) - P[0] 1) -
          (P[i] 1 - P[0] 1) * (((1 - t) * P[i] 0 + t * P[i + 1] 0) - P[0] 0) = _
        ring
      rw [h]; exact mul_pos ht0 hcr
    · have h : cross2 P[0] ((1 - t) • P[i] + t • P[i + 1]) P[i + 1] = ((1 : ℝ) - t) * cross2 P[0] P[i] P[i + 1] := by
        unfold cross2
        change (((1 - t) * P[i] 0 + t * P[i + 1] 0) - P[0] 0) * (P[i + 1] 1 - P[0] 1) -
          (((1 - t) * P[i] 1 + t * P[i + 1] 1) - P[0] 1) * (P[i + 1] 0 - P[0] 0) = _
        ring
      rw [h]; exact mul_pos (by linarith) hcr
  have hdisj_C_C : ∀ (i j : ℕ) (hi : 1 ≤ i) (hi2 : i + 1 < m) (hj : 1 ≤ j) (hj2 : j + 1 < m),
      i ≠ j → Disjoint (C i hi hi2) (C j hj hj2) := by
    intro i j hi hi2 hj hj2 hne_ij
    rw [Set.disjoint_left]; intro q hqi hqj
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · have h1 := (hC_signs i hi hi2 q hqi).2 (i + 1) le_rfl hi2
      have h2 := (hC_signs j hj hj2 q hqj).1 (i + 1) (by omega) (by omega)
      linarith
    · have h1 := (hC_signs j hj hj2 q hqj).2 (j + 1) le_rfl hj2
      have h2 := (hC_signs i hi hi2 q hqi).1 (j + 1) (by omega) (by omega)
      linarith
  have hdisj_R_C : ∀ (r i : ℕ) (hr1 : 1 ≤ r) (hrm : r < m) (hi : 1 ≤ i) (hi2 : i + 1 < m),
      Disjoint (openSeg P[0] P[r]) (C i hi hi2) := by
    intro r i hr1 hrm hi hi2
    rw [Set.disjoint_left]; intro q hqr hqi
    have h0 := (hR_signs r hr1 hrm q hqr).1
    by_cases hri : r ≤ i
    · have hpos := (hC_signs i hi hi2 q hqi).1 r hr1 hri; linarith
    · have hneg := (hC_signs i hi hi2 q hqi).2 r (by omega) hrm; linarith
  have hdisj_R_R : ∀ (r s : ℕ) (hr1 : 1 ≤ r) (hrm : r < m) (hs1 : 1 ≤ s) (hsm : s < m),
      r ≠ s → Disjoint (openSeg P[0] P[r]) (openSeg P[0] P[s]) := by
    intro r s hr1 hrm hs1 hsm hrs
    rw [Set.disjoint_left]; intro q hqr hqs
    have h0 := (hR_signs r hr1 hrm q hqr).1
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have hpos := (hR_signs s hs1 hsm q hqs).2.1 r hr1 hlt; linarith
    · have hneg := (hR_signs s hs1 hsm q hqs).2.2 r hgt hrm; linarith
  let fFun : Fin (m - 2) → Finset Pt := fun i => {P[0], P[i.val + 1]'(by omega), P[i.val + 2]'(by omega)}
  let F : Finset (Finset Pt) := Finset.univ.image fFun
  let diagE : Finset (Sym2 Pt) := (Finset.univ : Finset (Fin (m - 3))).image (fun i => s(P[0], P[i.val + 2]'(by omega)))
  let E : Finset (Sym2 Pt) := polyEdgeSet P ∪ diagE
  have hE_class : ∀ e ∈ E,
      (∃ (r : ℕ) (hr1 : 1 ≤ r) (hrm : r < m), e = s(P[0], P[r])) ∨
      (∃ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < m), e = s(P[i], P[i + 1])) := by
    intro e he
    rcases Finset.mem_union.mp he with hbd | hdg
    · rcases Finset.mem_image.mp hbd with ⟨j, _, rfl⟩
      by_cases hj0 : j.val = 0
      · left; refine ⟨1, le_rfl, by omega, ?_⟩
        have hn : (nextFin j).val = 1 := by dsimp only [nextFin]; rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [show P[j] = P[0] from list_get_eq hj0,
            show P[nextFin j] = P[1] from list_get_eq hn]
      · by_cases hjl : j.val + 1 = m
        · left; refine ⟨m - 1, by omega, by omega, ?_⟩
          have hn : (nextFin j).val = 0 := by dsimp only [nextFin]; rw [hjl, Nat.mod_self]
          have hjv : j.val = m - 1 := by omega
          rw [show P[j] = P[m - 1]'(by omega) from list_get_eq hjv,
              show P[nextFin j] = P[0] from list_get_eq hn, Sym2.eq_swap]
        · right; refine ⟨j.val, by omega, by omega, ?_⟩
          have hn : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          rw [show P[nextFin j] = P[j.val + 1]'(by omega) from list_get_eq hn]; rfl
    · rcases Finset.mem_image.mp hdg with ⟨j, _, rfl⟩
      left; exact ⟨j.val + 2, by omega, by omega, rfl⟩
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    ext; by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · have hm_in : P[j.val + 2]'(by omega) ∈ fFun i := by rw [hij]; simp [fFun]
      simp only [fFun, Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with h | h | h
      · exact hne (j.val + 2) 0 (by omega) (by omega) (by omega) h
      · exact hne (j.val + 2) (i.val + 1) (by omega) (by omega) (by omega) h
      · exact hne (j.val + 2) (i.val + 2) (by omega) (by omega) (by omega) h
    · have hm_in : P[i.val + 2]'(by omega) ∈ fFun j := by rw [← hij]; simp [fFun]
      simp only [fFun, Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with h | h | h
      · exact hne (i.val + 2) 0 (by omega) (by omega) (by omega) h
      · exact hne (i.val + 2) (j.val + 1) (by omega) (by omega) (by omega) h
      · exact hne (i.val + 2) (j.val + 2) (by omega) (by omega) (by omega) h
  have hcr_perm : ∀ {x y z x' y' z' : Pt}, ({x, y, z} : Finset Pt) = {x', y', z'} →
      x ≠ y → x ≠ z → y ≠ z → x' ≠ y' → x' ≠ z' → y' ≠ z' →
      cross2 x' y' z' ≠ 0 → cross2 x y z ≠ 0 := by
    intro x y z x' y' z' h e1 e2 e3 f1 f2 f3 hnz
    have hx : x ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hy : y ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hz : z ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first | exact absurd rfl e1 | exact absurd rfl e2 | exact absurd rfl e3
            | (intro h0; apply hnz; unfold cross2 at h0 ⊢; linarith)
  have hvert_not_R : ∀ (k r : ℕ) (hk : k < m) (hr1 : 1 ≤ r) (hrm : r < m),
      P[k] ∉ openSeg P[0] P[r] := by
    intro k r hk hr1 hrm hmem
    by_cases hk0 : k = 0
    · rcases hmem with ⟨t, ht0, _, heq⟩
      apply hne 0 r (by omega) hrm (by omega); apply pt_ext
      · have h0 := congrArg (fun q : Pt => q 0) heq; simp only [hk0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
        nlinarith only [h0, ht0]
      · have h1 := congrArg (fun q : Pt => q 1) heq; simp only [hk0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
        nlinarith only [h1, ht0]
    · by_cases hkr : k = r
      · rcases hmem with ⟨t, _, ht1, heq⟩
        apply hne 0 r (by omega) hrm (by omega); apply pt_ext
        · have h0 := congrArg (fun q : Pt => q 0) heq; simp only [hkr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
          nlinarith only [h0, ht1]
        · have h1 := congrArg (fun q : Pt => q 1) heq; simp only [hkr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
          nlinarith only [h1, ht1]
      · have h0 := (hR_signs r hr1 hrm P[k] hmem).1
        rcases lt_or_gt_of_ne hkr with hlt | hgt
        · have hpos := hfan k r (by omega) hlt hrm; unfold cross2 at h0 hpos; linarith
        · have hpos := hfan r k hr1 hgt hk; linarith
  have hvert_not_C : ∀ (k i : ℕ) (hk : k < m) (hi : 1 ≤ i) (hi2 : i + 1 < m),
      P[k] ∉ C i hi hi2 := by
    intro k i hk hi hi2 hmem
    by_cases hk0 : k = 0
    · have h := hmem.1; simp only [hk0] at h; unfold cross2 at h; linarith
    · by_cases hki : k ≤ i
      · have h := (hC_signs i hi hi2 P[k] hmem).1 k (by omega) hki; unfold cross2 at h; linarith
      · have h := (hC_signs i hi hi2 P[k] hmem).2 k (by omega) hk; unfold cross2 at h; linarith
  have hedge_disj_own_face : ∀ (i : ℕ) (hi : 1 ≤ i) (hi2 : i + 1 < m),
      Disjoint (openSeg P[i] P[i + 1]) (faceInt ({P[0], P[i], P[i + 1]} : Finset Pt)) := by
    intro i hi hi2
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 (hfan i (i + 1) hi (by omega) hi2)).mp hq
    have h0 : cross2 P[i] P[i + 1] ((1 - t) • P[i] + t • P[i + 1]) = 0 := by
      unfold cross2
      change (P[i + 1] 0 - P[i] 0) * (((1 - t) * P[i] 1 + t * P[i + 1] 1) - P[i] 1) -
        (P[i + 1] 1 - P[i] 1) * (((1 - t) * P[i] 0 + t * P[i + 1] 0) - P[i] 0) = 0; ring
    linarith [h.1]
  have hmem_E_ray : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrm : r < m), s(P[0], P[r]) ∈ E := by
    intro r hr1 hrm
    by_cases hr1' : r = 1
    · subst hr1'; apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      have hn : (nextFin (⟨0, by omega⟩ : Fin P.length)).val = 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
      rw [show P[nextFin (⟨0, by omega⟩ : Fin P.length)] = P[1] from list_get_eq hn]; rfl
    · by_cases hrl : r = m - 1
      · subst hrl; apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        have hn : (nextFin (⟨m - 1, by omega⟩ : Fin P.length)).val = 0 := by
          dsimp only [nextFin]; rw [show m - 1 + 1 = P.length by omega, Nat.mod_self]
        rw [show P[nextFin (⟨m - 1, by omega⟩ : Fin P.length)] = P[0] from list_get_eq hn, Sym2.eq_swap]; rfl
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨⟨r - 2, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [show r - 2 + 2 = r by omega]
  have hmem_E_rim : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < m), s(P[i], P[i + 1]) ∈ E := by
    intro i hi1 hi2
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩
    have hn : (nextFin (⟨i, by omega⟩ : Fin P.length)).val = i + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt hi2
    rw [show P[nextFin (⟨i, by omega⟩ : Fin P.length)] = P[i + 1] from list_get_eq hn]; rfl
  have hK0_ex : ∃ K0 : PlanarComplex P.toFinset, K0.edges = E ∧ K0.faces = F := by
    refine ⟨{
      edges := E
      faces := F
      edges_sub := fun e he => by
        rcases hE_class e he with ⟨r, _, hrm, rfl⟩ | ⟨i, _, hi2, rfl⟩ <;>
          (intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
      edges_nodiag := fun e he => by
        rcases hE_class e he with ⟨r, hr1, hrm, rfl⟩ | ⟨i, hi1, hi2, rfl⟩
        · exact hne 0 r (by omega) hrm (by omega)
        · exact hne i (i + 1) (by omega) hi2 (by omega)
      faces_card := fun g hg => by
        rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
        dsimp only [fFun]
        rw [Finset.card_insert_of_notMem (by simp [hne 0 (i.val + 1) (by omega) (by omega) (by omega),
              hne 0 (i.val + 2) (by omega) (by omega) (by omega)]),
            Finset.card_insert_of_notMem (by simp [hne (i.val + 1) (i.val + 2) (by omega) (by omega) (by omega)]),
            Finset.card_singleton]
      faces_sub := fun g hg => by
        rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
        intro v hv; simp only [fFun, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
      faces_edges := fun g hg u hu v hv huv => by
        rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
        simp only [fFun, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact hmem_E_ray (i.val + 1) (by omega) (by omega)
        · exact hmem_E_ray (i.val + 2) (by omega) (by omega)
        · rw [Sym2.eq_swap]; exact hmem_E_ray (i.val + 1) (by omega) (by omega)
        · exact absurd rfl huv
        · exact hmem_E_rim (i.val + 1) (by omega) (by omega)
        · rw [Sym2.eq_swap]; exact hmem_E_ray (i.val + 2) (by omega) (by omega)
        · rw [Sym2.eq_swap]; exact hmem_E_rim (i.val + 1) (by omega) (by omega)
        · exact absurd rfl huv
      faces_nondeg := fun x y z hg hxy hxz hyz => by
        rcases Finset.mem_image.mp hg with ⟨i, _, heq⟩
        exact hcr_perm heq.symm hxy hxz hyz
          (hne 0 (i.val + 1) (by omega) (by omega) (by omega))
          (hne 0 (i.val + 2) (by omega) (by omega) (by omega))
          (hne (i.val + 1) (i.val + 2) (by omega) (by omega) (by omega))
          (ne_of_gt (hfan (i.val + 1) (i.val + 2) (by omega) (by omega) (by omega)))
      disj_v_e := fun v hv e he => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
        rcases hE_class e he with ⟨r, hr1, hrm, rfl⟩ | ⟨i, hi1, hi2, rfl⟩
        · exact hvert_not_R k r hk hr1 hrm
        · exact fun hmem => hvert_not_C k i hk hi1 hi2 (hE_in_C i hi1 hi2 _ hmem)
      disj_v_f := fun v hv g hg => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
        rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
        exact fun hmem => hvert_not_C k (i.val + 1) hk (by omega) (by omega) (hF_in_C (i.val + 1) (by omega) (by omega) _ hmem)
      disj_e_e := fun e₁ h1 e₂ h2 hne_e => by
        rcases hE_class e₁ h1 with ⟨r₁, hr1, hrm1, rfl⟩ | ⟨i₁, hi1, hi2, rfl⟩ <;>
        rcases hE_class e₂ h2 with ⟨r₂, hr2, hrm2, rfl⟩ | ⟨i₂, hj1, hj2, rfl⟩
        · have hrs : r₁ ≠ r₂ := fun h => by subst h; exact hne_e rfl
          exact hdisj_R_R r₁ r₂ hr1 hrm1 hr2 hrm2 hrs
        · exact (hdisj_R_C r₁ i₂ hr1 hrm1 hj1 hj2).mono_right (hE_in_C i₂ hj1 hj2)
        · exact ((hdisj_R_C r₂ i₁ hr2 hrm2 hi1 hi2).mono_right (hE_in_C i₁ hi1 hi2)).symm
        · have hij : i₁ ≠ i₂ := fun h => by subst h; exact hne_e rfl
          exact (hdisj_C_C i₁ i₂ hi1 hi2 hj1 hj2 hij).mono (hE_in_C i₁ hi1 hi2) (hE_in_C i₂ hj1 hj2)
      disj_e_f := fun e he g hg => by
        rcases Finset.mem_image.mp hg with ⟨j, _, rfl⟩
        rcases hE_class e he with ⟨r, hr1, hrm, rfl⟩ | ⟨i, hi1, hi2, rfl⟩
        · exact (hdisj_R_C r (j.val + 1) hr1 hrm (by omega) (by omega)).mono_right (hF_in_C (j.val + 1) (by omega) (by omega))
        · by_cases hij : i = j.val + 1
          · subst hij; exact hedge_disj_own_face (j.val + 1) hi1 hi2
          · exact (hdisj_C_C i (j.val + 1) hi1 hi2 (by omega) (by omega) hij).mono
              (hE_in_C i hi1 hi2) (hF_in_C (j.val + 1) (by omega) (by omega))
      disj_f_f := fun g₁ h1 g₂ h2 hne_f => by
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
        have hij : i.val + 1 ≠ j.val + 1 := fun h => hne_f (by congr 1; exact Fin.ext (by omega))
        exact (hdisj_C_C (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega) (by omega) hij).mono
          (hF_in_C (i.val + 1) (by omega) (by omega)) (hF_in_C (j.val + 1) (by omega) (by omega)) }, rfl, rfl⟩
  obtain ⟨K0, hK0_edges, hK0_faces⟩ := hK0_ex
  have hinc_ray_1 : edgeInc K0 s(P[0], P[1]) = 1 := by
    have h : incFaces K0 s(P[0], P[1]) = {fFun ⟨0, by omega⟩} := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hall⟩
        rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
        have h1 := hall P[1] (Sym2.mem_mk_right P[0] P[1])
        simp only [fFun, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h | h
        · exact absurd h (hne 1 0 (by omega) (by omega) (by omega))
        · congr 1; exact Fin.ext (by have := hinj 1 (i.val + 1) (by omega) (by omega) h; dsimp only; omega)
        · exfalso; have := hinj 1 (i.val + 2) (by omega) (by omega) h; omega
      · rintro rfl
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [fFun]⟩
    unfold edgeInc; rw [h, Finset.card_singleton]
  have hinc_ray_last : edgeInc K0 s(P[0], P[m - 1]) = 1 := by
    have h : incFaces K0 s(P[0], P[m - 1]) = {fFun ⟨m - 3, by omega⟩} := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hall⟩
        rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
        have h1 := hall P[m - 1] (Sym2.mem_mk_right P[0] P[m - 1])
        simp only [fFun, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h | h
        · exact absurd h (hne (m - 1) 0 (by omega) (by omega) (by omega))
        · exfalso; have := hinj (m - 1) (i.val + 1) (by omega) (by omega) h; omega
        · congr 1; exact Fin.ext (by have := hinj (m - 1) (i.val + 2) (by omega) (by omega) h; dsimp only; omega)
      · rintro rfl
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl
        · simp [fFun]
        · simp only [fFun, Finset.mem_insert, Finset.mem_singleton]; right; right; congr 1; omega
    unfold edgeInc; rw [h, Finset.card_singleton]
  have hinc_rim : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < m), edgeInc K0 s(P[i], P[i + 1]) = 1 := by
    intro i hi1 hi2
    have h : incFaces K0 s(P[i], P[i + 1]) = {fFun ⟨i - 1, by omega⟩} := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hall⟩
        rcases Finset.mem_image.mp hg with ⟨j, _, rfl⟩
        have h1 := hall P[i] (Sym2.mem_mk_left P[i] P[i + 1])
        have h2 := hall P[i + 1] (Sym2.mem_mk_right P[i] P[i + 1])
        simp only [fFun, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha | ha | ha <;> rcases h2 with hb | hb | hb
        · exact absurd ha (hne i 0 (by omega) (by omega) (by omega))
        · exact absurd ha (hne i 0 (by omega) (by omega) (by omega))
        · exact absurd ha (hne i 0 (by omega) (by omega) (by omega))
        · exact absurd hb (hne (i + 1) 0 (by omega) (by omega) (by omega))
        · exfalso; have := hinj i (j.val + 1) (by omega) (by omega) ha
          have := hinj (i + 1) (j.val + 1) (by omega) (by omega) hb; omega
        · congr 1; exact Fin.ext (by have := hinj i (j.val + 1) (by omega) (by omega) ha; dsimp only; omega)
        · exact absurd hb (hne (i + 1) 0 (by omega) (by omega) (by omega))
        · exfalso; have := hinj i (j.val + 2) (by omega) (by omega) ha
          have := hinj (i + 1) (j.val + 1) (by omega) (by omega) hb; omega
        · exfalso; have := hinj i (j.val + 2) (by omega) (by omega) ha
          have := hinj (i + 1) (j.val + 2) (by omega) (by omega) hb; omega
      · rintro rfl
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl
        · simp only [fFun, Finset.mem_insert, Finset.mem_singleton]; right; left; congr 1; omega
        · simp only [fFun, Finset.mem_insert, Finset.mem_singleton]; right; right; congr 1; omega
    unfold edgeInc; rw [h, Finset.card_singleton]
  have hinc_diag : ∀ (r : ℕ) (hr2 : 2 ≤ r) (hrl : r + 1 < m), edgeInc K0 s(P[0], P[r]) = 2 := by
    intro r hr2 hrl
    have hne_f : fFun ⟨r - 2, by omega⟩ ≠ fFun ⟨r - 1, by omega⟩ := fun h => by
      have := hf_inj h; simp only [Fin.mk.injEq] at this; omega
    have h : incFaces K0 s(P[0], P[r]) = {fFun ⟨r - 2, by omega⟩, fFun ⟨r - 1, by omega⟩} := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hall⟩
        rcases Finset.mem_image.mp hg with ⟨j, _, rfl⟩
        have h1 := hall P[r] (Sym2.mem_mk_right P[0] P[r])
        simp only [fFun, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h | h
        · exact absurd h (hne r 0 (by omega) (by omega) (by omega))
        · right; congr 1; exact Fin.ext (by have := hinj r (j.val + 1) (by omega) (by omega) h; dsimp only; omega)
        · left; congr 1; exact Fin.ext (by have := hinj r (j.val + 2) (by omega) (by omega) h; dsimp only; omega)
      · rintro (rfl | rfl)
        · refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl
          · simp [fFun]
          · simp only [fFun, Finset.mem_insert, Finset.mem_singleton]; right; right; congr 1; omega
        · refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl
          · simp [fFun]
          · simp only [fFun, Finset.mem_insert, Finset.mem_singleton]; right; left; congr 1; omega
    unfold edgeInc; rw [h, Finset.card_pair hne_f]
  have hinc : ∀ e ∈ K0.edges, edgeInc K0 e = 1 ∨ edgeInc K0 e = 2 := by
    intro e he
    rw [hK0_edges] at he
    rcases hE_class e he with ⟨r, hr1, hrm, rfl⟩ | ⟨i, hi1, hi2, rfl⟩
    · by_cases h1 : r = 1; · subst h1; exact Or.inl hinc_ray_1
      by_cases h2 : r = m - 1; · subst h2; exact Or.inl hinc_ray_last
      exact Or.inr (hinc_diag r (by omega) (by omega))
    · exact Or.inl (hinc_rim i hi1 hi2)
  have hbdry : K0.edges.filter (fun e => edgeInc K0 e = 1) = polyEdgeSet P := by
    ext e; simp only [Finset.mem_filter, hK0_edges]
    constructor
    · rintro ⟨he, h1⟩
      rcases Finset.mem_union.mp he with hbd | hdg
      · exact hbd
      · rcases Finset.mem_image.mp hdg with ⟨j, _, rfl⟩
        have h2 := hinc_diag (j.val + 2) (by omega) (by omega); omega
    · intro hbd
      refine ⟨Finset.mem_union_left _ hbd, ?_⟩
      rcases Finset.mem_image.mp hbd with ⟨j, _, rfl⟩
      by_cases hj0 : j.val = 0
      · have hn : (nextFin j).val = 1 := by dsimp only [nextFin]; rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [show P[j] = P[0] from list_get_eq hj0,
            show P[nextFin j] = P[1] from list_get_eq hn]; exact hinc_ray_1
      · by_cases hjl : j.val + 1 = m
        · have hn : (nextFin j).val = 0 := by dsimp only [nextFin]; rw [hjl, Nat.mod_self]
          have hjv : j.val = m - 1 := by omega
          rw [show P[j] = P[m - 1]'(by omega) from list_get_eq hjv,
              show P[nextFin j] = P[0] from list_get_eq hn, Sym2.eq_swap]; exact hinc_ray_last
        · have hn : (nextFin j).val = j.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
          rw [show P[nextFin j] = P[j.val + 1]'(by omega) from list_get_eq hn]; exact hinc_rim j.val (by omega) (by omega)
  have hF_card : K0.faces.card = m - 2 := by
    rw [hK0_faces, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have heuler : (K0.faces.card : ℝ) + ((K0.edges.filter (fun e => edgeInc K0 e = 1)).card : ℝ) =
      2 * (P.toFinset.card : ℝ) - 2 := by
    rw [hF_card, hbdry, polyEdgeSet_card h3 hnod, List.toFinset_card_of_nodup hnod]
    have hm_ge : (2 : ℕ) ≤ m := by omega
    have : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub hm_ge
    linarith
  let R : Set Pt := ⋃ i : Fin (m - 2), closedTri (fFun i)
  have hcov : ∀ x : Pt, x ∈ R ↔ ∃ g ∈ K0.faces, x ∈ closedTri g := by
    intro x; simp only [R, Set.mem_iUnion, hK0_faces]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨fFun i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
    · rintro ⟨g, hg, hgx⟩; rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩; exact ⟨i, hgx⟩
  have hVreg : ∀ v ∈ P.toFinset, v ∈ R := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
    simp only [R, Set.mem_iUnion]
    by_cases hk0 : k = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩
      subst hk0; exact subset_convexHull ℝ _ (by simp [fFun])
    · by_cases hk1 : k = 1
      · refine ⟨⟨0, by omega⟩, ?_⟩
        subst hk1; exact subset_convexHull ℝ _ (by simp [fFun])
      · refine ⟨⟨k - 2, by omega⟩, ?_⟩
        exact subset_convexHull ℝ _ (by simp [fFun, show k - 2 + 2 = k by omega])
  let K : DiskTri P.toFinset := ⟨K0, R, hcov, hinc, heuler⟩
  refine ⟨K, hbdry, rfl, hVreg, ?_, ?_⟩
  · unfold DiskTri.totalNormArea
    change ∑ g ∈ K0.faces, faceNormArea g = _
    rw [hK0_faces, Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hterm : ∀ i : Fin (m - 2), faceNormArea (fFun i) =
        2 * cross2 P[0] P[i.val + 1] P[i.val + 2] / Real.sqrt 3 := by
      intro i
      rw [faceNormArea_triple'
        (hne 0 (i.val + 1) (by omega) (by omega) (by omega))
        (hne 0 (i.val + 2) (by omega) (by omega) (by omega))
        (hne (i.val + 1) (i.val + 2) (by omega) (by omega) (by omega))]
      unfold normArea triArea
      rw [abs_of_pos (hfan (i.val + 1) (i.val + 2) (by omega) (by omega) (by omega))]; ring
    simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
    have hsum_cr : ∑ i : Fin (m - 2), cross2 P[0] P[i.val + 1] P[i.val + 2] = 2 * polySignedArea P := by
      rw [← sum_cross2_eq_two_polySignedArea P[0] P]
      have hR : ∑ i : Fin P.length, cross2 P[0] P[i] P[nextFin i] =
          ∑ k ∈ Finset.range m, (if h : k < m then cross2 P[0] P[k] P[nextFin ⟨k, h⟩] else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < m then cross2 P[0] P[k] P[nextFin ⟨k, h⟩] else 0) m]
        refine Finset.sum_congr rfl fun i _ => by
          rw [dite_eq_left_of_eq_true (eq_true i.isLt)]; rfl
      have hL : ∑ i : Fin (m - 2), cross2 P[0] P[i.val + 1] P[i.val + 2] =
          ∑ k ∈ Finset.range (m - 2), (if h : k < m - 2 then cross2 P[0] (P[k + 1]'(by omega)) (P[k + 2]'(by omega)) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < m - 2 then cross2 P[0] (P[k + 1]'(by omega)) (P[k + 2]'(by omega)) else 0) (m - 2)]
        refine Finset.sum_congr rfl fun i _ => by
          rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
      rw [hL, hR]
      have hzero0 : cross2 P[0] P[0] P[nextFin (⟨0, by omega⟩ : Fin P.length)] = 0 := by unfold cross2; ring
      have hzerol : cross2 P[0] P[m - 1] P[nextFin (⟨m - 1, by omega⟩ : Fin P.length)] = 0 := by
        have hn : (nextFin (⟨m - 1, by omega⟩ : Fin P.length)).val = 0 := by
          dsimp only [nextFin]; rw [show m - 1 + 1 = P.length by omega, Nat.mod_self]
        rw [show P[nextFin (⟨m - 1, by omega⟩ : Fin P.length)] = P[0] from list_get_eq hn]; unfold cross2; ring
      have h1 : m = (m - 1) + 1 := by omega
      have hm1 : m - 1 < m := by omega
      have h0m : 0 < m := by omega
      rw [show Finset.range m = Finset.range ((m - 1) + 1) from congrArg Finset.range h1,
          Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hm1), hzerol, add_zero]
      have h2 : m - 1 = (m - 2) + 1 := by omega
      rw [show Finset.range (m - 1) = Finset.range ((m - 2) + 1) from congrArg Finset.range h2,
          Finset.sum_range_succ', dite_eq_left_of_eq_true (eq_true h0m), hzero0, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m - 2 := Finset.mem_range.mp hk
      have hkm1 : k + 1 < m := by omega
      simp only [hkm, hkm1, ↓reduceDIte]
      have hn : (nextFin (⟨k + 1, hkm1⟩ : Fin P.length)).val = k + 2 := by
        dsimp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
      rw [show P[nextFin (⟨k + 1, hkm1⟩ : Fin P.length)] = P[k + 2]'(by omega) from list_get_eq hn]
    rw [hsum_cr]; ring
  · unfold DiskTri.totalPerim
    change ∑ e ∈ K0.edges.filter (fun e => edgeInc K0 e = 1), edgeLen e = polyPerim P
    rw [hbdry, sum_polyEdgeSet_len h3 hnod]

/-! ### Gluing an ear triangle onto a `DiskTri` along a boundary edge -/

/-- Glue a single new vertex `p ∉ V` and triangle `{a, p, b}` (`0 < cross2 a p b`) onto
a `DiskTri V` along a boundary edge `s(a, b) ∈ K.bdryEdges`. -/
lemma glue_ear_diskTri {V : Finset Pt} (K : DiskTri V) {a b p : Pt}
    (hpV : p ∉ V) (hab_bd : s(a, b) ∈ K.bdryEdges)
    (hcr : 0 < cross2 a p b)
    (hVreg : ∀ v ∈ V, v ∈ K.region)
    (hp_out : p ∉ K.region)
    (hdisj_ap : Disjoint (openSeg a p) K.region)
    (hdisj_pb : Disjoint (openSeg p b) K.region)
    (hdisj_f : Disjoint (faceInt ({a, p, b} : Finset Pt)) K.region) :
    ∃ K' : DiskTri (insert p V),
      K'.region = K.region ∪ closedTri ({a, p, b} : Finset Pt) ∧
      (∀ v ∈ insert p V, v ∈ K'.region) ∧
      K'.bdryEdges = insert s(a, p) (insert s(p, b) (K.bdryEdges.erase s(a, b))) ∧
      K'.totalNormArea = K.totalNormArea + normArea a p b ∧
      K'.totalPerim = K.totalPerim - dist a b + dist a p + dist p b := by
  have he : s(a, b) ∈ K.edges := (Finset.mem_filter.mp hab_bd).1
  have hinc1 : edgeInc K.toPlanarComplex s(a, b) = 1 := (Finset.mem_filter.mp hab_bd).2
  have hab : a ≠ b := fun h => K.edges_nodiag s(a, b) he (by subst h; rfl)
  have haV : a ∈ V := K.edges_sub _ he a (Sym2.mem_mk_left a b)
  have hbV : b ∈ V := K.edges_sub _ he b (Sym2.mem_mk_right a b)
  have hap : a ≠ p := fun h => hpV (h ▸ haV)
  have hbp : b ≠ p := fun h => hpV (h ▸ hbV)
  -- Every open edge and open face of K is a subset of K.region!
  have hface_sub : ∀ g ∈ K.faces, faceInt g ⊆ K.region := by
    intro g hg x hx
    refine (K.covers x).mpr ⟨g, hg, ?_⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp (K.faces_card g hg)
    rcases (mem_faceInt_triple huv huw hvw).mp hx with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact mem_closedTri_triple.mpr ⟨α, β, γ, le_of_lt hα, le_of_lt hβ, le_of_lt hγ, hsum, rfl⟩
  have hedge_sub : ∀ e ∈ K.edges, edgeInt e ⊆ K.region := by
    intro e he' x hx
    have hpos : 0 < edgeInc K.toPlanarComplex e := by rcases K.inc_one_or_two e he' with h | h <;> omega
    obtain ⟨g, hg_in⟩ := Finset.card_pos.mp hpos
    have hgK : g ∈ K.faces := (Finset.mem_filter.mp hg_in).1
    have hsub_e : ∀ v ∈ e, v ∈ g := (Finset.mem_filter.mp hg_in).2
    refine (K.covers x).mpr ⟨g, hgK, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases hx with ⟨t, ht0, ht1, rfl⟩
      exact convex_convexHull ℝ (g : Set Pt)
        (subset_convexHull _ _ (hsub_e u (Sym2.mem_mk_left u v)))
        (subset_convexHull _ _ (hsub_e v (Sym2.mem_mk_right u v)))
        (by linarith) (le_of_lt ht0) (by ring)
  have hp_not_seg : ∀ x : Pt, x ≠ p → p ∉ openSeg x p := by
    rintro x hxp ⟨t, _, ht1, heq⟩
    apply hxp; apply pt_ext
    · have h0 := congrArg (fun q : Pt => q 0) heq; change p 0 = (1 - t) * x 0 + t * p 0 at h0; nlinarith only [h0, ht1]
    · have h1 := congrArg (fun q : Pt => q 1) heq; change p 1 = (1 - t) * x 1 + t * p 1 at h1; nlinarith only [h1, ht1]
  have hp_not_seg' : p ∉ openSeg p b := by
    rintro ⟨t, ht0, _, heq⟩
    apply hbp; apply pt_ext
    · have h0 := congrArg (fun q : Pt => q 0) heq; change p 0 = (1 - t) * p 0 + t * b 0 at h0; nlinarith only [h0, ht0]
    · have h1 := congrArg (fun q : Pt => q 1) heq; change p 1 = (1 - t) * p 1 + t * b 1 at h1; nlinarith only [h1, ht0]
  have hp_not_fint : p ∉ faceInt ({a, p, b} : Finset Pt) := by
    intro hmem; have h := (mem_faceInt_iff_cross2 hcr).mp hmem
    have h0 : cross2 p b p = 0 := by unfold cross2; ring
    linarith [h.1]
  have hdisj_ap_pb' : Disjoint (openSeg a p) (openSeg p b) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ ⟨s, hs0, _, heq⟩
    have h1 : cross2 a p ((1 - t) • a + t • p) = 0 := by
      unfold cross2; change (p 0 - a 0) * (((1 - t) * a 1 + t * p 1) - a 1) -
        (p 1 - a 1) * (((1 - t) * a 0 + t * p 0) - a 0) = 0; ring
    have h2 : cross2 a p ((1 - s) • p + s • b) = s * cross2 a p b := by
      unfold cross2; change (p 0 - a 0) * (((1 - s) * p 1 + s * b 1) - a 1) -
        (p 1 - a 1) * (((1 - s) * p 0 + s * b 0) - a 0) = _; ring
    rw [heq] at h1; nlinarith only [h1, h2, hs0, hcr]
  have hdisj_ap_f : Disjoint (openSeg a p) (faceInt ({a, p, b} : Finset Pt)) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hcr).mp hq
    have h0 : cross2 a p ((1 - t) • a + t • p) = 0 := by
      unfold cross2; change (p 0 - a 0) * (((1 - t) * a 1 + t * p 1) - a 1) -
        (p 1 - a 1) * (((1 - t) * a 0 + t * p 0) - a 0) = 0; ring
    linarith [h.2.2]
  have hdisj_pb_f : Disjoint (openSeg p b) (faceInt ({a, p, b} : Finset Pt)) := by
    rw [Set.disjoint_left]; rintro q ⟨t, _, _, rfl⟩ hq
    have h := (mem_faceInt_iff_cross2 hcr).mp hq
    have h0 : cross2 p b ((1 - t) • p + t • b) = 0 := by
      unfold cross2; change (b 0 - p 0) * (((1 - t) * p 1 + t * b 1) - p 1) -
        (b 1 - p 1) * (((1 - t) * p 0 + t * b 0) - p 0) = 0; ring
    linarith [h.1]
  have hcr_perm : ∀ {x y z x' y' z' : Pt}, ({x, y, z} : Finset Pt) = {x', y', z'} →
      x ≠ y → x ≠ z → y ≠ z → x' ≠ y' → x' ≠ z' → y' ≠ z' →
      cross2 x' y' z' ≠ 0 → cross2 x y z ≠ 0 := by
    intro x y z x' y' z' h e1 e2 e3 f1 f2 f3 hnz
    have hx : x ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hy : y ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    have hz : z ∈ ({x', y', z'} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first | exact absurd rfl e1 | exact absurd rfl e2 | exact absurd rfl e3
            | (intro h0; apply hnz; unfold cross2 at h0 ⊢; linarith)
  have hK0_ex : ∃ K0 : PlanarComplex (insert p V),
      K0.edges = insert s(a, p) (insert s(p, b) K.edges) ∧
      K0.faces = insert {a, p, b} K.faces := by
    refine ⟨{
      edges := insert s(a, p) (insert s(p, b) K.edges)
      faces := insert {a, p, b} K.faces
      edges_sub := fun e' he' => by
        rcases Finset.mem_insert.mp he' with rfl | h1
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [haV]
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hbV]
        intro v hv; exact Finset.mem_insert_of_mem (K.edges_sub e' h2 v hv)
      edges_nodiag := fun e' he' => by
        rcases Finset.mem_insert.mp he' with rfl | h1; · exact hap
        rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hbp.symm
        exact K.edges_nodiag e' h2
      faces_card := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · rw [Finset.card_insert_of_notMem (by simp [hap, hab]), Finset.card_insert_of_notMem (by simp [hbp.symm]), Finset.card_singleton]
        exact K.faces_card g h1
      faces_sub := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [haV, hbV]
        intro v hv; exact Finset.mem_insert_of_mem (K.faces_sub g h1 hv)
      faces_edges := fun g hg u hu v hv huv => by
        rcases Finset.mem_insert.mp hg with rfl | h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
          · rw [show s(u, v) = s(v, u) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact absurd rfl huv
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (K.faces_edges g h1 u hu v hv huv))
      faces_nondeg := fun x y z hg hxy hxz hyz => by
        rcases Finset.mem_insert.mp hg with heq | h1
        · exact hcr_perm heq hxy hxz hyz hap hab hbp.symm (ne_of_gt hcr)
        exact K.faces_nondeg x y z h1 hxy hxz hyz
      disj_v_e := fun v hv e' he' => by
        rcases Finset.mem_insert.mp hv with rfl | hvV
        · rcases Finset.mem_insert.mp he' with rfl | h1; · exact hp_not_seg a hap
          rcases Finset.mem_insert.mp h1 with rfl | h2; · exact hp_not_seg'
          exact fun hmem => hp_out (hedge_sub e' h2 hmem)
        · rcases Finset.mem_insert.mp he' with rfl | h1
          · exact fun hmem => Set.disjoint_left.mp hdisj_ap hmem (hVreg v hvV)
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact fun hmem => Set.disjoint_left.mp hdisj_pb hmem (hVreg v hvV)
          exact K.disj_v_e v hvV e' h2
      disj_v_f := fun v hv g hg => by
        rcases Finset.mem_insert.mp hv with rfl | hvV
        · rcases Finset.mem_insert.mp hg with rfl | h1; · exact hp_not_fint
          exact fun hmem => hp_out (hface_sub g h1 hmem)
        · rcases Finset.mem_insert.mp hg with rfl | h1
          · exact fun hmem => Set.disjoint_left.mp hdisj_f hmem (hVreg v hvV)
          exact K.disj_v_f v hvV g h1
      disj_e_e := fun e₁ h1 e₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp h2a with rfl | h2b; · exact hdisj_ap_pb'
          exact hdisj_ap.mono_right (hedge_sub e₂ h2b)
        · rcases Finset.mem_insert.mp h1a with rfl | h1b; · exact hdisj_ap_pb'.symm
          exact (hdisj_ap.mono_right (hedge_sub e₁ h1b)).symm
        · rcases Finset.mem_insert.mp h1a with rfl | h1b <;> rcases Finset.mem_insert.mp h2a with rfl | h2b
          · exact absurd rfl hne
          · exact hdisj_pb.mono_right (hedge_sub e₂ h2b)
          · exact (hdisj_pb.mono_right (hedge_sub e₁ h1b)).symm
          · exact K.disj_e_e e₁ h1b e₂ h2b hne
      disj_e_f := fun e' he' g hg => by
        rcases Finset.mem_insert.mp he' with rfl | h1
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact hdisj_ap_f
          exact hdisj_ap.mono_right (hface_sub g hg1)
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · rcases Finset.mem_insert.mp hg with rfl | hg1; · exact hdisj_pb_f
          exact hdisj_pb.mono_right (hface_sub g hg1)
        · rcases Finset.mem_insert.mp hg with rfl | hg1
          · exact (hdisj_f.mono_right (hedge_sub e' h2)).symm
          exact K.disj_e_f e' h2 g hg1
      disj_f_f := fun g₁ h1 g₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
        · exact absurd rfl hne
        · exact hdisj_f.mono_right (hface_sub g₂ h2a)
        · exact (hdisj_f.mono_right (hface_sub g₁ h1a)).symm
        · exact K.disj_f_f g₁ h1a g₂ h2a hne }, rfl, rfl⟩
  obtain ⟨K0, hK0_edges, hK0_faces⟩ := hK0_ex
  have hf_not_K : ({a, p, b} : Finset Pt) ∉ K.faces := fun h => hpV (K.faces_sub _ h (by simp))
  have hinc_ap : edgeInc K0 s(a, p) = 1 := by
    have h : incFaces K0 s(a, p) = {{a, p, b}} := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hgK, hall⟩
        · rfl
        · exfalso; exact hpV (K.faces_sub g hgK (hall p (Sym2.mem_mk_right a p)))
      · rintro rfl; exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
    unfold edgeInc; rw [h, Finset.card_singleton]
  have hinc_pb : edgeInc K0 s(p, b) = 1 := by
    have h : incFaces K0 s(p, b) = {{a, p, b}} := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hgK, hall⟩
        · rfl
        · exfalso; exact hpV (K.faces_sub g hgK (hall p (Sym2.mem_mk_left p b)))
      · rintro rfl; exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
    unfold edgeInc; rw [h, Finset.card_singleton]
  have hinc_ab : edgeInc K0 s(a, b) = 2 := by
    have h : incFaces K0 s(a, b) = insert {a, p, b} (incFaces K.toPlanarComplex s(a, b)) := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hgK, hall⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hgK, hall⟩]
      · rintro (rfl | ⟨hgK, hall⟩)
        · exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
        · exact ⟨Or.inr hgK, hall⟩
    have hnot : ({a, p, b} : Finset Pt) ∉ incFaces K.toPlanarComplex s(a, b) := fun h =>
      hf_not_K (Finset.mem_filter.mp h).1
    unfold edgeInc at hinc1 ⊢; rw [h, Finset.card_insert_of_notMem hnot, hinc1]
  have hinc_other : ∀ e' ∈ K.edges, e' ≠ s(a, b) → edgeInc K0 e' = edgeInc K.toPlanarComplex e' := by
    intro e' he' hne
    have h : incFaces K0 e' = incFaces K.toPlanarComplex e' := by
      ext g; simp only [incFaces, hK0_faces, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hgK, hall⟩
        · exfalso
          induction e' using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := fun h => K.edges_nodiag s(u, v) he' (by subst h; rfl)
            have hup : u ≠ p := fun h => hpV (h ▸ K.edges_sub _ he' u (Sym2.mem_mk_left u v))
            have hvp : v ≠ p := fun h => hpV (h ▸ K.edges_sub _ he' v (Sym2.mem_mk_right u v))
            have hu := hall u (Sym2.mem_mk_left u v)
            have hv := hall v (Sym2.mem_mk_right u v)
            simp only [Finset.mem_insert, Finset.mem_singleton, hup, hvp, false_or] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact huv rfl
            · exact hne rfl
            · exact hne Sym2.eq_swap
            · exact huv rfl
        · exact ⟨hgK, hall⟩
      · rintro ⟨hgK, hall⟩; exact ⟨Or.inr hgK, hall⟩
    unfold edgeInc; rw [h]
  have hinc : ∀ e' ∈ K0.edges, edgeInc K0 e' = 1 ∨ edgeInc K0 e' = 2 := by
    intro e' he'
    rw [hK0_edges] at he'
    rcases Finset.mem_insert.mp he' with rfl | h1; · exact Or.inl hinc_ap
    rcases Finset.mem_insert.mp h1 with rfl | h2; · exact Or.inl hinc_pb
    by_cases h : e' = s(a, b)
    · subst h; exact Or.inr hinc_ab
    · rw [hinc_other e' h2 h]; exact K.inc_one_or_two e' h2
  have hbdry : K0.edges.filter (fun e' => edgeInc K0 e' = 1) =
      insert s(a, p) (insert s(p, b) (K.bdryEdges.erase s(a, b))) := by
    ext e'; simp only [DiskTri.bdryEdges, hK0_edges, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | rfl | heK, h1⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have hne : e' ≠ s(a, b) := fun h => by subst h; omega
        exact Or.inr (Or.inr ⟨hne, heK, by rwa [← hinc_other e' heK hne]⟩)
    · rintro (rfl | rfl | ⟨hne, heK, h1⟩)
      · exact ⟨Or.inl rfl, hinc_ap⟩
      · exact ⟨Or.inr (Or.inl rfl), hinc_pb⟩
      · exact ⟨Or.inr (Or.inr heK), by rwa [hinc_other e' heK hne]⟩
  have hne_ap_pb : s(a, p) ≠ s(p, b) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hap h; exact hab h]
  have hap_not_bd : s(a, p) ∉ K.bdryEdges.erase s(a, b) := fun h =>
    hpV (K.edges_sub _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1 p (Sym2.mem_mk_right a p))
  have hpb_not_bd : s(p, b) ∉ K.bdryEdges.erase s(a, b) := fun h =>
    hpV (K.edges_sub _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1 p (Sym2.mem_mk_left p b))
  have hbdry_card : (K0.edges.filter (fun e' => edgeInc K0 e' = 1)).card = K.bdryEdges.card + 1 := by
    rw [hbdry, Finset.card_insert_of_notMem (by simp [hne_ap_pb, hap_not_bd]),
        Finset.card_insert_of_notMem hpb_not_bd]
    have h := Finset.card_erase_add_one hab_bd; omega
  have hF_card : K0.faces.card = K.faces.card + 1 := by
    rw [hK0_faces]; exact Finset.card_insert_of_notMem hf_not_K
  have heuler : (K0.faces.card : ℝ) + ((K0.edges.filter (fun e' => edgeInc K0 e' = 1)).card : ℝ) =
      2 * ((insert p V).card : ℝ) - 2 := by
    rw [hF_card, hbdry_card, Finset.card_insert_of_notMem hpV]
    have heu := K.euler; unfold DiskTri.bdryEdges at hbdry_card ⊢; push_cast; linarith
  have hcov : ∀ x : Pt, x ∈ K.region ∪ closedTri ({a, p, b} : Finset Pt) ↔ ∃ g ∈ K0.faces, x ∈ closedTri g := by
    intro x; simp only [Set.mem_union, K.covers x, hK0_faces]
    constructor
    · rintro (⟨g, hg, hgx⟩ | hx)
      · exact ⟨g, Finset.mem_insert_of_mem hg, hgx⟩
      · exact ⟨{a, p, b}, Finset.mem_insert_self _ _, hx⟩
    · rintro ⟨g, hg, hgx⟩
      rcases Finset.mem_insert.mp hg with rfl | hgK
      · exact Or.inr hgx
      · exact Or.inl ⟨g, hgK, hgx⟩
  let K' : DiskTri (insert p V) := ⟨K0, K.region ∪ closedTri {a, p, b}, hcov, hinc, heuler⟩
  refine ⟨K', rfl, ?_, hbdry, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvV
    · exact Or.inr (subset_convexHull ℝ _ (by simp))
    · exact Or.inl (hVreg v hvV)
  · unfold DiskTri.totalNormArea
    change ∑ g ∈ K0.faces, faceNormArea g = _
    rw [hK0_faces, Finset.sum_insert hf_not_K, faceNormArea_triple' hap hab hbp.symm]; ring
  · unfold DiskTri.totalPerim
    change ∑ e' ∈ K0.edges.filter (fun e' => edgeInc K0 e' = 1), edgeLen e' = _
    rw [hbdry, Finset.sum_insert (by simp [hne_ap_pb, hap_not_bd]),
        Finset.sum_insert hpb_not_bd]
    have hsum := Finset.add_sum_erase K.bdryEdges edgeLen hab_bd
    have h1 : edgeLen s(a, b) = dist a b := rfl
    have h2 : edgeLen s(a, p) = dist a p := rfl
    have h3 : edgeLen s(p, b) = dist p b := rfl
    linarith

end Conjectures.ArxivProblems.TriangularMinusOneAux
