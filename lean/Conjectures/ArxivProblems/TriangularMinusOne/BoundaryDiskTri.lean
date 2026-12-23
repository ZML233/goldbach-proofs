import Conjectures.ArxivProblems.TriangularMinusOne.BoundaryDiskChains

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.1 (triangle side chains and Lemma 2.4 `counts`) of the Erdős–Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1):
- Modular triangle 3-side chain polygon (`triSideChain`, `triPoly`), star-shapedness,
  enclosure, area/perimeter/height bounds (`triPoly_area_perim`).
- Lemma 2.4 (`lemma_counts`): each side list has `k` or `k + 1` points, and at most one
  side list has `k` points.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Small arithmetic & `Fin` helpers -/

lemma mul_add_div_right (r j k : ℕ) (hk : 0 < k) (hj : j < k) :
    (r * k + j) / k = r := by
  rw [mul_comm r k, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, add_zero]

lemma mul_add_mod_right (r j k : ℕ) (hj : j < k) :
    (r * k + j) % k = j := by
  rw [mul_comm r k, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

lemma sum_fin_add3 {n0 n1 n2 : ℕ} (f : Fin (n0 + n1 + n2) → ℝ) :
    ∑ i : Fin (n0 + n1 + n2), f i =
      (∑ j : Fin n0, f ⟨j.val, by omega⟩) +
      (∑ j : Fin n1, f ⟨n0 + j.val, by omega⟩) +
      (∑ j : Fin n2, f ⟨n0 + n1 + j.val, by omega⟩) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  rfl

lemma sum_fin_four_mul {k : ℕ} (f : Fin (4 * k) → ℝ) :
    ∑ i : Fin (4 * k), f i =
      ∑ r : Fin 4, ∑ j : Fin k, f ⟨r.val * k + j.val, by
        have := r.isLt; have := j.isLt; nlinarith⟩ := by
  let e : Fin (4 * k) ≃ Fin 4 × Fin k := {
    toFun := fun i =>
      if hk0 : k = 0 then absurd i.isLt (by omega)
      else (⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩,
            ⟨i.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩)
    invFun := fun p => ⟨p.1.val * k + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
    left_inv := fun i => by
      by_cases hk0 : k = 0
      · exact absurd i.isLt (by omega)
      · simp only [hk0, ↓reduceDIte]; apply Fin.ext
        have := Nat.div_add_mod i.val k; linarith
    right_inv := fun ⟨r, j⟩ => by
      have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hk0 : k ≠ 0 := ne_of_gt hkpos
      simp only [hk0, ↓reduceDIte]
      exact Prod.ext (Fin.ext (mul_add_div_right r.val j.val k hkpos j.isLt))
        (Fin.ext (mul_add_mod_right r.val j.val k j.isLt))
  }
  rw [Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun i => by simp [e.symm_apply_apply]),
      Fintype.sum_prod_type]
  rfl

/-! ### `stdTri ℓ` side frames and corner geometry -/

/-- The 3 CCW corners of `stdTri ℓ`: `0 ↦ stdV0 ℓ`, `1 ↦ stdV1 ℓ`, `2 ↦ stdV2 ℓ`. -/
noncomputable def triCorner (ℓ : ℝ) (r : Fin 3) : Pt :=
  match r.val with
  | 0 => stdV0 ℓ
  | 1 => stdV1 ℓ
  | _ => stdV2 ℓ

@[simp] lemma triCorner_zero (ℓ : ℝ) : triCorner ℓ 0 = stdV0 ℓ := rfl
@[simp] lemma triCorner_one (ℓ : ℝ) : triCorner ℓ 1 = stdV1 ℓ := rfl
@[simp] lemma triCorner_two (ℓ : ℝ) : triCorner ℓ 2 = stdV2 ℓ := rfl
@[simp] lemma triCorner_mk0 (ℓ : ℝ) (h : 0 < 3) : triCorner ℓ ⟨0, h⟩ = stdV0 ℓ := rfl
@[simp] lemma triCorner_mk1 (ℓ : ℝ) (h : 1 < 3) : triCorner ℓ ⟨1, h⟩ = stdV1 ℓ := rfl
@[simp] lemma triCorner_mk2 (ℓ : ℝ) (h : 2 < 3) : triCorner ℓ ⟨2, h⟩ = stdV2 ℓ := rfl

/-- Cyclic successor in `Fin 3`. -/
def triNext (r : Fin 3) : Fin 3 := ⟨(r.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

@[simp] lemma triNext_zero : triNext 0 = 1 := rfl
@[simp] lemma triNext_one : triNext 1 = 2 := rfl
@[simp] lemma triNext_two : triNext 2 = 0 := rfl
@[simp] lemma triNext_mk0 (h : 0 < 3) : triNext ⟨0, h⟩ = 1 := Fin.ext (by simp [triNext])
@[simp] lemma triNext_mk1 (h : 1 < 3) : triNext ⟨1, h⟩ = 2 := Fin.ext (by simp [triNext])
@[simp] lemma triNext_mk2 (h : 2 < 3) : triNext ⟨2, h⟩ = 0 := Fin.ext (by simp [triNext])

/-- Rotation aligning side `r` of `stdTri ℓ` onto side `0` (`(0,0) → (ℓ,0)`). -/
noncomputable def triAlign (ℓ : ℝ) (r : Fin 3) (p : Pt) : Pt :=
  match r.val with
  | 0 => p
  | 1 => rot120Tri ℓ (rot120Tri ℓ p)
  | _ => rot120Tri ℓ p

lemma triCorner_distSq (ℓ : ℝ) (r : Fin 3) :
    distSq (triCorner ℓ r) (triCorner ℓ (triNext r)) = ℓ ^ 2 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases r <;> dsimp only
  · simp only [distSq, triNext_mk0, triCorner_mk0, triCorner_one, stdV0, stdV1, mkPt_zero, mkPt_one]; ring
  · simp only [distSq, triNext_mk1, triCorner_mk1, triCorner_two, stdV1, stdV2, mkPt_zero, mkPt_one]; ring_nf; simp only [h3]; ring
  · simp only [distSq, triNext_mk2, triCorner_mk2, triCorner_zero, stdV2, stdV0, mkPt_zero, mkPt_one]; ring_nf; simp only [h3]; ring

lemma toHoriz_triCorner_eq_triAlign {ℓ : ℝ} (hℓ : 0 < ℓ) (r : Fin 3) (p : Pt) :
    toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ p = triAlign ℓ r p := by
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases r <;> dsimp only
  · apply pt_ext <;>
      (simp only [toHoriz, triNext_mk0, triCorner_mk0, triCorner_one, triAlign, stdV0, stdV1, mkPt_zero, mkPt_one];
       field_simp [hℓne]; ring)
  · apply pt_ext <;>
      (simp only [toHoriz, triNext_mk1, triCorner_mk1, triCorner_two, triAlign, rot120Tri, stdV1, stdV2, mkPt_zero, mkPt_one];
       field_simp [hℓne]; ring_nf; simp only [h3]; ring)
  · apply pt_ext
    · simp only [toHoriz, triNext_mk2, triCorner_mk2, triCorner_zero, triAlign, rot120Tri, stdV2, stdV0, mkPt_zero, mkPt_one]
      field_simp [hℓne]; ring_nf; simp only [h3]; ring
    · simp only [toHoriz, triNext_mk2, triCorner_mk2, triCorner_zero, triAlign, rot120Tri, stdV2, stdV0, mkPt_zero, mkPt_one]
      field_simp [hℓne]; ring

lemma triAlign_mem_stdTri {ℓ : ℝ} (r : Fin 3) {p : Pt} (hp : p ∈ stdTri ℓ) :
    triAlign ℓ r p ∈ stdTri ℓ := by
  fin_cases r <;> dsimp only
  · exact hp
  · exact rot120Tri_mem_stdTri (rot120Tri_mem_stdTri hp)
  · exact rot120Tri_mem_stdTri hp

lemma triAlign_center (ℓ : ℝ) (r : Fin 3) :
    triAlign ℓ r (triCenter ℓ) = triCenter ℓ := by
  fin_cases r <;> dsimp only
  · rfl
  · simp only [triAlign, rot120Tri_center]
  · simp only [triAlign, rot120Tri_center]

lemma triAlign_dist (ℓ : ℝ) (r : Fin 3) (p q : Pt) :
    dist (triAlign ℓ r p) (triAlign ℓ r q) = dist p q := by
  fin_cases r <;> dsimp only
  · rfl
  · simp only [triAlign, rot120Tri_dist]
  · simp only [triAlign, rot120Tri_dist]

lemma triAlign_inj (ℓ : ℝ) (r : Fin 3) : Function.Injective (triAlign ℓ r) := by
  fin_cases r <;> dsimp only
  · exact Function.injective_id
  · exact (rot120Tri_inj ℓ).comp (rot120Tri_inj ℓ)
  · exact rot120Tri_inj ℓ

lemma mem_stdTri_x_bounds {ℓ : ℝ} {p : Pt} (hp : p ∈ stdTri ℓ) :
    0 ≤ p 1 ∧ 0 ≤ p 0 ∧ (p 0 = 0 → p = mkPt 0 0) ∧ p 0 ≤ ℓ ∧ (p 0 = ℓ → p = mkPt ℓ 0) := by
  rcases hp with ⟨h1, h2, h3⟩
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨h1, by nlinarith, fun hx => pt_ext (by simp [hx]) (by simp; nlinarith),
    by nlinarith, fun hx => pt_ext (by simp [hx]) (by simp; nlinarith)⟩

lemma triCorner_sector_props {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ r : Fin 3, 0 < cross2 (triCenter ℓ) (triCorner ℓ r) (triCorner ℓ (triNext r))) ∧
    (∀ p : Pt, ∃ r : Fin 3,
      0 ≤ cross2 (triCenter ℓ) (triCorner ℓ r) p ∧
      0 ≤ cross2 (triCenter ℓ) p (triCorner ℓ (triNext r))) ∧
    (∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → ∀ p : Pt, p ≠ triCenter ℓ →
      0 ≤ cross2 (triCenter ℓ) (triCorner ℓ r₁) p →
      0 ≤ cross2 (triCenter ℓ) p (triCorner ℓ (triNext r₁)) →
      0 ≤ cross2 (triCenter ℓ) (triCorner ℓ r₂) p →
      0 ≤ cross2 (triCenter ℓ) p (triCorner ℓ (triNext r₂)) →
      (r₂.val = (r₁.val + 1) % 3 ∧ cross2 (triCenter ℓ) (triCorner ℓ r₂) p = 0) ∨
      (r₁.val = (r₂.val + 1) % 3 ∧ cross2 (triCenter ℓ) (triCorner ℓ r₁) p = 0)) ∧
    (∑ r : Fin 3, cross2 (triCenter ℓ) (triCorner ℓ r) (triCorner ℓ (triNext r)) =
      ℓ ^ 2 * Real.sqrt 3 / 2) := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcr_each : ∀ r : Fin 3,
      cross2 (triCenter ℓ) (triCorner ℓ r) (triCorner ℓ (triNext r)) = ℓ ^ 2 * Real.sqrt 3 / 6 := by
    intro r
    rw [← toHoriz_cross2 hℓ (triCorner_distSq ℓ r), toHoriz_triCorner_eq_triAlign hℓ,
        triAlign_center, toHoriz_U, toHoriz_V hℓ (triCorner_distSq ℓ r)]
    unfold cross2 triCenter; simp only [mkPt_zero, mkPt_one]
    field_simp [ne_of_gt hsq3]; ring_nf; simp only [h3]; ring
  have hsum0 : ∀ p : Pt,
      cross2 (triCenter ℓ) (triCorner ℓ 0) p +
      cross2 (triCenter ℓ) (triCorner ℓ 1) p +
      cross2 (triCenter ℓ) (triCorner ℓ 2) p = 0 := by
    intro p
    unfold cross2 triCenter
    simp only [triCorner_zero, triCorner_one, triCorner_two, stdV0, stdV1, stdV2, mkPt_zero, mkPt_one]
    field_simp [ne_of_gt hsq3]; ring_nf; simp only [h3]; ring
  have hanti : ∀ (a b c : Pt), cross2 a b c = -cross2 a c b := fun a b c => by unfold cross2; ring
  refine ⟨fun r => by rw [hcr_each r]; positivity, ?_, ?_, ?_⟩
  · intro p
    set c0 := cross2 (triCenter ℓ) (triCorner ℓ 0) p
    set c1 := cross2 (triCenter ℓ) (triCorner ℓ 1) p
    set c2 := cross2 (triCenter ℓ) (triCorner ℓ 2) p
    have hs := hsum0 p
    by_cases h0 : 0 ≤ c0 ∧ c1 ≤ 0
    · exact ⟨0, h0.1, by change 0 ≤ cross2 (triCenter ℓ) p (triCorner ℓ 1); rw [hanti]; linarith [h0.2]⟩
    · by_cases h1 : 0 ≤ c1 ∧ c2 ≤ 0
      · exact ⟨1, h1.1, by change 0 ≤ cross2 (triCenter ℓ) p (triCorner ℓ 2); rw [hanti]; linarith [h1.2]⟩
      · refine ⟨2, ?_, ?_⟩
        · by_contra hneg; push Not at hneg
          rcases le_total 0 c0 with hc0 | hc0
          · have hc1 : 0 < c1 := by by_contra h; exact h0 ⟨hc0, le_of_not_gt h⟩
            exact h1 ⟨le_of_lt hc1, le_of_lt hneg⟩
          · have hc1 : 0 < c1 := by linarith
            exact h1 ⟨le_of_lt hc1, le_of_lt hneg⟩
        · change 0 ≤ cross2 (triCenter ℓ) p (triCorner ℓ 0)
          have : c0 ≤ 0 := by
            by_contra hpos; push Not at hpos
            have hc1 : 0 < c1 := by by_contra h; exact h0 ⟨le_of_lt hpos, le_of_not_gt h⟩
            have hc2 : 0 < c2 := by by_contra h; exact h1 ⟨le_of_lt hc1, le_of_not_gt h⟩
            linarith
          rw [hanti]; linarith
  · intro r₁ r₂ hne p _ ha1 ha2 hb1 hb2
    by_cases h12 : r₂.val = (r₁.val + 1) % 3
    · left; refine ⟨h12, ?_⟩
      have heq : triNext r₁ = r₂ := Fin.ext h12.symm
      rw [heq, hanti] at ha2; linarith
    · right
      have h21 : r₁.val = (r₂.val + 1) % 3 := by
        have := r₁.isLt; have := r₂.isLt; have : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h); omega
      refine ⟨h21, ?_⟩
      have heq : triNext r₂ = r₁ := Fin.ext h21.symm
      rw [heq, hanti] at hb2; linarith
  · rw [Fin.sum_univ_three, hcr_each 0, hcr_each 1, hcr_each 2]; ring

/-! ### Triangle 3-side chain polygon (`triPoly`) and Lemma 2.4 (`counts`) -/

/-- Side `r` chain of `P ⊆ stdTri ℓ` (from `triCorner ℓ r` to `triCorner ℓ (triNext r)`). -/
noncomputable def triSideChain (ℓ : ℝ) (P : Finset Pt) (r : Fin 3) : List Pt :=
  (botChain (P.image (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ))).map
    (fromHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ)

lemma triSideChain_length (ℓ : ℝ) (P : Finset Pt) (r : Fin 3) :
    (triSideChain ℓ P r).length =
      (botChain (P.image (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ))).length :=
  List.length_map _

lemma triSideChain_getElem (ℓ : ℝ) (P : Finset Pt) (r : Fin 3) (j : ℕ)
    (hj : j < (triSideChain ℓ P r).length) :
    (triSideChain ℓ P r)[j]'hj =
      fromHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ
        ((botChain (P.image (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ)))[j]'(by
          rwa [← triSideChain_length])) :=
  List.getElem_map _

/-- Side list count `C_r = (triSideChain ℓ P r).length`. -/
noncomputable def triSideCount (ℓ : ℝ) (P : Finset Pt) (r : Fin 3) : ℕ :=
  (triSideChain ℓ P r).length

lemma triSideCount_eq_card {ℓ : ℝ} (hℓ : 0 < ℓ) (P : Finset Pt) (r : Fin 3) :
    triSideCount ℓ P r =
      (P.filter (fun p => (triAlign ℓ r p) 1 < 1 / 2)).card := by
  unfold triSideCount
  rw [triSideChain_length, botChain_length]
  have hf : ∀ p : Pt, toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ p = triAlign ℓ r p :=
    toHoriz_triCorner_eq_triAlign hℓ r
  have himg : (P.image (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ)).filter (fun q => q 1 < 1 / 2) =
      (P.filter (fun p => (triAlign ℓ r p) 1 < 1 / 2)).image (triAlign ℓ r) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩; exact ⟨p, ⟨hp, by rwa [← hf p]⟩, (hf p).symm⟩
    · rintro ⟨p, ⟨hp, hpy⟩, rfl⟩; exact ⟨⟨p, hp, hf p⟩, hpy⟩
  rw [himg, Finset.card_image_of_injective _ (triAlign_inj ℓ r)]

/-- Cyclic concatenation of the 3 side chains of `P ⊆ stdTri ℓ`. -/
noncomputable def triPoly (ℓ : ℝ) (P : Finset Pt) : List Pt :=
  let L := triSideChain ℓ P
  let n0 := (L 0).length - 1
  let n1 := (L 1).length - 1
  let n2 := (L 2).length - 1
  (L 0).take n0 ++ (L 1).take n1 ++ (L 2).take n2

lemma triPoly_length (ℓ : ℝ) (P : Finset Pt) :
    (triPoly ℓ P).length =
      ((triSideChain ℓ P 0).length - 1) +
      ((triSideChain ℓ P 1).length - 1) +
      ((triSideChain ℓ P 2).length - 1) := by
  unfold triPoly
  simp only [List.length_append, List.length_take]
  omega

private lemma triPoly_getElem (ℓ : ℝ) (P : Finset Pt) (m : ℕ) (hm : m < (triPoly ℓ P).length) :
    (∀ h0 : m < (triSideChain ℓ P 0).length - 1, (triPoly ℓ P)[m]'hm = (triSideChain ℓ P 0)[m]'(by omega)) ∧
    (∀ h0 : (triSideChain ℓ P 0).length - 1 ≤ m,
      ∀ h1 : m < ((triSideChain ℓ P 0).length - 1) + ((triSideChain ℓ P 1).length - 1),
      (triPoly ℓ P)[m]'hm = (triSideChain ℓ P 1)[m - ((triSideChain ℓ P 0).length - 1)]'(by omega)) ∧
    (∀ h1 : ((triSideChain ℓ P 0).length - 1) + ((triSideChain ℓ P 1).length - 1) ≤ m,
      (triPoly ℓ P)[m]'hm =
        (triSideChain ℓ P 2)[m - ((triSideChain ℓ P 0).length - 1) - ((triSideChain ℓ P 1).length - 1)]'(by
          have := triPoly_length ℓ P; omega)) := by
  have hl0 : ((triSideChain ℓ P 0).take ((triSideChain ℓ P 0).length - 1)).length = (triSideChain ℓ P 0).length - 1 := by
    rw [List.length_take]; omega
  have hl1 : ((triSideChain ℓ P 1).take ((triSideChain ℓ P 1).length - 1)).length = (triSideChain ℓ P 1).length - 1 := by
    rw [List.length_take]; omega
  have hl2 : ((triSideChain ℓ P 2).take ((triSideChain ℓ P 2).length - 1)).length = (triSideChain ℓ P 2).length - 1 := by
    rw [List.length_take]; omega
  have hlen : (triPoly ℓ P).length =
      ((triSideChain ℓ P 0).length - 1) + ((triSideChain ℓ P 1).length - 1) + ((triSideChain ℓ P 2).length - 1) :=
    triPoly_length ℓ P
  have hm' : m < ((triSideChain ℓ P 0).take ((triSideChain ℓ P 0).length - 1) ++
      (triSideChain ℓ P 1).take ((triSideChain ℓ P 1).length - 1) ++
      (triSideChain ℓ P 2).take ((triSideChain ℓ P 2).length - 1)).length := by
    rw [List.length_append, List.length_append, hl0, hl1, hl2]; omega
  refine ⟨fun h0 => ?_, fun h0 h1 => ?_, fun h1 => ?_⟩
  · change ((triSideChain ℓ P 0).take ((triSideChain ℓ P 0).length - 1) ++
        (triSideChain ℓ P 1).take ((triSideChain ℓ P 1).length - 1) ++
        (triSideChain ℓ P 2).take ((triSideChain ℓ P 2).length - 1))[m]'hm' = _
    rw [List.getElem_append_left (by rw [List.length_append, hl0, hl1]; omega),
        List.getElem_append_left (by rw [hl0]; omega), List.getElem_take]
  · change ((triSideChain ℓ P 0).take ((triSideChain ℓ P 0).length - 1) ++
        (triSideChain ℓ P 1).take ((triSideChain ℓ P 1).length - 1) ++
        (triSideChain ℓ P 2).take ((triSideChain ℓ P 2).length - 1))[m]'hm' = _
    rw [List.getElem_append_left (by rw [List.length_append, hl0, hl1]; omega),
        List.getElem_append_right (by rw [hl0]; omega), List.getElem_take]
    exact list_get_eq (by rw [hl0])
  · change ((triSideChain ℓ P 0).take ((triSideChain ℓ P 0).length - 1) ++
        (triSideChain ℓ P 1).take ((triSideChain ℓ P 1).length - 1) ++
        (triSideChain ℓ P 2).take ((triSideChain ℓ P 2).length - 1))[m]'hm' = _
    rw [List.getElem_append_right (by rw [List.length_append, hl0, hl1]; omega), List.getElem_take]
    exact list_get_eq (by rw [List.length_append, hl0, hl1]; omega)

/-- Packaged properties of a single triangle side chain `triSideChain ℓ P r`. -/
lemma triSideChain_length_ge_two {ℓ : ℝ} (hℓ : 0 < ℓ) {P : Finset Pt}
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P) (r : Fin 3) :
    2 ≤ (triSideChain ℓ P r).length := by
  have hC : ∀ s : Fin 3, triCorner ℓ s ∈ P := fun s => by
    fin_cases s
    · simpa using hV0
    · simpa using hV1
    · simpa using hV2
  rw [triSideChain_length]
  exact botChain_length_ge_two hℓ
    (Finset.mem_image.mpr ⟨triCorner ℓ r, hC r, toHoriz_U _ _ _⟩)
    (Finset.mem_image.mpr ⟨triCorner ℓ (triNext r), hC (triNext r), toHoriz_V hℓ (triCorner_distSq ℓ r)⟩)

/-- Basic per-side properties of `triSideChain ℓ P r`. -/
lemma triSideChain_basic {ℓ : ℝ} (hℓ : 2 ≤ ℓ) {P : Finset Pt}
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P) (r : Fin 3) :
    let f := toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ
    let B := botChain (P.image f)
    let L := triSideChain ℓ P r
    L.length = B.length ∧ 2 ≤ L.length ∧
    (∀ (j : ℕ) (hj : j < L.length), f (L[j]'hj) = B[j]'(by rwa [← triSideChain_length])) ∧
    (∀ (j : ℕ) (hj : j < L.length), L[j]'hj ∈ P) ∧
    (L[0]'(by have := triSideChain_length_ge_two (by linarith) hV0 hV1 hV2 r; dsimp only [L]; omega) = triCorner ℓ r) ∧
    (L[L.length - 1]'(by have := triSideChain_length_ge_two (by linarith) hV0 hV1 hV2 r; dsimp only [L]; omega) =
      triCorner ℓ (triNext r)) ∧
    (∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b →
      0 < cross2 (triCenter ℓ) (L[a]'ha) (L[b]'hb)) := by
  dsimp only
  have hℓp : 0 < ℓ := by linarith
  set f := toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ
  set S := P.image f
  set B := botChain S
  set L := triSideChain ℓ P r
  have hS_sub : (S : Set Pt) ⊆ stdTri ℓ := by
    intro q hq; simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rw [show f p = triAlign ℓ r p from toHoriz_triCorner_eq_triAlign hℓp r p]
    exact triAlign_mem_stdTri r (hsub hp)
  have hS_sep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy; simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    rw [toHoriz_dist hℓp (triCorner_distSq ℓ r)]; exact hsep ha hb (fun h => hxy (congrArg f h))
  have hC : ∀ s : Fin 3, triCorner ℓ s ∈ P := fun s => by
    fin_cases s
    · simpa using hV0
    · simpa using hV1
    · simpa using hV2
  have hS0 : mkPt 0 0 ∈ S := Finset.mem_image.mpr ⟨triCorner ℓ r, hC r, toHoriz_U _ _ _⟩
  have hSℓ : mkPt ℓ 0 ∈ S :=
    Finset.mem_image.mpr ⟨triCorner ℓ (triNext r), hC (triNext r), toHoriz_V hℓp (triCorner_distSq ℓ r)⟩
  have hbp := botChain_properties hℓp hS_sep
    (fun p hp => (mem_stdTri_x_bounds (hS_sub hp)).1)
    (fun p hp _ => ⟨(mem_stdTri_x_bounds (hS_sub hp)).2.1, (mem_stdTri_x_bounds (hS_sub hp)).2.2.1⟩)
    (fun p hp _ => ⟨(mem_stdTri_x_bounds (hS_sub hp)).2.2.2.1, (mem_stdTri_x_bounds (hS_sub hp)).2.2.2.2⟩)
    hS0 hSℓ
  have hlen : L.length = B.length := triSideChain_length ℓ P r
  have hlen2 : 2 ≤ L.length := by rw [hlen]; exact hbp.1
  have hfL : ∀ (j : ℕ) (hj : j < L.length), f (L[j]'hj) = B[j]'(by rwa [← triSideChain_length]) := fun j hj => by
    dsimp only [f]; rw [triSideChain_getElem, toHoriz_fromHoriz hℓp (triCorner_distSq ℓ r)]
  refine ⟨hlen, hlen2, hfL, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hmem : B[j]'(by rwa [← triSideChain_length]) ∈ S := ((botChain_mem_iff S _).mp (List.getElem_mem _)).1
    rcases Finset.mem_image.mp hmem with ⟨p, hpP, hfp⟩
    rw [triSideChain_getElem, ← hfp, fromHoriz_toHoriz hℓp (triCorner_distSq ℓ r)]; exact hpP
  · rw [triSideChain_getElem, hbp.2.1, ← toHoriz_U (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ,
        fromHoriz_toHoriz hℓp (triCorner_distSq ℓ r)]
  · rw [triSideChain_getElem,
        show B[L.length - 1]'(by rw [← hlen]; omega) = B[B.length - 1]'(by rw [← hlen]; omega) from
          list_get_eq (by rw [hlen]),
        hbp.2.2.1, ← toHoriz_V hℓp (triCorner_distSq ℓ r), fromHoriz_toHoriz hℓp (triCorner_distSq ℓ r)]
  · intro a b ha hb hab
    rw [← toHoriz_cross2 hℓp (triCorner_distSq ℓ r)]
    change 0 < cross2 (f (triCenter ℓ)) (f (L[a]'ha)) (f (L[b]'hb))
    rw [hfL a ha, hfL b hb, show f (triCenter ℓ) = triCenter ℓ by dsimp only [f]; rw [toHoriz_triCorner_eq_triAlign hℓp, triAlign_center]]
    set Ba := B[a]'(by rw [← hlen]; exact ha); set Bb := B[b]'(by rw [← hlen]; exact hb)
    have hBa := (botChain_mem_iff S Ba).mp (List.getElem_mem _)
    have hBb := (botChain_mem_iff S Bb).mp (List.getElem_mem _)
    have hpw := List.pairwise_iff_getElem.mp (botChain_pairwise_lt hS_sep (fun p hp => (mem_stdTri_x_bounds (hS_sub hp)).1))
    have hlt := hpw a b (by rw [← hlen]; exact ha) (by rw [← hlen]; exact hb) hab
    have hne : Ba ≠ Bb := fun h => by change Ba 0 < Bb 0 at hlt; rw [h] at hlt; linarith
    exact botLink_cross2_pos hℓ le_rfl (hS_sep hBa.1 hBb.1 hne)
      (mem_stdTri_x_bounds (hS_sub hBa.1)).2.1 (le_of_lt hlt)
      (mem_stdTri_x_bounds (hS_sub hBb.1)).2.2.2.1
      (mem_stdTri_x_bounds (hS_sub hBa.1)).1 hBa.2
      (mem_stdTri_x_bounds (hS_sub hBb.1)).1 hBb.2

/-- Exact edge indexing of `triPoly ℓ P`. -/
lemma triPoly_indexing {ℓ : ℝ} (hℓ : 2 ≤ ℓ) {P : Finset Pt}
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P) :
    let Q := triPoly ℓ P
    let L := triSideChain ℓ P
    let n0 := (L 0).length - 1
    let n1 := (L 1).length - 1
    let n2 := (L 2).length - 1
    Q.length = n0 + n1 + n2 ∧
    (∀ (i : Fin Q.length),
      (∀ h0 : i.val < n0,
        Q[i] = (L 0)[i.val]'(by have := triSideChain_length_ge_two (by linarith) hV0 hV1 hV2 0; omega) ∧
        Q[nextFin i] = (L 0)[i.val + 1]'(by have := triSideChain_length_ge_two (by linarith) hV0 hV1 hV2 0; omega)) ∧
      (∀ h0 : n0 ≤ i.val, ∀ h1 : i.val < n0 + n1,
        Q[i] = (L 1)[i.val - n0]'(by have := triSideChain_length_ge_two (by linarith) hV0 hV1 hV2 1; omega) ∧
        Q[nextFin i] = (L 1)[i.val - n0 + 1]'(by have := triSideChain_length_ge_two (by linarith) hV0 hV1 hV2 1; omega)) ∧
      (∀ h1 : n0 + n1 ≤ i.val,
        Q[i] = (L 2)[i.val - n0 - n1]'(by have := triPoly_length ℓ P; have := i.isLt; dsimp only [Q, L, n0, n1, n2] at *; omega) ∧
        Q[nextFin i] = (L 2)[i.val - n0 - n1 + 1]'(by have := triPoly_length ℓ P; have := i.isLt; dsimp only [Q, L, n0, n1, n2] at *; omega))) := by
  dsimp only
  have hb0 := triSideChain_basic hℓ hsep hsub hV0 hV1 hV2 0
  have hb1 := triSideChain_basic hℓ hsep hsub hV0 hV1 hV2 1
  have hb2 := triSideChain_basic hℓ hsep hsub hV0 hV1 hV2 2
  have hl0_ge : 2 ≤ (triSideChain ℓ P 0).length := hb0.2.1
  have hl1_ge : 2 ≤ (triSideChain ℓ P 1).length := hb1.2.1
  have hl2_ge : 2 ≤ (triSideChain ℓ P 2).length := hb2.2.1
  have hQlen : (triPoly ℓ P).length =
      ((triSideChain ℓ P 0).length - 1) + ((triSideChain ℓ P 1).length - 1) + ((triSideChain ℓ P 2).length - 1) :=
    triPoly_length ℓ P
  have hget := triPoly_getElem ℓ P
  refine ⟨hQlen, fun i => ?_⟩
  have hi : i.val < ((triSideChain ℓ P 0).length - 1) + ((triSideChain ℓ P 1).length - 1) + ((triSideChain ℓ P 2).length - 1) := by
    rw [← hQlen]; exact i.isLt
  refine ⟨fun h0 => ⟨(hget i.val i.isLt).1 h0, ?_⟩, fun h0 h1 => ⟨(hget i.val i.isLt).2.1 h0 h1, ?_⟩,
    fun h1 => ⟨(hget i.val i.isLt).2.2 h1, ?_⟩⟩
  · have hmod : (nextFin i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    change (triPoly ℓ P)[(nextFin i).val]'(nextFin i).isLt = _
    by_cases h0' : i.val + 1 < (triSideChain ℓ P 0).length - 1
    · rw [(hget _ _).1 (by omega)]; exact list_get_eq hmod
    · rw [(hget _ _).2.1 (by omega) (by omega),
          show (triSideChain ℓ P 1)[(nextFin i).val - ((triSideChain ℓ P 0).length - 1)]'(by omega) =
            (triSideChain ℓ P 1)[0]'(by omega) from list_get_eq (by omega),
          hb1.2.2.2.2.1,
          show (triSideChain ℓ P 0)[i.val + 1]'(by omega) =
            (triSideChain ℓ P 0)[(triSideChain ℓ P 0).length - 1]'(by omega) from list_get_eq (by omega),
          hb0.2.2.2.2.2.1]; rfl
  · have hmod : (nextFin i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    change (triPoly ℓ P)[(nextFin i).val]'(nextFin i).isLt = _
    by_cases h1' : i.val + 1 < ((triSideChain ℓ P 0).length - 1) + ((triSideChain ℓ P 1).length - 1)
    · rw [(hget _ _).2.1 (by omega) (by omega)]; exact list_get_eq (by omega)
    · rw [(hget _ _).2.2 (by omega),
          show (triSideChain ℓ P 2)[(nextFin i).val - ((triSideChain ℓ P 0).length - 1) - ((triSideChain ℓ P 1).length - 1)]'(by omega) =
            (triSideChain ℓ P 2)[0]'(by omega) from list_get_eq (by omega),
          hb2.2.2.2.2.1,
          show (triSideChain ℓ P 1)[i.val - ((triSideChain ℓ P 0).length - 1) + 1]'(by omega) =
            (triSideChain ℓ P 1)[(triSideChain ℓ P 1).length - 1]'(by omega) from list_get_eq (by omega),
          hb1.2.2.2.2.2.1]; rfl
  · change (triPoly ℓ P)[(nextFin i).val]'(nextFin i).isLt = _
    by_cases h2' : i.val + 1 < ((triSideChain ℓ P 0).length - 1) + ((triSideChain ℓ P 1).length - 1) + ((triSideChain ℓ P 2).length - 1)
    · have hmod : (nextFin i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [(hget _ _).2.2 (by omega)]; exact list_get_eq (by omega)
    · have hmod : (nextFin i).val = 0 := by
        dsimp only [nextFin]; rw [show i.val + 1 = (triPoly ℓ P).length by omega, Nat.mod_self]
      rw [(hget _ _).1 (by omega),
          show (triSideChain ℓ P 0)[(nextFin i).val]'(by omega) = (triSideChain ℓ P 0)[0]'(by omega) from list_get_eq hmod,
          hb0.2.2.2.2.1,
          show (triSideChain ℓ P 2)[i.val - ((triSideChain ℓ P 0).length - 1) - ((triSideChain ℓ P 1).length - 1) + 1]'(by omega) =
            (triSideChain ℓ P 2)[(triSideChain ℓ P 2).length - 1]'(by omega) from list_get_eq (by omega),
          hb2.2.2.2.2.2.1]; rfl

set_option maxHeartbeats 600000 in
/-- `triPoly ℓ P` is strictly star-shaped about `triCenter ℓ` and encloses all of `P`. -/
lemma triPoly_starPoly {ℓ : ℝ} (hℓ : 2 ≤ ℓ) {P : Finset Pt}
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P) :
    let Q := triPoly ℓ P
    Q.toFinset ⊆ P ∧
    StarPoly (triCenter ℓ) Q ∧
    (∀ p ∈ P, p ∈ starRegion (triCenter ℓ) Q) ∧
    (∀ p ∈ P \ Q.toFinset, ∀ e ∈ polyEdgeSet Q, p ∉ edgeInt e) := by
  dsimp only
  have hℓp : 0 < ℓ := by linarith
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set M := triCenter ℓ
  set L := triSideChain ℓ P
  set n0 := (L 0).length - 1; set n1 := (L 1).length - 1; set n2 := (L 2).length - 1
  set Q := triPoly ℓ P
  have hb := fun r => triSideChain_basic hℓ hsep hsub hV0 hV1 hV2 r
  have hb_len : ∀ r : Fin 3, (L r).length = (botChain (P.image (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ))).length :=
    fun r => (hb r).1
  have hb_ge2 : ∀ r : Fin 3, 2 ≤ (L r).length := fun r => (hb r).2.1
  have hb_fL : ∀ (r : Fin 3) (j : ℕ) (hj : j < (L r).length),
      toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ ((L r)[j]'hj) =
        (botChain (P.image (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ)))[j]'(by rw [← hb_len r]; exact hj) :=
    fun r => (hb r).2.2.1
  have hb_mem : ∀ (r : Fin 3) (j : ℕ) (hj : j < (L r).length), (L r)[j]'hj ∈ P := fun r => (hb r).2.2.2.1
  have hb_first : ∀ r : Fin 3, (L r)[0]'(by have := hb_ge2 r; omega) = triCorner ℓ r := fun r => (hb r).2.2.2.2.1
  have hb_last : ∀ r : Fin 3, (L r)[(L r).length - 1]'(by have := hb_ge2 r; omega) = triCorner ℓ (triNext r) :=
    fun r => (hb r).2.2.2.2.2.1
  have hb_cross : ∀ (r : Fin 3) (a b : ℕ) (ha : a < (L r).length) (hb' : b < (L r).length),
      a < b → 0 < cross2 M ((L r)[a]'ha) ((L r)[b]'hb') := fun r => (hb r).2.2.2.2.2.2
  have hl0_ge : 2 ≤ (L 0).length := hb_ge2 0
  have hl1_ge : 2 ≤ (L 1).length := hb_ge2 1
  have hl2_ge : 2 ≤ (L 2).length := hb_ge2 2
  have hn0 : 1 ≤ n0 := by omega
  have hn1 : 1 ≤ n1 := by omega
  have hn2 : 1 ≤ n2 := by omega
  have hQlen : Q.length = n0 + n1 + n2 := triPoly_length ℓ P
  have hQ_edge : ∀ (i : Fin Q.length),
      (∀ h0 : i.val < n0, Q[i] = (L 0)[i.val]'(by omega) ∧ Q[nextFin i] = (L 0)[i.val + 1]'(by omega)) ∧
      (∀ h0 : n0 ≤ i.val, ∀ h1 : i.val < n0 + n1, Q[i] = (L 1)[i.val - n0]'(by omega) ∧ Q[nextFin i] = (L 1)[i.val - n0 + 1]'(by omega)) ∧
      (∀ h1 : n0 + n1 ≤ i.val, Q[i] = (L 2)[i.val - n0 - n1]'(by have := i.isLt; omega) ∧ Q[nextFin i] = (L 2)[i.val - n0 - n1 + 1]'(by have := i.isLt; omega)) :=
    (triPoly_indexing hℓ hsep hsub hV0 hV1 hV2).2
  let secOf : Fin Q.length → ℕ := fun i => if i.val < n0 then 0 else if i.val < n0 + n1 then 1 else 2
  have hsec_lt : ∀ i, secOf i < 3 := fun i => by dsimp only [secOf]; split_ifs <;> omega
  have ⟨hC_ccw, hC_cover, hC_disj, _⟩ := triCorner_sector_props hℓp
  have hhelp : ∀ (r : Fin 3) (j : ℕ) (hj : j + 1 < (L r).length),
      0 ≤ cross2 M (triCorner ℓ r) ((L r)[j]'(by omega)) ∧
      0 < cross2 M ((L r)[j]'(by omega)) (triCorner ℓ (triNext r)) ∧
      0 < cross2 M (triCorner ℓ r) ((L r)[j + 1]'hj) ∧
      0 ≤ cross2 M ((L r)[j + 1]'hj) (triCorner ℓ (triNext r)) := by
    intro r j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hj0 : j = 0
      · rw [show (L r)[j]'(by omega) = (L r)[0]'(by omega) from list_get_eq hj0, hb_first r]; unfold cross2; linarith
      · rw [← hb_first r]; exact le_of_lt (hb_cross r 0 j (by omega) (by omega) (by omega))
    · rw [← hb_last r]; exact hb_cross r j ((L r).length - 1) (by omega) (by omega) (by omega)
    · rw [← hb_first r]; exact hb_cross r 0 (j + 1) (by omega) hj (by omega)
    · by_cases hjl : j + 1 = (L r).length - 1
      · rw [show (L r)[j + 1]'hj = (L r)[(L r).length - 1]'(by omega) from list_get_eq hjl, hb_last r]; unfold cross2; linarith
      · rw [← hb_last r]; exact le_of_lt (hb_cross r (j + 1) ((L r).length - 1) hj (by omega) (by omega))
  have hQ_in_sec : ∀ i : Fin Q.length,
      let r : Fin 3 := ⟨secOf i, hsec_lt i⟩
      let r1 : Fin 3 := ⟨(r.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      0 ≤ cross2 M (triCorner ℓ r) Q[i] ∧ 0 < cross2 M Q[i] (triCorner ℓ r1) ∧
      0 < cross2 M (triCorner ℓ r) Q[nextFin i] ∧ 0 ≤ cross2 M Q[nextFin i] (triCorner ℓ r1) := by
    intro i; dsimp only [secOf]; have hge := hQ_edge i
    by_cases h0 : i.val < n0
    · simp only [h0, ↓reduceIte]; rw [(hge.1 h0).1, (hge.1 h0).2]; exact hhelp 0 i.val (by omega)
    · by_cases h1 : i.val < n0 + n1
      · simp only [h0, h1, ↓reduceIte]; rw [(hge.2.1 (by omega) h1).1, (hge.2.1 (by omega) h1).2]
        exact hhelp 1 (i.val - n0) (by omega)
      · simp only [h0, h1, ↓reduceIte]; rw [(hge.2.2 (by omega)).1, (hge.2.2 (by omega)).2]
        exact hhelp 2 (i.val - n0 - n1) (by have := i.isLt; omega)
  have hccw : ∀ i : Fin Q.length, 0 < cross2 M Q[i] Q[nextFin i] := by
    intro i; have hge := hQ_edge i
    by_cases h0 : i.val < n0
    · rw [(hge.1 h0).1, (hge.1 h0).2]; exact hb_cross 0 i.val (i.val + 1) (by omega) (by omega) (by omega)
    · by_cases h1 : i.val < n0 + n1
      · rw [(hge.2.1 (by omega) h1).1, (hge.2.1 (by omega) h1).2]
        exact hb_cross 1 (i.val - n0) (i.val - n0 + 1) (by omega) (by omega) (by omega)
      · rw [(hge.2.2 (by omega)).1, (hge.2.2 (by omega)).2]
        exact hb_cross 2 (i.val - n0 - n1) (i.val - n0 - n1 + 1) (by have := i.isLt; omega) (by have := i.isLt; omega) (by omega)
  have hmono : ∀ i j : Fin Q.length, secOf i = secOf j → i.val < j.val → 0 < cross2 M Q[i] Q[j] := by
    intro i j hsec hij; dsimp only [secOf] at hsec
    have hi := hQ_edge i; have hj := hQ_edge j
    by_cases h0i : i.val < n0
    · have h0j : j.val < n0 := by by_contra h; simp only [h0i, h, ↓reduceIte] at hsec; split_ifs at hsec; all_goals omega
      rw [(hi.1 h0i).1, (hj.1 h0j).1]; exact hb_cross 0 i.val j.val (by omega) (by omega) hij
    · by_cases h1i : i.val < n0 + n1
      · have h0j : ¬(j.val < n0) := by omega
        have h1j : j.val < n0 + n1 := by by_contra h; simp only [h0i, h1i, h0j, h, ↓reduceIte] at hsec; omega
        rw [(hi.2.1 (by omega) h1i).1, (hj.2.1 (by omega) h1j).1]
        exact hb_cross 1 (i.val - n0) (j.val - n0) (by omega) (by omega) (by omega)
      · rw [(hi.2.2 (by omega)).1, (hj.2.2 (by omega)).1]
        exact hb_cross 2 (i.val - n0 - n1) (j.val - n0 - n1) (by have := i.isLt; omega) (by have := j.isLt; omega) (by omega)
  have hnodup : Q.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro i j heq; change Q[i] = Q[j] at heq; by_contra hne
    by_cases hsec : secOf i = secOf j
    · rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hmono i j hsec hlt; rw [heq] at this; unfold cross2 at this; linarith
      · have := hmono j i hsec.symm hgt; rw [heq] at this; unfold cross2 at this; linarith
    · set ri : Fin 3 := ⟨secOf i, hsec_lt i⟩; set rj : Fin 3 := ⟨secOf j, hsec_lt j⟩
      have hQi := hQ_in_sec i; have hQj := hQ_in_sec j
      have hneM : Q[i] ≠ M := fun h => by have := hccw i; rw [h] at this; unfold cross2 at this; linarith
      rw [← heq] at hQj
      rcases hC_disj ri rj (fun h => hsec (congrArg Fin.val h)) Q[i] hneM hQi.1 (le_of_lt hQi.2.1) hQj.1 (le_of_lt hQj.2.1) with ⟨hr, h0⟩ | ⟨hr, h0⟩
      · have hr1 : rj = ⟨(ri.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ := Fin.ext hr
        rw [hr1] at h0; have hq := hQi.2.1; unfold cross2 at h0 hq; linarith
      · have hr1 : ri = ⟨(rj.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ := Fin.ext hr
        rw [hr1] at h0; have hq := hQj.2.1; unfold cross2 at h0 hq; linarith
  have hedge_sec : ∀ i : Fin Q.length,
      (secOf (nextFin i) = secOf i ∧ i.val + 1 = (nextFin i).val) ∨
      (Q[nextFin i] = triCorner ℓ ⟨(secOf i + 1) % 3, Nat.mod_lt _ (by omega)⟩ ∧
        ∀ j : Fin Q.length, secOf j = secOf i → j.val ≤ i.val) := by
    intro i; have hi := i.isLt
    by_cases h0 : i.val < n0
    · have hmod : (nextFin i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases h0' : i.val + 1 < n0
      · left; refine ⟨?_, hmod.symm⟩; dsimp only [secOf]; simp only [h0, hmod, h0', ↓reduceIte]
      · right
        have hsec_i : secOf i = 0 := by dsimp only [secOf]; simp only [h0, ↓reduceIte]
        refine ⟨?_, fun j hj => by
          rw [hsec_i] at hj; dsimp only [secOf] at hj
          by_contra hgt; simp only [show ¬(j.val < n0) by omega, ↓reduceIte] at hj; split_ifs at hj; all_goals omega⟩
        rw [((hQ_edge i).1 h0).2, show (L 0)[i.val + 1]'(by omega) = (L 0)[(L 0).length - 1]'(by omega) from list_get_eq (by omega),
            hb_last 0, hsec_i]; rfl
    · by_cases h1 : i.val < n0 + n1
      · have hmod : (nextFin i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases h1' : i.val + 1 < n0 + n1
        · left; refine ⟨?_, hmod.symm⟩
          dsimp only [secOf]; simp only [h0, h1, hmod, show ¬(i.val + 1 < n0) by omega, h1', ↓reduceIte]
        · right
          have hsec_i : secOf i = 1 := by dsimp only [secOf]; simp only [h0, h1, ↓reduceIte]
          refine ⟨?_, fun j hj => by
            rw [hsec_i] at hj; dsimp only [secOf] at hj
            by_contra hgt; by_cases hj0 : j.val < n0
            · simp only [hj0, ↓reduceIte] at hj; omega
            · simp only [hj0, show ¬(j.val < n0 + n1) by omega, ↓reduceIte] at hj; omega⟩
          rw [((hQ_edge i).2.1 (by omega) h1).2,
              show (L 1)[i.val - n0 + 1]'(by omega) = (L 1)[(L 1).length - 1]'(by omega) from list_get_eq (by omega),
              hb_last 1, hsec_i]; rfl
      · by_cases h2' : i.val + 1 < n0 + n1 + n2
        · have hmod : (nextFin i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          left; refine ⟨?_, hmod.symm⟩
          dsimp only [secOf]; simp only [h0, h1, hmod, show ¬(i.val + 1 < n0) by omega, show ¬(i.val + 1 < n0 + n1) by omega, ↓reduceIte]
        · right
          have hsec_i : secOf i = 2 := by dsimp only [secOf]; simp only [h0, h1, ↓reduceIte]
          refine ⟨?_, fun j _ => by have := j.isLt; omega⟩
          rw [((hQ_edge i).2.2 (by omega)).2,
              show (L 2)[i.val - n0 - n1 + 1]'(by omega) = (L 2)[(L 2).length - 1]'(by omega) from list_get_eq (by omega),
              hb_last 2, hsec_i]; rfl
  have hC_start : ∀ r : Fin 3, ∃ i : Fin Q.length, secOf i = r.val ∧ Q[i] = triCorner ℓ r := by
    intro r; fin_cases r <;> dsimp only
    · refine ⟨⟨0, by omega⟩, by dsimp only [secOf]; simp only [show 0 < n0 by omega, ↓reduceIte], ?_⟩
      rw [((hQ_edge ⟨0, by omega⟩).1 (by dsimp only; omega)).1, hb_first 0]; rfl
    · refine ⟨⟨n0, by omega⟩, by dsimp only [secOf]; simp only [show ¬(n0 < n0) by omega, show n0 < n0 + n1 by omega, ↓reduceIte], ?_⟩
      rw [((hQ_edge ⟨n0, by omega⟩).2.1 le_rfl (by dsimp only; omega)).1,
          show (L 1)[n0 - n0]'(by omega) = (L 1)[0]'(by omega) from list_get_eq (by omega), hb_first 1]; rfl
    · refine ⟨⟨n0 + n1, by omega⟩, by dsimp only [secOf]; simp only [show ¬(n0 + n1 < n0) by omega, show ¬(n0 + n1 < n0 + n1) by omega, ↓reduceIte], ?_⟩
      rw [((hQ_edge ⟨n0 + n1, by omega⟩).2.2 le_rfl).1,
          show (L 2)[n0 + n1 - n0 - n1]'(by omega) = (L 2)[0]'(by omega) from list_get_eq (by omega), hb_first 2]; rfl
  have hstar : StarPoly M Q :=
    starPoly_of_sector_order (by omega) hnodup hccw secOf 3 (by omega) hsec_lt
      (triCorner ℓ) hC_ccw hC_cover hC_disj hQ_in_sec hmono hedge_sec hC_start
  have hQ_sub : Q.toFinset ⊆ P := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    change Q[(⟨i, hi⟩ : Fin Q.length)] ∈ P
    have hge := hQ_edge ⟨i, hi⟩
    by_cases h0 : i < n0
    · rw [(hge.1 h0).1]; exact hb_mem 0 i (by omega)
    · by_cases h1 : i < n0 + n1
      · rw [(hge.2.1 (by dsimp only; omega) h1).1]; exact hb_mem 1 (i - n0) (by omega)
      · rw [(hge.2.2 (by dsimp only; omega)).1]; exact hb_mem 2 (i - n0 - n1) (by omega)
  have hL_in_Q : ∀ (r : Fin 3) (j : ℕ) (hj : j < (L r).length), (L r)[j]'hj ∈ Q.toFinset := by
    intro r j hj; rw [List.mem_toFinset]
    by_cases hlast : j = (L r).length - 1
    · rw [show (L r)[j]'hj = (L r)[(L r).length - 1]'(by have := hb_ge2 r; omega) from list_get_eq hlast, hb_last r]
      obtain ⟨i₀, _, hi₀⟩ := hC_start (triNext r); rw [← hi₀]; exact List.getElem_mem _
    · fin_cases r
      · change j < (L 0).length at hj; change j ≠ (L 0).length - 1 at hlast
        change (L 0)[j]'hj ∈ Q
        rw [← ((hQ_edge ⟨j, by omega⟩).1 (by dsimp only; omega)).1]; exact List.getElem_mem _
      · change j < (L 1).length at hj; change j ≠ (L 1).length - 1 at hlast
        change (L 1)[j]'hj ∈ Q
        have heq := ((hQ_edge ⟨n0 + j, by omega⟩).2.1 (by dsimp only; omega) (by dsimp only; omega)).1
        rw [show (L 1)[n0 + j - n0]'(by omega) = (L 1)[j]'hj from list_get_eq (by omega)] at heq
        rw [← heq]; exact List.getElem_mem _
      · change j < (L 2).length at hj; change j ≠ (L 2).length - 1 at hlast
        change (L 2)[j]'hj ∈ Q
        have heq := ((hQ_edge ⟨n0 + n1 + j, by omega⟩).2.2 (by dsimp only; omega)).1
        rw [show (L 2)[n0 + n1 + j - n0 - n1]'(by omega) = (L 2)[j]'hj from list_get_eq (by omega)] at heq
        rw [← heq]; exact List.getElem_mem _
  have hMy : 1 / 2 < (triCenter ℓ) 1 := by
    unfold triCenter; simp only [mkPt_one]; rw [lt_div_iff₀ (by positivity)]
    nlinarith [h3, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hside_case : ∀ (i : Fin Q.length) (r : Fin 3) (j : ℕ) (hj : j + 1 < (L r).length),
      Q[i] = (L r)[j]'(by omega) → Q[nextFin i] = (L r)[j + 1]'hj →
      ∃ U W : Pt, distSq U W = ℓ ^ 2 ∧
        let fr := toHoriz U W ℓ
        1 / 2 < (fr M) 1 ∧ (fr Q[i]) 1 < 1 / 2 ∧ (fr Q[nextFin i]) 1 < 1 / 2 ∧
        (∀ p ∈ P, (fr p) 1 < 1 / 2 →
          p ∈ Q.toFinset ∧
          ((fr p) 0 < (fr Q[i]) 0 → cross2 M Q[i] p < 0) ∧
          ((fr Q[nextFin i]) 0 < (fr p) 0 → cross2 M p Q[nextFin i] < 0) ∧
          ((fr p) 0 ≤ (fr Q[i]) 0 ∨ (fr Q[nextFin i]) 0 ≤ (fr p) 0) ∧
          ((fr p) 0 = (fr Q[i]) 0 → p = Q[i]) ∧
          ((fr p) 0 = (fr Q[nextFin i]) 0 → p = Q[nextFin i])) := by
    intro i r j hj hQi hQn
    set fr := toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ
    set Sr := P.image fr
    set Br := botChain Sr
    have hfrL : ∀ (m : ℕ) (hm : m < (L r).length), fr ((L r)[m]'hm) = Br[m]'(by rw [← hb_len r]; exact hm) := hb_fL r
    have hSr_sub : (Sr : Set Pt) ⊆ stdTri ℓ := by
      intro q hq; simp only [Sr, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
      rcases hq with ⟨p, hp, rfl⟩; rw [show fr p = triAlign ℓ r p from toHoriz_triCorner_eq_triAlign hℓp r p]
      exact triAlign_mem_stdTri r (hsub hp)
    have hSr_sep : Set.Pairwise (Sr : Set Pt) (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy; simp only [Sr, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb', rfl⟩
      rw [toHoriz_dist hℓp (triCorner_distSq ℓ r)]; exact hsep ha hb' (fun h => hxy (congrArg fr h))
    have hSr_y0 : ∀ q ∈ Sr, 0 ≤ q 1 := fun q hq => (mem_stdTri_x_bounds (hSr_sub hq)).1
    refine ⟨triCorner ℓ r, triCorner ℓ (triNext r), triCorner_distSq ℓ r, ?_, ?_, ?_, ?_⟩
    · rw [toHoriz_triCorner_eq_triAlign hℓp, show M = triCenter ℓ from rfl, triAlign_center]; exact hMy
    · rw [hQi]; change (fr ((L r)[j]'(by omega))) 1 < 1 / 2
      rw [hfrL]; exact ((botChain_mem_iff Sr _).mp (List.getElem_mem _)).2
    · rw [hQn]; change (fr ((L r)[j + 1]'hj)) 1 < 1 / 2
      rw [hfrL]; exact ((botChain_mem_iff Sr _).mp (List.getElem_mem _)).2
    · intro p hpP hpy
      have hfpS : fr p ∈ Sr := Finset.mem_image_of_mem _ hpP
      have hfpB : fr p ∈ Br := (botChain_mem_iff Sr _).mpr ⟨hfpS, hpy⟩
      obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hfpB
      have hml : m < (L r).length := by rw [hb_len r]; exact hm
      have hp_eq_L : p = (L r)[m]'hml := by
        apply toHoriz_inj hℓp (triCorner_distSq ℓ r)
        change fr p = fr ((L r)[m]'hml); rw [hfrL, hmeq]
      have hpw := List.pairwise_iff_getElem.mp (botChain_pairwise_lt hSr_sep hSr_y0)
      refine ⟨by rw [hp_eq_L]; exact hL_in_Q r m hml, ?_, ?_, ?_, ?_, ?_⟩
      · intro hlt; change (fr p) 0 < (fr Q[i]) 0 at hlt; rw [hQi, hfrL, ← hmeq] at hlt
        have hmj : m < j := by
          by_contra hge'; push Not at hge'
          rcases eq_or_lt_of_le hge' with rfl | hjm; linarith; linarith [hpw j m (by rw [← hb_len r]; omega) hm hjm]
        have hc := hb_cross r m j hml (by omega) hmj
        rw [← hp_eq_L, ← hQi] at hc; unfold cross2 at hc ⊢; linarith
      · intro hgt; change (fr Q[nextFin i]) 0 < (fr p) 0 at hgt; rw [hQn, hfrL, ← hmeq] at hgt
        have hjm : j + 1 < m := by
          by_contra hle'; push Not at hle'
          rcases eq_or_lt_of_le hle' with rfl | hmj; linarith; linarith [hpw m (j + 1) hm (by rw [← hb_len r]; exact hj) hmj]
        have hc := hb_cross r (j + 1) m (by omega) hml hjm
        rw [← hp_eq_L, ← hQn] at hc; unfold cross2 at hc ⊢; linarith
      · change (fr p) 0 ≤ (fr Q[i]) 0 ∨ (fr Q[nextFin i]) 0 ≤ (fr p) 0
        rw [hQi, hQn, hfrL, hfrL]
        exact botChain_no_between hSr_sep hSr_y0 (by rw [← hb_len r]; exact hj) hfpS hpy
      · intro hx; change (fr p) 0 = (fr Q[i]) 0 at hx; rw [hQi, hfrL] at hx
        have hfeq := botChain_x_inj hSr_sep hSr_y0 hfpB (List.getElem_mem _) hx
        apply toHoriz_inj hℓp (triCorner_distSq ℓ r)
        change fr p = fr Q[i]; rw [hQi, hfrL]; exact hfeq
      · intro hx; change (fr p) 0 = (fr Q[nextFin i]) 0 at hx; rw [hQn, hfrL] at hx
        have hfeq := botChain_x_inj hSr_sep hSr_y0 hfpB (List.getElem_mem _) hx
        apply toHoriz_inj hℓp (triCorner_distSq ℓ r)
        change fr p = fr Q[nextFin i]; rw [hQn, hfrL]; exact hfeq
  have hreg := mem_starRegion_of_sideChains hℓp hstar (V := P) (by
    intro i; have hge := hQ_edge i
    by_cases h0 : i.val < n0
    · exact hside_case i 0 i.val (by omega) (hge.1 h0).1 (hge.1 h0).2
    · by_cases h1 : i.val < n0 + n1
      · exact hside_case i 1 (i.val - n0) (by omega) (hge.2.1 (by omega) h1).1 (hge.2.1 (by omega) h1).2
      · exact hside_case i 2 (i.val - n0 - n1) (by have := i.isLt; omega) (hge.2.2 (by omega)).1 (hge.2.2 (by omega)).2)
  exact ⟨hQ_sub, hstar, hreg.1, hreg.2⟩

/-- Generic edge-sum splitting of `triPoly ℓ P` into the 3 side chains. -/
private lemma triPoly_sum_edges {ℓ : ℝ} (hℓ : 2 ≤ ℓ) {P : Finset Pt}
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (g : Pt → Pt → ℝ) :
    let Q := triPoly ℓ P
    let L := triSideChain ℓ P
    ∑ i : Fin Q.length, g Q[i] Q[nextFin i] =
      (∑ j : Fin ((L 0).length - 1), g ((L 0)[j.val]'(by omega)) ((L 0)[j.val + 1]'(by omega))) +
      (∑ j : Fin ((L 1).length - 1), g ((L 1)[j.val]'(by omega)) ((L 1)[j.val + 1]'(by omega))) +
      (∑ j : Fin ((L 2).length - 1), g ((L 2)[j.val]'(by omega)) ((L 2)[j.val + 1]'(by omega))) := by
  dsimp only
  set Q := triPoly ℓ P
  set L := triSideChain ℓ P
  set n0 := (L 0).length - 1; set n1 := (L 1).length - 1; set n2 := (L 2).length - 1
  have hl0_ge : 2 ≤ (L 0).length := triSideChain_length_ge_two (by linarith) hV0 hV1 hV2 0
  have hl1_ge : 2 ≤ (L 1).length := triSideChain_length_ge_two (by linarith) hV0 hV1 hV2 1
  have hl2_ge : 2 ≤ (L 2).length := triSideChain_length_ge_two (by linarith) hV0 hV1 hV2 2
  have hQlen : Q.length = n0 + n1 + n2 := triPoly_length ℓ P
  have hQ_edge : ∀ (i : Fin Q.length),
      (∀ h0 : i.val < n0, Q[i] = (L 0)[i.val]'(by omega) ∧ Q[nextFin i] = (L 0)[i.val + 1]'(by omega)) ∧
      (∀ h0 : n0 ≤ i.val, ∀ h1 : i.val < n0 + n1, Q[i] = (L 1)[i.val - n0]'(by omega) ∧ Q[nextFin i] = (L 1)[i.val - n0 + 1]'(by omega)) ∧
      (∀ h1 : n0 + n1 ≤ i.val, Q[i] = (L 2)[i.val - n0 - n1]'(by have := i.isLt; omega) ∧ Q[nextFin i] = (L 2)[i.val - n0 - n1 + 1]'(by have := i.isLt; omega)) :=
    (triPoly_indexing hℓ hsep hsub hV0 hV1 hV2).2
  have heq := Fintype.sum_equiv (finCongr hQlen)
    (fun i : Fin Q.length => g Q[i] Q[nextFin i])
    (fun i : Fin (n0 + n1 + n2) =>
      g Q[(⟨i.val, by omega⟩ : Fin Q.length)] Q[nextFin (⟨i.val, by omega⟩ : Fin Q.length)])
    (fun _ => rfl)
  rw [heq, sum_fin_add3]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun j _ => by
        have h := (hQ_edge ⟨j.val, by omega⟩).1 (by dsimp only; exact j.isLt); rw [h.1, h.2]
    · exact Finset.sum_congr rfl fun j _ => by
        have h := (hQ_edge ⟨n0 + j.val, by omega⟩).2.1 (by dsimp only; omega) (by dsimp only; omega)
        rw [h.1, h.2, show (L 1)[n0 + j.val - n0]'(by omega) = (L 1)[j.val]'(by omega) from list_get_eq (by omega),
            show (L 1)[n0 + j.val - n0 + 1]'(by omega) = (L 1)[j.val + 1]'(by omega) from list_get_eq (by omega)]
  · exact Finset.sum_congr rfl fun j _ => by
      have h := (hQ_edge ⟨n0 + n1 + j.val, by omega⟩).2.2 (by dsimp only; omega)
      rw [h.1, h.2, show (L 2)[n0 + n1 + j.val - n0 - n1]'(by omega) = (L 2)[j.val]'(by omega) from list_get_eq (by omega),
          show (L 2)[n0 + n1 + j.val - n0 - n1 + 1]'(by omega) = (L 2)[j.val + 1]'(by omega) from list_get_eq (by omega)]

set_option maxHeartbeats 600000 in
/-- Area, perimeter, height, and Oler surplus bounds for `triPoly ℓ P`. -/
lemma triPoly_area_perim {ℓ : ℝ} (hℓ : 2 ≤ ℓ) {P : Finset Pt}
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P) :
    let Q := triPoly ℓ P
    let L := triSideChain ℓ P
    ∃ (F H DG : Fin 3 → ℝ),
      (∀ r : Fin 3,
        H r = ∑ j : Fin (L r).length, (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ (L r)[j]) 1 ∧
        0 ≤ H r ∧ (Real.sqrt 3 - 1) * H r ≤ F r ∧ DG r ≤ 2 * (2 - Real.sqrt 3) * H r ∧
        ∑ j : Fin ((L r).length - 1), dist ((L r)[j.val]'(by omega)) ((L r)[j.val + 1]'(by omega)) = ℓ + DG r) ∧
      4 * polySignedArea Q / Real.sqrt 3 = ℓ ^ 2 - (2 * (F 0 + F 1 + F 2) + (DG 0 + DG 1 + DG 2)) ∧
      polyPerim Q = 3 * ℓ + (DG 0 + DG 1 + DG 2) ∧
      2 * (F 0 + F 1 + F 2) ≤ triSurplus ℓ P.card := by
  dsimp only
  have hℓp : 0 < ℓ := by linarith
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set M := triCenter ℓ
  set L := triSideChain ℓ P
  set Q := triPoly ℓ P
  set n0 := (L 0).length - 1; set n1 := (L 1).length - 1; set n2 := (L 2).length - 1
  set f : Fin 3 → Pt → Pt := fun r => toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ
  set B : Fin 3 → List Pt := fun r => botChain (P.image (f r))
  have hb := fun r => triSideChain_basic hℓ hsep hsub hV0 hV1 hV2 r
  have hl0_ge : 2 ≤ (L 0).length := (hb 0).2.1
  have hl1_ge : 2 ≤ (L 1).length := (hb 1).2.1
  have hl2_ge : 2 ≤ (L 2).length := (hb 2).2.1
  have hQlen : Q.length = n0 + n1 + n2 := triPoly_length ℓ P
  have hQ_edge : ∀ (i : Fin Q.length),
      (∀ h0 : i.val < n0, Q[i] = (L 0)[i.val]'(by omega) ∧ Q[nextFin i] = (L 0)[i.val + 1]'(by omega)) ∧
      (∀ h0 : n0 ≤ i.val, ∀ h1 : i.val < n0 + n1, Q[i] = (L 1)[i.val - n0]'(by omega) ∧ Q[nextFin i] = (L 1)[i.val - n0 + 1]'(by omega)) ∧
      (∀ h1 : n0 + n1 ≤ i.val, Q[i] = (L 2)[i.val - n0 - n1]'(by have := i.isLt; omega) ∧ Q[nextFin i] = (L 2)[i.val - n0 - n1 + 1]'(by have := i.isLt; omega)) :=
    (triPoly_indexing hℓ hsep hsub hV0 hV1 hV2).2
  have ⟨hQ_sub, hstar, hVin, _⟩ := triPoly_starPoly hℓ hsep hsub hV0 hV1 hV2
  have hC : ∀ s : Fin 3, triCorner ℓ s ∈ P := fun s => by
    fin_cases s
    · simpa using hV0
    · simpa using hV1
    · simpa using hV2
  have hbp : ∀ r, 2 ≤ (B r).length ∧
      (B r)[0]'(by have h1 : (L r).length = (B r).length := (hb r).1; have h2 : 2 ≤ (L r).length := (hb r).2.1; omega) = mkPt 0 0 ∧
      (B r)[(B r).length - 1]'(by have h1 : (L r).length = (B r).length := (hb r).1; have h2 : 2 ≤ (L r).length := (hb r).2.1; omega) = mkPt ℓ 0 ∧
      (∑ i : Fin ((B r).length - 1), (((B r)[i.val + 1]'(by omega)) 0 - ((B r)[i.val]'(by omega)) 0) = ℓ) ∧
      (∑ i : Fin ((B r).length - 1), (((B r)[i.val]'(by omega)) 1 + ((B r)[i.val + 1]'(by omega)) 1) =
        2 * ∑ i : Fin (B r).length, ((B r)[i] 1)) ∧
      ((Real.sqrt 3 - 1) * (∑ i : Fin (B r).length, ((B r)[i] 1)) ≤
        ∑ i : Fin ((B r).length - 1),
          ((((B r)[i.val + 1]'(by omega)) 0 - ((B r)[i.val]'(by omega)) 0) *
            (((B r)[i.val]'(by omega)) 1 + ((B r)[i.val + 1]'(by omega)) 1) / Real.sqrt 3 -
           (dist ((B r)[i.val]'(by omega)) ((B r)[i.val + 1]'(by omega)) -
            (((B r)[i.val + 1]'(by omega)) 0 - ((B r)[i.val]'(by omega)) 0)) / 2)) ∧
      (∑ i : Fin ((B r).length - 1),
          (dist ((B r)[i.val]'(by omega)) ((B r)[i.val + 1]'(by omega)) -
           (((B r)[i.val + 1]'(by omega)) 0 - ((B r)[i.val]'(by omega)) 0)) ≤
        2 * (2 - Real.sqrt 3) * (∑ i : Fin (B r).length, ((B r)[i] 1))) := by
    intro r
    have hSr_sub : ((P.image (f r) : Finset Pt) : Set Pt) ⊆ stdTri ℓ := by
      intro q hq; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
      rcases hq with ⟨p, hp, rfl⟩; rw [show f r p = triAlign ℓ r p from toHoriz_triCorner_eq_triAlign hℓp r p]
      exact triAlign_mem_stdTri r (hsub hp)
    have hSr_sep : Set.Pairwise ((P.image (f r) : Finset Pt) : Set Pt) (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb', rfl⟩
      rw [toHoriz_dist hℓp (triCorner_distSq ℓ r)]; exact hsep ha hb' (fun h => hxy (congrArg (f r) h))
    exact botChain_properties hℓp hSr_sep
      (fun p hp => (mem_stdTri_x_bounds (hSr_sub hp)).1)
      (fun p hp _ => ⟨(mem_stdTri_x_bounds (hSr_sub hp)).2.1, (mem_stdTri_x_bounds (hSr_sub hp)).2.2.1⟩)
      (fun p hp _ => ⟨(mem_stdTri_x_bounds (hSr_sub hp)).2.2.2.1, (mem_stdTri_x_bounds (hSr_sub hp)).2.2.2.2⟩)
      (Finset.mem_image.mpr ⟨triCorner ℓ r, hC r, toHoriz_U _ _ _⟩)
      (Finset.mem_image.mpr ⟨triCorner ℓ (triNext r), hC (triNext r), toHoriz_V hℓp (triCorner_distSq ℓ r)⟩)
  let H : Fin 3 → ℝ := fun r => ∑ j : Fin (B r).length, ((B r)[j] 1)
  let DG : Fin 3 → ℝ := fun r =>
    ∑ j : Fin ((B r).length - 1),
      (dist ((B r)[j.val]'(by omega)) ((B r)[j.val + 1]'(by omega)) -
       (((B r)[j.val + 1]'(by omega)) 0 - ((B r)[j.val]'(by omega)) 0))
  let F : Fin 3 → ℝ := fun r =>
    ∑ j : Fin ((B r).length - 1),
      ((((B r)[j.val + 1]'(by omega)) 0 - ((B r)[j.val]'(by omega)) 0) *
        (((B r)[j.val]'(by omega)) 1 + ((B r)[j.val + 1]'(by omega)) 1) / Real.sqrt 3 -
       (dist ((B r)[j.val]'(by omega)) ((B r)[j.val + 1]'(by omega)) -
        (((B r)[j.val + 1]'(by omega)) 0 - ((B r)[j.val]'(by omega)) 0)) / 2)
  have hSide_area : ∀ r : Fin 3,
      cross2 M (triCorner ℓ r) (triCorner ℓ (triNext r)) -
        ∑ j : Fin ((L r).length - 1), cross2 M ((L r)[j.val]'(by omega)) ((L r)[j.val + 1]'(by omega)) =
      Real.sqrt 3 * F r + Real.sqrt 3 / 2 * DG r := by
    intro r
    have h1 := horizontal_chain_area_loss (f r M) ℓ (B r) (hbp r).1 (hbp r).2.1 (hbp r).2.2.1
    have hcr0 : cross2 (f r M) (mkPt 0 0) (mkPt ℓ 0) = cross2 M (triCorner ℓ r) (triCorner ℓ (triNext r)) := by
      rw [← toHoriz_U (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ,
          ← toHoriz_V hℓp (triCorner_distSq ℓ r), toHoriz_cross2 hℓp (triCorner_distSq ℓ r)]
    have hsum_eq : ∑ j : Fin ((L r).length - 1), cross2 M ((L r)[j.val]'(by omega)) ((L r)[j.val + 1]'(by omega)) =
        ∑ j : Fin ((B r).length - 1), cross2 (f r M) ((B r)[j.val]'(by omega)) ((B r)[j.val + 1]'(by omega)) := by
      have hlen_r : (L r).length = (B r).length := (hb r).1
      refine Fintype.sum_equiv (finCongr (by rw [hlen_r])) _ _ fun j => ?_
      have hj := j.isLt
      rw [← toHoriz_cross2 hℓp (triCorner_distSq ℓ r)]
      have h1 : f r ((L r)[j.val]'(by omega)) = (B r)[j.val]'(by omega) :=
        (hb r).2.2.1 j.val (show j.val < (L r).length by omega)
      have h2 : f r ((L r)[j.val + 1]'(by omega)) = (B r)[j.val + 1]'(by omega) :=
        (hb r).2.2.1 (j.val + 1) (show j.val + 1 < (L r).length by omega)
      change cross2 (f r M) (f r ((L r)[j.val]'(by omega))) (f r ((L r)[j.val + 1]'(by omega))) = _
      rw [h1, h2]; rfl
    rw [← hcr0, hsum_eq, h1]
    have hF_mul : Real.sqrt 3 * F r = ∑ j : Fin ((B r).length - 1),
        Real.sqrt 3 * ((((B r)[j.val + 1]'(by omega)) 0 - ((B r)[j.val]'(by omega)) 0) *
          (((B r)[j.val]'(by omega)) 1 + ((B r)[j.val + 1]'(by omega)) 1) / Real.sqrt 3 -
         (dist ((B r)[j.val]'(by omega)) ((B r)[j.val + 1]'(by omega)) -
          (((B r)[j.val + 1]'(by omega)) 0 - ((B r)[j.val]'(by omega)) 0)) / 2) :=
      Finset.mul_sum _ _ _
    have hDG_mul : Real.sqrt 3 / 2 * DG r = ∑ j : Fin ((B r).length - 1),
        Real.sqrt 3 / 2 * (dist ((B r)[j.val]'(by omega)) ((B r)[j.val + 1]'(by omega)) -
         (((B r)[j.val + 1]'(by omega)) 0 - ((B r)[j.val]'(by omega)) 0)) :=
      Finset.mul_sum _ _ _
    rw [hF_mul, hDG_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by field_simp [ne_of_gt hsq3]; ring
  have hSide_perim : ∀ r : Fin 3,
      ∑ j : Fin ((L r).length - 1), dist ((L r)[j.val]'(by omega)) ((L r)[j.val + 1]'(by omega)) = ℓ + DG r := by
    intro r
    have hsum_eq : ∑ j : Fin ((L r).length - 1), dist ((L r)[j.val]'(by omega)) ((L r)[j.val + 1]'(by omega)) =
        ∑ j : Fin ((B r).length - 1), dist ((B r)[j.val]'(by omega)) ((B r)[j.val + 1]'(by omega)) := by
      have hlen_r : (L r).length = (B r).length := (hb r).1
      refine Fintype.sum_equiv (finCongr (by rw [hlen_r])) _ _ fun j => ?_
      have hj := j.isLt
      rw [← toHoriz_dist hℓp (triCorner_distSq ℓ r)]
      have h1 : f r ((L r)[j.val]'(by omega)) = (B r)[j.val]'(by omega) :=
        (hb r).2.2.1 j.val (show j.val < (L r).length by omega)
      have h2 : f r ((L r)[j.val + 1]'(by omega)) = (B r)[j.val + 1]'(by omega) :=
        (hb r).2.2.1 (j.val + 1) (show j.val + 1 < (L r).length by omega)
      change dist (f r ((L r)[j.val]'(by omega))) (f r ((L r)[j.val + 1]'(by omega))) = _
      rw [h1, h2]; rfl
    rw [hsum_eq]; conv_rhs => rw [← (hbp r).2.2.2.1]; dsimp only [DG]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hQ_area : 4 * polySignedArea Q / Real.sqrt 3 =
      ℓ ^ 2 - (2 * (F 0 + F 1 + F 2) + (DG 0 + DG 1 + DG 2)) := by
    have h2A := two_mul_polySignedArea_eq_sum_cross2 M Q
    have hC_area := (triCorner_sector_props hℓp).2.2.2
    rw [Fin.sum_univ_three] at hC_area
    have hsplit := triPoly_sum_edges hℓ hsep hsub hV0 hV1 hV2 (fun a b => cross2 M a b)
    have h0 := hSide_area 0; have h1 := hSide_area 1; have h2 := hSide_area 2
    have h2A_eq : 2 * polySignedArea Q =
        ℓ ^ 2 * Real.sqrt 3 / 2 - Real.sqrt 3 * (F 0 + F 1 + F 2) - Real.sqrt 3 / 2 * (DG 0 + DG 1 + DG 2) := by
      dsimp only at hsplit; linarith
    field_simp [ne_of_gt hsq3]; linarith
  have hQ_perim : polyPerim Q = 3 * ℓ + (DG 0 + DG 1 + DG 2) := by
    unfold polyPerim
    have hsplit := triPoly_sum_edges hℓ hsep hsub hV0 hV1 hV2 dist
    dsimp only at hsplit
    rw [show ∑ i : Fin Q.length, dist Q[i] Q[nextFin i] = _ from hsplit,
        hSide_perim 0, hSide_perim 1, hSide_perim 2]
    ring
  have hol : (P.card : ℝ) ≤ 2 * polySignedArea Q / Real.sqrt 3 + polyPerim Q / 2 + 1 :=
    oler_star_poly hstar hQ_sub hsep hVin
  have hdiv2 : 2 * polySignedArea Q / Real.sqrt 3 = (4 * polySignedArea Q / Real.sqrt 3) / 2 := by ring
  have hEb_le : 2 * (F 0 + F 1 + F 2) ≤ triSurplus ℓ P.card := by unfold triSurplus; linarith
  refine ⟨F, H, DG, fun r => ⟨?_, ?_, (hbp r).2.2.2.2.2.1, (hbp r).2.2.2.2.2.2, hSide_perim r⟩, hQ_area, hQ_perim, hEb_le⟩
  · symm; refine Fintype.sum_equiv (finCongr (show (L r).length = (B r).length from (hb r).1)) _ _ fun j => ?_
    change (f r ((L r)[j.val]'j.isLt)) 1 = _; dsimp only [f]; rw [(hb r).2.2.1]; rfl
  · refine Finset.sum_nonneg fun j _ => ?_
    have hmem : (B r)[j] ∈ P.image (f r) := ((botChain_mem_iff _ _).mp (List.getElem_mem j.isLt)).1
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hfp⟩
    rw [← hfp, show f r p = triAlign ℓ r p from toHoriz_triCorner_eq_triAlign hℓp r p]
    exact (triAlign_mem_stdTri r (hsub hp)).1

/-- Lemma 2.4 (`counts`): for a putative counterexample (`k ≥ 3`, `ℓ < k`, `P.card = Tnum k - 1`,
`P ⊆ stdTri ℓ`) occupying all three corners, each side list has `k` or `k + 1` points,
and at most one side list has `k` points! -/
theorem lemma_counts {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k) {P : Finset Pt}
    (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P) :
    (∀ r : Fin 3, triSideCount ℓ P r = k ∨ triSideCount ℓ P r = k + 1) ∧
    (∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → 2 * k + 1 ≤ triSideCount ℓ P r₁ + triSideCount ℓ P r₂) := by
  have hb := counterexample_basic hk hℓ_lt hcard hsep hsub
  have hℓp : 0 < ℓ := hb.1
  have hE_eq : triSurplus ℓ P.card = 2 - ((k : ℝ) - ℓ) * (2 * (k : ℝ) + 3 - ((k : ℝ) - ℓ)) := hb.2.2.1
  have hE_lt2 : triSurplus ℓ P.card < 2 := hb.2.2.2.1
  have hδ0 : 0 < (k : ℝ) - ℓ := hb.2.2.2.2.1
  have hδ_lt : (k : ℝ) - ℓ < 1 / 4 := hb.2.2.2.2.2.1
  have hℓ2 : 2 ≤ ℓ := by linarith [hb.2.2.2.2.2.2.1]
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs31 : 0 < Real.sqrt 3 - 1 := by nlinarith [h3, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  obtain ⟨F, H, DG, hside, _, _, hEb_le⟩ := triPoly_area_perim hℓ2 hsep hsub hV0 hV1 hV2
  have hF_nn : ∀ r : Fin 3, 0 ≤ F r := fun r => by nlinarith [(hside r).2.1, (hside r).2.2.1]
  have hC_le : ∀ r : Fin 3, triSideCount ℓ P r ≤ k + 1 := by
    intro r
    have hFr : 2 * F r < 2 := by
      have h0 := hF_nn 0; have h1 := hF_nn 1; have h2 := hF_nn 2
      fin_cases r
      · change 2 * F 0 < 2; linarith
      · change 2 * F 1 < 2; linarith
      · change 2 * F 2 < 2; linarith
    have hHr : (Real.sqrt 3 - 1) * H r < 1 := by linarith [(hside r).2.2.1]
    have hDG_lt : DG r < Real.sqrt 3 - 1 := by
      have hcoef : 2 * (2 - Real.sqrt 3) = (Real.sqrt 3 - 1) * (Real.sqrt 3 - 1) := by nlinarith [h3]
      nlinarith only [(hside r).2.2.2.1, hcoef, hHr, hs31]
    have hbr := triSideChain_basic hℓ2 hsep hsub hV0 hV1 hV2 r
    have hsum_ge : ((triSideCount ℓ P r - 1 : ℕ) : ℝ) ≤
        ∑ j : Fin ((triSideChain ℓ P r).length - 1),
          dist ((triSideChain ℓ P r)[j.val]'(by omega)) ((triSideChain ℓ P r)[j.val + 1]'(by omega)) := by
      have h1 : ∀ j : Fin ((triSideChain ℓ P r).length - 1),
          (1 : ℝ) ≤ dist ((triSideChain ℓ P r)[j.val]'(by omega)) ((triSideChain ℓ P r)[j.val + 1]'(by omega)) := by
        intro j
        have hcc := hbr.2.2.2.2.2.2 j.val (j.val + 1) (by omega) (by omega) (by omega)
        have hne : (triSideChain ℓ P r)[j.val]'(by omega) ≠ (triSideChain ℓ P r)[j.val + 1]'(by omega) := fun h => by
          rw [h] at hcc; unfold cross2 at hcc; linarith
        exact hsep (hbr.2.2.2.1 j.val (by omega)) (hbr.2.2.2.1 (j.val + 1) (by omega)) hne
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
      unfold triSideCount; simpa using hs
    have hlt_k : ((triSideCount ℓ P r - 1 : ℕ) : ℝ) < (k : ℝ) + 1 := by
      have hs3_lt : Real.sqrt 3 < 2 := by nlinarith [h3]
      linarith [(hside r).2.2.2.2]
    have hnat : triSideCount ℓ P r - 1 < k + 1 := by exact_mod_cast hlt_k
    have hge2 : 2 ≤ triSideCount ℓ P r := hbr.2.1
    omega
  have hPr_props : ∀ r : Fin 3,
      let Pr := P.image (triAlign ℓ r)
      Pr.card = P.card ∧ Set.Pairwise (Pr : Set Pt) (fun x y => 1 ≤ dist x y) ∧
      (Pr : Set Pt) ⊆ stdTri ℓ ∧ stdV0 ℓ ∈ Pr ∧
      (Pr.filter (fun p => p 1 < 1 / 2)).card = triSideCount ℓ P r ∧
      (Pr.filter (fun p => Real.sqrt 3 * p 0 - p 1 < 1)).card =
        triSideCount ℓ P ⟨(r.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
    intro r; dsimp only; set Pr := P.image (triAlign ℓ r)
    refine ⟨Finset.card_image_of_injective _ (triAlign_inj ℓ r), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy; simp only [Pr, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb', rfl⟩
      rw [triAlign_dist]; exact hsep ha hb' (fun h => hxy (congrArg _ h))
    · intro x hx; simp only [Pr, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      rcases hx with ⟨a, ha, rfl⟩; exact triAlign_mem_stdTri r (hsub ha)
    · refine Finset.mem_image.mpr ⟨triCorner ℓ r, ?_, ?_⟩
      · fin_cases r
        · simpa using hV0
        · simpa using hV1
        · simpa using hV2
      · rw [← toHoriz_triCorner_eq_triAlign hℓp, toHoriz_U]; rfl
    · rw [triSideCount_eq_card hℓp]
      have hfilt : Pr.filter (fun p => p 1 < 1 / 2) =
          (P.filter (fun p => (triAlign ℓ r p) 1 < 1 / 2)).image (triAlign ℓ r) := by
        ext q; simp only [Pr, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hq⟩; exact ⟨p, ⟨hp, hq⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hq⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hq⟩
      rw [hfilt, Finset.card_image_of_injective _ (triAlign_inj ℓ r)]
    · rw [triSideCount_eq_card hℓp]
      have hrot_eq : ∀ p : Pt, rot120Tri ℓ (triAlign ℓ r p) =
          triAlign ℓ ⟨(r.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ p := by
        intro p; fin_cases r <;> dsimp only [triAlign]
        · rfl
        · exact rot120Tri_cube ℓ p
        · rfl
      have hy_iff : ∀ a : Pt, Real.sqrt 3 * a 0 - a 1 < 1 ↔ (rot120Tri ℓ a) 1 < 1 / 2 := fun a => by
        simp only [rot120Tri, mkPt_one]; constructor <;> intro h <;> linarith
      have hfilt : Pr.filter (fun p => Real.sqrt 3 * p 0 - p 1 < 1) =
          (P.filter (fun p => (triAlign ℓ ⟨(r.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ p) 1 < 1 / 2)).image (triAlign ℓ r) := by
        ext q; simp only [Pr, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hq⟩; exact ⟨p, ⟨hp, by rw [← hrot_eq p]; exact (hy_iff _).mp hq⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hq⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, (hy_iff _).mpr (by rwa [hrot_eq p])⟩
      rw [hfilt, Finset.card_image_of_injective _ (triAlign_inj ℓ r)]
  have hE2δ : triSurplus ℓ P.card + 2 * ((k : ℝ) - ℓ) < 2 := by rw [hE_eq]; nlinarith
  have hC_ge : ∀ r : Fin 3, k ≤ triSideCount ℓ P r := by
    intro r
    have ⟨hc, hps, hpsub, _, hCr, _⟩ := hPr_props r
    have hrb := rhombus_reflection_bound hℓp hps hpsub
    dsimp only at hrb
    rw [hc, hCr] at hrb
    have hgt : ((k - 1 : ℕ) : ℝ) < (triSideCount ℓ P r : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp only [Nat.cast_one]
      unfold triSurplus at hE2δ; linarith
    have hnat : k - 1 < triSideCount ℓ P r := by exact_mod_cast hgt
    omega
  have hpair : ∀ r : Fin 3,
      2 * k + 1 ≤ triSideCount ℓ P r + triSideCount ℓ P ⟨(r.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
    intro r
    have ⟨hc, hps, hpsub, hV0r, hCr, hCr2⟩ := hPr_props r
    have hhb := hexagon_reflection_bound hℓp hps hpsub hV0r
    dsimp only at hhb
    rw [hc, hCr, hCr2] at hhb
    have hgt : (2 * k : ℝ) < (triSideCount ℓ P r : ℝ) +
        (triSideCount ℓ P ⟨(r.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ : ℝ) := by
      unfold triSurplus at hE2δ; linarith
    have hnat : 2 * k < triSideCount ℓ P r + triSideCount ℓ P ⟨(r.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
      exact_mod_cast hgt
    omega
  have h02 : 2 * k + 1 ≤ triSideCount ℓ P 0 + triSideCount ℓ P 2 := hpair 0
  have h10 : 2 * k + 1 ≤ triSideCount ℓ P 1 + triSideCount ℓ P 0 := hpair 1
  have h21 : 2 * k + 1 ≤ triSideCount ℓ P 2 + triSideCount ℓ P 1 := hpair 2
  refine ⟨fun r => by have := hC_ge r; have := hC_le r; omega, fun r₁ r₂ hne => ?_⟩
  fin_cases r₁ <;> fin_cases r₂
  · exact absurd rfl hne
  · change 2 * k + 1 ≤ triSideCount ℓ P 0 + triSideCount ℓ P 1; omega
  · exact h02
  · exact h10
  · exact absurd rfl hne
  · change 2 * k + 1 ≤ triSideCount ℓ P 1 + triSideCount ℓ P 2; omega
  · change 2 * k + 1 ≤ triSideCount ℓ P 2 + triSideCount ℓ P 0; omega
  · exact h21
  · exact absurd rfl hne

end Conjectures.ArxivProblems.TriangularMinusOneAux
