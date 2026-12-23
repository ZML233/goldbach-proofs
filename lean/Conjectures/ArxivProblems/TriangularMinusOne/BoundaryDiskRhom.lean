import Conjectures.ArxivProblems.TriangularMinusOne.BoundaryDiskTri

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.1 (rhombus reflection & unified `ContainerData`) of the Erdős–Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1):
- Optional reflection across the unique `C_i = k` side into `stdRhom ℓ` (`rhomReflSet`, `rhomPoly`).
- Unified `ContainerData` structure (including exact wall heights `Hsum`, `2 * (√3 - 1) * Hsum ≤ Eb`,
  every link `< √3`, saturation, `StarPoly M Q`, and polygonal budget relation) and master constructor
  `build_container_data`.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Rhombus `stdRhom ℓ` geometry and reflected set `rhomReflSet P` -/

/-- The 4 CCW corners of `stdRhom ℓ` (matching `stdRhomPoly ℓ`). -/
noncomputable def rhomCorner (ℓ : ℝ) (r : Fin 4) : Pt :=
  match r.val with
  | 0 => mkPt 0 0
  | 1 => mkPt (ℓ / 2) (-ℓ * Real.sqrt 3 / 2)
  | 2 => mkPt ℓ 0
  | _ => mkPt (ℓ / 2) (ℓ * Real.sqrt 3 / 2)

@[simp] lemma rhomCorner_zero (ℓ : ℝ) : rhomCorner ℓ 0 = mkPt 0 0 := rfl
@[simp] lemma rhomCorner_one (ℓ : ℝ) : rhomCorner ℓ 1 = mkPt (ℓ / 2) (-ℓ * Real.sqrt 3 / 2) := rfl
@[simp] lemma rhomCorner_two (ℓ : ℝ) : rhomCorner ℓ 2 = mkPt ℓ 0 := rfl
@[simp] lemma rhomCorner_three (ℓ : ℝ) : rhomCorner ℓ 3 = mkPt (ℓ / 2) (ℓ * Real.sqrt 3 / 2) := rfl
@[simp] lemma rhomCorner_mk0 (ℓ : ℝ) (h : 0 < 4) : rhomCorner ℓ ⟨0, h⟩ = mkPt 0 0 := rfl
@[simp] lemma rhomCorner_mk1 (ℓ : ℝ) (h : 1 < 4) : rhomCorner ℓ ⟨1, h⟩ = mkPt (ℓ / 2) (-ℓ * Real.sqrt 3 / 2) := rfl
@[simp] lemma rhomCorner_mk2 (ℓ : ℝ) (h : 2 < 4) : rhomCorner ℓ ⟨2, h⟩ = mkPt ℓ 0 := rfl
@[simp] lemma rhomCorner_mk3 (ℓ : ℝ) (h : 3 < 4) : rhomCorner ℓ ⟨3, h⟩ = mkPt (ℓ / 2) (ℓ * Real.sqrt 3 / 2) := rfl

/-- Cyclic successor in `Fin 4`. -/
def rhomNext (r : Fin 4) : Fin 4 := ⟨(r.val + 1) % 4, Nat.mod_lt _ (by omega)⟩

@[simp] lemma rhomNext_zero : rhomNext 0 = 1 := rfl
@[simp] lemma rhomNext_one : rhomNext 1 = 2 := rfl
@[simp] lemma rhomNext_two : rhomNext 2 = 3 := rfl
@[simp] lemma rhomNext_three : rhomNext 3 = 0 := rfl
@[simp] lemma rhomNext_mk0 (h : 0 < 4) : rhomNext ⟨0, h⟩ = 1 := Fin.ext (by simp [rhomNext])
@[simp] lemma rhomNext_mk1 (h : 1 < 4) : rhomNext ⟨1, h⟩ = 2 := Fin.ext (by simp [rhomNext])
@[simp] lemma rhomNext_mk2 (h : 2 < 4) : rhomNext ⟨2, h⟩ = 3 := Fin.ext (by simp [rhomNext])
@[simp] lemma rhomNext_mk3 (h : 3 < 4) : rhomNext ⟨3, h⟩ = 0 := Fin.ext (by simp [rhomNext])

/-- Reflected rhombus point set `S = P ∪ (P.filter (y ≥ 1/2)).image reflY`. -/
noncomputable def rhomReflSet (P : Finset Pt) : Finset Pt :=
  P ∪ (P.filter (fun p => 1 / 2 ≤ p 1)).image reflY

/-- Side `r` chain of `S ⊆ stdRhom ℓ`. -/
noncomputable def rhomSideChain (ℓ : ℝ) (S : Finset Pt) (r : Fin 4) : List Pt :=
  (botChain (S.image (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ))).map
    (fromHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ)

lemma rhomSideChain_length (ℓ : ℝ) (S : Finset Pt) (r : Fin 4) :
    (rhomSideChain ℓ S r).length =
      (botChain (S.image (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ))).length :=
  List.length_map _

lemma rhomSideChain_getElem (ℓ : ℝ) (S : Finset Pt) (r : Fin 4) (j : ℕ)
    (hj : j < (rhomSideChain ℓ S r).length) :
    (rhomSideChain ℓ S r)[j]'hj =
      fromHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ
        ((botChain (S.image (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ)))[j]'(by
          rwa [← rhomSideChain_length])) :=
  List.getElem_map _

/-- Cyclic concatenation of the 4 equal-length (`k`-link) side chains of `S ⊆ stdRhom ℓ`. -/
noncomputable def rhomPoly (ℓ : ℝ) (S : Finset Pt) (k : ℕ) : List Pt :=
  (rhomSideChain ℓ S 0).take k ++ (rhomSideChain ℓ S 1).take k ++
  (rhomSideChain ℓ S 2).take k ++ (rhomSideChain ℓ S 3).take k

lemma rhomCorner_distSq (ℓ : ℝ) (r : Fin 4) :
    distSq (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) = ℓ ^ 2 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases r <;> dsimp only
  · simp only [distSq, rhomNext_mk0, rhomCorner_mk0, rhomCorner_one, mkPt_zero, mkPt_one]; ring_nf; simp only [h3]; ring
  · simp only [distSq, rhomNext_mk1, rhomCorner_mk1, rhomCorner_two, mkPt_zero, mkPt_one]; ring_nf; simp only [h3]; ring
  · simp only [distSq, rhomNext_mk2, rhomCorner_mk2, rhomCorner_three, mkPt_zero, mkPt_one]; ring_nf; simp only [h3]; ring
  · simp only [distSq, rhomNext_mk3, rhomCorner_mk3, rhomCorner_zero, mkPt_zero, mkPt_one]; ring_nf; simp only [h3]; ring

lemma rhomCorner_toHoriz_center {ℓ : ℝ} (hℓ : 0 < ℓ) (r : Fin 4) :
    let M' := toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ (rhomCenter ℓ)
    (M' 0 = ℓ / 4 ∨ M' 0 = 3 * ℓ / 4) ∧ M' 1 = ℓ * Real.sqrt 3 / 4 := by
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases r <;> dsimp only
  · refine ⟨Or.inl ?_, ?_⟩ <;>
      (simp only [toHoriz, rhomNext_mk0, rhomCorner_mk0, rhomCorner_one, rhomCenter, mkPt_zero, mkPt_one];
       field_simp [hℓne]; ring)
  · refine ⟨Or.inr ?_, ?_⟩
    · simp only [toHoriz, rhomNext_mk1, rhomCorner_mk1, rhomCorner_two, rhomCenter, mkPt_zero, mkPt_one]
      field_simp [hℓne]; ring_nf; simp only [h3]; ring
    · simp only [toHoriz, rhomNext_mk1, rhomCorner_mk1, rhomCorner_two, rhomCenter, mkPt_zero, mkPt_one]
      field_simp [hℓne]; ring
  · refine ⟨Or.inl ?_, ?_⟩ <;>
      (simp only [toHoriz, rhomNext_mk2, rhomCorner_mk2, rhomCorner_three, rhomCenter, mkPt_zero, mkPt_one];
       field_simp [hℓne]; ring)
  · refine ⟨Or.inr ?_, ?_⟩
    · simp only [toHoriz, rhomNext_mk3, rhomCorner_mk3, rhomCorner_zero, rhomCenter, mkPt_zero, mkPt_one]
      field_simp [hℓne]; ring_nf; simp only [h3]; ring
    · simp only [toHoriz, rhomNext_mk3, rhomCorner_mk3, rhomCorner_zero, rhomCenter, mkPt_zero, mkPt_one]
      field_simp [hℓne]; ring

lemma rhomCorner_sector_props {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ r : Fin 4, 0 < cross2 (rhomCenter ℓ) (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r))) ∧
    (∀ p : Pt, ∃ r : Fin 4,
      0 ≤ cross2 (rhomCenter ℓ) (rhomCorner ℓ r) p ∧
      0 ≤ cross2 (rhomCenter ℓ) p (rhomCorner ℓ (rhomNext r))) ∧
    (∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → ∀ p : Pt, p ≠ rhomCenter ℓ →
      0 ≤ cross2 (rhomCenter ℓ) (rhomCorner ℓ r₁) p →
      0 ≤ cross2 (rhomCenter ℓ) p (rhomCorner ℓ (rhomNext r₁)) →
      0 ≤ cross2 (rhomCenter ℓ) (rhomCorner ℓ r₂) p →
      0 ≤ cross2 (rhomCenter ℓ) p (rhomCorner ℓ (rhomNext r₂)) →
      (r₂.val = (r₁.val + 1) % 4 ∧ cross2 (rhomCenter ℓ) (rhomCorner ℓ r₂) p = 0) ∨
      (r₁.val = (r₂.val + 1) % 4 ∧ cross2 (rhomCenter ℓ) (rhomCorner ℓ r₁) p = 0)) ∧
    (∑ r : Fin 4, cross2 (rhomCenter ℓ) (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) =
      ℓ ^ 2 * Real.sqrt 3) := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcr_each : ∀ r : Fin 4,
      cross2 (rhomCenter ℓ) (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) = ℓ ^ 2 * Real.sqrt 3 / 4 := by
    intro r; fin_cases r <;> dsimp only
    · simp only [cross2, rhomCenter, rhomNext_mk0, rhomCorner_mk0, rhomCorner_one, mkPt_zero, mkPt_one]; ring
    · simp only [cross2, rhomCenter, rhomNext_mk1, rhomCorner_mk1, rhomCorner_two, mkPt_zero, mkPt_one]; ring
    · simp only [cross2, rhomCenter, rhomNext_mk2, rhomCorner_mk2, rhomCorner_three, mkPt_zero, mkPt_one]; ring
    · simp only [cross2, rhomCenter, rhomNext_mk3, rhomCorner_mk3, rhomCorner_zero, mkPt_zero, mkPt_one]; ring
  have hcr_p : ∀ p : Pt,
      cross2 (rhomCenter ℓ) (rhomCorner ℓ 0) p = -(ℓ / 2) * p 1 ∧
      cross2 (rhomCenter ℓ) (rhomCorner ℓ 1) p = (ℓ * Real.sqrt 3 / 2) * (p 0 - ℓ / 2) ∧
      cross2 (rhomCenter ℓ) (rhomCorner ℓ 2) p = (ℓ / 2) * p 1 ∧
      cross2 (rhomCenter ℓ) (rhomCorner ℓ 3) p = -(ℓ * Real.sqrt 3 / 2) * (p 0 - ℓ / 2) := by
    intro p; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (unfold cross2 rhomCenter; simp only [rhomCorner_zero, rhomCorner_one, rhomCorner_two, rhomCorner_three,
        mkPt_zero, mkPt_one]; ring)
  have hanti : ∀ (a b c : Pt), cross2 a b c = -cross2 a c b := fun a b c => by unfold cross2; ring
  refine ⟨fun r => by rw [hcr_each r]; positivity, ?_, ?_, ?_⟩
  · intro p
    have ⟨h0, h1, h2, h3⟩ := hcr_p p
    have hc1 : 0 < ℓ / 2 := by positivity
    have hc2 : 0 < ℓ * Real.sqrt 3 / 2 := by positivity
    rcases le_total (p 1) 0 with hy | hy <;> rcases le_total (p 0) (ℓ / 2) with hx | hx
    · exact ⟨0, by rw [h0]; nlinarith, by change 0 ≤ cross2 _ p (rhomCorner ℓ 1); rw [hanti, h1]; nlinarith⟩
    · exact ⟨1, by rw [h1]; nlinarith, by change 0 ≤ cross2 _ p (rhomCorner ℓ 2); rw [hanti, h2]; nlinarith⟩
    · exact ⟨3, by rw [h3]; nlinarith, by change 0 ≤ cross2 _ p (rhomCorner ℓ 0); rw [hanti, h0]; nlinarith⟩
    · exact ⟨2, by rw [h2]; nlinarith, by change 0 ≤ cross2 _ p (rhomCorner ℓ 3); rw [hanti, h3]; nlinarith⟩
  · intro r₁ r₂ hne p hpM ha1 ha2 hb1 hb2
    by_cases h12 : r₂.val = (r₁.val + 1) % 4
    · left; refine ⟨h12, ?_⟩
      have heq : rhomNext r₁ = r₂ := Fin.ext h12.symm
      rw [heq, hanti] at ha2; linarith
    · by_cases h21 : r₁.val = (r₂.val + 1) % 4
      · right; refine ⟨h21, ?_⟩
        have heq : rhomNext r₂ = r₁ := Fin.ext h21.symm
        rw [heq, hanti] at hb2; linarith
      · exfalso
        have ⟨h0, h1, h2, h3⟩ := hcr_p p
        have hc1 : 0 < ℓ / 2 := by positivity
        have hc2 : 0 < ℓ * Real.sqrt 3 / 2 := by positivity
        have hcontra_eq : p 0 = ℓ / 2 → p 1 = 0 → False := fun hx hy =>
          hpM (pt_ext (by simpa [rhomCenter] using hx) (by simpa [rhomCenter] using hy))
        rw [hanti] at ha2 hb2
        simp only [rhomCorner_zero, rhomCorner_one, rhomCorner_two, rhomCorner_three] at h0 h1 h2 h3
        fin_cases r₁ <;> fin_cases r₂ <;>
          simp only [rhomNext_mk0, rhomNext_mk1, rhomNext_mk2, rhomNext_mk3] at ha2 hb2
        all_goals first
          | exact absurd rfl hne
          | exact absurd rfl h12
          | exact absurd rfl h21
          | (simp only [rhomCorner_mk0, rhomCorner_mk1, rhomCorner_mk2, rhomCorner_mk3,
              rhomCorner_zero, rhomCorner_one, rhomCorner_two, rhomCorner_three] at ha1 ha2 hb1 hb2;
             apply hcontra_eq <;> nlinarith only [ha1, ha2, hb1, hb2, h0, h1, h2, h3, hc1, hc2])
  · rw [Fin.sum_univ_four, hcr_each 0, hcr_each 1, hcr_each 2, hcr_each 3]; ring

private lemma cone60_refl_height_ge {p : Pt} (h1 : 0 ≤ p 1) (h2 : p 1 ≤ Real.sqrt 3 * p 0)
    (hd : 1 ≤ p 0 ^ 2 + p 1 ^ 2) :
    1 / 2 ≤ (Real.sqrt 3 * p 0 + p 1) / 2 := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp0 : 0 ≤ p 0 := by nlinarith
  have hsq : 3 * (p 0 ^ 2 + p 1 ^ 2) ≤ (Real.sqrt 3 * p 0 + p 1) ^ 2 := by
    have hdiff : (Real.sqrt 3 * p 0 + p 1) ^ 2 - 3 * (p 0 ^ 2 + p 1 ^ 2) =
        2 * p 1 * (Real.sqrt 3 * p 0 - p 1) := by ring_nf; simp only [h3]; ring
    nlinarith only [hdiff, h1, h2]
  have hpos : 0 ≤ Real.sqrt 3 * p 0 + p 1 := by positivity
  nlinarith only [hsq, hd, hpos]

private lemma rhom_toHoriz_coords {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Pt) :
    (toHoriz (rhomCorner ℓ 0) (rhomCorner ℓ 1) ℓ p 1 = (Real.sqrt 3 * p 0 + p 1) / 2) ∧
    (toHoriz (rhomCorner ℓ 1) (rhomCorner ℓ 2) ℓ p 1 = (Real.sqrt 3 * (ℓ - p 0) + p 1) / 2) ∧
    (toHoriz (rhomCorner ℓ 2) (rhomCorner ℓ 3) ℓ p 1 = (Real.sqrt 3 * (ℓ - p 0) - p 1) / 2) ∧
    (toHoriz (rhomCorner ℓ 3) (rhomCorner ℓ 0) ℓ p 1 = (Real.sqrt 3 * p 0 - p 1) / 2) ∧
    (toHoriz (rhomCorner ℓ 0) (rhomCorner ℓ 1) ℓ p 0 = (p 0 - Real.sqrt 3 * p 1) / 2) ∧
    (toHoriz (rhomCorner ℓ 1) (rhomCorner ℓ 2) ℓ p 0 = (p 0 + Real.sqrt 3 * p 1 + ℓ) / 2) ∧
    (toHoriz (rhomCorner ℓ 2) (rhomCorner ℓ 3) ℓ p 0 = (ℓ - p 0 + Real.sqrt 3 * p 1) / 2) ∧
    (toHoriz (rhomCorner ℓ 3) (rhomCorner ℓ 0) ℓ p 0 = (2 * ℓ - p 0 - Real.sqrt 3 * p 1) / 2) := by
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [toHoriz, rhomCorner_zero, rhomCorner_one, mkPt_zero, mkPt_one]; field_simp [hℓne]; ring
  · simp only [toHoriz, rhomCorner_one, rhomCorner_two, mkPt_zero, mkPt_one]; field_simp [hℓne]; ring
  · simp only [toHoriz, rhomCorner_two, rhomCorner_three, mkPt_zero, mkPt_one]; field_simp [hℓne]; ring
  · simp only [toHoriz, rhomCorner_three, rhomCorner_zero, mkPt_zero, mkPt_one]; field_simp [hℓne]; ring
  · simp only [toHoriz, rhomCorner_zero, rhomCorner_one, mkPt_zero, mkPt_one]; field_simp [hℓne]; ring
  · simp only [toHoriz, rhomCorner_one, rhomCorner_two, mkPt_zero, mkPt_one]; field_simp [hℓne]; ring_nf; simp only [h3]; ring
  · simp only [toHoriz, rhomCorner_two, rhomCorner_three, mkPt_zero, mkPt_one]; field_simp [hℓne]; ring
  · simp only [toHoriz, rhomCorner_three, rhomCorner_zero, mkPt_zero, mkPt_one]; field_simp [hℓne]; ring_nf; simp only [h3]; ring

/-- Basic separation, cardinality, surplus, saturation, and corner occupation of `rhomReflSet P`. -/
lemma rhomReflSet_basic {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k) :
    let S := rhomReflSet P
    S.card = (k + 1) ^ 2 - 1 ∧
    Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y) ∧
    (S : Set Pt) ⊆ stdRhom ℓ ∧
    0 ≤ rhomSurplus ℓ S.card ∧
    rhomSurplus ℓ S.card < 2 ∧
    (∀ q ∈ stdRhom ℓ, ∃ p ∈ S, dist q p < 1) ∧
    (∀ r : Fin 4, rhomCorner ℓ r ∈ S) := by
  dsimp only
  have hb := counterexample_basic hk hℓ_lt hcard hsep hsub
  have hℓp : 0 < ℓ := hb.1
  have hδ0 : 0 < (k : ℝ) - ℓ := hb.2.2.2.2.1
  have hδ_lt : (k : ℝ) - ℓ < 1 / 4 := hb.2.2.2.2.2.1
  have hℓgt : 11 / 4 < ℓ := hb.2.2.2.2.2.2.1
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set Pbot := P.filter (fun p => p 1 < 1 / 2)
  set Pup := P.filter (fun p => 1 / 2 ≤ p 1)
  set S := rhomReflSet P
  have hPbot_card : Pbot.card = k := by have := triSideCount_eq_card hℓp P 0; rw [hC0] at this; exact this.symm
  have hdisj_PR : Disjoint P (Pup.image reflY) := by
    rw [Finset.disjoint_left]; intro x hxP hxI
    rcases Finset.mem_image.mp hxI with ⟨p, hp, rfl⟩
    have := (Finset.mem_filter.mp hp).2; have hx1 := (hsub hxP).1; simp only [reflY, mkPt_one] at hx1; linarith
  have hinj_refl : Function.Injective reflY := fun a b h => by have := congrArg reflY h; rwa [reflY_invol, reflY_invol] at this
  have hpart : Pbot.card + Pup.card = P.card := by
    have hd : Disjoint Pbot Pup := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    rw [← Finset.card_union_of_disjoint hd]; congr 1; ext x; simp only [Pbot, Pup, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
           fun h => by rcases lt_or_ge (x 1) (1 / 2) with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩⟩
  have hScard : S.card = (k + 1) ^ 2 - 1 := by
    have h1 : S.card = P.card + Pup.card := by
      unfold S rhomReflSet; rw [Finset.card_union_of_disjoint hdisj_PR, Finset.card_image_of_injective _ hinj_refl]
    have h2 := two_mul_Tnum k
    have h3' : 1 ≤ Tnum k := by nlinarith
    have hsq_eq : (k + 1) * (k + 2) = (k + 1) ^ 2 + (k + 1) := by ring
    omega
  have hS_sep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy
    simp only [S, rhomReflSet, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with hxP | ⟨p, hp, rfl⟩
    · rcases hy with hyP | ⟨q, hq, rfl⟩
      · exact hsep hxP hyP hxy
      · have hqP := (Finset.mem_filter.mp hq).1; have hq1 := (Finset.mem_filter.mp hq).2
        by_cases hxq : x = q
        · subst hxq; rw [dist_comm]; exact reflY_self_dist_ge hq1
        · rw [dist_comm]; exact le_trans (hsep hqP hxP (Ne.symm hxq)) (reflY_cross_dist_ge (hsub hqP).1 (hsub hxP).1)
    · have hpP := (Finset.mem_filter.mp hp).1; have hp1 := (Finset.mem_filter.mp hp).2
      rcases hy with hyP | ⟨q, hq, rfl⟩
      · by_cases hpy : p = y
        · subst hpy; exact reflY_self_dist_ge hp1
        · exact le_trans (hsep hpP hyP hpy) (reflY_cross_dist_ge (hsub hpP).1 (hsub hyP).1)
      · rw [reflY_dist]; exact hsep hpP (Finset.mem_filter.mp hq).1 (fun h => hxy (congrArg reflY h))
  have hS_sub : (S : Set Pt) ⊆ stdRhom ℓ := by
    intro x hx
    simp only [S, rhomReflSet, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with hxP | ⟨p, hp, rfl⟩
    · exact (mem_stdRhom_of_mem_stdTri hℓp (hsub hxP)).1
    · exact (mem_stdRhom_of_mem_stdTri hℓp (hsub (Finset.mem_filter.mp hp).1)).2
  have hE0_nn : 0 ≤ rhomSurplus ℓ S.card := by have hol := convex_oler_stdRhom hℓp hS_sep hS_sub; unfold rhomSurplus; linarith
  have hE0_lt2 : rhomSurplus ℓ S.card < 2 := by
    have h1 : S.card + 1 = (k + 1) ^ 2 := by rw [hScard]; exact Nat.sub_add_cancel (by nlinarith)
    have h1r : (S.card : ℝ) + 1 = ((k : ℝ) + 1) ^ 2 := by exact_mod_cast h1
    have hE0_form : rhomSurplus ℓ S.card = 2 - 2 * ((k : ℝ) - ℓ) * (2 * (k : ℝ) + 2 - ((k : ℝ) - ℓ)) := by
      unfold rhomSurplus; linarith
    rw [hE0_form]; nlinarith
  have hsat : ∀ q ∈ stdRhom ℓ, ∃ p ∈ S, dist q p < 1 := by
    intro q hq; by_contra hnone; push Not at hnone
    have hq_not : q ∉ S := fun h => by have := hnone q h; rw [dist_self] at this; linarith
    have hsep' : Set.Pairwise ((insert q S : Finset Pt) : Set Pt) (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxS
      · rcases hy with rfl | hyS; exact absurd rfl hxy; exact hnone y hyS
      · rcases hy with rfl | hyS; rw [dist_comm]; exact hnone x hxS; exact hS_sep hxS hyS hxy
    have hsub' : ((insert q S : Finset Pt) : Set Pt) ⊆ stdRhom ℓ := fun x hx => by
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hxS; exact hq; exact hS_sub hxS
    have hol := convex_oler_stdRhom hℓp hsep' hsub'
    rw [Finset.card_insert_of_notMem hq_not, Nat.cast_add, Nat.cast_one] at hol
    unfold rhomSurplus at hE0_lt2; linarith
  have hV2_Pup : stdV2 ℓ ∈ Pup := Finset.mem_filter.mpr ⟨hV2, by simp only [stdV2, mkPt_one]; nlinarith [sqrt3_gt]⟩
  refine ⟨hScard, hS_sep, hS_sub, hE0_nn, hE0_lt2, hsat, fun r => ?_⟩
  fin_cases r
  · simp only [rhomCorner_mk0]; exact Finset.mem_union_left _ hV0
  · simp only [rhomCorner_mk1]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨stdV2 ℓ, hV2_Pup, ?_⟩)
    apply pt_ext
    · simp only [reflY, stdV2, mkPt_zero]
    · simp only [reflY, stdV2, mkPt_one]; ring
  · simp only [rhomCorner_mk2]; exact Finset.mem_union_left _ hV1
  · simp only [rhomCorner_mk3]
    have heq : mkPt (ℓ / 2) (ℓ * Real.sqrt 3 / 2) = stdV2 ℓ :=
      pt_ext (by simp [stdV2]) (by simp [stdV2])
    exact Finset.mem_union_left _ (by rw [heq]; exact hV2)

/-- Packaged side-chain invariants for `rhomSideChain ℓ (rhomReflSet P) r`. -/
structure RhomSideInfo (ℓ : ℝ) (P : Finset Pt) (k : ℕ) (r : Fin 4) where
  hS_y : ∀ p ∈ rhomReflSet P, 0 ≤ (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 1
  hOpp : ∀ p ∈ rhomReflSet P, (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 1 < 1 / 2 →
    0 ≤ (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 0 ∧
    ((toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 0 = 0 →
      toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p = mkPt 0 0) ∧
    (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 0 ≤ ℓ ∧
    ((toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 0 = ℓ →
      toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p = mkPt ℓ 0)
  hLlen : (rhomSideChain ℓ (rhomReflSet P) r).length = k + 1
  hBlen : (botChain ((rhomReflSet P).image (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ))).length = k + 1
  hfL : ∀ (j : ℕ) (hj : j < k + 1),
    toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ
      ((rhomSideChain ℓ (rhomReflSet P) r)[j]'(by rw [hLlen]; exact hj)) =
    (botChain ((rhomReflSet P).image (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ)))[j]'(by
      rw [hBlen]; exact hj)
  hmem : ∀ (j : ℕ) (hj : j < k + 1),
    (rhomSideChain ℓ (rhomReflSet P) r)[j]'(by rw [hLlen]; exact hj) ∈ rhomReflSet P
  hfirst : (rhomSideChain ℓ (rhomReflSet P) r)[0]'(by rw [hLlen]; omega) = rhomCorner ℓ r
  hlast : (rhomSideChain ℓ (rhomReflSet P) r)[k]'(by rw [hLlen]; omega) = rhomCorner ℓ (rhomNext r)
  hcross : ∀ (a b : ℕ) (ha : a < k + 1) (hb : b < k + 1), a < b →
    0 < cross2 (rhomCenter ℓ)
      ((rhomSideChain ℓ (rhomReflSet P) r)[a]'(by rw [hLlen]; exact ha))
      ((rhomSideChain ℓ (rhomReflSet P) r)[b]'(by rw [hLlen]; exact hb))

set_option maxHeartbeats 600000 in
/-- Construct `RhomSideInfo` for every side `r : Fin 4` of `rhomReflSet P`. -/
lemma rhomSideChain_info {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k) (hC1 : triSideCount ℓ P 1 = k + 1) (hC2 : triSideCount ℓ P 2 = k + 1)
    (r : Fin 4) : RhomSideInfo ℓ P k r := by
  have hb := counterexample_basic hk hℓ_lt hcard hsep hsub
  have hℓp : 0 < ℓ := hb.1; have hℓgt : 11 / 4 < ℓ := hb.2.2.2.2.2.2.1
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ⟨_, hS_sep, _, _, _, _, hC_in_S⟩ := rhomReflSet_basic hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0
  set S := rhomReflSet P
  set f := toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ
  set B := botChain (S.image f)
  set L := rhomSideChain ℓ S r
  have hinj_refl : Function.Injective reflY := fun a b h => by have := congrArg reflY h; rwa [reflY_invol, reflY_invol] at this
  have hcone_half : ∀ q ∈ P,
      (q ≠ stdV0 ℓ → 1 / 2 ≤ (Real.sqrt 3 * q 0 + q 1) / 2) ∧
      (q ≠ stdV1 ℓ → 1 / 2 ≤ (Real.sqrt 3 * (ℓ - q 0) + q 1) / 2) := by
    intro q hqP; rcases hsub hqP with ⟨hq1, hq2, hq3⟩
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · have hd := distSq_ge_one_iff.mp (hsep hqP hV0 hne)
      unfold distSq stdV0 at hd; simp only [mkPt_zero, mkPt_one, sub_zero] at hd
      exact cone60_refl_height_ge hq1 hq2 hd
    · have hd := distSq_ge_one_iff.mp (hsep hqP hV1 hne)
      unfold distSq stdV1 at hd; simp only [mkPt_zero, mkPt_one, sub_zero] at hd
      simpa only [mkPt_zero, mkPt_one] using cone60_refl_height_ge (p := mkPt (ℓ - q 0) (q 1))
        (by simpa using hq1) (by simp only [mkPt_zero, mkPt_one]; linarith) (by simp only [mkPt_zero, mkPt_one]; linarith)
  have hS_y : ∀ p ∈ S, 0 ≤ (f p) 1 := by
    intro p hpS; have hc := rhom_toHoriz_coords hℓp p
    rcases Finset.mem_union.mp hpS with hpP | hpI
    · rcases hsub hpP with ⟨h1, h2, h3'⟩
      fin_cases r <;> dsimp only [f, rhomNext]
      · change 0 ≤ (toHoriz (rhomCorner ℓ 0) (rhomCorner ℓ 1) ℓ p) 1; rw [hc.1]; linarith
      · change 0 ≤ (toHoriz (rhomCorner ℓ 1) (rhomCorner ℓ 2) ℓ p) 1; rw [hc.2.1]; linarith
      · change 0 ≤ (toHoriz (rhomCorner ℓ 2) (rhomCorner ℓ 3) ℓ p) 1; rw [hc.2.2.1]; linarith
      · change 0 ≤ (toHoriz (rhomCorner ℓ 3) (rhomCorner ℓ 0) ℓ p) 1; rw [hc.2.2.2.1]; linarith
    · rcases Finset.mem_image.mp hpI with ⟨q, hq, rfl⟩
      rcases hsub (Finset.mem_filter.mp hq).1 with ⟨h1, h2, h3'⟩
      have hcq := rhom_toHoriz_coords hℓp (reflY q)
      fin_cases r <;> dsimp only [f, rhomNext]
      · change 0 ≤ (toHoriz (rhomCorner ℓ 0) (rhomCorner ℓ 1) ℓ (reflY q)) 1; rw [hcq.1]; simp only [reflY, mkPt_zero, mkPt_one]; linarith
      · change 0 ≤ (toHoriz (rhomCorner ℓ 1) (rhomCorner ℓ 2) ℓ (reflY q)) 1; rw [hcq.2.1]; simp only [reflY, mkPt_zero, mkPt_one]; linarith
      · change 0 ≤ (toHoriz (rhomCorner ℓ 2) (rhomCorner ℓ 3) ℓ (reflY q)) 1; rw [hcq.2.2.1]; simp only [reflY, mkPt_zero, mkPt_one]; linarith
      · change 0 ≤ (toHoriz (rhomCorner ℓ 3) (rhomCorner ℓ 0) ℓ (reflY q)) 1; rw [hcq.2.2.2.1]; simp only [reflY, mkPt_zero, mkPt_one]; linarith
  have hOpp : ∀ p ∈ S, (f p) 1 < 1 / 2 → 0 ≤ (f p) 0 ∧ ((f p) 0 = 0 → f p = mkPt 0 0) ∧
      (f p) 0 ≤ ℓ ∧ ((f p) 0 = ℓ → f p = mkPt ℓ 0) := by
    intro p hpS hpy
    have hhalf : ∀ q ∈ stdTri ℓ,
        (0 ≤ (q 0 + Real.sqrt 3 * q 1) / 2 ∧ (q 0 + Real.sqrt 3 * q 1) / 2 ≤ ℓ ∧
         ((q 0 + Real.sqrt 3 * q 1) / 2 = 0 → q 0 = 0 ∧ q 1 = 0) ∧
         ((q 0 + Real.sqrt 3 * q 1) / 2 = ℓ → q 0 = ℓ / 2 ∧ q 1 = ℓ * Real.sqrt 3 / 2)) ∧
        (0 ≤ (q 0 - Real.sqrt 3 * q 1 + ℓ) / 2 ∧ (q 0 - Real.sqrt 3 * q 1 + ℓ) / 2 ≤ ℓ ∧
         ((q 0 - Real.sqrt 3 * q 1 + ℓ) / 2 = 0 → q 0 = ℓ / 2 ∧ q 1 = ℓ * Real.sqrt 3 / 2) ∧
         ((q 0 - Real.sqrt 3 * q 1 + ℓ) / 2 = ℓ → q 0 = ℓ ∧ q 1 = 0)) := by
      intro q ⟨hq1, hq2, hq3⟩
      have hq0 : 0 ≤ q 0 := by nlinarith only [hq1, hq2, hsq3]
      have hq0ℓ : q 0 ≤ ℓ := by nlinarith only [hq1, hq3, hsq3]
      exact ⟨⟨by nlinarith only [hq0, hq1, hsq3], by nlinarith only [hq0, hq0ℓ, hq1, hq2, hq3, h3, hsq3],
        fun h => ⟨by nlinarith only [hq0, hq1, hsq3, h], by nlinarith only [hq0, hq1, hsq3, h]⟩,
        fun h => ⟨by nlinarith only [hq0, hq0ℓ, hq1, hq2, hq3, h3, hsq3, h], by nlinarith only [hq0, hq0ℓ, hq1, hq2, hq3, h3, hsq3, h]⟩⟩,
       ⟨by nlinarith only [hq0, hq0ℓ, hq1, hq2, hq3, h3, hsq3], by nlinarith only [hq0ℓ, hq1, hsq3],
        fun h => ⟨by nlinarith only [hq0, hq0ℓ, hq1, hq2, hq3, h3, hsq3, h], by nlinarith only [hq0, hq0ℓ, hq1, hq2, hq3, h3, hsq3, h]⟩,
        fun h => ⟨by nlinarith only [hq0ℓ, hq1, hsq3, h], by nlinarith only [hq0ℓ, hq1, hsq3, h]⟩⟩⟩
    have hc := rhom_toHoriz_coords hℓp p
    fin_cases r
    · have hfeq : f = toHoriz (rhomCorner ℓ 0) (rhomCorner ℓ 1) ℓ := rfl
      rw [hfeq] at hpy ⊢; rw [hc.1] at hpy
      rcases Finset.mem_union.mp hpS with hpP | hpI
      · have hp0 : p = stdV0 ℓ := by by_contra hne; linarith [(hcone_half p hpP).1 hne]
        rw [hp0, show stdV0 ℓ = rhomCorner ℓ 0 from rfl, toHoriz_U]
        simp only [mkPt_zero]; exact ⟨le_rfl, fun _ => trivial, le_of_lt hℓp, fun h => by linarith⟩
      · rcases Finset.mem_image.mp hpI with ⟨q, hq, rfl⟩
        have hb0 := (hhalf q (hsub (Finset.mem_filter.mp hq).1)).1
        have hfx : toHoriz (rhomCorner ℓ 0) (rhomCorner ℓ 1) ℓ (reflY q) 0 = (q 0 + Real.sqrt 3 * q 1) / 2 := by
          rw [(rhom_toHoriz_coords hℓp _).2.2.2.2.1]; simp only [reflY, mkPt_zero, mkPt_one]; ring
        have hfy : toHoriz (rhomCorner ℓ 0) (rhomCorner ℓ 1) ℓ (reflY q) 1 = (Real.sqrt 3 * q 0 - q 1) / 2 := by
          rw [(rhom_toHoriz_coords hℓp _).1]; simp only [reflY, mkPt_zero, mkPt_one]; ring
        refine ⟨by rw [hfx]; exact hb0.1, fun hx => ?_, by rw [hfx]; exact hb0.2.1, fun hx => ?_⟩
        · have ⟨h0, h1⟩ := hb0.2.2.1 (by rwa [← hfx])
          apply pt_ext <;> (simp only [hfx, hfy, mkPt_zero, mkPt_one, h0, h1]; ring)
        · have ⟨h0, h1⟩ := hb0.2.2.2 (by rwa [← hfx])
          apply pt_ext
          · simp only [hfx, mkPt_zero, h0, h1]; ring_nf; simp only [h3]; ring
          · simp only [hfy, mkPt_one, h0, h1]; ring
    · have hfeq : f = toHoriz (rhomCorner ℓ 1) (rhomCorner ℓ 2) ℓ := rfl
      rw [hfeq] at hpy ⊢; rw [hc.2.1] at hpy
      rcases Finset.mem_union.mp hpS with hpP | hpI
      · have hp1 : p = stdV1 ℓ := by by_contra hne; linarith [(hcone_half p hpP).2 hne]
        have hd1 : distSq (rhomCorner ℓ 1) (rhomCorner ℓ 2) = ℓ ^ 2 := rhomCorner_distSq ℓ 1
        rw [hp1, show stdV1 ℓ = rhomCorner ℓ 2 from rfl, toHoriz_V hℓp hd1]
        simp only [mkPt_zero]; exact ⟨le_of_lt hℓp, fun h => by linarith, le_rfl, fun _ => trivial⟩
      · rcases Finset.mem_image.mp hpI with ⟨q, hq, rfl⟩
        have hb1 := (hhalf q (hsub (Finset.mem_filter.mp hq).1)).2
        have hfx : toHoriz (rhomCorner ℓ 1) (rhomCorner ℓ 2) ℓ (reflY q) 0 = (q 0 - Real.sqrt 3 * q 1 + ℓ) / 2 := by
          rw [(rhom_toHoriz_coords hℓp _).2.2.2.2.2.1]; simp only [reflY, mkPt_zero, mkPt_one]; ring
        have hfy : toHoriz (rhomCorner ℓ 1) (rhomCorner ℓ 2) ℓ (reflY q) 1 = (Real.sqrt 3 * (ℓ - q 0) - q 1) / 2 := by
          rw [(rhom_toHoriz_coords hℓp _).2.1]; simp only [reflY, mkPt_zero, mkPt_one]; ring
        refine ⟨by rw [hfx]; exact hb1.1, fun hx => ?_, by rw [hfx]; exact hb1.2.1, fun hx => ?_⟩
        · have ⟨h0, h1⟩ := hb1.2.2.1 (by rwa [← hfx])
          apply pt_ext
          · simp only [hfx, mkPt_zero, h0, h1]; ring_nf; simp only [h3]; ring
          · simp only [hfy, mkPt_one, h0, h1]; ring
        · have ⟨h0, h1⟩ := hb1.2.2.2 (by rwa [← hfx])
          apply pt_ext <;> (simp only [hfx, hfy, mkPt_zero, mkPt_one, h0, h1]; ring)
    · have hfeq : f = toHoriz (rhomCorner ℓ 2) (rhomCorner ℓ 3) ℓ := rfl
      rw [hfeq] at hpy ⊢; rw [hc.2.2.1] at hpy
      rcases Finset.mem_union.mp hpS with hpP | hpI
      · have hpT : toHoriz (rhomCorner ℓ 2) (rhomCorner ℓ 3) ℓ p ∈ stdTri ℓ := by
          have heq : toHoriz (rhomCorner ℓ 2) (rhomCorner ℓ 3) ℓ p = triAlign ℓ 1 p := by
            have := toHoriz_triCorner_eq_triAlign hℓp 1 p
            have h1 : triCorner ℓ 1 = rhomCorner ℓ 2 := rfl
            have h2 : triCorner ℓ (triNext 1) = rhomCorner ℓ 3 :=
              pt_ext (by simp [stdV2]) (by simp [stdV2])
            rwa [h1, h2] at this
          rw [heq]; exact triAlign_mem_stdTri 1 (hsub hpP)
        have hb2 := mem_stdTri_x_bounds hpT; exact ⟨hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2⟩
      · exfalso; rcases Finset.mem_image.mp hpI with ⟨q, hq, rfl⟩
        have hne : q ≠ stdV1 ℓ := fun h => by subst h; have := (Finset.mem_filter.mp hq).2; simp [stdV1] at this; linarith
        simp only [reflY, mkPt_zero, mkPt_one] at hpy; linarith [(hcone_half q (Finset.mem_filter.mp hq).1).2 hne]
    · have hfeq : f = toHoriz (rhomCorner ℓ 3) (rhomCorner ℓ 0) ℓ := rfl
      rw [hfeq] at hpy ⊢; rw [hc.2.2.2.1] at hpy
      rcases Finset.mem_union.mp hpS with hpP | hpI
      · have hpT : toHoriz (rhomCorner ℓ 3) (rhomCorner ℓ 0) ℓ p ∈ stdTri ℓ := by
          have heq : toHoriz (rhomCorner ℓ 3) (rhomCorner ℓ 0) ℓ p = triAlign ℓ 2 p := by
            have := toHoriz_triCorner_eq_triAlign hℓp 2 p
            have h1 : triCorner ℓ 2 = rhomCorner ℓ 3 :=
              pt_ext (by simp [stdV2]) (by simp [stdV2])
            have h2 : triCorner ℓ (triNext 2) = rhomCorner ℓ 0 := rfl
            rwa [h1, h2] at this
          rw [heq]; exact triAlign_mem_stdTri 2 (hsub hpP)
        have hb3 := mem_stdTri_x_bounds hpT; exact ⟨hb3.2.1, hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2⟩
      · exfalso; rcases Finset.mem_image.mp hpI with ⟨q, hq, rfl⟩
        have hne : q ≠ stdV0 ℓ := fun h => by subst h; have := (Finset.mem_filter.mp hq).2; simp [stdV0] at this; linarith
        simp only [reflY, mkPt_zero, mkPt_one] at hpy; linarith [(hcone_half q (Finset.mem_filter.mp hq).1).1 hne]
  have hBlen : B.length = k + 1 := by
    have hcard_eq : B.length = (S.filter (fun p => (f p) 1 < 1 / 2)).card := by
      unfold B; rw [botChain_length]
      have himg : (S.image f).filter (fun q => q 1 < 1 / 2) = (S.filter (fun p => (f p) 1 < 1 / 2)).image f := by
        ext q; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hq⟩; exact ⟨p, ⟨hp, hq⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hq⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hq⟩
      rw [himg, Finset.card_image_of_injective _ (toHoriz_inj hℓp (rhomCorner_distSq ℓ r))]
    rw [hcard_eq]
    have hside1_up : ∀ q ∈ P, q ≠ stdV1 ℓ → (Real.sqrt 3 * (ℓ - q 0) - q 1) / 2 < 1 / 2 → 1 / 2 ≤ q 1 := by
      intro q hqP hne hlt; by_contra hbot; push Not at hbot
      have hd := distSq_ge_one_iff.mp (hsep hqP hV1 hne)
      unfold distSq stdV1 at hd; simp only [mkPt_zero, mkPt_one, sub_zero] at hd
      have hsq_x : 3 * (ℓ - q 0) ^ 2 < 9 / 4 := by
        have h1 : Real.sqrt 3 * (ℓ - q 0) < 3 / 2 := by linarith
        have h2 : 0 ≤ Real.sqrt 3 * (ℓ - q 0) := by nlinarith [(hsub hqP).1, (hsub hqP).2.2]
        have hsq : (Real.sqrt 3 * (ℓ - q 0)) ^ 2 < (3 / 2) ^ 2 := by nlinarith
        rw [mul_pow, h3] at hsq; linarith
      nlinarith [(hsub hqP).1]
    have hside2_up : ∀ q ∈ P, q ≠ stdV0 ℓ → (Real.sqrt 3 * q 0 - q 1) / 2 < 1 / 2 → 1 / 2 ≤ q 1 := by
      intro q hqP hne hlt; by_contra hbot; push Not at hbot
      exact Finset.disjoint_left.mp (disjoint_side0_side2 hsep hsub hV0)
        (Finset.mem_filter.mpr ⟨hqP, hne, hbot⟩) (Finset.mem_filter.mpr ⟨hqP, hne, by linarith⟩)
    have htr2 : ∀ q : Pt, (triAlign ℓ 2 q) 1 = (Real.sqrt 3 * q 0 - q 1) / 2 := fun q => by simp [triAlign, rot120Tri]; ring
    have htr1 : ∀ q : Pt, (triAlign ℓ 1 q) 1 = (Real.sqrt 3 * (ℓ - q 0) - q 1) / 2 := fun q => by
      rw [← toHoriz_triCorner_eq_triAlign hℓp 1 q]
      have h1 : triCorner ℓ 1 = rhomCorner ℓ 2 := rfl
      have h2 : triCorner ℓ (triNext 1) = rhomCorner ℓ 3 := pt_ext (by simp [stdV2]) (by simp [stdV2])
      rw [h1, h2]; exact (rhom_toHoriz_coords hℓp q).2.2.1
    fin_cases r <;> dsimp only [f, rhomNext]
    · change (S.filter (fun p => (toHoriz (rhomCorner ℓ 0) (rhomCorner ℓ 1) ℓ p) 1 < 1 / 2)).card = k + 1
      have heq : S.filter (fun p => (toHoriz (rhomCorner ℓ 0) (rhomCorner ℓ 1) ℓ p) 1 < 1 / 2) =
          (P.filter (fun q => (triAlign ℓ 2 q) 1 < 1 / 2)).image reflY := by
        ext p; simp only [Finset.mem_filter, Finset.mem_image]; constructor
        · rintro ⟨hpS, hpy⟩; rw [(rhom_toHoriz_coords hℓp p).1] at hpy
          rcases Finset.mem_union.mp hpS with hpP | hpI
          · have hp0 : p = stdV0 ℓ := by by_contra hne; linarith [(hcone_half p hpP).1 hne]
            exact ⟨stdV0 ℓ, ⟨hV0, by rw [htr2]; simp [stdV0]⟩, by rw [hp0]; apply pt_ext <;> simp [reflY, stdV0]⟩
          · rcases Finset.mem_image.mp hpI with ⟨q, hq, rfl⟩
            exact ⟨q, ⟨(Finset.mem_filter.mp hq).1, by rw [htr2]; simp only [reflY, mkPt_zero, mkPt_one] at hpy; linarith⟩, rfl⟩
        · rintro ⟨q, ⟨hqP, hqy⟩, rfl⟩; rw [htr2] at hqy
          refine ⟨?_, by rw [(rhom_toHoriz_coords hℓp _).1]; simp only [reflY, mkPt_zero, mkPt_one]; linarith⟩
          by_cases hq0 : q = stdV0 ℓ
          · rw [hq0, show reflY (stdV0 ℓ) = stdV0 ℓ from pt_ext (by simp [reflY, stdV0]) (by simp [reflY, stdV0])]; exact Finset.mem_union_left _ hV0
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqP, hside2_up q hqP hq0 hqy⟩))
      rw [heq, Finset.card_image_of_injective _ hinj_refl, ← triSideCount_eq_card hℓp, hC2]
    · change (S.filter (fun p => (toHoriz (rhomCorner ℓ 1) (rhomCorner ℓ 2) ℓ p) 1 < 1 / 2)).card = k + 1
      have heq : S.filter (fun p => (toHoriz (rhomCorner ℓ 1) (rhomCorner ℓ 2) ℓ p) 1 < 1 / 2) =
          (P.filter (fun q => (triAlign ℓ 1 q) 1 < 1 / 2)).image reflY := by
        ext p; simp only [Finset.mem_filter, Finset.mem_image]; constructor
        · rintro ⟨hpS, hpy⟩; rw [(rhom_toHoriz_coords hℓp p).2.1] at hpy
          rcases Finset.mem_union.mp hpS with hpP | hpI
          · have hp1 : p = stdV1 ℓ := by by_contra hne; linarith [(hcone_half p hpP).2 hne]
            exact ⟨stdV1 ℓ, ⟨hV1, by rw [htr1]; simp [stdV1]⟩, by rw [hp1]; apply pt_ext <;> simp [reflY, stdV1]⟩
          · rcases Finset.mem_image.mp hpI with ⟨q, hq, rfl⟩
            exact ⟨q, ⟨(Finset.mem_filter.mp hq).1, by rw [htr1]; simp only [reflY, mkPt_zero, mkPt_one] at hpy; linarith⟩, rfl⟩
        · rintro ⟨q, ⟨hqP, hqy⟩, rfl⟩; rw [htr1] at hqy
          refine ⟨?_, by rw [(rhom_toHoriz_coords hℓp _).2.1]; simp only [reflY, mkPt_zero, mkPt_one]; linarith⟩
          by_cases hq1 : q = stdV1 ℓ
          · rw [hq1, show reflY (stdV1 ℓ) = stdV1 ℓ from pt_ext (by simp [reflY, stdV1]) (by simp [reflY, stdV1])]; exact Finset.mem_union_left _ hV1
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqP, hside1_up q hqP hq1 hqy⟩))
      rw [heq, Finset.card_image_of_injective _ hinj_refl, ← triSideCount_eq_card hℓp, hC1]
    · change (S.filter (fun p => (toHoriz (rhomCorner ℓ 2) (rhomCorner ℓ 3) ℓ p) 1 < 1 / 2)).card = k + 1
      have heq : S.filter (fun p => (toHoriz (rhomCorner ℓ 2) (rhomCorner ℓ 3) ℓ p) 1 < 1 / 2) =
          P.filter (fun q => (triAlign ℓ 1 q) 1 < 1 / 2) := by
        ext p; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hpS, hpy⟩; rw [(rhom_toHoriz_coords hℓp p).2.2.1] at hpy
          rcases Finset.mem_union.mp hpS with hpP | hpI
          · exact ⟨hpP, by rwa [htr1]⟩
          · exfalso; rcases Finset.mem_image.mp hpI with ⟨q, hq, rfl⟩
            have hne : q ≠ stdV1 ℓ := fun h => by subst h; have := (Finset.mem_filter.mp hq).2; simp [stdV1] at this; linarith
            simp only [reflY, mkPt_zero, mkPt_one] at hpy; linarith [(hcone_half q (Finset.mem_filter.mp hq).1).2 hne]
        · rintro ⟨hpP, hpy⟩; rw [htr1] at hpy; exact ⟨Finset.mem_union_left _ hpP, by rw [(rhom_toHoriz_coords hℓp p).2.2.1]; exact hpy⟩
      rw [heq, ← triSideCount_eq_card hℓp, hC1]
    · change (S.filter (fun p => (toHoriz (rhomCorner ℓ 3) (rhomCorner ℓ 0) ℓ p) 1 < 1 / 2)).card = k + 1
      have heq : S.filter (fun p => (toHoriz (rhomCorner ℓ 3) (rhomCorner ℓ 0) ℓ p) 1 < 1 / 2) =
          P.filter (fun q => (triAlign ℓ 2 q) 1 < 1 / 2) := by
        ext p; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hpS, hpy⟩; rw [(rhom_toHoriz_coords hℓp p).2.2.2.1] at hpy
          rcases Finset.mem_union.mp hpS with hpP | hpI
          · exact ⟨hpP, by rwa [htr2]⟩
          · exfalso; rcases Finset.mem_image.mp hpI with ⟨q, hq, rfl⟩
            have hne : q ≠ stdV0 ℓ := fun h => by subst h; have := (Finset.mem_filter.mp hq).2; simp [stdV0] at this; linarith
            simp only [reflY, mkPt_zero, mkPt_one] at hpy; linarith [(hcone_half q (Finset.mem_filter.mp hq).1).1 hne]
        · rintro ⟨hpP, hpy⟩; rw [htr2] at hpy; exact ⟨Finset.mem_union_left _ hpP, by rw [(rhom_toHoriz_coords hℓp p).2.2.2.1]; exact hpy⟩
      rw [heq, ← triSideCount_eq_card hℓp, hC2]
  have hLlen : L.length = k + 1 := by rw [rhomSideChain_length, hBlen]
  have hSr_sep : Set.Pairwise ((S.image f : Finset Pt) : Set Pt) (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb', rfl⟩
    rw [toHoriz_dist hℓp (rhomCorner_distSq ℓ r)]; exact hS_sep ha hb' (fun h => hxy (congrArg f h))
  have hSr_y0 : ∀ q ∈ S.image f, 0 ≤ q 1 := fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hS_y p hp
  have hbp := botChain_properties hℓp hSr_sep hSr_y0
    (fun q hq hqy => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact ⟨(hOpp p hp hqy).1, (hOpp p hp hqy).2.1⟩)
    (fun q hq hqy => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact ⟨(hOpp p hp hqy).2.2.1, (hOpp p hp hqy).2.2.2⟩)
    (Finset.mem_image.mpr ⟨rhomCorner ℓ r, hC_in_S r, toHoriz_U _ _ _⟩)
    (Finset.mem_image.mpr ⟨rhomCorner ℓ (rhomNext r), hC_in_S (rhomNext r), toHoriz_V hℓp (rhomCorner_distSq ℓ r)⟩)
  have hfL : ∀ (j : ℕ) (hj : j < k + 1), f (L[j]'(by rw [hLlen]; exact hj)) = B[j]'(by rw [hBlen]; exact hj) := fun j hj => by
    dsimp only [f]; rw [rhomSideChain_getElem, toHoriz_fromHoriz hℓp (rhomCorner_distSq ℓ r)]
  refine {
    hS_y := hS_y, hOpp := hOpp, hLlen := hLlen, hBlen := hBlen, hfL := hfL
    hmem := fun j hj => by
      have hmem : B[j]'(by rw [hBlen]; exact hj) ∈ S.image f := ((botChain_mem_iff _ _).mp (List.getElem_mem _)).1
      rcases Finset.mem_image.mp hmem with ⟨p, hpS, hfp⟩
      rw [rhomSideChain_getElem, ← hfp, fromHoriz_toHoriz hℓp (rhomCorner_distSq ℓ r)]; exact hpS
    hfirst := by
      rw [rhomSideChain_getElem, hbp.2.1, ← toHoriz_U (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ,
          fromHoriz_toHoriz hℓp (rhomCorner_distSq ℓ r)]
    hlast := by
      rw [rhomSideChain_getElem,
          show B[k]'(by rw [hBlen]; omega) = B[B.length - 1]'(by rw [hBlen]; omega) from list_get_eq (by omega),
          hbp.2.2.1, ← toHoriz_V hℓp (rhomCorner_distSq ℓ r), fromHoriz_toHoriz hℓp (rhomCorner_distSq ℓ r)]
    hcross := fun a b ha hb' hab => by
      rw [← toHoriz_cross2 hℓp (rhomCorner_distSq ℓ r)]
      change 0 < cross2 (f (rhomCenter ℓ)) (f (L[a]'(by rw [hLlen]; exact ha))) (f (L[b]'(by rw [hLlen]; exact hb')))
      rw [hfL a ha, hfL b hb']
      set Ba := B[a]'(by rw [hBlen]; exact ha); set Bb := B[b]'(by rw [hBlen]; exact hb')
      have hBa := (botChain_mem_iff (S.image f) Ba).mp (List.getElem_mem _)
      have hBb := (botChain_mem_iff (S.image f) Bb).mp (List.getElem_mem _)
      have hpw := List.pairwise_iff_getElem.mp (botChain_pairwise_lt hSr_sep hSr_y0)
      have hlt := hpw a b (by rw [hBlen]; exact ha) (by rw [hBlen]; exact hb') hab
      have hne : Ba ≠ Bb := fun h => by change Ba 0 < Bb 0 at hlt; rw [h] at hlt; linarith
      have ⟨hMx, hMy⟩ := rhomCorner_toHoriz_center hℓp r
      have hMeq : f (rhomCenter ℓ) = mkPt (f (rhomCenter ℓ) 0) (f (rhomCenter ℓ) 1) := pt_ext (by simp) (by simp)
      rw [hMeq]
      have hax : 0 ≤ Ba 0 := by rcases Finset.mem_image.mp hBa.1 with ⟨p, hp, hfp⟩; rw [← hfp]; exact (hOpp p hp (hfp.symm ▸ hBa.2)).1
      have hbx : Bb 0 ≤ ℓ := by rcases Finset.mem_image.mp hBb.1 with ⟨p, hp, hfp⟩; rw [← hfp]; exact (hOpp p hp (hfp.symm ▸ hBb.2)).2.2.1
      exact botLink_cross2_pos_rhom hℓgt
        (by rcases hMx with h | h <;> linarith) (by rcases hMx with h | h <;> linarith) (by linarith)
        (hSr_sep hBa.1 hBb.1 hne) hax (le_of_lt hlt) hbx (hSr_y0 _ hBa.1) hBa.2 (hSr_y0 _ hBb.1) hBb.2
  }

lemma rhomPoly_length_eq {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k) (hC1 : triSideCount ℓ P 1 = k + 1) (hC2 : triSideCount ℓ P 2 = k + 1) :
    (rhomPoly ℓ (rhomReflSet P) k).length = 4 * k := by
  have hb := fun r => (rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r).hLlen
  unfold rhomPoly
  simp only [List.length_append, List.length_take, hb]
  omega

/-- Exact edge indexing of `rhomPoly ℓ (rhomReflSet P) k`. -/
lemma rhomPoly_indexing {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k) (hC1 : triSideCount ℓ P 1 = k + 1) (hC2 : triSideCount ℓ P 2 = k + 1) :
    let S := rhomReflSet P
    let L := rhomSideChain ℓ S
    let Q := rhomPoly ℓ S k
    Q.length = 4 * k ∧
    (∀ (i : Fin Q.length),
      let r : Fin 4 := ⟨i.val / k, Nat.div_lt_of_lt_mul (by
        have := rhomPoly_length_eq hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
        have := i.isLt; dsimp only [Q, S] at *; omega)⟩
      let j : ℕ := i.val % k
      Q[i] = (L r)[j]'(by
        have := (rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r).hLlen
        have := Nat.mod_lt i.val (by omega : 0 < k); dsimp only [L, S, j] at *; omega) ∧
      Q[nextFin i] = (L r)[j + 1]'(by
        have := (rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r).hLlen
        have := Nat.mod_lt i.val (by omega : 0 < k); dsimp only [L, S, j] at *; omega)) := by
  dsimp only
  set S := rhomReflSet P; set L := rhomSideChain ℓ S; set Q := rhomPoly ℓ S k
  have hb := fun r => rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r
  have hl : ∀ r : Fin 4, ((L r).take k).length = k := fun r => by rw [List.length_take, (hb r).hLlen]; omega
  have hQlen : Q.length = 4 * k := rhomPoly_length_eq hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
  have hget : ∀ (m : ℕ) (hm : m < Q.length),
      Q[m]'hm = (L ⟨m / k, Nat.div_lt_of_lt_mul (by omega)⟩)[m % k]'(by rw [(hb _).hLlen]; have := Nat.mod_lt m (by omega : 0 < k); omega) := by
    intro m hm
    have hdiv_lt : m / k < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hrem_lt : m % k < k := Nat.mod_lt m (by omega)
    have hm_eq : m = (m / k) * k + m % k := by have := Nat.div_add_mod m k; linarith
    have hm' : m < ((L 0).take k ++ (L 1).take k ++ (L 2).take k ++ (L 3).take k).length := by
      simp only [List.length_append, hl]; rw [hQlen] at hm; omega
    have hq_cases : m / k = 0 ∨ m / k = 1 ∨ m / k = 2 ∨ m / k = 3 := by
      generalize hq : m / k = q at hdiv_lt
      omega
    rcases hq_cases with hd | hd | hd | hd
    · rw [hd] at hm_eq
      have hfin : (⟨m / k, hdiv_lt⟩ : Fin 4) = 0 := Fin.ext hd
      simp only [hfin]
      change ((L 0).take k ++ (L 1).take k ++ (L 2).take k ++ (L 3).take k)[m]'hm' = _
      rw [List.getElem_append_left (by simp only [List.length_append, hl]; omega),
          List.getElem_append_left (by simp only [List.length_append, hl]; omega),
          List.getElem_append_left (by rw [hl 0]; omega), List.getElem_take]
      exact list_get_eq (by omega)
    · rw [hd] at hm_eq
      have hfin : (⟨m / k, hdiv_lt⟩ : Fin 4) = 1 := Fin.ext hd
      simp only [hfin]
      change ((L 0).take k ++ (L 1).take k ++ (L 2).take k ++ (L 3).take k)[m]'hm' = _
      rw [List.getElem_append_left (by simp only [List.length_append, hl]; omega),
          List.getElem_append_left (by simp only [List.length_append, hl]; omega),
          List.getElem_append_right (by rw [hl 0]; omega), List.getElem_take]
      exact list_get_eq (by rw [hl 0]; omega)
    · rw [hd] at hm_eq
      have hfin : (⟨m / k, hdiv_lt⟩ : Fin 4) = 2 := Fin.ext hd
      simp only [hfin]
      change ((L 0).take k ++ (L 1).take k ++ (L 2).take k ++ (L 3).take k)[m]'hm' = _
      rw [List.getElem_append_left (by simp only [List.length_append, hl]; omega),
          List.getElem_append_right (by simp only [List.length_append, hl]; omega), List.getElem_take]
      exact list_get_eq (by simp only [List.length_append, hl]; omega)
    · rw [hd] at hm_eq
      have hfin : (⟨m / k, hdiv_lt⟩ : Fin 4) = 3 := Fin.ext hd
      simp only [hfin]
      change ((L 0).take k ++ (L 1).take k ++ (L 2).take k ++ (L 3).take k)[m]'hm' = _
      rw [List.getElem_append_right (by simp only [List.length_append, hl]; omega), List.getElem_take]
      exact list_get_eq (by simp only [List.length_append, hl]; omega)
  refine ⟨hQlen, ?_⟩
  change ∀ i : Fin Q.length, _
  intro i
  refine ⟨hget i.val i.isLt, ?_⟩
  set r : Fin 4 := ⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩
  set j : ℕ := i.val % k
  have hj : j < k := Nat.mod_lt i.val (by omega)
  have hi_eq : i.val = r.val * k + j := by have := Nat.div_add_mod i.val k; dsimp only [r, j]; linarith
  change Q[(nextFin i).val]'(nextFin i).isLt = _
  rw [hget (nextFin i).val (nextFin i).isLt]
  by_cases hjk : j + 1 < k
  · have hmod : (nextFin i).val = r.val * k + (j + 1) := by
      have hltQ : i.val + 1 < Q.length := by have := r.isLt; nlinarith [hQlen, hi_eq]
      dsimp only [nextFin]; rw [Nat.mod_eq_of_lt hltQ]; omega
    have hdiv : (nextFin i).val / k = r.val := by rw [hmod]; exact mul_add_div_right r.val (j + 1) k (by omega) hjk
    have hrem : (nextFin i).val % k = j + 1 := by rw [hmod]; exact mul_add_mod_right r.val (j + 1) k hjk
    have hr_fin : (⟨(nextFin i).val / k, Nat.div_lt_of_lt_mul (by have := (nextFin i).isLt; omega)⟩ : Fin 4) = r := Fin.ext hdiv
    simp only [hr_fin]; exact list_get_eq hrem
  · have hjeq : j + 1 = k := by omega
    have hdiv : (nextFin i).val / k = (r.val + 1) % 4 := by
      dsimp only [nextFin]
      by_cases hr3 : r.val < 3
      · have hltQ : i.val + 1 < Q.length := by nlinarith [hQlen, hi_eq]
        rw [Nat.mod_eq_of_lt hltQ, show i.val + 1 = (r.val + 1) * k by nlinarith [hi_eq],
            Nat.mul_div_cancel _ (by omega), Nat.mod_eq_of_lt (by omega)]
      · have hr_eq : r.val = 3 := by have := r.isLt; omega
        have heqQ : i.val + 1 = Q.length := by nlinarith [hQlen, hi_eq, hr_eq]
        rw [heqQ, Nat.mod_self, Nat.zero_div, hr_eq]
    have hrem : (nextFin i).val % k = 0 := by
      dsimp only [nextFin]
      by_cases hr3 : r.val < 3
      · have hltQ : i.val + 1 < Q.length := by nlinarith [hQlen, hi_eq]
        rw [Nat.mod_eq_of_lt hltQ, show i.val + 1 = (r.val + 1) * k by nlinarith [hi_eq], Nat.mul_mod_left]
      · have hr_eq : r.val = 3 := by have := r.isLt; omega
        have heqQ : i.val + 1 = Q.length := by nlinarith [hQlen, hi_eq, hr_eq]
        rw [heqQ, Nat.mod_self, Nat.zero_mod]
    have hr_fin : (⟨(nextFin i).val / k, Nat.div_lt_of_lt_mul (by have := (nextFin i).isLt; omega)⟩ : Fin 4) = rhomNext r := Fin.ext hdiv
    simp only [hr_fin]
    rw [show (L (rhomNext r))[(nextFin i).val % k]'(by rw [(hb _).hLlen]; omega) =
        (L (rhomNext r))[0]'(by rw [(hb _).hLlen]; omega) from list_get_eq hrem, (hb (rhomNext r)).hfirst,
        show (L r)[j + 1]'(by rw [(hb r).hLlen]; omega) = (L r)[k]'(by rw [(hb r).hLlen]; omega) from list_get_eq hjeq,
        (hb r).hlast]

set_option maxHeartbeats 600000 in
/-- `rhomPoly ℓ (rhomReflSet P) k` is strictly star-shaped about `rhomCenter ℓ` and encloses all of `S`. -/
lemma rhomPoly_starPoly {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k) (hC1 : triSideCount ℓ P 1 = k + 1) (hC2 : triSideCount ℓ P 2 = k + 1) :
    let S := rhomReflSet P
    let Q := rhomPoly ℓ S k
    Q.toFinset ⊆ S ∧
    StarPoly (rhomCenter ℓ) Q ∧
    (∀ p ∈ S, p ∈ starRegion (rhomCenter ℓ) Q) ∧
    (∀ p ∈ S \ Q.toFinset, ∀ e ∈ polyEdgeSet Q, p ∉ edgeInt e) := by
  dsimp only
  have hℓp : 0 < ℓ := (counterexample_basic hk hℓ_lt hcard hsep hsub).1
  have hℓgt : 11 / 4 < ℓ := (counterexample_basic hk hℓ_lt hcard hsep hsub).2.2.2.2.2.2.1
  have ⟨_, hS_sep, _, _, _, _, _⟩ := rhomReflSet_basic hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0
  have hb := fun r => rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r
  have ⟨hQlen, hQ_edge⟩ := rhomPoly_indexing hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
  set M := rhomCenter ℓ; set S := rhomReflSet P; set L := rhomSideChain ℓ S; set Q := rhomPoly ℓ S k
  let secOf : Fin Q.length → ℕ := fun i => i.val / k
  have hsec_lt : ∀ i, secOf i < 4 := fun i => Nat.div_lt_of_lt_mul (by have := i.isLt; omega)
  have ⟨hC_ccw, hC_cover, hC_disj, _⟩ := rhomCorner_sector_props hℓp
  have hQ_in_sec : ∀ i : Fin Q.length,
      let r : Fin 4 := ⟨secOf i, hsec_lt i⟩
      let r1 : Fin 4 := ⟨(r.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      0 ≤ cross2 M (rhomCorner ℓ r) Q[i] ∧ 0 < cross2 M Q[i] (rhomCorner ℓ r1) ∧
      0 < cross2 M (rhomCorner ℓ r) Q[nextFin i] ∧ 0 ≤ cross2 M Q[nextFin i] (rhomCorner ℓ r1) := by
    intro i; dsimp only [secOf]
    set r : Fin 4 := ⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩
    set j : ℕ := i.val % k
    have hj : j < k := Nat.mod_lt i.val (by omega)
    rw [(hQ_edge i).1, (hQ_edge i).2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hj0 : j = 0
      · rw [show (L r)[j]'(by rw [(hb r).hLlen]; omega) = (L r)[0]'(by rw [(hb r).hLlen]; omega) from list_get_eq hj0,
            (hb r).hfirst]; unfold cross2; linarith
      · rw [← (hb r).hfirst]; exact le_of_lt ((hb r).hcross 0 j (by omega) (by omega) (by omega))
    · change 0 < cross2 M ((L r)[j]'(by rw [(hb r).hLlen]; omega)) (rhomCorner ℓ (rhomNext r))
      rw [← (hb r).hlast]; exact (hb r).hcross j k (by omega) (by omega) hj
    · rw [← (hb r).hfirst]; exact (hb r).hcross 0 (j + 1) (by omega) (by omega) (by omega)
    · change 0 ≤ cross2 M ((L r)[j + 1]'(by rw [(hb r).hLlen]; omega)) (rhomCorner ℓ (rhomNext r))
      by_cases hjl : j + 1 = k
      · rw [show (L r)[j + 1]'(by rw [(hb r).hLlen]; omega) = (L r)[k]'(by rw [(hb r).hLlen]; omega) from list_get_eq hjl,
            (hb r).hlast]; unfold cross2; linarith
      · rw [← (hb r).hlast]; exact le_of_lt ((hb r).hcross (j + 1) k (by omega) (by omega) (by omega))
  have hccw : ∀ i : Fin Q.length, 0 < cross2 M Q[i] Q[nextFin i] := fun i => by
    rw [(hQ_edge i).1, (hQ_edge i).2]
    have hj := Nat.mod_lt i.val (by omega : 0 < k)
    exact (hb _).hcross (i.val % k) (i.val % k + 1) (by omega) (by omega) (by omega)
  have hmono : ∀ i j : Fin Q.length, secOf i = secOf j → i.val < j.val → 0 < cross2 M Q[i] Q[j] := by
    intro i j hsec hij
    rw [(hQ_edge i).1, (hQ_edge j).1]
    have hr_eq : (⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩ : Fin 4) =
        ⟨j.val / k, Nat.div_lt_of_lt_mul (by have := j.isLt; omega)⟩ := Fin.ext hsec
    simp only [hr_eq]
    have hlt_mod : i.val % k < j.val % k := by
      have hi := Nat.div_add_mod i.val k; have hj := Nat.div_add_mod j.val k
      dsimp only [secOf] at hsec; nlinarith
    exact (hb _).hcross _ _ (by have := Nat.mod_lt i.val (by omega : 0 < k); omega)
      (by have := Nat.mod_lt j.val (by omega : 0 < k); omega) hlt_mod
  have hnodup : Q.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro i j heq; change Q[i] = Q[j] at heq; by_contra hne
    by_cases hsec : secOf i = secOf j
    · rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hmono i j hsec hlt; rw [heq] at this; unfold cross2 at this; linarith
      · have := hmono j i hsec.symm hgt; rw [heq] at this; unfold cross2 at this; linarith
    · set ri : Fin 4 := ⟨secOf i, hsec_lt i⟩; set rj : Fin 4 := ⟨secOf j, hsec_lt j⟩
      have hQi := hQ_in_sec i; have hQj := hQ_in_sec j
      have hneM : Q[i] ≠ M := fun h => by have := hccw i; rw [h] at this; unfold cross2 at this; linarith
      rw [← heq] at hQj
      rcases hC_disj ri rj (fun h => hsec (congrArg Fin.val h)) Q[i] hneM hQi.1 (le_of_lt hQi.2.1) hQj.1 (le_of_lt hQj.2.1) with ⟨hr, h0⟩ | ⟨hr, h0⟩
      · have hr1 : rj = ⟨(ri.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ := Fin.ext hr
        rw [hr1] at h0; have hq := hQi.2.1; unfold cross2 at h0 hq; linarith
      · have hr1 : ri = ⟨(rj.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ := Fin.ext hr
        rw [hr1] at h0; have hq := hQj.2.1; unfold cross2 at h0 hq; linarith
  have hedge_sec : ∀ i : Fin Q.length,
      (secOf (nextFin i) = secOf i ∧ i.val + 1 = (nextFin i).val) ∨
      (Q[nextFin i] = rhomCorner ℓ ⟨(secOf i + 1) % 4, Nat.mod_lt _ (by omega)⟩ ∧
        ∀ j : Fin Q.length, secOf j = secOf i → j.val ≤ i.val) := by
    intro i; dsimp only [secOf]
    have hj_lt := Nat.mod_lt i.val (by omega : 0 < k); have hi_eq := Nat.div_add_mod i.val k
    by_cases hjk : i.val % k + 1 < k
    · left
      have hltQ : i.val + 1 < Q.length := by
        have hdiv4 : i.val / k < 4 := Nat.div_lt_of_lt_mul (show i.val < k * 4 by have := i.isLt; omega)
        nlinarith [hQlen, hi_eq]
      have hnv : (nextFin i).val = i.val + 1 := by dsimp only [nextFin]; exact Nat.mod_eq_of_lt hltQ
      rw [hnv]
      exact ⟨by rw [show i.val + 1 = (i.val / k) * k + (i.val % k + 1) by linarith]; exact mul_add_div_right _ _ _ (by omega) hjk, rfl⟩
    · right
      refine ⟨?_, fun j hj => by have := Nat.div_add_mod j.val k; have := Nat.mod_lt j.val (by omega : 0 < k); nlinarith⟩
      rw [(hQ_edge i).2, show (L _)[i.val % k + 1]'(by rw [(hb _).hLlen]; omega) = (L _)[k]'(by rw [(hb _).hLlen]; omega) from list_get_eq (by omega),
          (hb _).hlast]; rfl
  have hC_start : ∀ r : Fin 4, ∃ i : Fin Q.length, secOf i = r.val ∧ Q[i] = rhomCorner ℓ r := by
    intro r
    have hlt : r.val * k < Q.length := by rw [hQlen]; exact Nat.mul_lt_mul_of_pos_right r.isLt (by omega)
    refine ⟨⟨r.val * k, hlt⟩, by dsimp only [secOf]; exact Nat.mul_div_cancel _ (by omega), ?_⟩
    rw [(hQ_edge ⟨r.val * k, hlt⟩).1]
    have hr_fin : (⟨(r.val * k) / k, Nat.div_lt_of_lt_mul (by have := r.isLt; nlinarith)⟩ : Fin 4) = r := Fin.ext (Nat.mul_div_cancel _ (by omega))
    simp only [hr_fin]
    rw [show (L r)[(r.val * k) % k]'(by rw [(hb r).hLlen]; have := Nat.mod_lt (r.val * k) (by omega : 0 < k); omega) =
        (L r)[0]'(by rw [(hb r).hLlen]; omega) from list_get_eq (Nat.mul_mod_left _ _), (hb r).hfirst]
  have hstar : StarPoly M Q :=
    starPoly_of_sector_order (by omega) hnodup hccw secOf 4 (by omega) hsec_lt
      (rhomCorner ℓ) hC_ccw hC_cover hC_disj hQ_in_sec hmono hedge_sec hC_start
  have hQ_sub : Q.toFinset ⊆ S := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    change Q[(⟨i, hi⟩ : Fin Q.length)] ∈ S
    rw [(hQ_edge ⟨i, hi⟩).1]; exact (hb _).hmem _ (by dsimp only; have := Nat.mod_lt i (by omega : 0 < k); omega)
  have hL_in_Q : ∀ (r : Fin 4) (j : ℕ) (hj : j < k + 1), (L r)[j]'(by rw [(hb r).hLlen]; exact hj) ∈ Q.toFinset := by
    intro r j hj; rw [List.mem_toFinset]
    by_cases hjk : j = k
    · rw [show (L r)[j]'(by rw [(hb r).hLlen]; exact hj) = (L r)[k]'(by rw [(hb r).hLlen]; omega) from list_get_eq hjk, (hb r).hlast]
      obtain ⟨i₀, _, hi₀⟩ := hC_start (rhomNext r); rw [← hi₀]; exact List.getElem_mem _
    · have hj' : j < k := by omega
      have hlt : r.val * k + j < Q.length := by rw [hQlen]; have := r.isLt; nlinarith
      have h1 := (hQ_edge ⟨r.val * k + j, hlt⟩).1
      have hr_fin : (⟨(r.val * k + j) / k, Nat.div_lt_of_lt_mul (by have := r.isLt; nlinarith)⟩ : Fin 4) = r :=
        Fin.ext (mul_add_div_right r.val j k (by omega) (by omega))
      simp only [hr_fin] at h1
      rw [show (L r)[(r.val * k + j) % k]'(by rw [(hb r).hLlen]; have := Nat.mod_lt (r.val * k + j) (by omega : 0 < k); omega) =
          (L r)[j]'(by rw [(hb r).hLlen]; exact hj) from list_get_eq (mul_add_mod_right r.val j k (by omega))] at h1
      rw [← h1]; exact List.getElem_mem _
  have hreg := mem_starRegion_of_sideChains hℓp hstar (V := S) (by
    intro i
    set r : Fin 4 := ⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩
    set j : ℕ := i.val % k
    have hj : j < k := Nat.mod_lt i.val (by omega)
    set fr := toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ
    set Sr := S.image fr; set Br := botChain Sr
    have hbr := hb r
    have hSr_sep : Set.Pairwise (Sr : Set Pt) (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy; simp only [Sr, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb', rfl⟩
      rw [toHoriz_dist hℓp (rhomCorner_distSq ℓ r)]; exact hS_sep ha hb' (fun h => hxy (congrArg fr h))
    have hSr_y0 : ∀ q ∈ Sr, 0 ≤ q 1 := fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hbr.hS_y p hp
    have hfrL : ∀ (m : ℕ) (hm : m < k + 1), fr ((L r)[m]'(by rw [hbr.hLlen]; exact hm)) = Br[m]'(by rw [hbr.hBlen]; exact hm) :=
      hbr.hfL
    refine ⟨rhomCorner ℓ r, rhomCorner ℓ (rhomNext r), rhomCorner_distSq ℓ r, ?_, ?_, ?_, ?_⟩
    · change 1 / 2 < (fr M) 1; rw [(rhomCorner_toHoriz_center hℓp r).2]; nlinarith [sqrt3_gt]
    · rw [(hQ_edge i).1]; change (fr ((L r)[j]'(by rw [hbr.hLlen]; omega))) 1 < 1 / 2
      rw [hfrL j (by omega)]; exact ((botChain_mem_iff Sr _).mp (List.getElem_mem _)).2
    · rw [(hQ_edge i).2]; change (fr ((L r)[j + 1]'(by rw [hbr.hLlen]; omega))) 1 < 1 / 2
      rw [hfrL (j + 1) (by omega)]; exact ((botChain_mem_iff Sr _).mp (List.getElem_mem _)).2
    · intro p hpS hpy
      have hfpS : fr p ∈ Sr := Finset.mem_image_of_mem _ hpS
      have hfpB : fr p ∈ Br := (botChain_mem_iff Sr _).mpr ⟨hfpS, hpy⟩
      obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hfpB
      have hmk : m < k + 1 := by rw [← hbr.hBlen]; exact hm
      have hp_eq_L : p = (L r)[m]'(by rw [hbr.hLlen]; exact hmk) := by
        apply toHoriz_inj hℓp (rhomCorner_distSq ℓ r)
        change fr p = fr ((L r)[m]'(by rw [hbr.hLlen]; exact hmk)); rw [hfrL m hmk, hmeq]
      have hpw := List.pairwise_iff_getElem.mp (botChain_pairwise_lt hSr_sep hSr_y0)
      refine ⟨by rw [hp_eq_L]; exact hL_in_Q r m hmk, ?_, ?_, ?_, ?_, ?_⟩
      · intro hlt; change (fr p) 0 < (fr Q[i]) 0 at hlt; rw [(hQ_edge i).1, hfrL j (by omega), ← hmeq] at hlt
        have hmj : m < j := by
          by_contra hge'; push Not at hge'
          rcases eq_or_lt_of_le hge' with rfl | hjm; linarith; linarith [hpw j m (by rw [hbr.hBlen]; omega) hm hjm]
        have hc := hbr.hcross m j hmk (by omega) hmj
        rw [← hp_eq_L, ← (hQ_edge i).1] at hc; unfold cross2 at hc ⊢; linarith
      · intro hgt; change (fr Q[nextFin i]) 0 < (fr p) 0 at hgt; rw [(hQ_edge i).2, hfrL (j + 1) (by omega), ← hmeq] at hgt
        have hjm : j + 1 < m := by
          by_contra hle'; push Not at hle'
          rcases eq_or_lt_of_le hle' with rfl | hmj; linarith; linarith [hpw m (j + 1) hm (by rw [hbr.hBlen]; omega) hmj]
        have hc := hbr.hcross (j + 1) m (by omega) hmk hjm
        rw [← hp_eq_L, ← (hQ_edge i).2] at hc; unfold cross2 at hc ⊢; linarith
      · change (fr p) 0 ≤ (fr Q[i]) 0 ∨ (fr Q[nextFin i]) 0 ≤ (fr p) 0
        rw [(hQ_edge i).1, (hQ_edge i).2, hfrL j (by omega), hfrL (j + 1) (by omega)]
        exact botChain_no_between hSr_sep hSr_y0 (by rw [hbr.hBlen]; omega) hfpS hpy
      · intro hx; change (fr p) 0 = (fr Q[i]) 0 at hx; rw [(hQ_edge i).1, hfrL j (by omega)] at hx
        have hfeq := botChain_x_inj hSr_sep hSr_y0 hfpB (List.getElem_mem _) hx
        apply toHoriz_inj hℓp (rhomCorner_distSq ℓ r)
        change fr p = fr Q[i]; rw [(hQ_edge i).1, hfrL j (by omega)]; exact hfeq
      · intro hx; change (fr p) 0 = (fr Q[nextFin i]) 0 at hx; rw [(hQ_edge i).2, hfrL (j + 1) (by omega)] at hx
        have hfeq := botChain_x_inj hSr_sep hSr_y0 hfpB (List.getElem_mem _) hx
        apply toHoriz_inj hℓp (rhomCorner_distSq ℓ r)
        change fr p = fr Q[nextFin i]; rw [(hQ_edge i).2, hfrL (j + 1) (by omega)]; exact hfeq)
  exact ⟨hQ_sub, hstar, hreg.1, hreg.2⟩

/-- Split any sum over edges of `rhomPoly ℓ (rhomReflSet P) k` into its 4 side chains. -/
private lemma rhomPoly_sum_edges {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k) (hC1 : triSideCount ℓ P 1 = k + 1) (hC2 : triSideCount ℓ P 2 = k + 1)
    (g : Pt → Pt → ℝ) :
    let S := rhomReflSet P
    let Q := rhomPoly ℓ S k
    let L := rhomSideChain ℓ S
    ∑ i : Fin Q.length, g Q[i] Q[nextFin i] =
      ∑ r : Fin 4, ∑ j : Fin k,
        g ((L r)[j.val]'(by rw [(rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r).hLlen]; omega))
          ((L r)[j.val + 1]'(by rw [(rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r).hLlen]; omega)) := by
  dsimp only
  set S := rhomReflSet P; set Q := rhomPoly ℓ S k; set L := rhomSideChain ℓ S
  have hb := fun r => rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r
  have ⟨hQlen, hQ_edge⟩ := rhomPoly_indexing hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
  change Q.length = 4 * k at hQlen
  have heq := Fintype.sum_equiv (finCongr hQlen)
    (fun i : Fin Q.length => g Q[i] Q[nextFin i])
    (fun i : Fin (4 * k) =>
      g Q[(⟨i.val, by omega⟩ : Fin Q.length)] Q[nextFin (⟨i.val, by omega⟩ : Fin Q.length)])
    (fun _ => rfl)
  rw [heq, sum_fin_four_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  have hge := hQ_edge ⟨r.val * k + j.val, by rw [hQlen]; have := r.isLt; have := j.isLt; nlinarith⟩
  rw [hge.1, hge.2]
  have hr_fin : (⟨(r.val * k + j.val) / k, Nat.div_lt_of_lt_mul (by have := r.isLt; have := j.isLt; nlinarith)⟩ : Fin 4) = r :=
    Fin.ext (mul_add_div_right r.val j.val k (by omega) j.isLt)
  simp only [hr_fin]
  have hrem_lt : (r.val * k + j.val) % k < k := Nat.mod_lt _ (by omega)
  rw [show (L r)[(r.val * k + j.val) % k]'(by rw [(hb r).hLlen]; omega) = (L r)[j.val]'(by rw [(hb r).hLlen]; omega) from
        list_get_eq (mul_add_mod_right r.val j.val k j.isLt),
      show (L r)[(r.val * k + j.val) % k + 1]'(by rw [(hb r).hLlen]; omega) = (L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega) from
        list_get_eq (by rw [mul_add_mod_right r.val j.val k j.isLt])]

/-- Abstract single-link `< √3` bound for a side chain of `k` links summing to `ℓ + DG`. -/
lemma link_lt_sqrt3_of_sum_le {k : ℕ} {ℓ DG : ℝ} (hℓ_lt : ℓ < k) (hDG_lt : DG < Real.sqrt 3 - 1)
    {L : List Pt} (hLlen : L.length = k + 1)
    (hge1 : ∀ (m : ℕ) (hm : m < k), 1 ≤ dist (L[m]'(by omega)) (L[m + 1]'(by omega)))
    (hsum : ∑ m : Fin k, dist (L[m.val]'(by omega)) (L[m.val + 1]'(by omega)) = ℓ + DG)
    (j : ℕ) (hj : j < k) :
    dist (L[j]'(by omega)) (L[j + 1]'(by omega)) < Real.sqrt 3 := by
  let g : Fin k → ℝ := fun m => dist (L[m.val]'(by omega)) (L[m.val + 1]'(by omega)) - 1
  have hterm_le : g ⟨j, hj⟩ ≤ ∑ m : Fin k, g m :=
    Finset.single_le_sum (fun m _ => by dsimp only [g]; linarith [hge1 m.val m.isLt])
      (Finset.mem_univ (⟨j, hj⟩ : Fin k))
  have hsum_eq : ∑ m : Fin k, g m = ℓ + DG - (k : ℝ) := by
    dsimp only [g]
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  dsimp only [g] at hterm_le
  linarith

set_option maxHeartbeats 800000 in
/-- Area, perimeter, height, `Eb`, and link-length `< √3` bounds for `rhomPoly ℓ (rhomReflSet P) k`. -/
lemma rhomPoly_area_perim {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k) (hC1 : triSideCount ℓ P 1 = k + 1) (hC2 : triSideCount ℓ P 2 = k + 1) :
    let S := rhomReflSet P
    let Q := rhomPoly ℓ S k
    let L := rhomSideChain ℓ S
    ∃ (Eb Hsum : ℝ),
      0 ≤ Eb ∧ Eb ≤ rhomSurplus ℓ S.card ∧ 0 ≤ Hsum ∧
      Hsum = ∑ r : Fin 4, ∑ j : Fin k, (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ
        ((L r)[j.val]'(by rw [(rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r).hLlen]; omega))) 1 ∧
      2 * (Real.sqrt 3 - 1) * Hsum ≤ Eb ∧
      polyPerim Q - 4 * ℓ ≤ 2 * (2 - Real.sqrt 3) * Hsum ∧
      4 * polySignedArea Q / Real.sqrt 3 - (2 * (S.card : ℝ) - (Q.length : ℝ) - 2) =
        rhomSurplus ℓ S.card - Eb - (polyPerim Q - (Q.length : ℝ)) ∧
      (∀ i : Fin Q.length, dist Q[i] Q[nextFin i] < Real.sqrt 3) := by
  dsimp only
  have hℓp : 0 < ℓ := (counterexample_basic hk hℓ_lt hcard hsep hsub).1
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs31 : 0 < Real.sqrt 3 - 1 := by nlinarith [h3]
  set M := rhomCenter ℓ; set S := rhomReflSet P; set L := rhomSideChain ℓ S; set Q := rhomPoly ℓ S k
  have ⟨_, hS_sep, _, _, hE0_lt2, _, hC_in_S⟩ := rhomReflSet_basic hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0
  have hb := fun r => rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r
  have ⟨hQlen, hQ_edge⟩ := rhomPoly_indexing hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
  have ⟨hQ_sub, hstar, hVin, _⟩ := rhomPoly_starPoly hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
  change Q.length = 4 * k at hQlen
  change Q.toFinset ⊆ S at hQ_sub
  change StarPoly M Q at hstar
  change ∀ p ∈ S, p ∈ starRegion M Q at hVin
  set f : Fin 4 → Pt → Pt := fun r => toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ
  set Br : Fin 4 → List Pt := fun r => botChain (S.image (f r))
  have hbp : ∀ r, 2 ≤ (Br r).length ∧
      (Br r)[0]'(by rw [(hb r).hBlen]; omega) = mkPt 0 0 ∧
      (Br r)[(Br r).length - 1]'(by rw [(hb r).hBlen]; omega) = mkPt ℓ 0 ∧
      (∑ i : Fin ((Br r).length - 1), (((Br r)[i.val + 1]'(by omega)) 0 - ((Br r)[i.val]'(by omega)) 0) = ℓ) ∧
      (∑ i : Fin ((Br r).length - 1), (((Br r)[i.val]'(by omega)) 1 + ((Br r)[i.val + 1]'(by omega)) 1) =
        2 * ∑ i : Fin (Br r).length, ((Br r)[i] 1)) ∧
      ((Real.sqrt 3 - 1) * (∑ i : Fin (Br r).length, ((Br r)[i] 1)) ≤
        ∑ i : Fin ((Br r).length - 1),
          ((((Br r)[i.val + 1]'(by omega)) 0 - ((Br r)[i.val]'(by omega)) 0) *
            (((Br r)[i.val]'(by omega)) 1 + ((Br r)[i.val + 1]'(by omega)) 1) / Real.sqrt 3 -
           (dist ((Br r)[i.val]'(by omega)) ((Br r)[i.val + 1]'(by omega)) -
            (((Br r)[i.val + 1]'(by omega)) 0 - ((Br r)[i.val]'(by omega)) 0)) / 2)) ∧
      (∑ i : Fin ((Br r).length - 1),
          (dist ((Br r)[i.val]'(by omega)) ((Br r)[i.val + 1]'(by omega)) -
           (((Br r)[i.val + 1]'(by omega)) 0 - ((Br r)[i.val]'(by omega)) 0)) ≤
        2 * (2 - Real.sqrt 3) * (∑ i : Fin (Br r).length, ((Br r)[i] 1))) := by
    intro r
    have hSr_sep : Set.Pairwise ((S.image (f r) : Finset Pt) : Set Pt) (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb', rfl⟩
      rw [toHoriz_dist hℓp (rhomCorner_distSq ℓ r)]; exact hS_sep ha hb' (fun h => hxy (congrArg (f r) h))
    exact botChain_properties hℓp hSr_sep
      (fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact (hb r).hS_y p hp)
      (fun q hq hqy => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact ⟨((hb r).hOpp p hp hqy).1, ((hb r).hOpp p hp hqy).2.1⟩)
      (fun q hq hqy => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact ⟨((hb r).hOpp p hp hqy).2.2.1, ((hb r).hOpp p hp hqy).2.2.2⟩)
      (Finset.mem_image.mpr ⟨rhomCorner ℓ r, hC_in_S r, toHoriz_U _ _ _⟩)
      (Finset.mem_image.mpr ⟨rhomCorner ℓ (rhomNext r), hC_in_S (rhomNext r), toHoriz_V hℓp (rhomCorner_distSq ℓ r)⟩)
  let Hr : Fin 4 → ℝ := fun r => ∑ j : Fin (Br r).length, ((Br r)[j] 1)
  let DGr : Fin 4 → ℝ := fun r =>
    ∑ j : Fin ((Br r).length - 1),
      (dist ((Br r)[j.val]'(by omega)) ((Br r)[j.val + 1]'(by omega)) -
       (((Br r)[j.val + 1]'(by omega)) 0 - ((Br r)[j.val]'(by omega)) 0))
  let Fr : Fin 4 → ℝ := fun r =>
    ∑ j : Fin ((Br r).length - 1),
      ((((Br r)[j.val + 1]'(by omega)) 0 - ((Br r)[j.val]'(by omega)) 0) *
        (((Br r)[j.val]'(by omega)) 1 + ((Br r)[j.val + 1]'(by omega)) 1) / Real.sqrt 3 -
       (dist ((Br r)[j.val]'(by omega)) ((Br r)[j.val + 1]'(by omega)) -
        (((Br r)[j.val + 1]'(by omega)) 0 - ((Br r)[j.val]'(by omega)) 0)) / 2)
  have hHr_nn : ∀ r : Fin 4, 0 ≤ Hr r := fun r => Finset.sum_nonneg fun j _ => by
    have hmem := ((botChain_mem_iff _ _).mp (List.getElem_mem j.isLt)).1
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hfp⟩
    change 0 ≤ ((Br r)[j.val]'j.isLt) 1; rw [← hfp]; exact (hb r).hS_y p hp
  have hFr_nn : ∀ r : Fin 4, 0 ≤ Fr r := fun r => by nlinarith [hHr_nn r, (hbp r).2.2.2.2.2.1, hs31]
  have hHr_eq_k : ∀ r : Fin 4, Hr r = ∑ j : Fin k, (f r ((L r)[j.val]'(by rw [(hb r).hLlen]; omega))) 1 := by
    intro r; dsimp only [Hr]
    have h1 := Fintype.sum_equiv (finCongr (hb r).hBlen) (fun j : Fin (Br r).length => (Br r)[j] 1)
      (fun j : Fin (k + 1) => ((Br r)[j.val]'(by rw [(hb r).hBlen]; exact j.isLt)) 1) (fun _ => rfl)
    rw [h1, Fin.sum_univ_castSucc]
    have hlast0 : ((Br r)[k]'(by rw [(hb r).hBlen]; omega)) 1 = 0 := by
      rw [show (Br r)[k]'(by rw [(hb r).hBlen]; omega) = (Br r)[(Br r).length - 1]'(by rw [(hb r).hBlen]; omega) from list_get_eq (by rw [(hb r).hBlen]; omega),
          (hbp r).2.2.1]; simp
    simp only [Fin.val_last]; rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((Br r)[j.val]'(by rw [(hb r).hBlen]; omega)) 1 =
      (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ ((rhomSideChain ℓ (rhomReflSet P) r)[j.val]'(by rw [(hb r).hLlen]; omega))) 1
    rw [(hb r).hfL j.val (by omega)]
  have hSide_area : ∀ r : Fin 4,
      cross2 M (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) -
        ∑ j : Fin k, cross2 M ((L r)[j.val]'(by rw [(hb r).hLlen]; omega)) ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega)) =
      Real.sqrt 3 * Fr r + Real.sqrt 3 / 2 * DGr r := by
    intro r
    have h1 := horizontal_chain_area_loss (f r M) ℓ (Br r) (hbp r).1 (hbp r).2.1 (hbp r).2.2.1
    have hcr0 : cross2 (f r M) (mkPt 0 0) (mkPt ℓ 0) = cross2 M (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) := by
      rw [← toHoriz_U (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ,
          ← toHoriz_V hℓp (rhomCorner_distSq ℓ r), toHoriz_cross2 hℓp (rhomCorner_distSq ℓ r)]
    have hsum_eq : ∑ j : Fin k, cross2 M ((L r)[j.val]'(by rw [(hb r).hLlen]; omega)) ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega)) =
        ∑ j : Fin ((Br r).length - 1), cross2 (f r M) ((Br r)[j.val]'(by omega)) ((Br r)[j.val + 1]'(by omega)) := by
      refine Fintype.sum_equiv (finCongr (by rw [(hb r).hBlen]; omega)) _ _ fun j => ?_
      rw [← toHoriz_cross2 hℓp (rhomCorner_distSq ℓ r)]
      have h1 : f r ((L r)[j.val]'(by rw [(hb r).hLlen]; omega)) = (Br r)[j.val]'(by rw [(hb r).hBlen]; omega) :=
        (hb r).hfL j.val (by omega)
      have h2 : f r ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega)) = (Br r)[j.val + 1]'(by rw [(hb r).hBlen]; omega) :=
        (hb r).hfL (j.val + 1) (by omega)
      change cross2 (f r M) (f r ((L r)[j.val]'(by rw [(hb r).hLlen]; omega))) (f r ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega))) = _
      rw [h1, h2]; rfl
    rw [← hcr0, hsum_eq, h1]
    have hF_mul : Real.sqrt 3 * Fr r = ∑ j : Fin ((Br r).length - 1),
        Real.sqrt 3 * ((((Br r)[j.val + 1]'(by omega)) 0 - ((Br r)[j.val]'(by omega)) 0) *
          (((Br r)[j.val]'(by omega)) 1 + ((Br r)[j.val + 1]'(by omega)) 1) / Real.sqrt 3 -
         (dist ((Br r)[j.val]'(by omega)) ((Br r)[j.val + 1]'(by omega)) -
          (((Br r)[j.val + 1]'(by omega)) 0 - ((Br r)[j.val]'(by omega)) 0)) / 2) :=
      Finset.mul_sum _ _ _
    have hDG_mul : Real.sqrt 3 / 2 * DGr r = ∑ j : Fin ((Br r).length - 1),
        Real.sqrt 3 / 2 * (dist ((Br r)[j.val]'(by omega)) ((Br r)[j.val + 1]'(by omega)) -
         (((Br r)[j.val + 1]'(by omega)) 0 - ((Br r)[j.val]'(by omega)) 0)) :=
      Finset.mul_sum _ _ _
    rw [hF_mul, hDG_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp [ne_of_gt hsq3]; ring
  have hSide_perim : ∀ r : Fin 4,
      ∑ j : Fin k, dist ((L r)[j.val]'(by rw [(hb r).hLlen]; omega)) ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega)) = ℓ + DGr r := by
    intro r
    have hsum_eq : ∑ j : Fin k, dist ((L r)[j.val]'(by rw [(hb r).hLlen]; omega)) ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega)) =
        ∑ j : Fin ((Br r).length - 1), dist ((Br r)[j.val]'(by omega)) ((Br r)[j.val + 1]'(by omega)) := by
      refine Fintype.sum_equiv (finCongr (by rw [(hb r).hBlen]; omega)) _ _ fun j => ?_
      rw [← toHoriz_dist hℓp (rhomCorner_distSq ℓ r)]
      have h1 : f r ((L r)[j.val]'(by rw [(hb r).hLlen]; omega)) = (Br r)[j.val]'(by rw [(hb r).hBlen]; omega) :=
        (hb r).hfL j.val (by omega)
      have h2 : f r ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega)) = (Br r)[j.val + 1]'(by rw [(hb r).hBlen]; omega) :=
        (hb r).hfL (j.val + 1) (by omega)
      change dist (f r ((L r)[j.val]'(by rw [(hb r).hLlen]; omega))) (f r ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega))) = _
      rw [h1, h2]; rfl
    rw [hsum_eq]; conv_rhs => rw [← (hbp r).2.2.2.1]; dsimp only [DGr]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set Eb := 2 * ∑ r : Fin 4, Fr r
  set Hsum := ∑ r : Fin 4, Hr r
  have hQ_area : 4 * polySignedArea Q / Real.sqrt 3 = 2 * ℓ ^ 2 - (Eb + ∑ r : Fin 4, DGr r) := by
    have h2A := two_mul_polySignedArea_eq_sum_cross2 M Q
    have hC_area := (rhomCorner_sector_props hℓp).2.2.2
    have hsplit : ∑ i : Fin Q.length, cross2 M Q[i] Q[nextFin i] =
        ∑ r : Fin 4, ∑ j : Fin k, cross2 M ((L r)[j.val]'(by rw [(hb r).hLlen]; omega)) ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega)) :=
      rhomPoly_sum_edges hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 (fun a b => cross2 M a b)
    have hsub_sum : ∑ r : Fin 4, (cross2 M (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) -
        ∑ j : Fin k, cross2 M ((L r)[j.val]'(by rw [(hb r).hLlen]; omega)) ((L r)[j.val + 1]'(by rw [(hb r).hLlen]; omega))) =
        Real.sqrt 3 * (∑ r : Fin 4, Fr r) + Real.sqrt 3 / 2 * (∑ r : Fin 4, DGr r) := by
      rw [Finset.sum_congr rfl fun r _ => hSide_area r, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, hC_area, ← hsplit, ← h2A] at hsub_sum
    dsimp only [Eb]; field_simp [ne_of_gt hsq3]; linarith
  have hQ_perim : polyPerim Q = 4 * ℓ + ∑ r : Fin 4, DGr r := by
    unfold polyPerim
    rw [rhomPoly_sum_edges hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 dist]
    rw [Finset.sum_congr rfl fun r _ => hSide_perim r, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hEb_le : Eb ≤ rhomSurplus ℓ S.card := by
    have hol : (S.card : ℝ) ≤ 2 * polySignedArea Q / Real.sqrt 3 + polyPerim Q / 2 + 1 :=
      oler_star_poly hstar hQ_sub hS_sep hVin
    have hdiv2 : 2 * polySignedArea Q / Real.sqrt 3 = (4 * polySignedArea Q / Real.sqrt 3) / 2 := by ring
    unfold rhomSurplus; linarith
  refine ⟨Eb, Hsum, mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => hFr_nn r), hEb_le,
    Finset.sum_nonneg fun r _ => hHr_nn r,
    Finset.sum_congr rfl fun r _ => hHr_eq_k r, ?_, ?_, ?_, ?_⟩
  · dsimp only [Eb, Hsum]; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => by linarith [(hbp r).2.2.2.2.2.1]
  · rw [hQ_perim]; dsimp only [Hsum]; rw [add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => (hbp r).2.2.2.2.2.2
  · rw [hQ_area, hQ_perim]; unfold rhomSurplus; ring
  · intro i
    have hside_lt : ∀ (r : Fin 4) (j : ℕ) (hj : j < k),
        dist ((L r)[j]'(by rw [(hb r).hLlen]; omega)) ((L r)[j + 1]'(by rw [(hb r).hLlen]; omega)) < Real.sqrt 3 := by
      intro r j hj
      have hFr_lt : 2 * Fr r < 2 := by
        have hle : Fr r ≤ ∑ s : Fin 4, Fr s := Finset.single_le_sum (fun s _ => hFr_nn s) (Finset.mem_univ r)
        dsimp only [Eb] at hEb_le; linarith
      have hHr_lt : (Real.sqrt 3 - 1) * Hr r < 1 := by linarith [(hbp r).2.2.2.2.2.1]
      have hDGr_lt : DGr r < Real.sqrt 3 - 1 := by
        have hcoef : 2 * (2 - Real.sqrt 3) = (Real.sqrt 3 - 1) * (Real.sqrt 3 - 1) := by nlinarith [h3]
        nlinarith only [(hbp r).2.2.2.2.2.2, hcoef, hHr_lt, hs31]
      exact link_lt_sqrt3_of_sum_le hℓ_lt hDGr_lt (hb r).hLlen (fun m hm => by
        have hcc := (hb r).hcross m (m + 1) (by omega) (by omega) (by omega)
        have hne : (L r)[m]'(by rw [(hb r).hLlen]; omega) ≠ (L r)[m + 1]'(by rw [(hb r).hLlen]; omega) := fun h => by
          rw [h] at hcc; unfold cross2 at hcc; linarith
        exact hS_sep ((hb r).hmem m (by omega)) ((hb r).hmem (m + 1) (by omega)) hne)
        (hSide_perim r) j hj
    rw [(hQ_edge i).1, (hQ_edge i).2]
    exact hside_lt _ (i.val % k) (Nat.mod_lt i.val (by omega))

end Conjectures.ArxivProblems.TriangularMinusOneAux
