import Conjectures.BrownianBuriedPoints.FiniteContact.Similarity

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community Excursions and Avoidance modules, Apache-2.0.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section

variable {Q R : Set ℂ → Prop} {μ : Measure Ω} {P : Measure F} [IsProbabilityMeasure P]
  {z : ℂ} {τ : ℝ≥0} {f g : Ω}

lemma Feasible.mono [IsProbabilityMeasure μ] (h : Feasible μ Q) (he : ∀ S, Q S → R S) :
    Feasible μ R := by
  intro x hx
  obtain ⟨p,hp,hp'⟩ := h x hx
  refine ⟨p,hp,?_⟩
  filter_upwards [hp'] with w hw
  refine hw.trans (measureReal_mono ?_)
  rintro f ⟨hu,u,hu',hs,hq,he'⟩
  exact ⟨hu,u,hu',hs,he _ hq,he'⟩

lemma forward_trial (hm : Monotone R)
    (hg : X g 0 = 0)
    (hs : ∀ s ∈ Icc (0:ℝ) τ, z + X f s ∈ band)
    (hh : ∀ S, trace z f τ ⊆ S → R S → Q S)
    (h : g ∈ trial R 1 (z + X f τ)) : paste τ f g ∈ trial Q 1 z := by
  obtain ⟨⟨t,ht,hb,he⟩,u,hu,hb',hr,hu'⟩ := h
  have firstPart (s : ℝ) (hs' : 0 ≤ s) (hle : s ≤ τ) :
      1/2 < ‖z + X (paste τ f g) s‖ ∧ ‖z + X (paste τ f g) s‖ < 2*1 := by
    rw [X_paste_before hle, mul_one]
    exact hs s ⟨hs',hle⟩
  have lastPart (s : ℝ) (hge : τ ≤ s) :
      z + X (paste τ f g) s = z + X f τ + X g (s-τ) := by
    have h' := X_paste_after (t := τ) (sub_nonneg.mpr hge) f g hg
    rw [show (τ:ℝ) + (s-τ) = s by ring] at h'
    rw [h',add_assoc]
  refine ⟨⟨τ+t,add_pos_of_nonneg_of_pos τ.2 ht,?_,?_⟩,τ+u,add_nonneg τ.2 hu,?_,?_,?_⟩
  · intro s hst
    rcases le_total s (τ:ℝ) with hle|hge
    · exact firstPart s hst.1 hle
    rw [lastPart s hge]
    exact hb _ ⟨sub_nonneg.mpr hge,by linarith [hst.2]⟩
  · rw [X_paste_after ht.le f g hg,← add_assoc]
    exact he
  · intro s hst
    rcases le_total s (τ:ℝ) with hle|hge
    · exact firstPart s hst.1 hle
    rw [lastPart s hge]
    exact hb' _ ⟨sub_nonneg.mpr hge,by linarith [hst.2]⟩
  · exact hh _ (prefix_trace (le_add_of_nonneg_right hu)) (hm (suffix_trace hg) hr)
  rw [X_paste_after hu f g hg,← add_assoc]
  exact hu'

lemma prefix_lower (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hm : Monotone R) (τ : ℝ≥0) {φ : Ω → Ω}
    (hφ : MeasurePreserving φ (P.prod P) (P.prod P)) {A : Set Ω} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ f ∈ A, (∀ s ∈ Icc (0:ℝ) τ, z + X (φ f) s ∈ band) ∧
      (∀ S, trace z (φ f) τ ⊆ S → R S → Q S) ∧
      p ≤ (P.prod P).real (trial R 1 (z + X (φ f) τ))) :
    (P.prod P).real A * p ≤ (P.prod P).real (trial Q 1 z) := by
  have he := image_probability hφ (mapsTo_image φ A)
  refine (mul_le_mul_of_nonneg_right he hp).trans
    (outer_single (paste_preserving hB τ) _ _ hp ?_)
  apply Eventually.of_forall
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨hs,hq,hp'⟩ := h f hf
  refine hp'.trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB] with g hg
  exact forward_trial hm hg hs hq

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
