import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Block
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Travel

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open FiniteArmsAux
variable {P : Measure F} [IsProbabilityMeasure P] {f g : Ω} {t r : ℝ}

def smallBlock (r t : ℝ) := {f : Ω | block r t f ∧ ∀ u ∈ Icc 0 t, ‖X f u‖ ≤ 1/10}

lemma scale_block (hr : 0 < r) (ht : 0 < t) (he : ∀ s : ℝ, 0 ≤ s →
    X g (t*s) = (r:ℂ)*X f s) (hb : block 1 1 f)
    (h : ∀ s ∈ I_unit, r*‖X f s‖ ≤ 1/10) : g ∈ smallBlock r t := by
  obtain ⟨z,hz,hcut,hx,hy⟩ := hb
  have hze := mul_nonneg ht.le hz.1
  have htz := mul_le_of_le_one_right ht.le hz.2
  have he' (s : ℝ) (hs : 0 ≤ s) : X g s = (r:ℂ)*X f (s/t) := by
    simpa only [mul_div_cancel₀ _ ht.ne'] using he (s/t) (div_nonneg hs ht.le)
  have hre (s : ℝ) (hs : 0 ≤ s) : (X g s).re = r*(X f (s/t)).re := by simp [he' s hs]
  have hr1 := hre t ht.le
  rw [div_self ht.ne'] at hr1
  refine ⟨⟨t*z,⟨hze,htz⟩,?_,?_,?_⟩,?_⟩
  · intro x ha y hb heq
    rw [he' x ha.1,he' y (hze.trans hb.1)] at heq
    obtain ⟨h₁,h₂⟩ := hcut (x/t)
      ⟨div_nonneg ha.1 ht.le,(div_le_iff₀ ht).mpr ((mul_comm t z) ▸ ha.2)⟩
      (y/t) ⟨(le_div_iff₀ ht).mpr ((mul_comm t z) ▸ hb.1),(div_le_one ht).mpr hb.2⟩
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') heq)
    exact ⟨((div_eq_iff ht.ne').mp h₁).trans (mul_comm _ _),
      ((div_eq_iff ht.ne').mp h₂).trans (mul_comm _ _)⟩
  · intro x ha
    rw [hre x ha.1,hr1]
    have hh := hx (x/t) ⟨div_nonneg ha.1 ht.le,
      (div_le_iff₀ ht).mpr ((mul_comm t z) ▸ ha.2)⟩
    linarith [mul_le_mul_of_nonneg_left hh hr.le]
  · intro y ha
    rw [hre y (hze.trans ha.1)]
    exact le_mul_of_one_le_right hr.le (hy (y/t)
      ⟨(le_div_iff₀ ht).mpr ((mul_comm t z) ▸ ha.1),(div_le_one ht).mpr ha.2⟩)
  intro u hu
  rw [he' u hu.1,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact h _ ⟨div_nonneg hu.1 ht.le,(div_le_one ht).mpr hu.2⟩

lemma smallBlock_pos (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∃ r : ℝ, 0 < r ∧ ∃ t : ℝ≥0, 0 < (P.prod P).real (smallBlock r t) := by
  let μ := P.prod P
  let A (n : ℕ) := {f : Ω | block 1 1 f ∧ ∀ s ∈ I_unit, ‖X f s‖ ≤ n}
  have hex : ∃ n : ℕ, 0 < μ (A n) := by
    by_contra! hn
    have h := block_positive hB (Cuts.linear_chance hB) (Cuts.wedge_estimate hB)
    apply (ENNReal.toReal_pos_iff.mp h).1.ne'
    refine measure_mono_null ?_ (measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (hn n))
    intro f hf
    obtain ⟨M,hM⟩ := (isCompact_Icc.image (continuous_X f).norm
      (s := I_unit)).bddAbove
    obtain ⟨n,hn'⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨n,hf,fun s hs => (hM (mem_image_of_mem _ hs)).trans hn'.le⟩
  obtain ⟨n,hn⟩ := hex
  let d := 1/(10*((n:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨τ,ht,φ,hφ,he⟩ := zoom hB.toIsPreBrownianReal (Complex.ofReal_ne_zero.mpr hd.ne')
  refine ⟨d,hd,τ,(ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)).trans_le
    (image_probability hφ ?_)⟩
  rintro g ⟨hg,hg'⟩
  refine scale_block hd ht (he g) hg (fun s hs => ?_)
  refine (mul_le_mul_of_nonneg_left (hg' s hs) hd.le).trans ?_
  unfold d
  rw [div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
