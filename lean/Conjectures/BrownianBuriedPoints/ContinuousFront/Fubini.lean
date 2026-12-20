import Conjectures.BrownianBuriedPoints.ContinuousFront.Passage

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets and Excursions (Apache-2.0).
-/
open Set Topology Filter MeasureTheory
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase
noncomputable section

lemma measurable_passage_at (b : ℝ) {u : Ω × ℝ → ℝ} (hu : Measurable u) :
    MeasurableSet {z : Ω × ℝ | passage z.1 b z.2 (u z)} := by
  have hf (q : ℚ) : Measurable (fun z : Ω × ℝ => front z.1 b q) :=
    (measurable_front q b).comp measurable_fst
  have he : Measurable (fun z : Ω × ℝ => (X z.1 (u z)).re) :=
    Complex.continuous_re.measurable.comp (path_joint.measurable.comp (measurable_fst.prodMk hu))
  simp only [passage_iff,Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
  refine (measurableSet_lt measurable_const hu).inter ((measurableSet_eq_fun he measurable_snd).inter
    ((MeasurableSet.iInter fun q => (measurableSet_lt measurable_const hu).imp
      (measurableSet_lt measurable_snd (hf q))).inter ?_))
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun c =>
    (measurableSet_lt measurable_const hu).inter ((measurableSet_lt hu measurable_const).inter
      ((measurableSet_lt (hf a) (measurable_snd.add measurable_const)).inter
        (measurableSet_lt (measurable_snd.sub measurable_const) (hf c))))

theorem measurable_passage (b : ℝ) :
    MeasurableSet {z : Ω × ℝ | ∃ t, passage z.1 b z.2 t} := by
  have he : {z : Ω × ℝ | ∃ t, passage z.1 b z.2 t} =
      ⋃ N : ℕ, {z | passage z.1 b z.2 (candidate b N z)} := by
    ext ⟨f,x⟩
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨N,hN⟩ := exists_nat_gt t
      exact mem_iUnion.mpr ⟨N,show passage f b x (candidate b N (f,x)) by
        rw [candidate_eq h hN]; exact h⟩
    intro hz
    obtain ⟨N,h⟩ := mem_iUnion.mp hz
    exact ⟨_,h⟩
  rw [he]
  exact MeasurableSet.iUnion fun N => measurable_passage_at b (candidate_meas b N)

/-- The fixed-level assertion may be restricted to levels below the bank.
Discontinuous times contribute only a countable set of levels. -/
theorem levels_of_fixed {μ : Measure Ω} [SFinite μ] {b : ℝ}
    (h : ∀ x < b, ∀ᵐ f ∂μ, ¬∃ t, passage f b x t) :
    ∀ᵐ f ∂μ, volume (recordLevels f b) = 0 := by
  have hall : ∀ᵐ f ∂μ, ∀ᵐ x ∂(volume : Measure ℝ), ¬∃ t, passage f b x t := by
    apply (Measure.ae_ae_comm (p := fun f x => ¬∃ t, passage f b x t)
      (measurable_passage b).compl).mpr
    refine Eventually.of_forall fun x => ?_
    rcases lt_or_ge x b with hx | hx
    · exact h x hx
    refine Eventually.of_forall fun f => ?_
    rintro ⟨t,ht⟩
    exact hx.not_gt ((ht.2.2.1 0 ht.1).trans_le (front_le_bank f b 0))
  filter_upwards [hall] with f hf
  have hd := ((decreasing f b).countable_not_continuousAt.image (front f b)).measure_zero
    (volume : Measure ℝ)
  refine measure_mono_null ?_ (measure_union_null (ae_iff.mp hf) hd)
  rintro _ ⟨t,⟨ht,hx,hs⟩,rfl⟩
  by_cases hc : ContinuousAt (front f b) t
  · exact .inl (not_not.mpr ⟨t,ht,hx,hs,hc⟩)
  exact .inr ⟨t,hc,rfl⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
