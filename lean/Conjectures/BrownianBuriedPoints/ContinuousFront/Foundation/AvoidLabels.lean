import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Sensor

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

variable {P : Measure F} [IsProbabilityMeasure P]
    {a b c d : ℝ} {Y : Ω → ℂ}

/-- Condition on the stopped path, then use the density of an intervening
Gaussian increment and zero planar area of the remaining trace. -/
theorem label_missed (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : Measurable Y) (hb : 0 ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∀ᵐ f ∂P.prod P, Y (stopMap2 b.toNNReal f) ∉ X f '' Icc c d := by
  let μ := P.prod P
  let u := b.toNNReal
  let v := c.toNNReal
  have hu : (u:ℝ) = b := Real.coe_toNNReal b hb
  have hv : (v:ℝ) = c := Real.coe_toNNReal c (hb.trans hbc.le)
  have huv : u < v := NNReal.coe_lt_coe.mp (by rwa [hu,hv])
  let Φ : Ω → Ω × (ℂ × Ω) :=
    fun f => (stopMap2 u f, (X f v - X f u, shiftMap2 v f))
  have hmΦ : Measurable Φ := (measurable_stopMap2 u).prodMk
      (((measurable_X_eval _).sub (measurable_X_eval _)).prodMk (measurable_shiftMap2 v))
  let A : Set (Ω × (ℂ × Ω)) := {p | Y p.1 - X p.1 u - p.2.1 ∈ T p.2.2 (d-c)}
  have ha : MeasurableSet A := (measurableSet_trace_Icc 0 _ (sub_nonneg.mpr hcd)).preimage
    ((measurable_snd.comp measurable_snd).prodMk (((hm.sub
      (measurable_X_eval u)).comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hsub : {f | Y (stopMap2 u f) ∈ X f '' Icc c d} ⊆ Φ ⁻¹' A := by
    rintro f ⟨s,hs,he⟩
    refine ⟨s-c,⟨sub_nonneg.mpr hs.1,sub_le_sub_right hs.2 _⟩,?_⟩
    change X (shiftMap2 v f) (s-c) = Y (stopMap2 u f) - X (stopMap2 u f) u -
      (X f v - X f u)
    rw [X_shiftMap2 v f (sub_nonneg.mpr hs.1),X_stopMap2_of_le u f le_rfl,hv,add_sub_cancel,he]
    abel
  rw [ae_iff]
  simp only [not_not]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply hmΦ ha,show μ.map Φ = _ from
    map_triple_2d_general hB.toIsPreBrownianReal huv.le,Measure.measure_prod_null ha]
  refine Eventually.of_forall fun f => ?_
  have hf := ha.preimage (measurable_const (a := f) |>.prodMk measurable_id)
  change MeasurableSet (Prod.mk f ⁻¹' A) at hf
  dsimp only [Pi.zero_apply]
  rw [Measure.prod_apply_symm hf]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hf)).mpr ?_
  filter_upwards [ae_volume_T_u_eq_zero hB.toIsPreBrownianReal
    (sub_nonneg.mpr hcd)] with g hg
  apply gauss2D_ac_volume (ne_of_gt (tsub_pos_of_lt huv))
  refine measure_mono_null (t := (fun z : ℂ => Y f - X f u - z) '' T g (d-c)) ?_
    ((volume_image_sub_left _ _).trans hg)
  exact fun z hz => ⟨_,hz,sub_sub_cancel _ _⟩

def avoidsLabel (b : ℝ) (Y : Ω → ℂ) (f : Ω) :=
  ∀ t : ℝ, b < t → X f t ≠ Y (stopMap2 b.toNNReal f)

lemma avoidsLabel_ae (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : Measurable Y) (hb : 0 ≤ b) : ∀ᵐ f ∂P.prod P, avoidsLabel b Y f := by
  have h : ∀ᵐ f ∂P.prod P, ∀ c : ℚ, b < (c:ℝ) → ∀ d : ℕ, (c:ℝ) ≤ d →
      Y (stopMap2 b.toNNReal f) ∉ X f '' Icc (c:ℝ) d :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hc => ae_all_iff.mpr fun _ =>
      ae_all_iff.mpr fun hd => label_missed hB hm hb hc hd
  filter_upwards [h] with f hf t ht he
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn ht
  obtain ⟨d,hd⟩ := exists_nat_gt t
  exact hf c hc d (hc'.le.trans hd.le) ⟨t,⟨hc'.le,hd.le⟩,he⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
