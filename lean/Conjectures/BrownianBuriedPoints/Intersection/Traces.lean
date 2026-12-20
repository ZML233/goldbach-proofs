import Conjectures.BrownianBuriedPoints.Intersection.Event

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open MeasureTheory ProbabilityTheory SpliceAux LocalAccessMain

abbrev Sample := (ℝ × ℝ) × Ω

noncomputable def offset (u : ℝ × ℝ) : ℂ := (u.1 : ℂ) + u.2 * Complex.I

noncomputable def trace (z : Sample) : Set ℂ :=
  (fun a : ℂ => a + (z.1.1 : ℂ) + (z.1.2 : ℂ) * Complex.I) '' T z.2 1

noncomputable def starts : Measure (ℝ × ℝ) :=
  let m := (volume : Measure ℝ).restrict (Icc 0 1)
  m.prod m

noncomputable def law (P : Measure F) := starts.prod (P.prod P)

lemma trace_eq (z : Sample) : trace z = (fun a : ℂ => a + offset z.1) '' T z.2 1 := by
  simp only [trace, offset, add_assoc]

lemma compact_trace (z : Sample) : IsCompact (trace z) := by
  unfold trace T
  exact (isCompact_Icc.image (continuous_X z.2)).image (by fun_prop)

lemma closed_trace : IsClosed {w : Sample × ℂ | w.2 ∈ trace w.1} := by
  let Y (w : Sample × ℂ) (t : ℝ) := X w.1.2 t + offset w.1.1
  have he : {w : Sample × ℂ | w.2 ∈ trace w.1} =
      {w : Sample × ℂ | ∃ t ∈ Icc (0 : ℝ) 1, Y w t = w.2} := by
    ext w
    simp only [trace_eq, T, image_image, mem_ofPred_eq, mem_image, Y]
  rw [he]
  apply closed_exists_compact isCompact_Icc (fun w t => Y w t = w.2)
  exact isClosed_eq (by unfold Y X offset; fun_prop) (by fun_prop)

def event : Set (Sample × Sample) :=
  {z | ContainsContinuum (trace z.1 ∩ trace z.2)}

lemma measurable_event : MeasurableSet event := by
  apply measurable_continuum (fun z : Sample × Sample => trace z.1 ∩ trace z.2)
    (fun z => (compact_trace z.1).inter_right (compact_trace z.2).isClosed)
  let f (z : (Sample × Sample) × ℂ) := (z.1.1, z.2)
  let g (z : (Sample × Sample) × ℂ) := (z.1.2, z.2)
  exact (closed_trace.preimage (show Continuous f by unfold f; fun_prop)).inter
    (closed_trace.preimage (show Continuous g by unfold g; fun_prop))

lemma measurable_miss {D : Set ℂ} (hd : D.Countable) :
    MeasurableSet {z : Sample | Disjoint D (trace z)} := by
  have he : {z : Sample | Disjoint D (trace z)} =
      (⋃ x ∈ D, {z : Sample | x ∈ trace z})ᶜ := by
    ext z
    simp [disjoint_left]
  rw [he]
  exact (MeasurableSet.biUnion hd fun x _ =>
    (closed_trace.preimage (Continuous.prodMk_left x)).measurableSet).compl

lemma ae_miss_fixed_trace (f : Ω) (hf : (volume : Measure ℂ) (T f 1) = 0)
    (D : Set ℂ) (hd : D.Countable) : ∀ᵐ u ∂starts, Disjoint D (trace (u,f)) := by
  have h : ∀ᵐ z ∂(volume : Measure ℂ), Disjoint D ((fun a : ℂ => a + z) '' T f 1) := by
    simpa only [Rat.cast_zero, T] using
      conjunct5_of_volume_zero f 0 (by norm_num) hf D hd
  have hm : MeasurePreserving offset (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) := by
    have he : offset = ⇑Complex.measurableEquivRealProd.symm := by
      funext u
      apply Complex.ext <;> simp [offset]
    rw [he]
    exact MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  unfold starts
  dsimp only
  rw [Measure.prod_restrict]
  apply ae_restrict_of_ae
  filter_upwards [hm.quasiMeasurePreserving.ae h] with u hu
  rw [trace_eq]
  exact hu

lemma ae_miss {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsBrownianReal (fun t (x : F) => x t) P)
    (D : Set ℂ) (hd : D.Countable) : ∀ᵐ z ∂law P, Disjoint D (trace z) := by
  have : IsFiniteMeasure starts := by unfold starts; dsimp only; infer_instance
  refine (Measure.ae_prod_iff_ae_ae (measurable_miss hd)).mpr ?_
  refine (Measure.ae_ae_comm (p := fun (u : ℝ × ℝ) (f : Ω) => Disjoint D (trace (u,f)))
    (measurable_miss hd)).mpr ?_
  filter_upwards [ae_volume_T_eq_zero hb] with f hf
  exact ae_miss_fixed_trace f hf D hd

end Conjectures.BrownianBuriedPoints.IntersectionAux
