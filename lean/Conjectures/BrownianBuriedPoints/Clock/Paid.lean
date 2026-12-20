import Conjectures.BrownianBuriedPoints.Clock.Joining

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation
lemma time_reflect (y : ℝ) (S : Set ℝ) :
    (volume : Measure ℝ) ((fun x : ℝ => y - x) '' S) = (volume : Measure ℝ) S := by
  have h : (fun x : ℝ => y - x) '' S = (fun z : ℝ => y - z) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨y - z, hz, by ring⟩
  have hmp : MeasurePreserving (fun z : ℝ => y - z) (volume : Measure ℝ) volume := by
    have hcomp : (fun z : ℝ => y - z) = (fun z : ℝ => y + z) ∘ (fun z : ℝ => -z) := by
      ext z; simp [sub_eq_add_neg]
    rw [hcomp]
    exact (measurePreserving_add_left (volume : Measure ℝ) y).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  rw [h, hmp.measure_preimage_emb (MeasurableEquiv.subLeft y).measurableEmbedding]

lemma time_move (y : ℝ) (S : Set ℝ) :
    (volume : Measure ℝ) ((fun x : ℝ => y + x) '' S) = (volume : Measure ℝ) S := by
  have h : (fun x : ℝ => y + x) '' S = (fun z : ℝ => (-y) + z) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨-y + z, hz, by ring⟩
  have hmp : MeasurePreserving (fun z : ℝ => (-y) + z) (volume : Measure ℝ) volume :=
    measurePreserving_add_left (volume : Measure ℝ) (-y)
  rw [h, hmp.measure_preimage_emb (MeasurableEquiv.addLeft (-y)).measurableEmbedding]

lemma time_scale {a : ℝ} (ha : 0 < a) (S : Set ℝ) :
    volume.real ((fun x => a*x) '' S) = a * volume.real S := by
  have h : (fun x => a*x) '' S = (fun x => a⁻¹*x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      rw [mem_preimage,inv_mul_cancel_left₀ ha.ne']; exact hs
    intro hx
    exact ⟨_,hx,mul_inv_cancel_left₀ ha.ne' x⟩
  rw [Measure.real_def,h,Real.volume_preimage_mul_left (inv_ne_zero ha.ne'),inv_inv,
    abs_of_pos ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le]; rfl

/-- A segment with a surrounding frame and enough occupied time
on the inner side, witnessed before leaving the radius R. -/
def paid (z : ℂ) (R m : ℝ) := {f : Ω | ∃ t : ℝ, 0 ≤ t ∧
  (∀ s ∈ Icc 0 t, ‖z + X f s‖ < R) ∧ ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
    fence r (trace z f t) ∧ ∃ A : Set ℝ, A ⊆ Icc 0 t ∧ m ≤ volume.real A ∧
      ∀ s ∈ A, pocket (trace z f t) r (z + X f s)}

variable {f g : Ω} {S U : Set ℂ} {z x : ℂ} {m m' R R' r t a : ℝ}

lemma pocket_mono (h : pocket S r x) (hs : S ⊆ U) : pocket U r x := by
  obtain ⟨hx,y,hy,hr⟩ := h
  exact ⟨hx,y,hy,related_mono hr hs⟩

lemma paid_mono (hm : m' ≤ m) (hr : R ≤ R') : paid z R m ⊆ paid z R' m' := by
  rintro f ⟨t,ht,hs,r,hr',hrR,hf,A,hA,hA',hp⟩
  exact ⟨t,ht,fun s h => (hs s h).trans_le hr,r,hr',hrR.trans hr,hf,A,hA,hm.trans hA',hp⟩

lemma paid_move (ha : 0 ≤ a) (hb : ∀ s ∈ Icc 0 a, ‖z + X f s‖ < R)
    (he : ∀ s : ℝ, 0 ≤ s → z + X f (a+s) = x + X g s) (hg : g ∈ paid x R m) :
    f ∈ paid z R m := by
  obtain ⟨t,ht,hs,r,hr,hr',hf,A,hA,hA',hp⟩ := hg
  have hi {u} (hu : u ∈ Icc 0 t) : a+u ∈ Icc 0 (a+t) :=
    ⟨add_nonneg ha hu.1,add_le_add_right hu.2 _⟩
  have hsub : trace x g t ⊆ trace z f (a+t) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨a+u,hi hu,he u hu.1⟩
  refine ⟨a+t,add_nonneg ha ht,?_,r,hr,hr',fence_mono _ hsub hf,(fun s => a+s) '' A,
    ?_,?_,?_⟩
  · intro u hu
    rcases le_total u a with h|h
    · exact hb u ⟨hu.1,h⟩
    have he' := he (u-a) (sub_nonneg.mpr h)
    rw [add_sub_cancel] at he'
    rw [he']
    exact hs _ ⟨sub_nonneg.mpr h,by linarith [hu.2]⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact hi (hA hu)
  · rwa [Measure.real_def,time_move]
  rintro _ ⟨u,hu,rfl⟩
  rw [he _ (hA hu).1]
  exact pocket_mono (hp _ hu) hsub

lemma paid_keep (hf : f ∈ paid z R m) (he : EqOn (X g) (X f) (Icc 0 a))
    (ha : 0 ≤ a) (hx : ‖z + X f a‖ = R) : g ∈ paid z R m := by
  obtain ⟨t,ht,hs,r,hr,hr',hf,A,hA,hA',hp⟩ := hf
  have ht' : t ≤ a := le_of_not_gt fun hh => (hs a ⟨ha,hh.le⟩).ne hx
  have h (u) (hu : u ∈ Icc 0 t) : z + X g u = z + X f u :=
    congrArg (z + ·) (he (Icc_subset_Icc_right ht' hu))
  have heq : trace z g t = trace z f t := EqOn.image_eq (fun _ hu => h _ hu)
  refine ⟨t,ht,fun s h' => (congrArg norm (h s h')).trans_lt (hs s h'),r,hr,hr',heq.symm ▸ hf,A,hA,hA',?_⟩
  intro s h'
  rw [heq,h _ (hA h')]
  exact hp _ h'

end
end Conjectures.BrownianBuriedPoints.ClockAux
