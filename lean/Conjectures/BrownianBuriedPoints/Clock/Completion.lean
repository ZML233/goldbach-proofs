import Conjectures.BrownianBuriedPoints.Clock.Fixed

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

structure Matches (f u w g : Ω) (z : ℂ) (a b : ℝ) : Prop where
  left : EqOn (X f) (X u) (Icc 0 a)
  start : ∀ t ∈ Icc 0 (3*((b-a)/4)), X f (a+t) = X u a + X g t
  right : ∀ t ∈ Icc 0 (1-b), X f (b+t) = z + X w t
  finish : X f b = z

def completion (u w : Ω) (s : ℝ) (e : Option Route) (a b r m N : ℝ) (g : Ω) (z : ℂ) :=
  ∃ f : Ω, Matches f u w g z a b ∧ bad f s e a b r m N

variable {f f' u w g g' : Ω} {z : ℂ} {a b s r m N : ℝ} {e : Option Route}

lemma Matches.same (h : Matches f u w g z a b) (h' : Matches f' u w g' z a b) :
    EqOn (X f) (X f') (rest a b) := by
  rintro t (ht|ht)
  · exact (h.left ht).trans (h'.left ht).symm
  have hi : t-b ∈ Icc 0 (1-b) := ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩
  simpa using (h.right _ hi).trans (h'.right _ hi).symm

lemma matches_closed (u w : Ω) (a b : ℝ) :
    IsClosed {p : (Ω × ℂ) × Ω | Matches p.2 u w p.1.1 p.1.2 a b} := by
  have he (g f : Ω) (z : ℂ) : Matches f u w g z a b ↔
      (∀ t ∈ Icc 0 a, X f t = X u t) ∧
      (∀ t ∈ Icc 0 (3*((b-a)/4)), X f (a+t) = X u a + X g t) ∧
      (∀ t ∈ Icc 0 (1-b), X f (b+t) = z + X w t) ∧ X f b = z :=
    ⟨fun h => ⟨fun _ ht => h.left ht,h.start,h.right,h.finish⟩,
      fun h => ⟨fun _ => h.1 _,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  have hc (t : ℝ) : Continuous (fun p : (Ω × ℂ) × Ω => X p.2 t) :=
    path_joint.comp (continuous_snd.prodMk continuous_const)
  have hg (t : ℝ) : Continuous (fun p : (Ω × ℂ) × Ω => X p.1.1 t) :=
    path_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)
  have hz : Continuous (fun p : (Ω × ℂ) × Ω => p.1.2) := continuous_snd.comp continuous_fst
  simp only [he,ofPred_forall,ofPred_and]
  exact (isClosed_biInter fun _ _ => isClosed_eq (hc _) continuous_const).inter
    ((isClosed_biInter fun t _ => isClosed_eq (hc _) (continuous_const.add (hg t))).inter
      ((isClosed_biInter fun _ _ => isClosed_eq (hc _) (hz.add continuous_const)).inter
        (isClosed_eq (hc b) hz)))

lemma completion_null (μ : Measure (Ω × ℂ)) [IsFiniteMeasure μ]
    (u w : Ω) (s : ℝ) (e : Option Route) (a b r m N : ℝ) :
    NullMeasurableSet {p : Ω × ℂ | completion u w s e a b r m N p.1 p.2} μ := by
  let R := {p : (Ω × ℂ) × (Ω × ℝ × Crew) |
    Matches p.2.1 u w p.1.1 p.1.2 a b ∧ cert p.2.1 s e a b r m N p.2.2}
  have hm : MeasurableSet R :=
    ((matches_closed u w a b).measurableSet.preimage
      (measurable_fst.prodMk measurable_snd.fst)).inter
        (cert_meas measurable_snd.fst measurable_const e a b r m N measurable_snd.snd)
  have he : {p : Ω × ℂ | completion u w s e a b r m N p.1 p.2} =
      {p | ∃ q, (p,q) ∈ R} := by
    ext p
    constructor
    · rintro ⟨f,hf,h⟩
      obtain ⟨q,hq⟩ := bad_iff.mp h
      exact ⟨(f,q),hf,hq⟩
    rintro ⟨⟨f,q⟩,hf,hq⟩
    exact ⟨f,hf,bad_iff.mpr ⟨q,hq⟩⟩
  rw [he]
  have : StandardBorelSpace (ℝ × Crew) := inferInstance
  exact null_projection μ hm

end
end Conjectures.BrownianBuriedPoints.ClockAux
