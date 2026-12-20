import Conjectures.BrownianBuriedPoints.ContinuousFront.Right

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {E : Set Ω} {σ : Ω → ℝ} {p : ℝ}

def possible (μ : Measure Ω) (σ : Ω → ℝ) (E : Set Ω) :=
  {f | μ {g | spliceAt σ f g ∈ E} ≠ 0}

lemma possible_meas [IsProbabilityMeasure μ] (hs : Past σ univ) (he : MeasurableSet E) :
    MeasurableSet (possible μ σ E) := by
  let G (a : Ω × Ω) := spliceAt σ a.1 a.2
  have hm : Measurable G := paste_meas hs.meas.real_toNNReal
  exact (measurableSet_eq_fun (measurable_measure_prodMk_left (ν := μ)
    (he.preimage hm)) (measurable_const (a := (0:ℝ≥0∞)))).compl

lemma twice (hs : Past σ univ) (f g w : Ω) :
    spliceAt σ (spliceAt σ f g) w = spliceAt σ f w := by
  have he : epoch σ (spliceAt σ f g) = epoch σ f :=
    congrArg Real.toNNReal (hs.prefix_eq f g).1
  unfold spliceAt at *
  rw [he]
  ext u <;> simp [paste,graft,tsub_eq_zero_of_le (min_le_right _ _)]

lemma possible_invariant (hs : Past σ univ) (f g : Ω) :
    spliceAt σ f g ∈ possible μ σ E ↔ f ∈ possible μ σ E := by
  simp only [possible,mem_ofPred_eq,twice hs]

lemma possible_witness (hs : Past σ univ) {f : Ω} (hf : f ∈ possible μ σ E) :
    ∃ v ∈ E, EqOn (X f) (X v) (Icc 0 (σ f)) := by
  obtain ⟨g,hg⟩ := nonempty_of_measure_ne_zero hf
  exact ⟨_,hg,hs.before f g⟩

lemma possible_ae (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : Past σ univ) (he : MeasurableSet E) :
    ∀ᵐ f ∂P.prod P, f ∈ E → f ∈ possible (P.prod P) σ E := by
  let μ := P.prod P
  let G (a : Ω × Ω) := spliceAt σ a.1 a.2
  have hp : MeasurePreserving G (μ.prod μ) μ := Past.law hB.toIsPreBrownianReal hs
  have hm := possible_meas (μ := μ) hs he
  change ∀ᵐ f ∂μ, f ∈ E → f ∈ possible μ σ E
  suffices (∀ᵐ f ∂(μ.prod μ).map G, f ∈ E → f ∈ possible μ σ E) by rwa [hp.map_eq] at this
  apply (ae_map_iff hp.measurable.aemeasurable (p := fun f => f ∈ E → f ∈ possible μ σ E) (he.imp hm)).mpr
  refine (Measure.ae_prod_iff_ae_ae ((he.imp hm).preimage hp.measurable)).mpr
    (Eventually.of_forall fun f => ?_)
  by_cases hf : f ∈ possible μ σ E
  · exact Eventually.of_forall fun g _ => (possible_invariant hs f g).mpr hf
  have hn : μ {g | spliceAt σ f g ∈ E} = 0 := not_ne_iff.mp hf
  have hh : ∀ᵐ g ∂μ, spliceAt σ f g ∉ E := by rw [ae_iff]; simpa only [not_not] using hn
  exact hh.mono fun _ h' h'' => False.elim (h' h'')

/-- Filter the terminal event by which stopped prefixes have a positive
probability of completion. The killing trial itself need not be measurable. -/
lemma possible_cost (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : Past σ univ) (he : MeasurableSet E) (hp : 0 ≤ p)
    (ht : ∀ f ∈ possible (P.prod P) σ E,
      p ≤ (P.prod P).real {g | spliceAt σ f g ∉ E}) :
    (P.prod P).real E ≤ (1-p) * (P.prod P).real (possible (P.prod P) σ E) := by
  let μ := P.prod P
  let B := possible μ σ E
  have hb : MeasurableSet B := possible_meas hs he
  have hsub : ∀ᵐ f ∂μ, f ∈ E → f ∈ B := possible_ae hB hs he
  have hle := outer_single (Past.law hB.toIsPreBrownianReal hs) (B \ (B ∩ E)) B hp
    (Eventually.of_forall (fun f hf => (ht f hf).trans
      (measureReal_mono fun g hg => ⟨(possible_invariant hs f g).mpr hf,fun h => hg h.2⟩)))
  rw [measureReal_sdiff inter_subset_left (hb.inter he)] at hle
  have hi : μ.real E ≤ μ.real (B ∩ E) :=
    outer_mono (hsub.mono fun _ hf he' => ⟨hf he',he'⟩)
  change μ.real E ≤ (1-p) * μ.real B
  change μ.real B * p ≤ μ.real B - μ.real (B ∩ E) at hle
  linarith

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
