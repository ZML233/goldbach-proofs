import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Encounter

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

variable {P : Measure F} [IsProbabilityMeasure P] {H : Ω → Set ℂ} {a b t : ℝ}
    {f : Ω} {A : Set ℂ}

def smoothHits (A : Set ℂ) (a : ℝ) (f : Ω) := ∀ t : ℝ, a < t → X f t ∈ A →
  (∀ s ∈ Ico a t, X f s ∉ A) → ∀ r : ℚ, 0 < (r:ℝ) → ¬ rough f a t r

lemma Obstacle.ae_smooth (h : Obstacle a H)
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, (H f).Nontrivial → smoothHits (H f) a f := by
  have hn : ∀ᵐ f ∂P.prod P, ∀ b : ℕ, a ≤ (b:ℝ) → ∀ r : ℚ, 0 < (r:ℝ) →
      ¬(f ∈ adverse H a b r ∧ (H f).Nontrivial) := by
    refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun hb => ae_all_iff.mpr fun r =>
      ae_all_iff.mpr fun hr => ?_
    rw [ae_iff]
    simp only [not_not]
    exact h.null_adverse hb hB hr
  filter_upwards [hn] with f hf hnt t ht hm he r hr hw
  obtain ⟨b,hb⟩ := exists_nat_gt t
  have hab := (ht.trans hb).le
  have hl := h.le_hit hab ht.le hm (le_refl 0)
  have eq := hl.eq_of_not_lt fun hlt =>
    he _ ⟨(h.span hab 0 f).1,hlt⟩ (h.hit hab (hlt.trans hb))
  apply hf b hab r hr
  refine ⟨?_,hnt⟩
  simpa only [adverse,mem_ofPred_eq,eq] using And.intro ht (And.intro hb hw)

def bankHits (A : Set ℂ) (f : Ω) := ∀ a : ℚ, 0 ≤ (a:ℝ) → smoothHits A a f
def traceHits (f : Ω) := ∀ a b : ℚ, 0 ≤ (a:ℝ) → (a:ℝ) ≤ b →
  (T f a).Nontrivial → smoothHits (T f a) b f

lemma ae_bankHits (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : IsClosed A) (hn : A.Nonempty) (hp : IsPreconnected A) (ht : A.Nontrivial) :
    ∀ᵐ f ∂P.prod P, bankHits A f := by
  unfold bankHits
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun ha => ?_
  exact ((fixed_obstacle ha hc hn hp).ae_smooth hB).mono fun _ hf => hf ht

lemma ae_traceHits (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, traceHits f := by
  unfold traceHits
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun ha =>
    ae_all_iff.mpr fun hab => ?_
  exact (trace_obstacle ha hab).ae_smooth hB

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
