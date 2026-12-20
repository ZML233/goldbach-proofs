import Conjectures.BrownianBuriedPoints.ContinuousFront.OrderTimes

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
  {ι : Type} [Fintype ι] {Z : ι → Ω → ℝ} {σ τ : Ω → ℝ}
  {p : ℝ} {E E' : Set Ω} {f g : Ω} {n : ℕ}

/-- The stopped trace has some completion in E. -/
def canReach (σ : Ω → ℝ) (E : Set Ω) :=
  {f | ∃ v ∈ E, EqOn (X f) (X v) (Icc 0 (σ f))}

lemma earlier_possible (hs : Past σ univ) (hle : ∀ v, σ v ≤ τ v)
    (he : E' ⊆ canReach τ E) : possible μ σ E' ⊆ canReach σ E := by
  intro f hf
  obtain ⟨g,hg,hg'⟩ := possible_witness hs hf
  obtain ⟨v,hv,hv'⟩ := he hg
  have hle' : σ f ≤ τ g := ((hs.same hg').1.symm.trans_le (hle g))
  exact ⟨v,hv,hg'.trans (hv'.mono (Icc_subset_Icc_right hle'))⟩

def eliminates (μ : Measure Ω) (E : Set Ω) (p : ℝ) (Z : ι → Ω → ℝ) :=
  ∀ i : ℕ, i+1 < Fintype.card ι → ∀ f ∈ canReach (arrival Z i) E,
    p ≤ μ.real {g | spliceAt (arrival Z i) f g ∉ canReach (arrival Z (i+1)) E}

theorem eliminates.bound (ht : eliminates (P.prod P) E p Z)
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hz : ∀ i, Past (Z i) univ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hn : n < Fintype.card ι) (he : MeasurableSet E') (hsub : E' ⊆ canReach (arrival Z n) E) :
    (P.prod P).real E' ≤ (1-p)^n := by
  induction n generalizing E' with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ n ih =>
    have hn' := Nat.lt_of_succ_lt hn
    have hs := arrival_past hz hn'
    have hin := earlier_possible (μ := P.prod P) hs
      (fun _ => arrival_mono (Nat.le_succ n) hn) hsub
    rw [pow_succ']
    refine (possible_cost hB hs he hp ?_).trans (mul_le_mul_of_nonneg_left
      (ih hn' (possible_meas hs he) hin) (sub_nonneg.mpr hp'))
    intro f hf
    exact (ht n hn f (hin hf)).trans (measureReal_mono fun _ h' hv => h' (hsub hv))

lemma eliminates.total (ht : eliminates (P.prod P) E p Z)
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hz : ∀ i, Past (Z i) univ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hn : n < Fintype.card ι) (he : MeasurableSet E) :
    (P.prod P).real E ≤ (1-p)^n :=
  ht.bound hB hz hp hp' hn he fun f hf => ⟨f,hf,fun _ _ => rfl⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
