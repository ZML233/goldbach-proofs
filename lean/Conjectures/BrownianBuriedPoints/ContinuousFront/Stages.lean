import Conjectures.BrownianBuriedPoints.ContinuousFront.Lines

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
  {E F' : ℝ≥0 → Set Ω} {ε p : ℝ} {Q : Set ℂ → Prop} {U W : Set ℂ} {a b : ℝ≥0}

def staged (μ : Measure Ω) (E : ℝ≥0 → Set Ω) := ∃ a, 0 < μ.real (E a)

lemma staged.append (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : staged (P.prod P) E) (hp : 0 < p)
    (hn : ∀ a : ℝ≥0, ∀ f ∈ E a, p ≤ (P.prod P).real {g | paste a f g ∈ F' (a+b)}) :
    staged (P.prod P) F' := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a+b,(mul_pos ha hp).trans_le (outer_single
    (paste_preserving hB.toIsPreBrownianReal a) _ _ hp.le (Eventually.of_forall (hn a)))⟩

lemma staged.run (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : staged (P.prod P) E) (hc : canDo (P.prod P) U W Q)
    (hi : ∀ a : ℝ≥0, ∀ f ∈ E a, X f a ∈ W)
    (hj : ∀ (a b : ℝ≥0) (f g : Ω), f ∈ E a → X g 0 = 0 →
      g ∈ within U W Q (X f a) b → paste a f g ∈ F' (a+b)) :
    staged (P.prod P) F' := by
  obtain ⟨b,p,hp,hq⟩ := hc
  refine staged.append (b := b) hB h hp (fun a f hf => (hq _ (hi a f hf)).trans (outer_mono ?_))
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg h'
  exact hj a b f g hf hg h'

lemma staged.move (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : staged (P.prod P) E) (v : ℂ) (he : 0 < ε)
    (hi : ∀ a : ℝ≥0, ∀ f ∈ E a, ‖v - X f a‖ ≤ 2)
    (hj : ∀ (a b : ℝ≥0) (f g : Ω), f ∈ E a → X g 0 = 0 →
      g ∈ travel (v-X f a) ε b → paste a f g ∈ F' (a+b)) :
    staged (P.prod P) F' := by
  obtain ⟨b,p,hp,hq⟩ := travel_pos hB.toIsPreBrownianReal he
  refine staged.append (b := b) hB h hp (fun a f hf => (hq _ (hi a f hf)).trans (outer_mono ?_))
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg h'
  exact hj a b f g hf hg h'

lemma travel_staged (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {v : ℂ} (he : 0 < ε) (hv : ‖v‖ ≤ 2) :
    staged (P.prod P) (fun a => travel v ε a) := by
  obtain ⟨a,p,hp,ha⟩ := travel_pos hB.toIsPreBrownianReal he
  exact ⟨a,hp.trans_le (ha v hv)⟩

lemma paste_end {f g : Ω} (hg : X g 0 = 0) (a b : ℝ≥0) :
    X (paste a f g) (a+b) = X f a + X g b := by
  exact X_paste_after (show (0:ℝ) ≤ b from b.2) f g hg

lemma trace_extension {f g : Ω} (hg : X g 0 = 0) (a b : ℝ≥0) :
    trace (X f a) g b ⊆ T (paste a f g) (a+b) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨a+s,⟨add_nonneg a.2 hs.1,add_le_add_right hs.2 _⟩,X_paste_after hs.1 _ _ hg⟩

lemma trace_prefix (f g : Ω) (a b : ℝ≥0) :
    T f a ⊆ T (paste a f g) (a+b) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s,⟨hs.1,hs.2.trans (le_add_of_nonneg_right b.2)⟩,X_paste_before hs.2 _ _⟩

lemma re_le_dist (x y : ℂ) : x.re - y.re ≤ dist x y := by
  rw [dist_eq_norm,← Complex.sub_re]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
