import Conjectures.BrownianBuriedPoints.Clock.Seal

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

variable {K : Set ℂ} {f f₀ g v u w : Ω} {x z : ℂ} {a b r R s m N : ℝ} {e : Option Route}

def gapTo (x : ℂ) (K : Set ℂ) (g : Ω) (t : ℝ) := infDist (x + X g t) K

lemma gap_gauge (x : ℂ) (K : Set ℂ) : Gauge 0 (gapTo x K) := by
  refine ⟨fun g => (continuous_infDist_pt _).comp (continuous_const.add (continuous_X _)),
    fun t => (continuous_infDist_pt _).measurable.comp (measurable_const.add (measurable_X_eval _)),
    ?_⟩
  intro f g t ht h
  rw [gapTo,gapTo,h (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)]

def detect (x : ℂ) (K : Set ℂ) (a b : ℝ) := alarm (gapTo x K) 0 ((b-a)/2)

lemma detect_past (hab : a < b) (x : ℂ) (K : Set ℂ) : Past (detect x K a b) univ :=
  (gap_gauge _ _).past le_rfl (by positivity) (Observed.univ _)

lemma detect_hit (hab : a < b) (hk : IsClosed K)
    (hf : Matches f u w g z a b)
    (h : ∃ t ∈ Icc a (a+(b-a)/2), X f t ∈ K) :
    X f (a+detect (X u a) K a b g) ∈ K := by
  obtain ⟨t,ht,ht'⟩ := h
  have ht₀ : 0 ≤ t-a := sub_nonneg.mpr ht.1
  have ht₁ : t-a ≤ (b-a)/2 := by linarith [ht.2]
  have hh : g ∈ scan (gapTo (X u a) K) 0 ((b-a)/2) := by
    refine ⟨t-a,⟨ht₀,ht₁⟩,?_⟩
    unfold gapTo
    rw [← hf.start _ ⟨ht₀,by linarith⟩,add_sub_cancel]
    exact (infDist_zero_of_mem ht').le
  have hc := gap_gauge (X u a) K
  have hl := hc.hits (show 0 ≤ (b-a)/2 by positivity) hh
  obtain ⟨h₁,h₂⟩ := hc.bounds (show 0 ≤ (b-a)/2 by positivity) g
  unfold detect
  rw [hf.start _ ⟨h₁,by linarith⟩,hk.mem_iff_infDist_zero ⟨_,ht'⟩]
  exact le_antisymm hl infDist_nonneg

set_option maxHeartbeats 700000 in
lemma excludes_completion (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hR : R ≤ r/32)
    (h₀ : ∃ g₀, Matches f₀ u w g₀ z a b) (hel : eligible f₀ s e a b)
    (g : Ω) (hv : v ∈ paid 0 R m) (hv₀ : X v 0 = 0) (ht : R ≤ ‖X v ((b-a)/4)‖) :
    ¬completion u w s e a b r m N
      (spliceAt (detect (X u a) (target f₀ a b r (mark f₀ s e)) a b) g v) z := by
  let K := target f₀ a b r (mark f₀ s e)
  let τ := detect (X u a) K a b
  have past := detect_past hab (X u a) K
  let W := spliceAt τ g v
  rintro ⟨f,hf,hd,hit⟩
  obtain ⟨g₀,hg₀⟩ := h₀
  have he : K = target f a b r (mark f s e) :=
    target_eq ha hab.le hb (hg₀.same hf) hel hd.1
  rw [← he] at hit
  have hp : X f (a+τ W) ∈ K :=
    detect_hit hab (target_compact _ _ _ _ _).isClosed hf hit
  rw [show τ W = τ g from (past.prefix_eq g v).1,he] at hp
  have hsub : exterior f a b ⊆ T f 1 := image_mono (rest_sub ha hab.le hb)
  have ht' : τ g ∈ Icc 0 ((b-a)/2) := (gap_gauge _ _).bounds (by positivity) _
  apply hd.2.2.2.not_ge
  refine paid_seals hR (related_mono hp.1 hsub) hd.2.1 (mem_closedBall.mp hp.2)
    (add_nonneg ha ht'.1) (by linarith [ht'.2]) hv ht (by positivity) ?_
  intro j hj
  have hmatch (t) (h : t ∈ Icc 0 (3*((b-a)/4))) :
      X f (a+t) = X u a + X W t := hf.start t h
  rw [add_assoc a (τ g) j,
    hmatch _ ⟨add_nonneg ht'.1 hj.1,by linarith [ht'.2,hj.2]⟩,
    hmatch _ ⟨ht'.1,by linarith [ht'.2]⟩]
  have htip : X W (τ g) = tip τ g := (past.before g v ⟨ht'.1,le_rfl⟩).symm
  rw [htip,show X W (τ g+j) = tip τ g + X v j from past.after g hv₀ hj.1,add_assoc]

end
end Conjectures.BrownianBuriedPoints.ClockAux
