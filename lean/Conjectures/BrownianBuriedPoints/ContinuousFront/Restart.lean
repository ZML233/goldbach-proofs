import Conjectures.BrownianBuriedPoints.ContinuousFront.FastSkip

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
variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {h b : ℝ}
  {a : ℝ≥0} {M : ℕ}

def denseAfter (f : Ω) (a : ℝ≥0) (b h : ℝ) (m : ℕ) :=
  {g : Ω | rich (passed (paste a f g) b) h (X f a).re m}

lemma paste_fixed (a : ℝ≥0) (f : Ω) : Measurable (fun g : Ω => paste a f g) :=
  (paste_meas (t := fun _ => a) measurable_const).comp
    ((measurable_const (a := f)).prodMk measurable_id)

lemma denseAfter_meas (f : Ω) (a : ℝ≥0) (b h : ℝ) (m : ℕ) :
    MeasurableSet (denseAfter f a b h m) := by
  have hm : Measurable (fun g => (paste a f g, (X f a).re)) := (paste_fixed a f).prodMk measurable_const
  have hset := (measurable_rich b h m).preimage hm
  rw [Set.preimage_ofPred_eq] at hset
  exact hset

lemma insert_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hh : 0 < h) (M : ℕ)
    (hb : (X f a).re < b) (hx : (X f a).re = front f b a)
    (hw : X f a ∈ reach (T f a) (bank b)) (he : holes f a (1000*h)) (m : ℕ)
    (u : Ω) (δ : ℝ≥0) (hd : 0 < (δ:ℝ)) :
    (P.prod P).real (fast h M) ≤
      (P.prod P).real {v | paste δ v u ∉ denseAfter f a b h m} := by
  obtain ⟨r,hr,hr',hrδ,he'⟩ := holes_choose he M m hd
  obtain ⟨τ,hτ,ht,φ,hφ,hs⟩ := zoom_timed hB.toIsPreBrownianReal
    (show -(r:ℂ) ≠ 0 from neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hr.le] at ht
  rw [← ht] at hrδ
  refine (image_probability hφ (mapsTo_image φ (fast h M))).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with v hv hv'
  obtain ⟨g,hg,rfl⟩ := hv'
  exact fast_skip (v := φ g) (g := g) (d := τ) (a := a) (f := f) (m := m) (M := M)
    (δ := δ) hh hb hx hw hr hr' he' hτ hrδ hv hg (hs g) u

theorem restart_null (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hh : 0 < h) (hp : 0 < (P.prod P).real (fast h M))
    (hb : (X f a).re < b) (hx : (X f a).re = front f b a)
    (hw : X f a ∈ reach (T f a) (bank b)) (he : holes f a (1000*h)) (m : ℕ) :
    (P.prod P) (denseAfter f a b h m) = 0 :=
  origin_null hB hp (denseAfter_meas f a b h m) (insert_bound hB hh M hb hx hw he m)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
