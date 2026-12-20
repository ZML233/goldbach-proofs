import Conjectures.BrownianBuriedPoints.Clock.LastQuarter
import Conjectures.BrownianBuriedPoints.Clock.Factor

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

def cap (μ : Measure Ω) (s : ℝ) (e : Option Route) (a b r m N : ℝ) (q : ℝ≥0∞) :=
  ∀ (u w : Ω) (z : ℂ) (B : Set Ω), MeasurableSet B →
    (∀ g ∈ B, completion u w s e a b r m N g z) → μ B ≤ q

variable {P : Measure F} [IsProbabilityMeasure P] {u w : Ω} {a b s r m N : ℝ}
  {d : ℝ≥0} {e : Option Route} {q : ℝ≥0∞}

lemma pair_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {a₀ : ℝ≥0} (hb : b = (a₀:ℝ) + 4*d) (hd : 0 < (d:ℝ)) (hN : 0 ≤ N)
    (hc : cap (P.prod P) s e a₀ b r m N q) (hw : X w 0 = 0) (u : Ω) :
    ((P.prod P).prod (P.prod P)) {p : Ω × Ω | bad (combine a₀ d u w p.1 p.2) s e a₀ b r m N}
      ≤ ENNReal.ofReal (N^2/(2*d)) * q := by
  have := finite_disk N
  let A := {p : Ω × ℂ | completion u w s e a₀ b r m N p.1 p.2}
  have hn (p) (hp : p ∈ A) : ‖p.2‖ ≤ N := by
    obtain ⟨f,hf,hf'⟩ := hp
    rw [← hf.finish]
    exact hf'.1.2.2.1
  have hz : Measurable (fun g => X u a₀ + X g (3*(d:ℝ))) := measurable_const.add (measurable_X_eval _)
  refine le_trans (measure_mono_ae ?_) (last_quarter hB hd hN (completion_null _ _ _ _ _ _ _ _ _ _)
    hn (hc u w) hz)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_X_zero hB),
    Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hB)] with p hg hh hp
  exact ⟨_,combine_matches hb hg hh hw,hp⟩

lemma forward_cost (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 ≤ a) (hab : a < b) (hN : 0 ≤ N) (hc : cap (P.prod P) s e a b r m N q)
    {A : Set Ω} (hm : MeasurableSet A) (hs : ∀ f ∈ A, bad f s e a b r m N) :
    (P.prod P) A ≤ ENNReal.ofReal (2*N^2/(b-a)) * q := by
  let a₀ : ℝ≥0 := ⟨a,ha⟩
  let d : ℝ≥0 := ⟨(b-a)/4,by positivity⟩
  have hd : 0 < (d:ℝ) := by change 0 < (b-a)/4; positivity
  have hb : b = (a₀:ℝ) + 4*d := by change b = a + 4*((b-a)/4); ring
  have he : 2*N^2/(b-a) = N^2/(2*d) := by change _ = N^2/(2*((b-a)/4)); have := sub_pos.mpr hab; field_simp; ring
  have hp := combine_law hB a₀ d
  rw [he,← hp.measure_preimage hm.nullMeasurableSet,Measure.prod_apply (hm.preimage hp.measurable)]
  refine lintegral_le_const ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hB)] with p hw
  exact le_trans (measure_mono fun _ h => hs _ h) (pair_bound hB hb hd hN hc hw p.1)

abbrev uni : Measure ℝ := volume.restrict I_unit

lemma uni_prob : IsProbabilityMeasure uni := by
  constructor
  simp [uni,I_unit,Real.volume_Icc]

lemma marked_cost (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 ≤ a) (hab : a < b) (hN : 0 ≤ N)
    (hc : ∀ s : ℝ, cap (P.prod P) s e a b r m N q) :
    ((P.prod P).prod uni) {p : Ω × ℝ | bad p.1 p.2 e a b r m N} ≤
      ENNReal.ofReal (2*N^2/(b-a)) * q := by
  have := uni_prob
  obtain ⟨A,hA,hm,he⟩ := (bad_null ((P.prod P).prod uni)
    measurable_fst measurable_snd e a b r m N).exists_measurable_subset_ae_eq
  rw [← measure_congr he,Measure.prod_apply_symm hm]
  exact lintegral_le_const (Eventually.of_forall fun t =>
    forward_cost hB ha hab hN (hc t) (hm.preimage (measurable_id.prodMk measurable_const))
      (fun _ hf => hA hf))

end
end Conjectures.BrownianBuriedPoints.ClockAux
