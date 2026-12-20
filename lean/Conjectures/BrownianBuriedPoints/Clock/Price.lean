import Conjectures.BrownianBuriedPoints.Clock.Alarm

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

variable {P : Measure F} [IsProbabilityMeasure P] {R a b r m c N : ℝ}

lemma short_delay (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hR : 0 < R) (hab : a < b) :
    (P.prod P).real {v | ‖X v ((b-a)/4)‖ ≤ R} ≤ 2*R^2/(b-a) := by
  let d : ℝ≥0 := ⟨(b-a)/4,by positivity⟩
  have hd : 0 < (d:ℝ) := by change 0 < (b-a)/4; positivity
  have he := shift_bound (N := R) (A := closedBall 0 R) hB hd 0 isClosed_closedBall.measurableSet
    Subset.rfl
  rw [diskLaw,Measure.restrict_apply isClosed_closedBall.measurableSet,inter_self,
    Complex.volume_closedBall] at he
  have he' : {v | ‖X v ((b-a)/4)‖ ≤ R} =
      (fun v => (0:ℂ) + X v d) ⁻¹' closedBall 0 R := by
    ext v; simp [d,mem_closedBall]; rfl
  rw [Measure.real_def,he']
  refine (ENNReal.toReal_mono (by finiteness) he).trans ?_
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hR.le,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ 1 / (2 * Real.pi * (d:ℝ)) by positivity),
    ENNReal.coe_toReal,NNReal.coe_real_pi]
  change 1 / (2 * Real.pi * ((b-a)/4)) * (R^2 * Real.pi) ≤ _
  have := Real.pi_pos
  have := sub_pos.mpr hab
  exact le_of_eq (by field_simp; ring)

lemma price (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hR : 0 < R) (hr : R ≤ r/32) (hs : 1-c ≤ (P.prod P).real (paid 0 R m))
    (s : ℝ) (e : Option Route) (N : ℝ) :
    cap (P.prod P) s e a b r m N (ENNReal.ofReal (c + 2*R^2/(b-a))) := by
  intro u w z B hm hsub
  rcases B.eq_empty_or_nonempty with h|⟨g₀,hg₀⟩
  · simp [h]
  obtain ⟨f₀,h₀,hf₀⟩ := hsub g₀ hg₀
  let K := target f₀ a b r (mark f₀ s e)
  let τ := detect (X u a) K a b
  have past := detect_past hab (X u a) K
  let q := c + 2*R^2/(b-a)
  have hp (g : Ω) (_ : g ∈ (univ : Set Ω)) :
      1-q ≤ (P.prod P).real {v | spliceAt τ g v ∉ B} := by
    let E := {v | spliceAt τ g v ∉ B}
    let L := {v | ‖X v ((b-a)/4)‖ ≤ R}
    have he : (P.prod P).real (paid 0 R m) ≤ (P.prod P).real (E ∪ L) := by
      apply outer_mono
      filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with v hv hv'
      rcases le_total ‖X v ((b-a)/4)‖ R with h|h
      · exact .inr h
      exact .inl fun hmem => excludes_completion ha hab hb hr ⟨g₀,h₀⟩ hf₀.1.1 g hv' hv h
        (hsub _ hmem)
    have hl : (P.prod P).real L ≤ 2*R^2/(b-a) := short_delay hB.toIsPreBrownianReal hR hab
    change 1-q ≤ (P.prod P).real E
    unfold q
    linarith [he.trans (measureReal_union_le E L)]
  have hle := past.cost hB hm (subset_univ B) hp
  rw [probReal_univ,mul_one] at hle
  exact (ofReal_measureReal (measure_ne_top (P.prod P) B)).symm.le.trans (ENNReal.ofReal_le_ofReal hle)

lemma bad_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hN : 0 ≤ N)
    (hR : 0 < R) (hr : R ≤ r/32) (hs : 1-c ≤ (P.prod P).real (paid 0 R m))
    (e : Option Route) :
    ((P.prod P).prod uni) {p : Ω × ℝ | bad p.1 p.2 e a b r m N} ≤
      ENNReal.ofReal (2*N^2/(b-a)) * ENNReal.ofReal (c + 2*R^2/(b-a)) :=
  marked_cost hB.toIsPreBrownianReal ha hab hN fun s => price hB ha hab hb hR hr hs s e N

end
end Conjectures.BrownianBuriedPoints.ClockAux
