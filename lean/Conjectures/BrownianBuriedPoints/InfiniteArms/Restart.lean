import Conjectures.BrownianBuriedPoints.InfiniteArms.Cut

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R s a p q : ℝ} {z : ℂ} {Q H : Set ℂ → Prop}

lemma uniform_section {G : Ω × Ω → Ω} (h : MeasurePreserving G (μ.prod μ) μ)
    (E : Set Ω) (hp : 0 ≤ p)
    (hE : ∀ᵐ f ∂μ, p ≤ μ.real {g | G (f,g) ∈ E}) : p ≤ μ.real E := by
  simpa using outer_single h E univ hp (hE.mono fun _ hf _ => hf)

lemma mixed_section {G : Ω × Ω → Ω} (h : MeasurePreserving G (μ.prod μ) μ)
    (E A : Set Ω) (hc : p ≤ 1) (hA : q ≤ μ.real A)
    (hE : ∀ᵐ f ∂μ, p ≤ μ.real {g | G (f,g) ∈ E} ∧
      (f ∈ A → 1 ≤ μ.real {g | G (f,g) ∈ E})) :
    p + q*(1-p) ≤ μ.real E := by
  obtain ⟨v,hm,hi,hv,he⟩ := outer_sections h E
  let B := {f | 1 ≤ v f}
  have hb : MeasurableSet B := measurableSet_le measurable_const hm
  have hle : q ≤ μ.real B := hA.trans
    (outer_mono (hE.mono fun f hf ha => (hf.2 ha).trans (hv f)))
  have h1 : (∫ f, p + B.indicator (fun _ => 1-p) f ∂μ) ≤ ∫ f, v f ∂μ := by
    refine integral_mono_ae ((integrable_const _).add ((integrable_const _).indicator hb)) hi ?_
    filter_upwards [hE] with f hf
    by_cases h' : f ∈ B
    · rw [indicator_of_mem h']
      linarith only [show 1 ≤ v f from h']
    rw [indicator_of_notMem h',add_zero]
    exact hf.1.trans (hv f)
  rw [he,integral_add (integrable_const _) ((integrable_const _).indicator hb),
    integral_indicator_const _ hb,integral_const,probReal_univ] at h1
  simp only [smul_eq_mul,one_mul] at h1
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hc)) _).trans h1

lemma law (hB : IsBrownianReal (fun t (x : F) => x t) P) (hz : ‖z‖ < s) :
    MeasurePreserving (fun a : Ω × Ω => paste (first (rim s) z a.1) a.1 a.2)
      ((P.prod P).prod (P.prod P)) (P.prod P) :=
  first_law hB.toIsPreBrownianReal (rim_closed _) (reach hB hz)

lemma after_hit (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {t : ℝ≥0} {f : Ω} (hs : ∀ u ∈ Ico (0:ℝ) t, ‖z + X f u‖ < R)
    (hz : ‖z + X f t‖ < R)
    (cont : p ≤ (P.prod P).real (test (z + X f t) R (fun S => Q (trace z f t ∪ S)))) :
    p ≤ (P.prod P).real {g | paste t f g ∈ test z R Q} := by
  refine cont.trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB hz] with g hg hh
  intro h
  change Q (run _ _ _)
  rwa [split_run hs hg hh]

lemma outward (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hz : ‖z‖ < s) (hs : s < R) (hp : 0 ≤ p)
    (cont : ∀ S, H S → ∀ w : ℂ, ‖w‖ = s →
      p ≤ (P.prod P).real (test w R (fun U => Q (S ∪ U)))) :
    (P.prod P).real (test z s H) * p ≤ (P.prod P).real (test z R Q) := by
  refine outer_single (law hB hz) _ _ hp ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB hz] with f hf hh h
  have he : ‖z + X f (first (rim s) z f)‖ = s := (first_mem (rim_closed _) hh).2
  exact after_hit hB (fun u hu => (before_rim hf hz u hu).trans hs)
    (he.trans_lt hs) (cont _ h _ he)

lemma escape_prob (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 < a) (haz : a < ‖z‖) (hz : ‖z‖ < R) :
    (P.prod P).real (AnnulusHitOuter a R z)ᶜ =
    1 - (Real.log ‖z‖ - Real.log a) / (Real.log R - Real.log a) := by
  rw [probReal_compl_eq_one_sub (upperMeas (haz.trans hz) z),
    annulusExitProb_eq_log hB ha (haz.trans hz) haz hz,
    Real.log_div (ha.trans haz).ne' ha.ne',Real.log_div (ha.trans (haz.trans hz)).ne' ha.ne']

lemma inward (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : a < ‖z‖) (hz : ‖z‖ < R) (hp : 0 ≤ p)
    (hm : Monotone Q)
    (cont : ∀ w : ℂ, ‖w‖ = a → p ≤ (P.prod P).real (test w R Q)) :
    (P.prod P).real (AnnulusHitOuter a R z)ᶜ * p ≤ (P.prod P).real (test z R Q) := by
  let K := rim a ∪ rim R
  have hc : IsClosed K := (rim_closed _).union (rim_closed _)
  have hg : ∀ᵐ f ∂(P.prod P), f ∈ hits K z := by
    filter_upwards [reach hB hz] with f hf
    obtain ⟨t,ht,he⟩ := hf
    exact ⟨t,ht,Or.inr he⟩
  refine outer_single (first_law hB.toIsPreBrownianReal hc hg) _ _ hp ?_
  filter_upwards [ae_annulusHitOuter_or_inner hB ha hz,hg] with f hf hh he
  obtain ⟨u,hu,hs,he'⟩ := hf.resolve_left he
  let t := first K z f
  have ht : (t:ℝ) ≤ u := first_le (show u ∈ times K z f from ⟨hu.le,Or.inl he'⟩)
  have htime : (t:ℝ) = u := ht.eq_of_not_lt (by
    intro h
    have h' := hs _ ⟨t.2,h⟩
    exact (first_mem hc hh).2.elim (fun h0 => h'.1.ne' h0) (fun h0 => h'.2.ne h0))
  have hza : ‖z + X f t‖ = a := htime.symm ▸ he'
  refine after_hit hB (t := t) (f := f) (fun v hv => (hs v ⟨hv.1,hv.2.trans_le ht⟩).2)
    (hza.trans_lt (ha.trans hz)) ((cont _ hza).trans (measureReal_mono ?_))
  exact fun _ h => hm subset_union_right h

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
