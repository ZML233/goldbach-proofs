import Conjectures.BrownianBuriedPoints.FiniteArms.Wings

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

namespace Cuts
variable {ι : Type} (p : ι → ℂ →L[ℝ] ℝ)
  {c ε a b d : ℝ} {f g : Ω} {P : Measure F} [IsProbabilityMeasure P]
variable [Fintype ι]
def chance (μ : Measure Ω) (c : ℝ) := (μ.prod μ).real (pair p c)

lemma trial_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hc : 0 < c) (ha : 1/4 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/4)
    {D E : Set Ω} (hm : MeasurableSet E)
    (h : ∀ q : (Ω × Ω) × Ω, X q.2 0 = 0 → q.2 ∈ D →
      cover p a b c (triple a b q) → triple a b q ∈ E) :
    chance p (P.prod P) c * (P.prod P).real D ≤ (P.prod P).real E := by
  let μ := P.prod P
  let T := triple a b
  have hp := triplelaw hB a b
  have hn := normlaw hB (show 0 < a by linarith) (show b < 1 by linarith)
  rw [chance,← hn.measureReal_preimage (pair_meas p c).nullMeasurableSet,
    ← measureReal_prod_prod,← hp.measureReal_preimage hm.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hg : ∀ᵐ z ∂μ.prod μ, X z.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hB)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg,
    Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hB)] with q h1 h2 hq
  exact h q h2 hq.2 (triple_cover p hc ha hab hb h1 hq.1)

lemma seed (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (hc : 0 < c) :
    chance p (P.prod P) c ≤ (P.prod P).real (near p c 1) := by
  conv_lhs => rw [← mul_one (chance p _ _),← probReal_univ (μ := P.prod P)]
  apply trial_bound p hB hc (a := 1/2) (by norm_num) le_rfl (by norm_num) (near_meas p c 1)
  rintro q _ _ ⟨j,hj,hl,hr⟩
  refine ⟨1/2,by constructor <;> norm_num,?_⟩
  intro x hx y hy
  refine ⟨fun i => ?_,fun h => False.elim (by linarith [hx.1,hy.2])⟩
  have h1 := hj i
  have h2 := (hl x hx).2 i
  have h3 := (hr y hy).2 i
  simp only [map_sub] at h1 h2 h3 ⊢
  constructor <;> linarith

lemma box_meas (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (c ε a : ℝ) (hd : 0 < d) : MeasurableSet (box a d ⁻¹' near p c ε) :=
  (near_meas p c ε).preimage (boxlaw hB a hd).measurable

lemma grow (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : 1/4 ≤ a) (hd : 0 < d) (hd' : d ≤ 1/2) (hb : a+d ≤ 3/4)
    (hc : 0 < c) (hcd : 3*c ≤ Real.sqrt d) (he : 0 < ε) :
    chance p (P.prod P) c * (P.prod P).real (near p c ε) ≤
      (P.prod P).real (near p c (ε/2) ∩ box a d ⁻¹' near p c ε) := by
  have ha0 : 0 ≤ a := by linarith
  have hscale := measurePreserving_scaleMap2 hB (Real.toNNReal_pos.mpr hd).ne'
  rw [← hscale.measureReal_preimage (near_meas p c ε).nullMeasurableSet]
  apply trial_bound p hB hc ha (le_add_of_nonneg_right hd.le) hb
    ((near_meas p _ _).inter (box_meas p hB _ _ _ hd))
  intro q hq hq' hcv
  have h : box a d (triple a (a+d) q) ∈ near p c ε := by
    refine (near_congr p (g := scaleMap2 d.toNNReal q.2) ?_).mpr hq'
    intro t ht
    have e := Real.coe_toNNReal a ha0
    have e' := Real.coe_toNNReal (a+d) (by linarith)
    have hp := mul_nonneg hd.le ht.1
    have ht' : a+d*t ≤ a+d := add_le_add_right (mul_le_of_le_one_right hd.le ht.2) a
    have hh := X_paste_after (t := a.toNNReal) hp q.1.1 q.2 hq
    rw [e] at hh
    rw [Xbox ha0 hd _ ht.1,triple,X_paste_before (ht'.trans_eq e'.symm),hh,
      X_paste_before ((le_add_of_nonneg_right hd.le).trans_eq e'.symm),
      X_paste_before e.ge,add_sub_cancel_left,X_scaleMap2 _ _ ht.1,Real.coe_toNNReal _ hd.le,
      Complex.real_smul,Complex.ofReal_inv]
  exact ⟨fit p ha0 hd hd' (by linarith) hc hcd he h hcv,h⟩

lemma box_indep (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 ≤ a) (hd : 0 < d) (hab : a+d ≤ b) (c ε : ℝ) :
    (P.prod P).real ((box a d ⁻¹' near p c ε) ∩ (box b d ⁻¹' near p c ε)) =
      ((P.prod P).real (near p c ε))^2 := by
  have hb : 0 ≤ b := by linarith
  let A := box a d ⁻¹' near p c ε
  let B := scaleMap2 d.toNNReal ⁻¹' near p c ε
  have hstop : stopMap2 b.toNNReal ⁻¹' A = A := by
    ext f
    refine near_congr p (f := box a d (stopMap2 b.toNNReal f)) (g := box a d f) ?_
    intro x hx
    have hb' := (Real.coe_toNNReal b hb).ge
    rw [Xbox ha hd _ hx.1,Xbox ha hd _ hx.1,X_stopMap2_of_le _ _
      ((add_le_add_right (mul_le_of_le_one_right hd.le hx.2) a).trans (hab.trans hb')),
      X_stopMap2_of_le _ _ ((le_add_of_nonneg_right hd.le).trans (hab.trans hb'))]
  have hscale := measurePreserving_scaleMap2 hB (Real.toNNReal_pos.mpr hd).ne'
  have hm := near_meas p c ε
  have hh := measure_stop_inter_shift hB b.toNNReal (box_meas p hB c ε a hd)
    (hm.preimage hscale.measurable)
  change (P.prod P) ((stopMap2 b.toNNReal ⁻¹' A) ∩ (box b d ⁻¹' near p c ε)) =
    (P.prod P) (stopMap2 b.toNNReal ⁻¹' A) * (P.prod P) B at hh
  rw [hstop] at hh
  unfold A B at hh
  rw [(boxlaw hB a hd).measure_preimage hm.nullMeasurableSet,
    hscale.measure_preimage hm.nullMeasurableSet] at hh
  simp only [Measure.real,hh,ENNReal.toReal_mul,sq]

end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
