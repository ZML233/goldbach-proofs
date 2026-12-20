import Conjectures.BrownianBuriedPoints.FiniteArms.Reflection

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
def density := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-100)

lemma density_pos : 0 < density := by unfold density; positivity

lemma gain (hB : IsBrownianReal (fun t (x : F) => x t) P) (ha : 0 < a) (ha' : a < 1) :
    density*a ≤ (P.prod P).real (survives a) := by
  refine le_trans ?_ (reflection hB ha ha')
  have eq : {f : Ω | (X f 1).re ∈ Icc 6 (6+a)} =
      ((fun x : F => x 1) ⁻¹' Icc 6 (6+a)) ×ˢ (univ : Set F) := by
    ext f; simp [X]
  rw [eq,measureReal_prod_prod,probReal_univ,mul_one,Measure.real,
    ← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Icc,
    (hB.toIsPreBrownianReal.hasLaw_eval 1).map_eq]
  have h : ENNReal.ofReal (density*a) ≤ gaussianReal 0 1 (Icc 6 (6+a)) := by
    rw [gaussianReal_apply 0 one_ne_zero,ENNReal.ofReal_mul density_pos.le,
      show ENNReal.ofReal a = volume (Icc 6 (6+a)) by rw [Real.volume_Icc,add_sub_cancel_left],
      ← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_Icc
    intro x hx
    unfold gaussianPDF
    apply ENNReal.ofReal_le_ofReal
    rw [density,gaussianPDFReal_def,NNReal.coe_one,mul_one]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hx.1,hx.2]
  simpa only [ENNReal.toReal_ofReal (mul_pos density_pos ha).le] using
    ENNReal.toReal_mono (measure_ne_top _ _) h

lemma linear_chance (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    LinearChance (P.prod P) := by
  let μ := P.prod P
  obtain ⟨r,hr,ht⟩ := prob_tube_hit_ball hB.toIsPreBrownianReal
  let B := {g : F | ∀ t ∈ I_unit, |g (Real.toNNReal t)| ≤ 6}
  have hB' : r ≤ P.real B := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (ht 0 (by norm_num))
    rw [ENNReal.toReal_ofReal hr.le] at h
    have hm : μ.real ((univ : Set F) ×ˢ B) = P.real B := by
      rw [measureReal_prod_prod,probReal_univ,one_mul]
    refine h.trans (le_trans (measureReal_mono ?_) hm.le)
    intro f hf
    refine ⟨mem_univ _,fun t h' => ?_⟩
    simpa [X] using (Complex.abs_im_le_norm (X f t)).trans (hf.2 t h').le
  refine ⟨density*r/2,div_pos (mul_pos density_pos hr) (by norm_num),?_⟩
  intro v hv
  apply Eventually.of_forall
  intro n
  let a := δ n / 2
  have ha := half_pos (show 0 < δ n from rho_pos _)
  have ha' : a < 1 := by unfold a δ; linarith [rho_one (n+1)]
  let A := {g : F | 6 ≤ g 1 ∧ ∀ t ∈ I_unit, -a ≤ g (Real.toNNReal t)}
  have hA : density*a ≤ P.real A := by
    have h := gain hB ha ha'
    rw [show survives a = A ×ˢ (univ : Set F) by ext f; simp [survives,A,X,I_unit],
      measureReal_prod_prod,probReal_univ,mul_one] at h
    exact h
  have hp : density*r/2 * δ n ≤ μ.real (A ×ˢ B) := by
    rw [measureReal_prod_prod,show density*r/2 * δ n = density*a*r by unfold a; ring]
    exact mul_le_mul hA hB' hr.le measureReal_nonneg
  let k : ℂ := ⟨1,-v⟩
  have hk : ‖k‖^2 = 1+v^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; simp [k,sq]
  have hv1 := hv.1
  have hv2 := hv.2
  have hlo : 1 ≤ ‖k‖ := by nlinarith [norm_nonneg k]
  have hhi : ‖k‖ ≤ 3/2 := by nlinarith
  have eq (f : Ω) (t : ℝ) : (‖k‖:ℂ)*X (rotMap2 k.arg f) t = k * X f t := by
    rw [X_rotMap2,← mul_assoc,Complex.norm_mul_exp_arg_mul_I]
  have er (f : Ω) (t : ℝ) : ‖k‖ * (rotMap2 k.arg f).1 t.toNNReal = prism v (X f t) := by
    have h := congrArg Complex.re (eq f t)
    simpa [k,prism_eq,X] using h
  have hp' := measurePreserving_rotMap2 hB.toIsPreBrownianReal k.arg
  have hm : MeasurableSet A := by
    apply IsClosed.measurableSet
    simp only [A,ofPred_and,ofPred_forall]
    exact (isClosed_le continuous_const (continuous_eval_const _)).inter (isClosed_iInter fun t =>
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_eval_const _))
  have hm' : MeasurableSet B := by
    apply IsClosed.measurableSet
    simp only [B,ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const _).abs continuous_const
  rw [← hp'.measureReal_preimage (hm.prod hm').nullMeasurableSet] at hp
  refine hp.trans (measureReal_mono ?_)
  rintro f ⟨⟨hf,hf'⟩,hg⟩
  refine ⟨⟨?_,fun t ht' => ?_⟩,fun t ht' => ?_⟩
  · rw [← er,Real.toNNReal_one]
    nlinarith
  · rw [← er]
    have h := hf' t ht'
    unfold a at h
    nlinarith [show 0 < δ n from rho_pos _]
  have h := congrArg Complex.im (eq f t)
  have e : ‖k‖ * (rotMap2 k.arg f).2 t.toNNReal = (X f t).im - v*(X f t).re := by
    simpa [k,X,sub_eq_add_neg] using h
  rw [← e,abs_mul,abs_of_nonneg (norm_nonneg _)]
  nlinarith [hg t ht',abs_nonneg ((rotMap2 k.arg f).2 t.toNNReal)]
end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
