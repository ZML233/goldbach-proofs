import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Goals

section
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical
namespace SM4

variable {K : ℕ}

private lemma angle_sumF_cont (K : ℕ) : Continuous (sumF K) := by
  unfold sumF SM4.a mult e V17.arg
  fun_prop

private lemma angle_projected_zero (K : ℕ) (x : X K) (u : ℝ) :
    projected K x u 0 = e (2 * Real.pi * u) * sumF K x := by
  simp [projected, H, sumF]

private lemma angle_re_measurable (K : ℕ) :
    Measurable (fun p : X K × ℝ => (projected K p.1 p.2 0).re) := by
  simp_rw [angle_projected_zero]
  have hc : Continuous (fun p : X K × ℝ => sumF K p.1) :=
    (angle_sumF_cont K).comp continuous_fst
  unfold e
  apply Continuous.measurable
  fun_prop

theorem projected_zero_ae_ne (hF : ∀ᵐ x ∂μ K, sumF K x ≠ 0) :
    ∀ᵐ p ∂boxLaw K, (projected K p.1 p.2 0).re ≠ 0 := by
  unfold boxLaw
  apply (Measure.ae_prod_iff_ae_ae _).2
  · filter_upwards [hF] with x hx
    simp only [angle_projected_zero]
    exact phase_re_ae_ne_zero _ hx
  · exact (measurableSet_eq_fun (angle_re_measurable K) measurable_const).compl

private lemma angle_lp_sq_fiber (x : X K) (hx : sumF K x ≠ 0) :
    Integrable (fun u => lp (Aratio K (x,u)) ^ 2) U ∧
      (∫ u, lp (Aratio K (x,u)) ^ 2 ∂U) ≤ 66 := by
  have he (u : ℝ) : lp (Aratio K (x,u)) =
      max 0 (-Real.log (|(e (2 * Real.pi * u) * sumF K x).re| / ‖sumF K x‖)) := by
    unfold lp Aratio
    rw [angle_projected_zero, ← Real.log_inv, inv_div]
  simp_rw [he]
  exact phase_logNeg_sq _ hx

theorem Aratio_lp_sq_66 (hF : ∀ᵐ x ∂μ K, sumF K x ≠ 0) :
    Integrable (fun p => lp (Aratio K p) ^ 2) (boxLaw K) ∧
      (∫ p, lp (Aratio K p) ^ 2 ∂boxLaw K) ≤ 66 := by
  let f := fun p : X K × ℝ => lp (Aratio K p) ^ 2
  have hm : Measurable f := by
    have hr : Measurable (Aratio K) :=
      ((angle_sumF_cont K).measurable.comp measurable_fst).norm.div (angle_re_measurable K).abs
    unfold f lp
    fun_prop
  have hpos (p) : 0 ≤ f p := sq_nonneg _
  have hb : ∀ᵐ x ∂μ K, (∫ u, f (x,u) ∂U) ≤ 66 := by
    filter_upwards [hF] with x hx using (angle_lp_sq_fiber x hx).2
  have hconst : Integrable (fun _ : X K => (66 : ℝ)) (μ K) := integrable_const _
  have hi : Integrable f ((μ K).prod U) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hF] with x hx using (angle_lp_sq_fiber x hx).1
    · simp_rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
      refine hconst.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hb] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun u => hpos (x,u)))]
      exact hx
  refine ⟨hi, ?_⟩
  change (∫ p, f p ∂(μ K).prod U) ≤ 66
  rw [integral_prod f hi]
  refine (integral_mono_ae hi.integral_prod_left hconst hb).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

theorem Aratio_lp_sq (hF : ∀ᵐ x ∂μ K, sumF K x ≠ 0) :
    Integrable (fun p => lp (Aratio K p) ^ 2) (boxLaw K) ∧
      (∫ p, lp (Aratio K p) ^ 2 ∂boxLaw K) ≤ 1000 := by
  obtain ⟨hi, hb⟩ := Aratio_lp_sq_66 hF
  exact ⟨hi, hb.trans (by norm_num)⟩

section FirstMarginal

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  {ρ : Measure Y} [IsProbabilityMeasure ρ] (ν : Measure Z) [IsProbabilityMeasure ν]

theorem prob_prod_fst_integrable_integral {M : Y → ℝ} (hM : Integrable M ρ) :
    Integrable (fun p => M p.1) (ρ.prod ν) ∧
      (∫ p, M p.1 ∂ρ.prod ν) = ∫ y, M y ∂ρ := by
  exact ⟨hM.comp_fst ν, by rw [integral_fun_fst, probReal_univ, one_smul]⟩

theorem prob_prod_fst_ge (ρ : Measure Y) (M : Y → ℝ) (a : ℝ) :
    (ρ.prod ν) {p | a ≤ M p.1} = ρ {y | a ≤ M y} := by
  change (ρ.prod ν) (Prod.fst ⁻¹' {y | a ≤ M y}) = _
  rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]

end FirstMarginal

private lemma angle_prob_U : IsProbabilityMeasure U := by
  constructor
  simp [U, Real.volume_Icc]

theorem boxLaw_integrable_fst {M : X K → ℝ} (hM : Integrable M (μ K)) :
    Integrable (fun p => M p.1) (boxLaw K) :=
  hM.comp_fst U

theorem boxLaw_integral_fst (M : X K → ℝ) :
    (∫ p, M p.1 ∂boxLaw K) = ∫ x, M x ∂μ K := by
  let _ := angle_prob_U
  rw [boxLaw, integral_fun_fst, probReal_univ, one_smul]

theorem boxLaw_fst_ge (M : X K → ℝ) (a : ℝ) :
    boxLaw K {p | a ≤ M p.1} = μ K {x | a ≤ M x} := by
  let _ := angle_prob_U
  exact prob_prod_fst_ge U (μ K) M a

theorem boxLaw_real_fst_ge (M : X K → ℝ) (a : ℝ) :
    (boxLaw K).real {p | a ≤ M p.1} = (μ K).real {x | a ≤ M x} := by
  rw [measureReal_def, measureReal_def, boxLaw_fst_ge]

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

variable {K n : ℕ}

private def crossCell (K n i : ℕ) (p : X K × ℝ) : ℝ :=
  if (projected K p.1 p.2 (i / (4*n) : ℝ)).re *
      (projected K p.1 p.2 ((i+1) / (4*n) : ℝ)).re < 0 then 1 else 0

private lemma crossCell_integrable (K n i : ℕ) :
    Integrable (crossCell K n i) ((μ K).prod U) := by
  have hc (z : ℂ) :
      Continuous (fun p : X K × ℝ => (projected K p.1 p.2 z).re) := by
    unfold projected H SM4.a mult e arg
    fun_prop
  have hm := measurableSet_lt
    ((hc ((i / (4*n) : ℝ) : ℂ)).mul (hc (((i+1) / (4*n) : ℝ) : ℂ))).measurable
    (measurable_const (a := (0:ℝ)))
  exact (integrable_const (μ := (μ K).prod U) (1:ℝ)).indicator hm

theorem crossings_integrable (K n : ℕ) : Integrable (crossings K n) (boxLaw K) :=
  integrable_finsetSum (range n) (f := crossCell K n) fun i _ => crossCell_integrable K n i

private def crossAngle (A B : ℂ) : ℝ := |(B / A).im| / ‖B / A‖

private lemma crossAngle_le (A B : ℂ) :
    crossAngle A B ≤ 10 * ∫ u, if (e (2 * Real.pi * u) * A).re *
      (e (2 * Real.pi * u) * B).re < 0 then (1 : ℝ) else 0 ∂U := by
  let E := {u : ℝ | (e (2 * Real.pi * u) * A).re * (e (2 * Real.pi * u) * B).re < 0}
  have hm : MeasurableSet E := by
    unfold E e
    apply measurableSet_lt <;> fun_prop
  change crossAngle A B ≤ 10 * ∫ u, E.indicator 1 u ∂U
  rw [integral_indicator_one hm]
  by_cases hA : A = 0
  · rw [hA, crossAngle, div_zero, norm_zero, div_zero]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  by_cases hB : B = 0
  · rw [hB, crossAngle, zero_div, norm_zero, div_zero]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  have ht : crossAngle A B / 10 ≤ U.real E := by
    rw [crossAngle, ← div_mul_eq_div_div_swap]
    exact phase_opposite A B hA hB
  rw [mul_comm]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 10)).mp ht

private def firstAngle (K n : ℕ) (x : X K) : ℝ :=
  crossAngle (H K x 0) (H K x ((1 / (4*n) : ℝ) : ℂ))

private lemma firstAngle_integrable (K n : ℕ) :
    Integrable (firstAngle K n) (μ K) := by
  have hm (z : ℂ) : Measurable (fun x : X K => H K x z) := by
    unfold H SM4.a mult e arg
    fun_prop
  have hmeas : Measurable (firstAngle K n) := by
    have hr := (hm ((1 / (4*n) : ℝ) : ℂ)).div (hm 0)
    exact (Complex.measurable_im.comp hr).abs.div hr.norm
  refine (integrable_const (μ := μ K) (1:ℝ)).mono' hmeas.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  let r := H K x ((1 / (4*n) : ℝ) : ℂ) / H K x 0
  change ‖|r.im| / ‖r‖‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
  by_cases hr : r = 0
  · simp [hr]
  exact (div_le_one (norm_pos_iff.mpr hr)).mpr (Complex.abs_im_le_norm _)

private lemma meshSpeed_firstAngle (K n : ℕ) (x : X K) :
    meshSpeed (H K x) n = (n:ℝ) * firstAngle K n x := by
  simp only [meshSpeed, firstAngle, crossAngle, mul_div_assoc]

theorem meshSpeed_integrable (K n : ℕ) :
    Integrable (fun x => meshSpeed (H K x) n) (μ K) := by
  simp only [meshSpeed_firstAngle]
  exact (firstAngle_integrable K n).const_mul _


private lemma firstAngle_shift (hK : 2 ≤ K) (n i : ℕ) (x : X K) :
    firstAngle K n (shift K ((i / (4*n) : ℝ) / h K) x) =
      crossAngle (H K x (i / (4*n) : ℝ)) (H K x ((i+1) / (4*n) : ℝ)) := by
  let t : ℝ := i / (4*n)
  let u := t / h K
  have hh : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega) : (1:ℝ) < K)
  have hu : (u : ℂ) * h K = (t : ℂ) := by
    rw [← Complex.ofReal_mul, show u * h K = t from div_mul_cancel₀ t hh.ne']
  have hr : ((1 / (4*n) : ℝ) : ℂ) + (t:ℂ) = (((i+1) / (4*n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, add_comm, ← add_div]
  have he : e (-(u * h K)) ≠ 0 := Complex.exp_ne_zero _
  unfold firstAngle crossAngle
  rw [H_shift hK u, H_shift hK u, hu, zero_add, hr, mul_div_mul_left _ _ he]

private lemma integral_firstAngle_le_cell (hK : 2 ≤ K) (n i : ℕ) :
    (∫ x, firstAngle K n x ∂μ K) ≤
      10 * ∫ p, crossCell K n i p ∂(μ K).prod U := by
  let u := (i / (4*n) : ℝ) / h K
  have hm := shift_mp K u
  have hi := firstAngle_integrable K n
  have ha : AEStronglyMeasurable (firstAngle K n) ((μ K).map (shift K u)) := by
    rw [hm.map_eq]
    exact hi.aestronglyMeasurable
  have he : (∫ x, firstAngle K n (shift K u x) ∂μ K) =
      ∫ x, firstAngle K n x ∂μ K := by
    rw [← integral_map hm.aemeasurable ha, hm.map_eq]
  have hc := crossCell_integrable K n i
  rw [← he, integral_prod _ hc, ← integral_const_mul]
  refine integral_mono (hm.integrable_comp_of_integrable hi)
    (hc.integral_prod_left.const_mul _) ?_
  intro x
  change firstAngle K n (shift K u x) ≤ 10 * ∫ v, crossCell K n i (x, v) ∂U
  rw [firstAngle_shift hK n i]
  exact crossAngle_le _ _

theorem integral_meshSpeed_le_crossings (hK : 2 ≤ K) (_hn : 1 ≤ n) :
    (∫ x, meshSpeed (H K x) n ∂μ K) ≤
      10 * ∫ p, crossings K n p ∂boxLaw K := by
  simp only [meshSpeed_firstAngle, integral_const_mul]
  change (n:ℝ) * (∫ x, firstAngle K n x ∂μ K) ≤
    10 * ∫ p, ∑ i ∈ range n, crossCell K n i p ∂(μ K).prod U
  rw [integral_finsetSum (range n) (f := crossCell K n)
    (fun i _ => crossCell_integrable K n i), mul_sum]
  calc
    _ = ∑ _i ∈ range n, (∫ x, firstAngle K n x ∂μ K) := by simp
    _ ≤ _ := sum_le_sum fun i _ => integral_firstAngle_le_cell hK n i

end SM4
end
end
