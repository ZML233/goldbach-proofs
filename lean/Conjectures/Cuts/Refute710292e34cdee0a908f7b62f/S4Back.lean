import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Edge
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Mesh
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Transfer
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical
namespace SM4

lemma back_H0 (K : ℕ) (x : X K) : H K x 0 = sumF K x := by simp [H,sumF]

lemma back_H_analytic (K : ℕ) (x : X K) (z : ℂ) : AnalyticAt ℂ (H K x) z := by
  unfold H
  apply Finset.analyticAt_fun_sum
  intro n _
  exact analyticAt_const.mul
    ((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp'

lemma back_point {K n : ℕ} (hn : 1 ≤ n) {M : X K → ℝ} (p : X K × ℝ)
    (h0 : (projected K p.1 p.2 0).re ≠ 0)
    (hs : 0 < S K p.1) (hf : sumF K p.1 ≠ 0)
    (hm : ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖H K p.1 z - sumF K p.1‖ ≤ M p.1 * ‖D K p.1‖) :
    Real.log 2 * crossings K n p ≤
      Real.log (1 + M p.1 * Xratio K p.1 * Aratio K p * Dratio K p.1) := by
  have ha : AnalyticOnNhd ℂ (projected K p.1 p.2) (Metric.closedBall 0 (1/2)) := by
    intro z _
    exact analyticAt_const.mul (back_H_analytic K p.1 z)
  have hb (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) (1/2)) :
      ‖projected K p.1 p.2 z - projected K p.1 p.2 0‖ ≤ M p.1 * ‖D K p.1‖ := by
    rw [projected,projected,← mul_sub,norm_mul,back_H0,
      show ‖e (2*Real.pi*p.2)‖ = 1 by simp [e,Complex.norm_exp],one_mul]
    exact hm z (by simpa [Metric.mem_closedBall] using hz)
  have hc := mesh_sign_le_real ha h0 hb hn
  have heq : M p.1 * Xratio K p.1 * Aratio K p * Dratio K p.1 =
      M p.1 * ‖D K p.1‖ / |(projected K p.1 p.2 0).re| := by
    have hf' := norm_pos_iff.mpr hf
    unfold Xratio Aratio Dratio
    field_simp
  rw [heq,mul_comm]
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hc

lemma back_lift {K : ℕ} {g : X K → ℝ} {C : ℝ} (he : (∫ x, g x ∂μ K) ≤ C) :
    (∫ p, g p.1 ∂boxLaw K) ≤ C := (boxLaw_integral_fst g).trans_le he

lemma back_mesh {K n : ℕ} (hk : 2 ≤ K) (hn : 1 ≤ n) {C t : ℝ} (hc : 1000 ≤ C) (ht : 1 ≤ t)
    (hker : KernelGoal K C) (hrr : RatioGoal K C) (htail : TailGoal K C)
    (hbad : (μ K).real {x | Real.exp (-4*t) ≤ Dratio K x} ≤ 1/t^2) :
    (∫ x, meshSpeed (H K x) n ∂μ K) ≤ 10 * ((6 + 4*C)/t / Real.log 2) := by
  have : IsProbabilityMeasure U := ⟨by simp [U,Real.volume_Icc]⟩
  have : IsProbabilityMeasure (boxLaw K) := by unfold boxLaw; infer_instance
  have hp : MeasurePreserving Prod.fst (boxLaw K) (μ K) := measurePreserving_fst
  obtain ⟨M,hi,he,hm⟩ := hker
  obtain ⟨hS,hf,hx,hxe⟩ := hrr
  obtain ⟨hd,hd2,hde⟩ := htail
  have ha0 := projected_zero_ae_ne hf
  obtain ⟨hai,hae⟩ := Aratio_lp_sq hf
  have hbad' : (boxLaw K).real {p | Real.exp (-4*t) ≤ Dratio K p.1} ≤ 1/t^2 :=
    (boxLaw_real_fst_ge (Dratio K) _).trans_le hbad
  have hb : (∫ p, Real.log 2 * crossings K n p ∂boxLaw K) ≤ (6 + 4*C)/t := by
    refine budget (ν := boxLaw K) (t := t) (C := C) (A := fun p => Real.log 2 * crossings K n p)
      (u := fun p => M p.1) (v := fun p => Xratio K p.1) (w := Aratio K)
      (r := fun p => Dratio K p.1) (zero_lt_one.trans_le ht)
      (boxLaw_integrable_fst hi) (boxLaw_integrable_fst hx) hai (boxLaw_integrable_fst hd2)
      (hd.comp measurable_fst) ((crossings_integrable K n).const_mul _) (back_lift he)
      (back_lift hxe) (hae.trans hc) (back_lift hde) hbad' ?_
    filter_upwards [hp.quasiMeasurePreserving.ae hf,ha0] with p hf' h0
    exact ⟨(hm p.1).1,div_nonneg (hS _).le (norm_nonneg _),div_nonneg (norm_nonneg _) (abs_nonneg _),
      div_nonneg (norm_nonneg _) (hS _).le,back_point (M := M) hn p h0 (hS p.1) hf' (hm p.1).2⟩
  rw [integral_const_mul,mul_comm] at hb
  exact (integral_meshSpeed_le_crossings hk hn).trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hb) (by norm_num))
end SM4
end
