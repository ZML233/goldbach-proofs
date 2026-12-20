import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.LocalBV

open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

def cutZ (x : ℝ) := Real.exp (Real.log x ^ (7/8:ℝ))
def cutU (x : ℝ) := x ^ (1/10:ℝ)
def cutK := 40 + 2 * Real.exp 2
def cutR (x : ℝ) := ⌈cutK * Real.log (Real.log x)⌉₊

lemma tend_loglog : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma cutZ_atTop : Tendsto cutZ atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/8)).comp
    Real.tendsto_log_atTop)

lemma cutK_pos : 0 < cutK := by unfold cutK; positivity

lemma cutR_bounds {x : ℝ} (h : 1 ≤ Real.log (Real.log x)) :
    cutK * Real.log (Real.log x) ≤ ((cutR x + 1:ℕ):ℝ) ∧
    ((cutR x + 1:ℕ):ℝ) ≤ (cutK+2) * Real.log (Real.log x) := by
  have hl : 0 ≤ Real.log (Real.log x) := by linarith
  unfold cutR
  push_cast
  have h₁ := Nat.le_ceil (cutK * Real.log (Real.log x))
  have h₂ := Nat.ceil_lt_add_one (mul_nonneg cutK_pos.le hl)
  constructor <;> linarith

lemma cut_factorial :
    ∀ᶠ x : ℝ in atTop,
      (Sz (cutZ x)) ^ (cutR x + 1) / (((cutR x + 1).factorial):ℝ) ≤
        1/(Real.log x)^40 := by
  obtain ⟨C,hC,hM⟩ := sum_prime_inv_pred_le
  filter_upwards [cutZ_atTop.eventually_ge_atTop 2,tend_loglog.eventually_ge_atTop 1,
    tend_loglog.eventually_ge_atTop C, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hz hl hc hL
  have hLp : 0 < Real.log x := by linarith
  have hll : 0 ≤ Real.log (Real.log x) := by linarith
  have hs : Sz (cutZ x) ≤ 2 * Real.log (Real.log x) := by
    have h : Sz (cutZ x) ≤ Real.log (Real.log (cutZ x)) + C := hM _ hz
    rw [cutZ, Real.log_exp, Real.log_rpow hLp] at h
    unfold cutZ
    linarith
  have hr := (cutR_bounds hl).1
  have hK : Real.exp 2 * Sz (cutZ x) ≤ ((cutR x + 1:ℕ):ℝ) := by
    refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos 2).le).trans (le_trans ?_ hr)
    unfold cutK
    linarith
  have hbase := pow_div_factorial_le_exp_neg (Sz_nonneg _) (Nat.succ_pos _) hK
  refine hbase.trans ?_
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,Real.log_exp]
  have hk : (40:ℝ) ≤ cutK := by unfold cutK; linarith [Real.exp_pos 2]
  simpa using (mul_le_mul_of_nonneg_right hk hll).trans hr

lemma cut_height :
    ∀ᶠ x : ℝ in atTop, cutZ x ^ (cutR x + 1) ≤ x ^ (1/50:ℝ) := by
  have hk := cutK_pos
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).bound
    (show 0 < 1/((cutK+2)*50) by positivity)
  filter_upwards [Real.tendsto_log_atTop.eventually he,tend_loglog.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop 0] with x h hl hL hx
  have hLp : 0 < Real.log x := by linarith
  have hll : 0 ≤ Real.log (Real.log x) := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hll,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hLp.le _),one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at h
  have hR : ((cutR x + 1:ℕ):ℝ) ≤ 1/50 * Real.log x ^ (1/8:ℝ) :=
    (cutR_bounds hl).2.trans (by linarith)
  rw [cutZ, ← Real.exp_nat_mul, Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ Real.log x ^ (7/8:ℝ))).trans ?_
  rw [mul_assoc,← Real.rpow_add hLp,show (1/8:ℝ)+7/8 = 1 by norm_num, Real.rpow_one]
  exact le_of_eq (mul_comm _ _)

lemma cut_mod (W : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x^(3/5:ℝ) ≤ Y →
      (W:ℝ)*cutU x^2*cutZ x^(cutR x+1) ≤ Y^(2/5:ℝ) := by
  filter_upwards [cut_height, (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).eventually_ge_atTop W,
    eventually_ge_atTop 1] with x hz hw hx
  have hp : 0 < x := by linarith
  intro Y hy
  have hu : cutU x^2 = x^(1/5:ℝ) := by
    rw [cutU,← Real.rpow_natCast,← Real.rpow_mul hp.le]
    norm_num
  rw [hu]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ x^(1/5:ℝ)))
    hz (by unfold cutZ; positivity) (by positivity)).trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hy (by norm_num : (0:ℝ) ≤ 2/5))
  rw [← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_mul hp.le]
  norm_num

lemma log_pow_le :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ 40 ≤ x ^ (1/4:ℝ) := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/160)).bound one_pos
  filter_upwards [he,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with x h hL hx
  have hl : 0 ≤ Real.log x := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx.le _),one_mul] at h
  refine (pow_le_pow_left₀ hl h 40).trans ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
  norm_num

lemma height_small {x Y : ℝ} {W : ℕ} (hW : 2 ≤ W) (hx : 1 ≤ x) (hy : x^(3/5:ℝ) ≤ Y)
    (hL : 1 ≤ Real.log x) (hs : Real.log x^40 ≤ x^(1/4:ℝ))
    (hm : (W:ℝ)*cutU x^2*cutZ x^(cutR x+1) ≤ Y^(2/5:ℝ)) :
    cutU x^2*cutZ x^(cutR x+1) ≤ Y / Real.log x^40 := by
  have hp : 0 < x := by linarith
  have hY : 0 < Y := (by positivity : 0 < x^(3/5:ℝ)).trans_le hy
  have hl : 0 < Real.log x := by linarith
  have hw : (1:ℝ) ≤ W := by exact_mod_cast (show 1 ≤ W by omega)
  rw [mul_assoc] at hm
  have hmod := (le_mul_of_one_le_left
    (by unfold cutU cutZ; positivity : 0 ≤ cutU x^2*cutZ x^(cutR x+1)) hw).trans hm
  have hpow : Real.log x^40 ≤ Y^(3/5:ℝ) := by
    refine hs.trans (le_trans ?_ (Real.rpow_le_rpow (by positivity) hy (by norm_num : (0:ℝ)≤3/5)))
    rw [← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul hmod hpow (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hY, show (2/5:ℝ)+3/5=1 by norm_num,Real.rpow_one]

lemma bv_at_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x^(3/5:ℝ) ≤ Y →
      bvSum Y ≤ C * Y / Real.log x^40 := by
  obtain ⟨C,hC,hBV⟩ := PrimeBV.max_prime_bv_weighted (2/5:ℝ) (by norm_num) 2 40 (by norm_num)
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hBV
  refine ⟨C*2^40, by positivity, ?_⟩
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/5)).eventually_ge_atTop Y₀,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop 0] with x h₀ hl hx
  intro Y hy
  have hy' : 0 < Y := (by positivity : 0 < x^(3/5:ℝ)).trans_le hy
  have hlog := Real.log_le_log (by positivity) hy
  rw [Real.log_rpow hx] at hlog
  have hX : 0 < Real.log x := by linarith
  have hY : 0 < Real.log Y := by linarith
  have hpow : Real.log x^40 ≤ (2:ℝ)^40 * Real.log Y^40 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hX.le (by linarith) _
  refine (hY₀ Y (h₀.trans hy)).trans ?_
  rw [Real.rpow_neg hY.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*Y by positivity)).trans (le_of_eq (by ring))

lemma cost_algebra {L H E C T Y : ℝ} (hL : 1 ≤ L) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hH : H ≤ Y/L^40) (hE : E ≤ C*Y/L^40) (hT : T ≤ 1/L^40) :
    2*(L^2*(Y*(20*L^4)*T + 2*H)) + (16*L^2*E + 8*L*H) ≤
      (52+16*C)*Y/L^10 := by
  have hLp : 0 < L := by linarith
  have h₁ : L ≤ L^30 := le_self_pow₀ hL (by norm_num)
  have h₂ : L^2 ≤ L^30 := pow_le_pow_right₀ hL (by norm_num)
  have h₆ : L^6 ≤ L^30 := pow_le_pow_right₀ hL (by norm_num)
  have h₃ : 40*L^6 + 4*L^2 + 16*C*L^2 + 8*L ≤ (52+16*C)*L^30 := by
    linarith only [h₁,h₂,h₆,mul_le_mul_of_nonneg_left h₂ hC]
  calc
    _ ≤ 2*(L^2*(Y*(20*L^4)*(1/L^40) + 2*(Y/L^40))) +
        (16*L^2*(C*Y/L^40) + 8*L*(Y/L^40)) := by gcongr
    _ = (40*L^6 + 4*L^2 + 16*C*L^2 + 8*L)*(Y/L^40) := by ring
    _ ≤ (52+16*C)*L^30*(Y/L^40) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by field_simp <;> ring

lemma cost_bound (W : ℕ) (hW : 2 ≤ W) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x^(3/5:ℝ) ≤ Y →
      2 * brunBound x Y (cutU x) (cutZ x) (cutR x) +
        apBound x Y (cutU x) (cutZ x) (cutR x) ≤ D * Y / Real.log x^10 := by
  obtain ⟨C,hC,hBV⟩ := bv_at_scale
  refine ⟨52+16*C, by positivity, ?_⟩
  filter_upwards [hBV,cut_factorial,cut_mod W,log_pow_le,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with x he ht hm hs hl hx
  intro Y hy
  have hH := height_small hW hx hy hl hs (hm Y hy)
  have hx' : 0 < x := by linarith
  have hy' : 0 ≤ Y := le_trans (by positivity) hy
  have h := cost_algebra hl hy' hC.le hH (he Y hy) ht
  unfold brunBound apBound
  linarith only [h]

end OppositeT75
