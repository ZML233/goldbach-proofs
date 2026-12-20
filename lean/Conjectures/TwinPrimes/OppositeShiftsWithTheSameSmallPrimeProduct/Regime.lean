import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Blocks

open ProductiveT70
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

lemma par_log_tight (m : ℕ) : ∀ᶠ X : ℕ in atTop,
    Real.log X ≤ Real.log (paramX m X) ∧
    Real.log (paramX m X) ≤ (21/20)*Real.log X := by
  filter_upwards [tend_log_nat.eventually (small_logpow 1 (40 * (total m:ℝ))),
    tend_log_nat.eventually_ge_atTop (40 * Real.log (4 * 2^m)),
    tend_log_nat.eventually_ge_atTop 2,
    eventually_ge_atTop 3] with X hs hk hL hX
  have hp : 0 < (X:ℝ) := by positivity
  refine ⟨Real.log_le_log hp (le_trans (by linarith) (par_ge m hL)),?_⟩
  rw [paramX, Real.log_mul (by positivity) hp.ne', Real.log_mul (by positivity)
    (by positivity), Real.log_pow]
  rw [pow_one] at hs
  linarith

lemma cutoff_large (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, 2^m * Real.log X ^ total m ≤ cutZ (paramX m X) := by
  let A := (total m:ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 7/8)).bound
    (show 0 < 1/(2*A+1) by positivity)
  have hf : Tendsto (fun X : ℕ => Real.log X ^ (7/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/8)).comp tend_log_nat
  filter_upwards [par_log m,tend_log_nat.eventually he,
    hf.eventually_ge_atTop (2*Real.log (2^m)),tend_log_nat.eventually_ge_atTop 2]
    with X hl hp hg hL
  have hLp : 0 < Real.log X := by linarith
  have hll : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs,abs_of_nonneg hll,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hLp.le _),one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at hp
  rw [cutZ,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow (Real.log X)]
  refine le_trans ?_ (Real.rpow_le_rpow hLp.le hl.1 (by norm_num : (0:ℝ)≤7/8))
  change Real.log (2^m) + A * _ ≤ _
  linarith

structure Regime (m X : ℕ) : Prop where
  hm : 1 ≤ m
  hX : 100 ≤ X
  hL : 2 ≤ Real.log X
  hsmall : 2 ≤ firstBase X
  hsep : 1.1 * firstBase X ≤ lastBase X
  hlast : 2 * lastBase X ≤ (X:ℝ)/2
  hpow : paramX m X ^ (3/5:ℝ) ≤ 2 * lastBase X
  hmob : cutU (paramX m X) ^ 2 ≤ firstBase X
  hcut : 2^m * Real.log X ^ total m ≤ cutZ (paramX m X)
  hroot : 4 * paramX m X ^ (3/4:ℝ) ≤ (X:ℝ)/2

variable {m X : ℕ}

lemma regime_eventually (hm : 1 ≤ m) : ∀ᶠ X : ℕ in atTop, Regime m X := by
  filter_upwards [par_log_tight m,cutoff_large m,par_root m,
    tend_log_nat.eventually_ge_atTop 2,tend_log_nat.eventually_ge_atTop (10 * Real.log 4),
    tend_log_nat.eventually_ge_atTop (10 * Real.log 1.1),eventually_ge_atTop 100]
    with X hl hz hr hL he he' hx
  have hX : 0 < (X:ℝ) := by positivity
  have hp : 0 < paramX m X := (by linarith [par_ge m hL])
  refine ⟨hm,hx,hL,?_,?_,?_,?_,?_,hz,hr⟩
  · rw [firstBase,← Real.log_le_log_iff (by norm_num) (by positivity),Real.log_rpow hX]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ 4)]
  · rw [firstBase,lastBase,← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),Real.log_rpow hX,Real.log_rpow hX]
    linarith
  · suffices 4 * lastBase X ≤ (X:ℝ) by linarith
    rw [lastBase,← Real.log_le_log_iff (by positivity) hX,Real.log_mul (by norm_num)
      (by positivity),Real.log_rpow hX]
    linarith
  · suffices paramX m X ^ (3/5:ℝ) ≤ lastBase X by
      have hn : 0 ≤ lastBase X := by unfold lastBase; positivity
      linarith
    rw [lastBase,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hp,
      Real.log_rpow hX]
    linarith
  · rw [cutU,firstBase,← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow,Real.log_rpow hp,Real.log_rpow hX]
    norm_num
    linarith

lemma Regime.pos (H : Regime m X) : 0 < (X:ℝ) := by exact_mod_cast (by linarith [H.hX] : 0 < X)

lemma Regime.prod (H : Regime m X) : firstBase X * lastBase X = (X:ℝ) := by
  rw [firstBase,lastBase,← Real.rpow_add H.pos,show (7/20:ℝ)+13/20=1 by norm_num,Real.rpow_one]

lemma Regime.par (H : Regime m X) : 3 ≤ paramX m X := by
  have hx : (100:ℝ) ≤ X := by exact_mod_cast H.hX
  linarith [par_ge m H.hL]

lemma Regime.large (H : Regime m X) : 2 ≤ lastBase X := by linarith [H.hsmall,H.hsep]

lemma Regime.u_range (H : Regime m X) :
    1 ≤ cutU (paramX m X) ∧ cutU (paramX m X) ≤ 2 * lastBase X := by
  have h : 1 ≤ cutU (paramX m X) :=
    Real.one_le_rpow (by linarith [H.par]) (by norm_num)
  exact ⟨h,by nlinarith [H.hmob,H.hsep,H.hsmall]⟩

end OppositeT75
