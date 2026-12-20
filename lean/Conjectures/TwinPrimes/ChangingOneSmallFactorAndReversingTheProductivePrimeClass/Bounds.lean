import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Density

open Filter Finset Topology
noncomputable section
namespace ProductiveT70


variable {m X : ℕ}

lemma par_ge (m : ℕ) (hL : 2 ≤ Real.log X) : 2 * (X:ℝ) ≤ paramX m X := by
  have h1 : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ Real.log X ^ total m := one_le_pow₀ (by linarith)
  unfold paramX
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith

lemma small_logpow (n : ℕ) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, K * Real.log L ^ n ≤ L := by
  have hu := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n (by norm_num)).const_mul K
  simp only [one_mul, add_zero, mul_zero] at hu
  filter_upwards [hu.eventually_le_const (by norm_num : (0:ℝ) < 1),
    eventually_gt_atTop 0] with L hl hp
  rw [← mul_div_assoc, div_le_iff₀ hp,one_mul] at hl
  exact hl

lemma par_log (m : ℕ) : ∀ᶠ X : ℕ in atTop,
    Real.log X ≤ Real.log (paramX m X) ∧
    Real.log (paramX m X) ≤ (6/5)*Real.log X := by
  filter_upwards [tend_log_nat.eventually (small_logpow 1 (10 * (total m:ℝ))),
    tend_log_nat.eventually_ge_atTop (10 * Real.log (4 * 2^m)),
    tend_log_nat.eventually_ge_atTop 2,
    eventually_ge_atTop 3] with X hs hk hL hX
  have hp : 0 < (X:ℝ) := by positivity
  refine ⟨Real.log_le_log hp (le_trans (by linarith) (par_ge m hL)),?_⟩
  rw [paramX, Real.log_mul (by positivity) hp.ne', Real.log_mul (by positivity)
    (by positivity), Real.log_pow]
  rw [pow_one] at hs
  linarith

lemma par_root (m : ℕ) : ∀ᶠ X : ℕ in atTop,
    4 * paramX m X ^ (3/4:ℝ) ≤ (X:ℝ)/2 := by
  filter_upwards [par_log m,tend_log_nat.eventually_ge_atTop 2,
    tend_log_nat.eventually_ge_atTop (10 * Real.log 8),
    eventually_ge_atTop 3] with X hl hL hk hX
  have hp : 0 < (X:ℝ) := by positivity
  have hx : 0 < paramX m X := (by linarith [par_ge m hL] : 0 < paramX m X)
  suffices 8 * paramX m X ^ (3/4:ℝ) ≤ (X:ℝ) by linarith
  rw [← Real.log_le_log_iff (by positivity) hp, Real.log_mul (by norm_num)
    (by positivity), Real.log_rpow hx]
  linarith [hl.2]

lemma par_ll (m : ℕ) : ∀ᶠ X : ℕ in atTop,
    0 ≤ Real.log (Real.log (paramX m X)) ∧
    Real.log (Real.log (paramX m X)) ≤ 2 * Real.log (Real.log X) := by
  filter_upwards [par_log m,tend_log_nat.eventually_ge_atTop 2] with X hl hL
  have hp : 0 < Real.log X := by linarith
  have hx : 1 ≤ Real.log (paramX m X) := by linarith [hl.1]
  refine ⟨Real.log_nonneg hx,?_⟩
  rw [two_mul, ← Real.log_mul hp.ne' hp.ne']
  exact Real.log_le_log (by linarith) (by nlinarith [hl.2])

lemma par_lam (m : ℕ) : ∀ᶠ X : ℕ in atTop,
    (m:ℝ)/2 * Real.log (Real.log (paramX m X)) ≤ lam m (Real.log X) 1 ∧
    lam m (Real.log X) m ≤ (Real.log (paramX m X)) ^ ((1:ℝ)/1000) := by
  let f : ℝ := exponent m (m-1)
  have hf : 0 ≤ f := by unfold f; positivity
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).bound
    (show 0 < 1/(f+1) by positivity)
  filter_upwards [par_ll m,par_log m,tend_log_nat.eventually he,
    tend_log_nat.eventually_ge_atTop 2] with X hll hl hs hL
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hll.2 (show (0:ℝ) ≤ m by positivity)
    simp [lam, exponent]
    linarith
  · have hp : 0 < Real.log X := by linarith
    have hq := Real.log_nonneg (show 1 ≤ Real.log X by linarith)
    rw [Real.norm_eq_abs,abs_of_nonneg hq,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hp.le _), one_div,inv_mul_eq_div,
      le_div_iff₀ (by positivity)] at hs
    refine le_trans ?_ (Real.rpow_le_rpow hp.le hl.1 (by norm_num : (0:ℝ) ≤ 1/1000))
    change f * Real.log (Real.log X) ≤ _
    linarith

end ProductiveT70
