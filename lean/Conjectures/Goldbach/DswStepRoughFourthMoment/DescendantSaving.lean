import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.DswStepRoughFourthMoment.WindowScaling

section
-- DescendantSaving
namespace Score5Descend



theorem shrink {q η κ n t child K M : ℝ} (I h:ℕ) (hq:1<q) (he:0≤η) (he':η≤1)
    (hi:κ*n≤I) (hc:t-(I:ℝ)-h≤child) (hK:0≤K) (hM:0≤M)
    (hp:q^((1-η)*child)*K≤M) :
    q^((1-η)*t)*(K/q^(I+h)) ≤ q^(-η*κ*n)*M := by
  have hq0 := zero_lt_one.trans hq
  have eh : (1-η)*t - ((I:ℝ)+h) ≤ -η*κ*n + (1-η)*child := by
    have h1 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr he')
    have h2 := mul_le_mul_of_nonneg_left hi he
    have h3 := mul_nonneg he (Nat.cast_nonneg h : 0≤(h:ℝ))
    nlinarith only [h1,h2,h3]
  have hpow := Real.rpow_le_rpow_of_exponent_le hq.le eh
  calc
    _ = q^((1-η)*t-((I:ℝ)+h))*K := by
      rw [Real.rpow_sub hq0, ← Nat.cast_add, Real.rpow_natCast]
      ring
    _ ≤ q^(-η*κ*n+(1-η)*child)*K := mul_le_mul_of_nonneg_right hpow hK
    _ = q^(-η*κ*n)*(q^((1-η)*child)*K) := by rw [Real.rpow_add hq0,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.rpow_pos_of_pos hq0 _).le


theorem large_diagonal {q η t r N:ℝ} (i h:ℕ) (hq:1<q) (ht:0≤t) (he:0≤η)
    (hd:r-2*N ≤ (i:ℝ)-t-h) :
    q^((1-η)*t) * (q^(r-2*N)/q^(i+h)) ≤ 1 := by
  have hq0 := zero_lt_one.trans hq
  rw [←Real.rpow_natCast q (i+h), ←Real.rpow_sub hq0, ←Real.rpow_add hq0]
  apply Real.rpow_le_one_of_one_le_of_nonpos hq.le
  push_cast
  nlinarith [mul_nonneg he ht]
end Score5Descend
end
