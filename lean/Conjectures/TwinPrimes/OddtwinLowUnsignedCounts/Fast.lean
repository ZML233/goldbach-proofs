import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Model
namespace RemainderModel
open Filter
lemma lm_fast (d : ℕ) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ δ →
    ∀ᶠ n : ℕ in atTop, (κ⁻¹)^d * |lm c (min ⌊κ*n⌋₊ (n-1)) n| ≤ ε := by
  have t := ((Real.summable_pow_div_factorial (2^d * Real.exp 12)).tendsto_atTop_zero).const_mul
    (8^d * ((c+1)*4*Real.exp 24))
  rw [mul_zero] at t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds he))
  refine ⟨1/(((N:ℝ)+1)*4),by positivity,?_⟩
  intro κ hκ hk
  obtain ⟨A,hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 20] with n hn hn'
  let y := min ⌊κ*n⌋₊ (n-1)
  have hy : 0 < y := by
    have e : 1 ≤ ⌊κ*n⌋₊ := by
      apply Nat.le_floor
      have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hn)
      rw [div_lt_iff₀ hκ] at u
      rw [Nat.cast_one,mul_comm]
      exact u.le
    exact lt_min (by omega) (by omega)
  have e : (y:ℝ) ≤ κ*n := by
    exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
  have k0 : (N+1) ≤ n/(4*y) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have u := (le_div_iff₀ (by positivity : (0:ℝ)<((N:ℝ)+1)*4)).mp hk
    have v := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ n)
    have w := mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ (N+1:ℝ)*4)
    exact_mod_cast (show ((N:ℝ)+1)*(4*y) ≤ n by linarith)
  let k := n/(4*y)-1
  have kp : k+1 = n/(4*y) := by unfold k; omega
  have kl : 4*((k+1)*y) ≤ n := by
    rw [kp,show 4*(n/(4*y)*y) = n/(4*y)*(4*y) by ring]
    exact Nat.div_mul_le_self _ _
  have ku : n < 4*y*(k+2) := by
    rw [show k+2 = n/(4*y)+1 by omega]
    exact Nat.lt_mul_div_succ _ (by positivity)
  have uk : (n:ℝ) < 4*y*(k+2:ℝ) := by exact_mod_cast ku
  have uk' : κ⁻¹ ≤ 4*(k+2:ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hκ]
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<n by positivity)
    have mul := mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ 4*((k:ℝ)+2) by positivity)
    linarith
  have kt : (k:ℝ)+2 ≤ 2*2^k := by
    have z' : k+2 ≤ 2^(k+1) := Nat.lt_two_pow_self
    rw [←pow_succ']
    exact_mod_cast z'
  have z := pow_le_pow_left₀ (by positivity : 0 ≤ κ⁻¹)
    (uk'.trans (show 4*(k+2:ℝ) ≤ 8*2^k by linarith)) d
  refine (mul_le_mul z (lm_exp hc hy hn' kl ku) (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (hN k (by omega)).le
  rw [mul_pow,←pow_mul, Nat.mul_comm, pow_mul, mul_pow]
  exact le_of_eq (by ring)

end RemainderModel
