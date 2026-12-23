import Conjectures.TriangleLogSaving.Fb13.Phi
import Conjectures.TriangleLogSaving.Fb13.Gaps
import Conjectures.TriangleLogSaving.Fb13.Second

noncomputable section
namespace FB
open scoped Classical
open Finset Filter Real

theorem weight_small {q : ℕ} (hq : 1 ≤ q) :
    ‖wt q‖ ≤ 1/(q.totient:ℝ) ∧ 1/(q.totient:ℝ) ≤ 1 ∧
      1/(q.totient:ℝ) ≤ 2 / √(q:ℝ) := by
  have ht := Nat.totient_pos.mpr (show 0 < q from hq)
  have h1 : (1:ℝ) ≤ q.totient := by exact_mod_cast ht
  have hp : 0 < (q.totient:ℝ) := by positivity
  refine ⟨?_, (div_le_one hp).mpr h1, ?_⟩
  · rw [wt, mu, norm_div, Complex.norm_natCast, Complex.norm_intCast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)) hp.le
  · rw [div_le_div_iff₀ hp (by positivity), one_mul]
    exact sqrt_le_iff.mpr ⟨by positivity, (phi_bound q hq).trans (by nlinarith [sq_nonneg (q.totient:ℝ)])⟩

private theorem reciprocal (H : ℕ) :
    (∑ q ∈ Icc 1 H, (q.totient:ℝ) * ‖wt q‖^2) ≤ 4 * √(H:ℝ) := by
  induction H with
  | zero => simp
  | succ k ih =>
    let q := k+1
    have hq : 1 ≤ q := Nat.succ_pos _
    have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    obtain ⟨hw,_,hu⟩ := weight_small hq
    have hsq : (q.totient:ℝ)*‖wt q‖^2 ≤ 2/√(q:ℝ) := by
      calc
        _ ≤ (q.totient:ℝ)*(1/(q.totient:ℝ))^2 := by gcongr
        _ = 1/(q.totient:ℝ) := by field_simp
        _ ≤ _ := hu
    have h : 2/√(q:ℝ) ≤ 4*√(q:ℝ) - 4*√(k:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hm : (q:ℝ) = k+1 := by simp [q]
      nlinarith only [sq_sqrt (Nat.cast_nonneg q), sq_sqrt (Nat.cast_nonneg k),
        sq_nonneg (√(q:ℝ) - √(k:ℝ)), hm]
    rw [sum_Icc_succ_top (by omega)]
    exact (add_le_add ih (hsq.trans h)).trans_eq (by ring)

private theorem ram_eq (H x : ℕ) :
    ram H x = ∑ q ∈ Icc 1 H, wt q * clockSum q x := by
  simp only [ram, packet, sum_sigma, clockSum, mul_sum, freq]

theorem ram_energy : EnergyPrime := by
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (eventually_ge_atTop 10),
      cap_small 6 0] with X hx hl hs
  change 10 ≤ log X at hl
  have hX : 0 ≤ (X:ℝ) := by positivity
  have ll : 1 ≤ log X := by linarith
  have hh : √(cap X:ℝ) ≤ (log X)^120 := by
    apply sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨by positivity, Nat.floor_le (by positivity)⟩
  have hc : (cap X:ℝ)^6 ≤ X := by
    rw [PF.save, pow_zero, div_one] at hs
    exact le_trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (cap_mono hx (by omega))) _) hs
  simp_rw [ram_eq]
  refine (second gap geometric (cap X) (2*X) (Icc 1 (cap X)) (by exact subset_rfl)
    wt (fun _ h => (weight_small (mem_Icc.mp h).1).1.trans (weight_small (mem_Icc.mp h).1).2.1)).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ 2*(X:ℝ) * (4*(log X)^120) + X := by
      exact add_le_add (mul_le_mul_of_nonneg_left ((reciprocal _).trans
        (mul_le_mul_of_nonneg_left hh (by norm_num))) (by positivity)) hc
    _ ≤ (X:ℝ)*(log X)^121 := by
      rw [pow_succ (log X) 120]
      have hp := one_le_pow₀ ll (n := 120)
      nlinarith only [hX, mul_le_mul_of_nonneg_left hp hX,
        mul_le_mul_of_nonneg_left hl (show 0 ≤ (X:ℝ)*(log X)^120 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ll (by decide : 121 ≤ 130)) hX

end FB
end
