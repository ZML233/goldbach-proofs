import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting

section
-- ZeroLossAbsorb
open Filter
open scoped Topology
noncomputable section
namespace DSWWeak

theorem absorb_zero_coeff (q κ δ : ℝ) (hq : 1<q) (hκ : 0<κ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a H : ℕ, H≤a → a≤n → ∀ ds : Multiset ℕ, ds.sum≤n →
    (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    (((2*(a+H)+1)*16^(4*ds.card):ℕ):ℝ) ≤ q^(δ*(n:ℝ)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/κ)
  have hM' : 1 ≤ κ*(M:ℝ) := by have h := (div_lt_iff₀ hκ).mp hM; linarith
  let C := (16:ℝ)^(4*M)
  have hC : 0<C := by dsimp[C]; positivity
  let B := δ*Real.log q
  have hB : 0<B := mul_pos hδ (Real.log_pos hq)
  have little := ((isLittleO_pow_exp_pos_mul_atTop 1 hB).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<(5*C)⁻¹ by positivity)
  filter_upwards [little,eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro a H hha han ds hd hrough
  have hs := length_bound ds κ n M hn1 hκ hM' hrough hd
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn1
  have h1 : (n:ℝ) ≤ (5*C)⁻¹*Real.exp (B*n) := by
    simpa only [Function.comp_apply,pow_one,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n),abs_of_pos (Real.exp_pos _)] using hn
  have h2 : (16:ℝ)^(4*ds.card) ≤ C :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hs)
  have ha' : ((2*(a+H)+1:ℕ):ℝ) ≤ 5*n := by
    exact_mod_cast (show 2*(a+H)+1 ≤ 5*n by omega)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ (5*n)*C := mul_le_mul ha' h2 (by positivity) (by positivity)
    _ ≤ (5*((5*C)⁻¹*Real.exp (B*n)))*C := by gcongr
    _ = Real.exp (B*n) := by field_simp
    _ = q^(δ*(n:ℝ)) := by rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)];congr 1;dsimp [B];ring
end DSWWeak
end
end
