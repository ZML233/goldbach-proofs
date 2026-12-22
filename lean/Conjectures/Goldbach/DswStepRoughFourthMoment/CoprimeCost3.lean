import Conjectures.Goldbach.DswStepRoughFourthMoment.ZeroLossAbsorb

section
-- CoprimeCost3
open Filter
open scoped Topology
noncomputable section
namespace DSWStrong
theorem coprime_cost {q κ δ:ℝ} (hq:1<q) (hκ:0<κ) (hδ:0<δ) (m:ℕ) (hm:4≤κ*(m:ℝ)) :
    ∃ N:ℕ, ∀ n≥N, ∀ ds:Multiset ℕ, ds.sum≤n → (∀d∈ds,κ*(n:ℝ)<(d:ℝ)) →
      2*(4*(n:ℝ)+1)^3*((5*(2*(m+1):ℕ):ℝ)^(4*ds.card)) ≤ q^(δ*(n:ℝ)) := by
  let K:ℝ:=5*(2*(m+1):ℕ)
  have hk:1≤K:=by dsimp[K];push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  let C:ℝ:=250*K^(4*m)
  have hC:0<C:=by dsimp [C];positivity
  let b:=δ*Real.log q
  have hb:0<b:=mul_pos hδ (Real.log_pos hq)
  have h := ((isLittleO_pow_exp_pos_mul_atTop 3 hb).comp_tendsto
      (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<C⁻¹ by positivity)
  apply eventually_atTop.mp
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  intro ds hd hrough
  have hcard:=DSWWeak.length_bound ds κ n m hn' hκ (by linarith) hrough hd
  have powers:K^(4*ds.card)≤K^(4*m):=pow_le_pow_right₀ hk (Nat.mul_le_mul_left _ hcard)
  have npos:(1:ℝ)≤n:=by exact_mod_cast hn'
  have hc:(4*(n:ℝ)+1)^3≤(5*(n:ℝ))^3:=pow_le_pow_left₀ (by positivity) (by linarith) _
  have hu:(n:ℝ)^3≤C⁻¹*Real.exp (b*n):=by
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (show 0≤(n:ℝ)^3 by positivity),abs_of_pos (Real.exp_pos _)] using hn
  change 2*(4*(n:ℝ)+1)^3*K^(4*ds.card)≤_
  calc
    _ ≤ 2*(5*(n:ℝ))^3*K^(4*m) := by gcongr
    _ = C*(n:ℝ)^3 := by dsimp[C];ring
    _ ≤ C*(C⁻¹*Real.exp (b*n)) := mul_le_mul_of_nonneg_left hu hC.le
    _ = Real.exp (b*n) := by field_simp
    _ = q^(δ*(n:ℝ)) := by rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)];congr 1;dsimp[b];ring
end DSWStrong
end
end
