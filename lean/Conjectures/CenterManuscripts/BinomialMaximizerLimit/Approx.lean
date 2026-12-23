import Conjectures.CenterManuscripts.BinomialMaximizerLimit.Base
import Conjectures.CenterManuscripts.BinomialMaximizerLimit.Iter

namespace BinMax
open Real Filter Topology

def count (d n k : ℕ) := (fun a:ℕ => a.choose k)^[d] (n.choose k)

theorem raw (d n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    |log (count d n k : ℝ) - (k:ℝ)^d * (n:ℝ) * binEntropy ((k:ℝ)/n)| ≤
      (3+2*(d:ℝ)) * (n:ℝ)^d * (2+log ((n:ℝ)+1)) := by
  induction d with
  | zero => simpa [count] using base_est hn.ne' hk
  | succ d ih =>
    have eqC : count (d+1) n k = (count d n k).choose k := Function.iterate_succ_apply' ..
    rw [eqC]
    let A := log ((count d n k).choose k : ℝ)
    let B := log (count d n k : ℝ)
    let F := (k:ℝ)^d * (n:ℝ) * binEntropy ((k:ℝ)/n)
    let E := 2+log ((n:ℝ)+1)
    have hk0 : 0 ≤ (k:ℝ) := by positivity
    have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have nd : 1 ≤ (n:ℝ)^d := one_le_pow₀ nn
    have ln : 0 ≤ log ((n:ℝ)+1) := by simpa using nat_log_nonneg (n+1)
    have ee : 0 ≤ E := by dsimp [E]; linarith
    have k_le : (k:ℝ) ≤ n := by exact_mod_cast hk
    have kpow : (k:ℝ) ≤ (n:ℝ)^(d+1) := by
      rw [pow_succ]; exact k_le.trans (by nlinarith [mul_le_mul_of_nonneg_right nd (by positivity : 0 ≤ (n:ℝ))])
    have hs : |A-(k:ℝ)*B| ≤ 2*(k:ℝ)*E := by
      dsimp [A,B,E]; linarith [step_est (count d n k) k n hk]
    have hi : |B-F| ≤ (3+2*(d:ℝ))*(n:ℝ)^d*E := ih
    have hs' := mul_le_mul_of_nonneg_right kpow ee
    have hdpos : 0 ≤ (3+2*(d:ℝ))*(n:ℝ)^d*E := by positivity
    calc
      _ = |A-(k:ℝ)*F| := by dsimp [A,F]; congr 1; ring
      _ ≤ |A-(k:ℝ)*B| + |(k:ℝ)*B-(k:ℝ)*F| := abs_sub_le ..
      _ = |A-(k:ℝ)*B| + (k:ℝ)*|B-F| := by rw [← mul_sub, abs_mul, abs_of_nonneg hk0]
      _ ≤ 2*(k:ℝ)*E + (n:ℝ)*((3+2*(d:ℝ))*(n:ℝ)^d*E) := by
        linarith [mul_le_mul_of_nonneg_left hi hk0, mul_le_mul_of_nonneg_right k_le hdpos]
      _ ≤ _ := by
        change _ ≤ (3+2*((d+1:ℕ):ℝ))*(n:ℝ)^(d+1)*E
        push_cast; rw [pow_succ] at hs' ⊢; nlinarith

noncomputable def score (d n k : ℕ) : ℝ := log (count d n k : ℝ) / (n:ℝ)^(d+1)

theorem uniform (d:ℕ) (ε:ℝ) (he:0<ε) :
    ∀ᶠ n:ℕ in atTop, ∀ k ≤ n,
      |score d n k - ((k:ℝ)/n)^d * binEntropy ((k:ℝ)/n)| < ε := by
  let c : ℝ := 3+2*(d:ℝ)
  have tendLog : Tendsto (fun n:ℕ => log ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n:ℕ => (n:ℝ)+1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht
  have ti : Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have te : Tendsto (fun n:ℕ => c*((2+log ((n:ℝ)+1))/(n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, add_div, div_eq_mul_inv, add_mul] using
      (((ti.const_mul 2).add tendLog).const_mul c)
  filter_upwards [eventually_gt_atTop (0:ℕ), te.eventually_lt_const he] with n hn he' k hk
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  refine lt_of_le_of_lt ?_ he'
  dsimp [score]
  have eq : ((k:ℝ)/n)^d * binEntropy ((k:ℝ)/n) =
      ((k:ℝ)^d * n * binEntropy ((k:ℝ)/n))/(n:ℝ)^(d+1) := by
    rw [div_pow,pow_succ]; field_simp
  rw [eq, ← sub_div, abs_div, abs_of_pos (pow_pos npos _)]
  apply (div_le_iff₀ (pow_pos npos _)).2
  convert raw d n k hn hk using 1
  dsimp [c]; rw [pow_succ]; field_simp

end BinMax
