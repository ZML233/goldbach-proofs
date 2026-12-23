import Conjectures.TriangleLogSaving.Fb13.FBBase

namespace FB
open Filter
open Real (exp log)

theorem center_lo : 1/3 < center := by
  have h : exp (-((1+log 2)/4)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.log_two_gt_d9])
  unfold center
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem center_hi : center < 1/2 := by
  have h : 1/2 < exp (-((1+log 2)/4)) := by
    calc
      (1:ℝ)/2 = exp (-log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ < _ := Real.exp_lt_exp.mpr (by linarith [Real.log_two_gt_d9])
  unfold center
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem small_level (n : ℕ) (hn : 1 ≤ n) : small n = level (1/3) 0 n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  let t := exp (1/3 * log n)
  have ht : 0 < t := Real.exp_pos _
  have hc : t ^ 3 = (n:ℝ) := by
    unfold t
    rw [← Real.exp_nat_mul, show ((3:ℕ):ℝ) * (1/3 * log n) = log n by ring,
      Real.exp_log hn']
  rw [small, level, add_zero]
  apply congrArg (· + 1)
  apply Nat.nthRoot_eq_of_le_of_lt
  · have h : (⌊t⌋₊:ℝ) ^ 3 ≤ n := (pow_le_pow_left₀ (by positivity)
      (Nat.floor_le ht.le) 3).trans_eq hc
    exact_mod_cast h
  · have h : (n:ℝ) < ((⌊t⌋₊:ℝ) + 1) ^ 3 :=
      hc ▸ pow_lt_pow_left₀ (Nat.lt_floor_add_one t) ht.le (by decide : (3:ℕ) ≠ 0)
    exact_mod_cast h

private theorem level_mono {α b : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (level α b) (Set.Ici 2) := by
  intro n hn m _ hnm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide : 0 < 2) hn)
  apply Nat.add_le_add_right
  exact Nat.floor_mono (Real.exp_le_exp.mpr
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log hn' (Nat.cast_le.mpr hnm)) hα) _))

private theorem late_log (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop x)

private theorem level_sq {α : ℝ} (hα : 0 < α) (hu : α < 1/2) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, 4 * level α b n ^ 2 ≤ n := by
  filter_upwards [eventually_gt_atTop 0, late_log (-b / α),
    late_log ((log 16 + 2*b)/(1 - 2*α))] with n hn h₁ h₂
  let t := α * log n + b
  have ht : 0 ≤ t := by
    unfold t
    linarith [(div_le_iff₀' hα).mp h₁]
  have hlog : log 16 + (t + t) ≤ log n := by
    unfold t
    linarith [(div_le_iff₀' (by linarith : 0 < 1 - 2*α)).mp h₂]
  have hc : (level α b n:ℝ) ≤ 2 * exp t := by
    rw [level, Nat.cast_add, Nat.cast_one]
    change (⌊exp t⌋₊:ℝ) + 1 ≤ _
    linarith [Nat.floor_le (Real.exp_pos t).le, Real.one_le_exp_iff.mpr ht]
  have h : (4:ℝ) * (level α b n:ℝ) ^ 2 ≤ n := by
    calc
      _ ≤ 4 * (2 * exp t) ^ 2 := by gcongr
      _ = exp (log 16 + (t + t)) := by
        rw [Real.exp_add (log 16) _, Real.exp_add t t, Real.exp_log (by norm_num)]
        ring
      _ ≤ exp (log n) := Real.exp_le_exp.mpr hlog
      _ = n := Real.exp_log (by positivity)
  exact_mod_cast h

theorem small_adm : Admissible small := by
  constructor
  · intro n hn m hm hnm
    rw [small_level n (le_trans (by decide : 1 ≤ 2) hn),
      small_level m (le_trans (by decide : 1 ≤ 2) hm)]
    exact level_mono (by norm_num) hn hm hnm
  filter_upwards [eventually_ge_atTop 1,
    level_sq (by norm_num : (0:ℝ) < 1/3) (by norm_num) 0] with n hn h
  rw [small_level n hn]
  exact ⟨le_rfl, h⟩

theorem level_adm (b : ℝ) : Admissible (level center b) := by
  have hα : 0 < center := by linarith [center_lo]
  refine ⟨level_mono hα.le, ?_⟩
  filter_upwards [eventually_ge_atTop 1, late_log (-b/(center-1/3)),
    level_sq hα center_hi b] with n hn h hs
  refine ⟨?_, hs⟩
  rw [small_level n hn]
  apply Nat.add_le_add_right
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  linarith [(div_le_iff₀' (sub_pos.mpr center_lo)).mp h]

end FB
