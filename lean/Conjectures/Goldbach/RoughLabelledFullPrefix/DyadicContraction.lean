import Mathlib

open Finset Filter Real
open scoped Topology

namespace RoughLabelledFullPrefix

lemma tendsto_div_two_ratio :
    Tendsto (fun N : ℕ => ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h1
  have hlo : Tendsto (fun N : ℕ => (1 / 2 : ℝ) - (1 : ℝ) / (2 * (N : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hdiv : N - 1 ≤ 2 * (N / 2) := by omega
    have hdiv_r : (N : ℝ) - 1 ≤ 2 * ((N / 2 : ℕ) : ℝ) := by
      have hcast : ((N - 1 : ℕ) : ℝ) ≤ ((2 * (N / 2) : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [Nat.cast_sub hN, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
      exact hcast
    rw [sub_eq_add_neg, ← div_div]
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hdiv : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
    have hdiv_r : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdiv
    rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

lemma tendsto_log_div_two_ratio :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.log ((N / 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
  suffices h : Tendsto (fun N : ℕ => Real.log ((N / 2 : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) by
    have hinv := h.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with N _
    rw [inv_div]
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrem : Tendsto (fun N : ℕ => Real.log 3 / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hlo : Tendsto (fun N : ℕ => (1 : ℝ) - Real.log 3 / Real.log (N : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hrem
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with N hN
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    have h3 : N ≤ 3 * (N / 2) := by omega
    have h3r : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
      have hc : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    have hlog_le : Real.log ((N : ℝ) / 3) ≤ Real.log ((N / 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) h3r
    rw [Real.log_div hN0.ne' (by norm_num)] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hlogN.le
    rwa [sub_div, div_self hlogN.ne'] at hdiv
  · filter_upwards [eventually_ge_atTop 4] with N hN
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hpos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 2)
    have hle : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
    exact div_le_one_of_le₀ (Real.log_le_log hpos hle) hlogN.le

lemma tendsto_half_scale :
    Tendsto
      (fun N : ℕ => (((N / 2 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log ((N / 2 : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  simpa using tendsto_div_two_ratio.mul tendsto_log_div_two_ratio

theorem tendsto_zero_of_dyadic_rec
    {e α r : ℕ → ℝ}
    (hrec : ∀ N : ℕ, 4 ≤ N → e N = α N * e (N / 2) + r N)
    (hα : Tendsto α atTop (𝓝 (1 / 2 : ℝ)))
    (hr : Tendsto r atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → |e N| ≤ ε := by
  have hα_ev : ∀ᶠ n : ℕ in atTop, |α n| ≤ 3 / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp hα (1 / 4) (by norm_num)] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    rw [abs_le]
    constructor <;> linarith
  have hr1_ev : ∀ᶠ n : ℕ in atTop, |r n| ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hr 1 zero_lt_one] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact hn.le
  obtain ⟨N₀, hN₀_spec⟩ := eventually_atTop.mp ((eventually_ge_atTop 4).and (hα_ev.and hr1_ev))
  have hN₀_4 : 4 ≤ N₀ := (hN₀_spec N₀ le_rfl).1
  let B : ℝ := 4 + ∑ j ∈ Finset.range N₀, |e j|
  have hB_ge4 : 4 ≤ B := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N₀, |e j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]
    linarith
  have hB_bound : ∀ n : ℕ, |e n| ≤ B := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < N₀
      · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
        have hle : |e n| ≤ ∑ j ∈ Finset.range N₀, |e j| :=
          Finset.single_le_sum (f := fun j => |e j|) (fun _ _ => abs_nonneg _) hmem
        dsimp [B]
        linarith
      · have hn' : N₀ ≤ n := Nat.le_of_not_lt hn
        obtain ⟨hn4, hαn, hrn⟩ := hN₀_spec n hn'
        have hdiv_lt : n / 2 < n := by omega
        have hih := ih (n / 2) hdiv_lt
        rw [hrec n hn4]
        calc
          |α n * e (n / 2) + r n| ≤ |α n * e (n / 2)| + |r n| := abs_add_le _ _
          _ = |α n| * |e (n / 2)| + |r n| := by rw [abs_mul]
          _ ≤ (3 / 4) * B + 1 := by
            have hmul : |α n| * |e (n / 2)| ≤ (3 / 4) * B :=
              mul_le_mul hαn hih (abs_nonneg _) (by norm_num)
            linarith
          _ ≤ B := by linarith
  intro ε hε
  have hrε_ev : ∀ᶠ n : ℕ in atTop, |r n| ≤ ε / 8 := by
    filter_upwards [Metric.tendsto_nhds.mp hr (ε / 8) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact hn.le
  obtain ⟨N₁, hN₁_spec⟩ := eventually_atTop.mp ((eventually_ge_atTop N₀).and hrε_ev)
  have hN₁_ge_N₀ : N₀ ≤ N₁ := (hN₁_spec N₁ le_rfl).1
  have hiter : ∀ k : ℕ, ∀ n : ℕ, 2 ^ k * N₁ ≤ n →
      |e n| ≤ (3 / 4 : ℝ) ^ k * B + (ε / 2) * (1 - (3 / 4 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro n _
      simpa using hB_bound n
    | succ k ih =>
      intro n hn
      have hn_ge_N₁ : N₁ ≤ n := by
        have h1 : 1 * N₁ ≤ 2 ^ (k + 1) * N₁ :=
          Nat.mul_le_mul_right N₁ (Nat.one_le_pow (k + 1) 2 (by norm_num))
        omega
      have hn_ge_N₀ : N₀ ≤ n := hN₁_ge_N₀.trans hn_ge_N₁
      obtain ⟨hn4, hαn, _⟩ := hN₀_spec n hn_ge_N₀
      have hrn : |r n| ≤ ε / 8 := (hN₁_spec n hn_ge_N₁).2
      have hhalf : 2 ^ k * N₁ ≤ n / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
        calc
          2 ^ k * N₁ * 2 = 2 ^ (k + 1) * N₁ := by ring
          _ ≤ n := hn
      have hih := ih (n / 2) hhalf
      rw [hrec n hn4]
      calc
        |α n * e (n / 2) + r n| ≤ |α n * e (n / 2)| + |r n| := abs_add_le _ _
        _ = |α n| * |e (n / 2)| + |r n| := by rw [abs_mul]
        _ ≤ (3 / 4) * ((3 / 4 : ℝ) ^ k * B + (ε / 2) * (1 - (3 / 4 : ℝ) ^ k)) + ε / 8 := by
          have hmul : |α n| * |e (n / 2)| ≤
              (3 / 4) * ((3 / 4 : ℝ) ^ k * B + (ε / 2) * (1 - (3 / 4 : ℝ) ^ k)) :=
            mul_le_mul hαn hih (abs_nonneg _) (by norm_num)
          linarith
        _ = (3 / 4 : ℝ) ^ (k + 1) * B + (ε / 2) * (1 - (3 / 4 : ℝ) ^ (k + 1)) := by
          rw [pow_succ']
          ring
  have hpow_zero : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const B
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hpow_zero (ε / 2) (by positivity))
  have hKB : (3 / 4 : ℝ) ^ K * B ≤ ε / 2 := by
    have hdist := (hK K le_rfl).le
    rw [Real.dist_eq, sub_zero] at hdist
    have hnn : 0 ≤ (3 / 4 : ℝ) ^ K * B := by
      have hB0 : 0 ≤ B := by linarith
      positivity
    rwa [abs_of_nonneg hnn] at hdist
  refine ⟨2 ^ K * N₁, fun N hN => ?_⟩
  have h1 := hiter K N hN
  have hpow_nn : 0 ≤ (3 / 4 : ℝ) ^ K := by positivity
  nlinarith

end RoughLabelledFullPrefix
