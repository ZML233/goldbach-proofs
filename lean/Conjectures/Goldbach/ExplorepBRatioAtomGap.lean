import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExplorepBRatioAtomGap : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let y : ℕ × ℕ → ℝ := fun a => 1 - Real.cos (x a)
    let d : ℝ := 2 * (Real.log 4 / Real.log (N : ℝ))^2
    ∀ a ∈ S, d ≤ y a ∧ y a ≤ 2 ∧ (y a = 2 ↔ a.1 = a.2)) := by
  classical
  dsimp only
  intro N hN4 _hEven a ha
  have hf := (Finset.mem_filter.mp ha).2
  have hqP : a.1.Prime := hf.1
  have hrP : a.2.Prime := hf.2.1
  have hqr : a.1 ≤ a.2 := hf.2.2.1
  have hprod : a.1 * a.2 < N := hf.2.2.2.1
  have hq2 : 2 ≤ a.1 := hqP.two_le
  have hq_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast hqP.pos
  have hr_pos : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast hrP.pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_le : Real.log (a.1 : ℝ) ≤ Real.log (a.2 : ℝ) :=
    Real.log_le_log hq_pos (by exact_mod_cast hqr)
  have habs_eq : |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| =
      Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr hlog_le)
  have h4r_le : 4 * a.2 ≤ a.1 * N := by
    have h1 : 4 * a.2 ≤ a.1 * (a.1 * a.2) := by
      have h2 : 4 ≤ a.1 * a.1 := by nlinarith
      simpa [mul_assoc] using Nat.mul_le_mul_right a.2 h2
    exact le_trans h1 (Nat.mul_le_mul_left a.1 hprod.le)
  have hlog_bound : Real.log 4 + Real.log (a.2 : ℝ) ≤ Real.log (a.1 : ℝ) + Real.log (N : ℝ) := by
    have hreal : (4 : ℝ) * (a.2 : ℝ) ≤ (a.1 : ℝ) * (N : ℝ) := by exact_mod_cast h4r_le
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Real.log_mul (by norm_num) hr_pos.ne', Real.log_mul hq_pos.ne' hN_pos.ne'] at hlog
    exact hlog
  set t : ℝ := Real.log 4 / Real.log (N : ℝ)
  set u : ℝ := 1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ)
  have ht_pos : 0 < t := div_pos hlog4_pos hlogN_pos
  have ht_le_u : t ≤ u := by
    dsimp [t, u]
    rw [habs_eq]
    have hdiv : (Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)) / Real.log (N : ℝ) ≤
        1 - Real.log 4 / Real.log (N : ℝ) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hlogN_pos]
      linarith
    linarith
  have hu_le_one : u ≤ 1 := by
    dsimp [u]
    have hnn : 0 ≤ |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) :=
      div_nonneg (abs_nonneg _) hlogN_pos.le
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx_nn : 0 ≤ Real.pi * u := mul_nonneg hpi_pos.le (le_trans ht_pos.le ht_le_u)
  have hx_le_pi : Real.pi * u ≤ Real.pi := by
    simpa using mul_le_mul_of_nonneg_left hu_le_one hpi_pos.le
  refine ⟨?_, ?_, ?_⟩
  · have hhalf_cos : 1 - Real.cos (Real.pi * u) = 2 * Real.sin (Real.pi * u / 2) ^ 2 := by
      have harg : Real.pi * u = 2 * (Real.pi * u / 2) := by ring
      have hc := Real.cos_two_mul (Real.pi * u / 2)
      have hs := Real.sin_sq_add_cos_sq (Real.pi * u / 2)
      rw [← harg] at hc
      linarith
    have hsin_lb : 2 / Real.pi * (Real.pi * u / 2) ≤ Real.sin (Real.pi * u / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hsimp : 2 / Real.pi * (Real.pi * u / 2) = u := by
      have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
      field_simp [hpi_ne]
    have ht_le_sin : t ≤ Real.sin (Real.pi * u / 2) := by
      rw [hsimp] at hsin_lb
      exact le_trans ht_le_u hsin_lb
    have hsq : t ^ 2 ≤ Real.sin (Real.pi * u / 2) ^ 2 :=
      pow_le_pow_left₀ ht_pos.le ht_le_sin 2
    change 2 * t ^ 2 ≤ 1 - Real.cos (Real.pi * u)
    rw [hhalf_cos]
    linarith
  · have hcos_lb : -1 ≤ Real.cos (Real.pi * u) := Real.neg_one_le_cos (Real.pi * u)
    change 1 - Real.cos (Real.pi * u) ≤ 2
    linarith
  · constructor
    · intro hy2
      change 1 - Real.cos (Real.pi * u) = 2 at hy2
      have hcos_eq : Real.cos (Real.pi * u) = Real.cos Real.pi := by
        rw [Real.cos_pi]
        linarith
      have hx_eq_pi : Real.pi * u = Real.pi :=
        Real.strictAntiOn_cos.injOn
          ⟨hx_nn, hx_le_pi⟩
          ⟨hpi_pos.le, le_rfl⟩
          hcos_eq
      have hu_eq_one : u = 1 := by
        nlinarith [hpi_pos]
      have hdiv_zero : |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) = 0 := by
        dsimp [u] at hu_eq_one
        linarith
      have habs_zero : |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| = 0 :=
        (div_eq_zero_iff.mp hdiv_zero).resolve_right hlogN_pos.ne'
      have hlog_eq : Real.log (a.1 : ℝ) = Real.log (a.2 : ℝ) := by
        have := abs_eq_zero.mp habs_zero
        linarith
      have hcast_eq : (a.1 : ℝ) = (a.2 : ℝ) :=
        Real.log_injOn_pos hq_pos hr_pos hlog_eq
      exact_mod_cast hcast_eq
    · intro heq
      change 1 - Real.cos (Real.pi * u) = 2
      have hlog_eq : Real.log (a.2 : ℝ) = Real.log (a.1 : ℝ) := by
        rw [heq]
      have hu_eq_one : u = 1 := by
        dsimp [u]
        rw [hlog_eq, sub_self, abs_zero, zero_div, sub_zero]
      rw [hu_eq_one, mul_one, Real.cos_pi]
      norm_num
