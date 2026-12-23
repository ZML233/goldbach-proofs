import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomFoamZStep : (by classical exact ∀ {k L h : ℝ}, (∀ s ∈ Set.Icc 0 L, 0 < 1 + k * s) → 0 < h → ∃ τ : ℝ, 0 < τ ∧ ∀ s ∈ Set.Icc 0 L, s + h ∈ Set.Icc 0 L → τ ≤ (s + h) / (1 + k * (s + h)) - s / (1 + k * s)) := by
  classical
  intro k L h hg hh
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    ((by fun_prop : Continuous (fun s : ℝ => 1 + k * s)).continuousOn)
  obtain ⟨C, hC⟩ := exists_gt (max B 0)
  rw [max_lt_iff] at hC
  have hc : 0 < C := hC.2
  have hub (s) (hs : s ∈ Set.Icc 0 L) : 1 + k * s ≤ C :=
    (le_abs_self _).trans ((hB s hs).trans hC.1.le)
  refine ⟨h / (C * C), by positivity, fun s hs ht => ?_⟩
  have hs' : 0 < 1 + k * s := hg _ hs
  have ht' : 0 < 1 + k * (s + h) := hg _ ht
  have h1 : (1 + (s + h) * k) ≠ 0 := by rw [mul_comm]; exact ne_of_gt ht'
  have h2 : (1 + s * k) ≠ 0 := by rw [mul_comm]; exact ne_of_gt hs'
  rw [show (s + h) / (1 + k * (s + h)) - s / (1 + k * s) = (s + h - s) / ((1 + k * s) * (1 + k * (s + h))) by
    field_simp
    ring]
  rw [add_sub_cancel_left]
  exact div_le_div_of_nonneg_left hh.le (mul_pos hs' ht')
    (mul_le_mul (hub _ hs) (hub _ ht) ht'.le hc.le)
