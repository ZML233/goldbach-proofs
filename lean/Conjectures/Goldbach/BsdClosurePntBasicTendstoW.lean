import Mathlib

theorem Conjectures.Goldbach.BsdClosurePntBasicTendstoW : (by classical exact ∀ (h : (fun x : ℝ => (∑' p : Nat.Primes, if Real.log p.val ≤ x then Real.log p.val else 0) - Real.exp x) =o[Filter.atTop] Real.exp), Filter.Tendsto (fun t : ℝ => (∑' p : Nat.Primes, if Real.log p.val ≤ t then Real.log p.val else 0) / Real.exp t) Filter.atTop (nhds 1)) := by
  classical
  intro h
  have h0 := h.tendsto_div_nhds_zero
  have h1 := h0.add_const (1 : ℝ)
  rw [zero_add] at h1
  refine h1.congr (fun t => ?_)
  have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
  field_simp [hexp]
  ring
