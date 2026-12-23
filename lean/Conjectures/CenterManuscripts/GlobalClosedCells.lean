import Mathlib

theorem Conjectures.CenterManuscripts.GlobalClosedCells : (by
  classical
  exact ∀ (S : Finset (ℝ × ℝ)) (k : ℝ) (P : ℕ → Prop), 0<k → (∀ x : ℝ, 43≤x → x≤4600 → ∃ c ∈ S, c.1≤k*x ∧ k*x≤c.2) → (∀ c ∈ S, ∀ N : ℕ, Even N → c.1≤k*Real.log N → k*Real.log N≤c.2 → P N) → ∀ N : ℕ, Even N → 43≤Real.log N → Real.log N≤4600 → P N) := by
  intro S k P _ cover localResult N hEven hLo hHi
  obtain ⟨c, hc, hl, hr⟩ := cover (Real.log N) hLo hHi
  exact localResult c hc N hEven hl hr
