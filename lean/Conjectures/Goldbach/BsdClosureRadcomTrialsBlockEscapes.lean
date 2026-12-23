import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomTrialsBlockEscapes : (by classical exact ∀ {p : ℕ → Prop}, (∀ᶠ i in Filter.atTop, p i) → ∀ᶠ n in Filter.atTop, ∀ i ∈ Finset.Ico (4 ^ n) (2 * 4 ^ n), p i) := by
  intro p hp
  rw [Filter.eventually_atTop] at hp ⊢
  obtain ⟨N, hN⟩ := hp
  have h4 : ∀ n : ℕ, n ≤ 4 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
        nlinarith [ih, hpow]
  refine ⟨N, fun n hn => ?_⟩
  intro i hi
  have hi' := Finset.mem_Ico.mp hi
  have h4n : n ≤ 4 ^ n := h4 n
  apply hN
  omega
