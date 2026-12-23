import Mathlib

theorem Conjectures.CenterManuscripts.AckSquarefreeReduction : (by
  classical
  exact (∀ d : ℕ, Squarefree d → (d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7) → (fun d : ℚ => ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2+b^2=c^2 ∧ a*b/2=d) d) → ∀ n : ℕ, (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) → (fun d : ℚ => ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2+b^2=c^2 ∧ a*b/2=d) n) := by
  intro base n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hs : Squarefree n
    · exact base n hs hn
    have pos : 0 < n := by omega
    unfold Squarefree at hs
    push Not at hs
    obtain ⟨k, hd, nonunit⟩ := hs
    obtain ⟨d, rfl⟩ := hd
    have kp : 0 < k := by
      by_contra! h
      simp [show k = 0 by omega] at pos
    have dp : 0 < d := by
      by_contra! h
      simp [show d = 0 by omega] at pos
    have kl : 1 < k := by
      by_contra! h
      exact nonunit (by rw [show k = 1 by omega]; exact isUnit_one)
    have decr : d < k * k * d :=
      lt_mul_of_one_lt_left dp (by nlinarith)
    have rem : k * k % 8 = 1 := by
      have odd : k % 2 = 1 := by
        by_contra h
        obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero (show k % 2 = 0 by omega)
        rw [show k*k*d = 4*(j*j*d) by rw [hj]; ring] at hn
        omega
      rw [Nat.mul_mod]
      have aux : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
      rcases aux with a | a | a | a <;> rw [a]
    rw [Nat.mul_mod (k*k), rem, one_mul, Nat.mod_mod] at hn
    obtain ⟨a,b,c,ha,hb,hc,htri,harea⟩ := ih d decr hn
    refine ⟨k*a, k*b, k*c, by positivity, by positivity, by positivity, ?_, ?_⟩
    · linear_combination (k:ℚ)^2 * htri
    · push_cast
      linear_combination (k:ℚ)^2 * harea
