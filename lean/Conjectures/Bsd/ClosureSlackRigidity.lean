import Mathlib

theorem Conjectures.Bsd.ClosureSlackRigidity : (by
  classical
  exact
    ∀ {δ : ℚ → ℝ},
          (∀ (x d : ℚ), 0 < d → 2 * δ (x + d) ≤ δ x + δ (x + d + d)) →
          (∀ {x : ℚ}, 0 < x → δ x = 0) →
          Antitone δ ∧ (∀ x, 0 ≤ δ x) ∧
            (∀ {x y : ℚ}, 0 < x + y →
              (∀ z : ℚ, z + y < 0 → δ z = -((z : ℝ) + (y : ℝ))) → δ x = 0)) := by
  intro δ hmid hzero
  have step (d : ℚ) (hd : 0 < d) (n : ℕ) (x : ℚ) (hx : 0 < x + n * d) :
      δ (x + d) ≤ δ x := by
    induction n generalizing x with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero] at hx
      rw [hzero hx, hzero (add_pos hx hd)]
    | succ n ih =>
      push_cast at hx
      have h := ih (x + d) (by linarith)
      linarith only [h, hmid x d hd]
  have anti : Antitone δ := by
    intro x y h
    rcases lt_or_eq_of_le h with h | rfl
    · have hd := sub_pos.mpr h
      obtain ⟨n, hn⟩ := exists_nat_gt ((-x) / (y - x))
      have h' := step (y - x) hd n x (by linarith only [(div_lt_iff₀ hd).mp hn])
      simpa using h'
    · exact le_rfl
  have pos (x : ℚ) : 0 ≤ δ x := by
    have h := anti (le_max_left x 1)
    rwa [hzero (lt_of_lt_of_le zero_lt_one (le_max_right x 1))] at h
  refine ⟨anti, pos, ?_⟩
  intro x y hxy hneg
  refine (pos x).eq_or_lt.elim Eq.symm ?_
  intro hx
  obtain ⟨q, hq, hlt⟩ := exists_pos_rat_lt hx
  have h := anti (show -y - q ≤ x by linarith)
  rw [hneg (-y - q) (by linarith)] at h
  push_cast at h
  linarith only [h, hlt]
