import Mathlib

theorem Conjectures.Goldbach.Hpz39sJoint : (by
  classical
  exact
    ∀ (I J : Finset ℕ) (m : ℕ → ℕ → ℕ) (r b : ℕ → ℕ),
      (∀ j ∈ J, 1 ≤ r j ∧ r j ≤ b j) →
      (I.card : ℚ) ≤ ((I.filter (fun i => ∀ j ∈ J, m i j < b j)).card : ℚ) +
        ∑ j ∈ J, ∑ i ∈ I, ((m i j).choose (r j) : ℚ) / (b j).choose (r j)) := by
  classical
  intro I J m r b h
  let w := fun i j => ((m i j).choose (r j) : ℚ) / (b j).choose (r j)
  have nonneg (i j : ℕ) : 0 ≤ w i j := by unfold w; positivity
  have one (i : ℕ) :
      (1:ℚ) ≤ (if ∀ j ∈ J, m i j < b j then (1:ℚ) else 0) + ∑ j ∈ J, w i j := by
    split
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => nonneg i j)
    · rename_i hn
      push Not at hn
      obtain ⟨j,hj,hb⟩ := hn
      rw [zero_add]
      apply le_trans _ (Finset.single_le_sum (fun a _ => nonneg i a) hj)
      unfold w
      have hp : (0 : ℚ) < (b j).choose (r j) := by exact_mod_cast Nat.choose_pos (h j hj).2
      rw [le_div_iff₀ hp,one_mul]
      exact_mod_cast Nat.choose_le_choose (r j) hb
  have t := Finset.sum_le_sum (s:=I) (fun i _ => one i)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_comm (s:=I) (t:=J)] at t
  simpa [w] using t
