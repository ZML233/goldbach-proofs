import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

theorem Conjectures.Goldbach.Hpz51vEnvelope : (by
  classical
  exact
    ∀ (n : ℕ) (L c : ℕ → ℕ),
      ∃ f : ℕ → ℕ, (∀ i < n, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + c i) ∧
        ∀ i ≤ n, L i ≤ f i ∧
          (∀ j ≤ n, L j ≤ f i + ∑ k ∈ Finset.Ico i j, c k) ∧
          ∃ j ≤ n, f i = L j - ∑ k ∈ Finset.Ico i j, c k) := by
  classical
  intro n L c
  let F := fun i j => L j - ∑ k ∈ Finset.Ico i j, c k
  have h (i : ℕ) := Finset.exists_max_image (Finset.range (n+1)) (F i)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  choose a ha hm using h
  let f := fun i => F i (a i)
  have le (i j : ℕ) (hj : j ≤ n) : F i j ≤ f i :=
    hm i j (Finset.mem_range.mpr (by omega))
  have an (i : ℕ) : a i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (ha i))
  refine ⟨f, ?_, fun i hi => ⟨?_, ?_, a i, an i, rfl⟩⟩
  · intro i _
    constructor
    · refine le_trans ?_ (le (i+1) (a i) (an i))
      apply Nat.sub_le_sub_left
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_Ico] at *
        omega
      · intros
        exact Nat.zero_le _
    · let j := a (i+1)
      have e : (∑ k ∈ Finset.Ico i j, c k) ≤ (∑ k ∈ Finset.Ico (i+1) j, c k) + c i := by
        by_cases hij : i < j
        · have eq : Finset.Ico i j = insert i (Finset.Ico (i+1) j) := by
            ext k
            simp only [Finset.mem_insert, Finset.mem_Ico]
            omega
          rw [eq, Finset.sum_insert (by simp), add_comm]
        · simp [Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hij)]
      have u := le i j (an _)
      change F (i+1) j ≤ f i + c i
      unfold F at u ⊢
      omega
  · simpa [F] using le i i hi
  · intro j hj
    have u := le i j hj
    unfold F at u
    omega
