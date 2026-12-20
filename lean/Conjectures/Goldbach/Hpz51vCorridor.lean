import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

theorem Conjectures.Goldbach.Hpz51vCorridor : (by
  classical
  exact
    ∀ (n B : ℕ) (D c : ℕ → ℕ), D 0 = 0 → Monotone D →
      let b := fun i : ℕ => if i = 0 ∨ i = n then 0 else B
      ((∃ f : ℕ → ℕ, f 0 = 0 ∧ f n = D n ∧
        (∀ i < n, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + c i) ∧
        ∀ i ≤ n, D i ≤ f i + b i ∧ f i ≤ D i + b i) ↔
       (∀ i ≤ n, ∀ j ≤ n, i ≤ j →
         D j ≤ D i + b i + b j + ∑ k ∈ Finset.Ico i j, c k))) := by
  classical
  intro n B D c hz hm b
  have b0 : b 0 = 0 := by simp [b]
  have bn : b n = 0 := by simp [b]
  constructor
  · rintro ⟨f, _, _, hf, hd⟩ i hi j hj hij
    have step : f j ≤ f i + ∑ k ∈ Finset.Ico i j, c k := by
      induction j, hij using Nat.le_induction with
      | base => simp
      | succ j hij ih =>
        have eq : Finset.Ico i (j+1) = insert j (Finset.Ico i j) := by
          ext k
          simp only [Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [eq, Finset.sum_insert (by simp)]
        have := (hf j (by omega)).2
        specialize ih (by omega)
        omega
    have := (hd i hi).2
    have := (hd j hj).1
    omega
  · intro h
    let L := fun i => D i - b i
    have env : ∃ f : ℕ → ℕ, (∀ i < n, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + c i) ∧
        ∀ i ≤ n, L i ≤ f i ∧
          (∀ j ≤ n, L j ≤ f i + ∑ k ∈ Finset.Ico i j, c k) ∧
          ∃ j ≤ n, f i = L j - ∑ k ∈ Finset.Ico i j, c k := by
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
    obtain ⟨f, hf, hh⟩ := env
    have bounds (i) (hi : i ≤ n) : D i ≤ f i + b i ∧ f i ≤ D i + b i := by
      obtain ⟨lo, _, j, hj, he⟩ := hh i hi
      unfold L at lo he
      by_cases e : i ≤ j
      · have := h i hi j hj e
        omega
      · have := hm (show j ≤ i by omega)
        omega
    have := bounds 0 (Nat.zero_le n)
    have := bounds n le_rfl
    exact ⟨f, by omega, by omega, hf, bounds⟩
