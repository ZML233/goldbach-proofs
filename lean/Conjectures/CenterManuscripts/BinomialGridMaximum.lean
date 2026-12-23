import Mathlib

theorem Conjectures.CenterManuscripts.BinomialGridMaximum : (by
  classical
  exact ∀ (n d : ℕ), ∃ k ≤ n, ∀ j ≤ n, (fun x : ℕ => x.choose j)^[d] (n.choose j) ≤ (fun x : ℕ => x.choose k)^[d] (n.choose k)) := by
  intro n d
  let f := fun j : ℕ => (fun x : ℕ => x.choose j)^[d] (n.choose j)
  obtain ⟨k, hk, hmax⟩ :=
    Finset.exists_max_image (Finset.range (n+1)) f ⟨0, by simp⟩
  exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk),
    fun j hj => hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
