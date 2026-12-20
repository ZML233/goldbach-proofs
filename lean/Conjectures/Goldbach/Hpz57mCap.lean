import Mathlib

theorem Conjectures.Goldbach.Hpz57mCap : (by
  classical
  exact
    ∀ (M : Finset ℕ) (p : ℕ → ℝ) (K : ℝ),
      0 ≤ K → (∀ i ∈ M, 0 ≤ p i) →
      ∃ (t : ℝ) (u : ℕ → ℝ), 0 ≤ t ∧ (t = 0 ∨ ∃ i ∈ M, t = p i) ∧
        (∀ i ∈ M, 0 ≤ u i ∧ u i ≤ 1) ∧ (∑ i ∈ M, u i) ≤ K ∧
        (∑ i ∈ M, p i * u i) = K*t + ∑ i ∈ M, max 0 (p i - t)) := by
  classical
  intro M
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    intro p K hK hp
    rcases M.eq_empty_or_nonempty with h | h
    · subst M
      exact ⟨0, fun _ => 0, by simp, Or.inl rfl, by simp, by simpa using hK, by simp⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image M p h
    have hi0 := hp i hi
    by_cases small : K ≤ 1
    · -- A single maximal entry absorbs the entire remaining budget.
      refine ⟨p i, fun j => if j = i then K else 0, hi0, Or.inr ⟨i, hi, rfl⟩, ?_, ?_, ?_⟩
      · intro j _
        by_cases hji : j = i <;> simp [hji, hK, small]
      · simp [hi]
      · have z : (∑ j ∈ M, max 0 (p j - p i)) = 0 := by
          exact Finset.sum_eq_zero fun j hj => max_eq_left (sub_nonpos.mpr (hmax j hj))
        simp [z, mul_ite, hi, mul_comm]
    · -- Fill the maximal entry and reduce to the remaining set.
      obtain ⟨t,u,ht,htM,hu,hbudget,hgain⟩ :=
        ih (M.erase i) (Finset.erase_ssubset hi) p (K-1) (by linarith)
          (fun j hj => hp j (Finset.mem_of_mem_erase hj))
      have hti : t ≤ p i ∧ (t = 0 ∨ ∃ j ∈ M, t = p j) := by
        rcases htM with h0|⟨j,hj,rfl⟩
        · exact ⟨by rw [h0]; exact hi0, Or.inl h0⟩
        · have hj' := Finset.mem_of_mem_erase hj
          exact ⟨hmax j hj', Or.inr ⟨j, hj', rfl⟩⟩
      let v (j : ℕ) := if j = i then (1:ℝ) else u j
      have vi : v i = 1 := by simp [v]
      have hv (j : ℕ) (hj : j ∈ M.erase i) : v j = u j := by
        simp [v, (Finset.mem_erase.mp hj).1]
      refine ⟨t,v,ht,hti.2,?_,?_,?_⟩
      · intro j hj
        by_cases hji : j = i
        · simp [hji, vi]
        · have hj' := Finset.mem_erase.mpr ⟨hji,hj⟩
          rw [hv j hj']
          exact hu j hj'
      · rw [← Finset.add_sum_erase M v hi, vi, Finset.sum_congr rfl hv]
        linarith
      · have gain : (∑ j ∈ M.erase i, p j * v j) = ∑ j ∈ M.erase i, p j * u j :=
          Finset.sum_congr rfl fun j hj => by rw [hv j hj]
        rw [← Finset.add_sum_erase M (fun j => p j * v j) hi, vi, gain, hgain,
          ← Finset.add_sum_erase M (fun j => max 0 (p j - t)) hi,
          max_eq_right (sub_nonneg.mpr hti.1)]
        ring
