import Mathlib

theorem Conjectures.Goldbach.Hpz54aOnto : (by
  classical
  exact
    ∀ (n d : ℕ) (x : Fin n → ℝ),
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1:ℝ)^(n-S.card) * (∑ i ∈ S, x i)^d) =
      ∑ a ∈ (Finset.univ : Finset (Fin d → Fin n)).filter Function.Surjective,
        ∏ i, x (a i)) := by
  classical
  intro n d x
  have hexp (S : Finset (Fin n)) :
      (∑ i ∈ S, x i) ^ d =
        ∑ a : Fin d → Fin n,
          if ∀ i, a i ∈ S then ∏ i, x (a i) else 0 := by
    have hs : (∑ j : Fin n, if j ∈ S then x j else 0) = ∑ j ∈ S, x j := by
      rw [← Finset.sum_filter]
      have he : (Finset.univ.filter (fun j => j ∈ S)) = S := by
        ext j
        simp
      rw [he]
    calc
      _ = ∏ _i : Fin d, ∑ j : Fin n, if j ∈ S then x j else 0 := by
        simp [hs]
      _ = ∑ a : Fin d → Fin n, ∏ i, if a i ∈ S then x (a i) else 0 := by
        first
        | rw [Fintype.prod_sum]
        | rw [Finset.prod_univ_sum]
          simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : ∀ i, a i ∈ S
        · rw [if_pos h]
          apply Finset.prod_congr rfl
          intro i _
          rw [if_pos (h i)]
        · rw [if_neg h]
          push Not at h
          obtain ⟨i, hi⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : Function.Surjective a
  · rw [if_pos ha, Finset.sum_eq_single Finset.univ]
    · simp
    · intro S _ hS
      have h : ¬ ∀ i, a i ∈ S := by
        intro h
        apply hS
        ext j
        obtain ⟨i, rfl⟩ := ha j
        simp [h i]
      rw [if_neg h, mul_zero]
    · simp
  · rw [if_neg ha]
    unfold Function.Surjective at ha
    push Not at ha
    obtain ⟨j, hj⟩ := ha
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n)).powerset (fun S => j ∉ S)]
    apply eq_neg_iff_add_eq_zero.mp
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun S _ => insert j S) ?_ ?_ ?_ ?_
    · intro S _
      simp
    · intro S hS T hT he
      have hs := (Finset.mem_filter.mp hS).2
      have ht := (Finset.mem_filter.mp hT).2
      simpa [hs, ht] using congrArg (fun U : Finset (Fin n) => U.erase j) he
    · intro T hT
      have ht : j ∈ T := by
        simpa using (Finset.mem_filter.mp hT).2
      exact ⟨T.erase j, by simp, Finset.insert_erase ht⟩
    · intro S hS
      have hs := (Finset.mem_filter.mp hS).2
      have hc := Finset.card_le_univ (insert j S)
      rw [Finset.card_insert_of_notMem hs, Fintype.card_fin] at hc
      have he : (∀ i, a i ∈ insert j S) ↔ ∀ i, a i ∈ S := by
        simp [Finset.mem_insert, hj]
      rw [Finset.card_insert_of_notMem hs, if_congr he rfl rfl,
        show n - S.card = n - (S.card + 1) + 1 by omega, pow_succ]
      ring
