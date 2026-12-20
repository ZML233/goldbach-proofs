import Mathlib

theorem Conjectures.Goldbach.Hpz54aDrift : (by
  classical
  exact
    ∀ (n : ℕ) (x : Fin n → ℝ),
      let s := ∑ i, x i
      let f := fun t : ℝ => 2*t^3 - 3*t^2
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1:ℝ)^(n-S.card) * f (∑ i ∈ S, x i)) =
        if n = 1 then f s else if n = 2 then 6*(s-1)*(∏ i, x i)
        else if n = 3 then 12*(∏ i, x i) else 0) := by
  classical
  intro n x s f
  -- A shift lets insertion of one coordinate act by a finite difference.
  let D (A : Finset (Fin n)) (z : ℝ) :=
    ∑ S ∈ A.powerset, (-1:ℝ)^(A.card-S.card) * f (z + ∑ i ∈ S, x i)
  have formula (A : Finset (Fin n)) (z : ℝ) :
      D A z =
        if A.card = 0 then f z
        else if A.card = 1 then f (z + ∑ i ∈ A, x i) - f z
        else if A.card = 2 then 6*(2*z + (∑ i ∈ A, x i) - 1)*(∏ i ∈ A, x i)
        else if A.card = 3 then 12*(∏ i ∈ A, x i) else 0 := by
    induction A using Finset.induction_on generalizing z with
    | empty => simp [D]
    | @insert a A ha ih =>
      have step : D (insert a A) z = D A (z + x a) - D A z := by
        unfold D
        rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro S hS
        have h := Finset.mem_powerset.mp hS
        have hn := Finset.notMem_mono h ha
        have hc := Finset.card_le_card h
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hn,
          Finset.sum_insert hn, Nat.add_sub_add_right,
          show A.card + 1 - S.card = A.card - S.card + 1 by omega,
          pow_succ, ← add_assoc z]
        ring
      rw [step, ih, ih, Finset.card_insert_of_notMem ha, Finset.sum_insert ha,
        Finset.prod_insert ha]
      by_cases h0 : A.card = 0
      · simp [Finset.card_eq_zero.mp h0]
      by_cases h1 : A.card = 1
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
        norm_num [f]
        ring
      by_cases h2 : A.card = 2
      · norm_num [h2]
        ring
      split_ifs <;> first | contradiction | omega | ring
  have H := formula Finset.univ 0
  by_cases hn : n = 0
  · subst n
    simp [f]
  simpa [D, s, hn, show f 0 = 0 by simp [f]] using H
