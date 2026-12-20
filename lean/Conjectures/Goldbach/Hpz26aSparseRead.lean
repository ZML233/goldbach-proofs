import Mathlib

theorem Conjectures.Goldbach.Hpz26aSparseRead : (by
  classical
  exact
    ∀ (E Q : Finset ℕ) (x : ℕ → ℤ) (a b : ℕ → ℕ → ℤ),
      (∀ q ∈ Q, 0 < q) →
      let B := fun (q s : ℕ) => E.filter (fun i => i % q = s)
      let H := fun i : ℕ => ∑ q ∈ Q, (a q (i % q) + (i : ℤ) * b q (i % q))
      (∑ q ∈ Q, ∑ s ∈ Finset.range q,
        (a q s * (∑ i ∈ B q s, x i) + b q s * (∑ i ∈ B q s, (i : ℤ)*x i))) =
        ∑ i ∈ E, H i * x i) := by
  classical
  intro E Q x a b hQ
  dsimp only
  have hlocal : ∀ q ∈ Q,
      (∑ s ∈ Finset.range q,
        (a q s * (∑ i ∈ E.filter (fun i => i % q = s), x i) +
          b q s * (∑ i ∈ E.filter (fun i => i % q = s), (i : ℤ) * x i))) =
      (∑ i ∈ E, (a q (i % q) * x i + b q (i % q) * ((i : ℤ) * x i))) := by
    intro q hq
    have hqpos : 0 < q := hQ q hq
    calc
      (∑ s ∈ Finset.range q,
        (a q s * (∑ i ∈ E.filter (fun i => i % q = s), x i) +
          b q s * (∑ i ∈ E.filter (fun i => i % q = s), (i : ℤ) * x i)))
          = ∑ s ∈ Finset.range q, ∑ i ∈ E,
              (if i % q = s then
                a q s * x i + b q s * ((i : ℤ) * x i) else 0) := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [Finset.mul_sum, Finset.mul_sum]
            rw [Finset.sum_filter, Finset.sum_filter]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hmod : i % q = s
            · simp [hmod]
            · simp [hmod]
      _ = ∑ i ∈ E, ∑ s ∈ Finset.range q,
              (if i % q = s then
                a q s * x i + b q s * ((i : ℤ) * x i) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ i ∈ E, (a q (i % q) * x i + b q (i % q) * ((i : ℤ) * x i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_eq_single (i % q)]
            · simp
            · intro s hs hne
              simp [Ne.symm hne]
            · intro hmem
              exact False.elim (hmem (Finset.mem_range.mpr (Nat.mod_lt i hqpos)))
  calc
    (∑ q ∈ Q, ∑ s ∈ Finset.range q,
      (a q s * (∑ i ∈ E.filter (fun i => i % q = s), x i) +
        b q s * (∑ i ∈ E.filter (fun i => i % q = s), (i : ℤ) * x i)))
        = ∑ q ∈ Q, ∑ i ∈ E,
            (a q (i % q) * x i + b q (i % q) * ((i : ℤ) * x i)) :=
          Finset.sum_congr rfl hlocal
    _ = ∑ i ∈ E, ∑ q ∈ Q,
            (a q (i % q) * x i + b q (i % q) * ((i : ℤ) * x i)) :=
          Finset.sum_comm
    _ = ∑ i ∈ E,
          (∑ q ∈ Q, (a q (i % q) + (i : ℤ) * b q (i % q))) * x i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro q hq
          ring
