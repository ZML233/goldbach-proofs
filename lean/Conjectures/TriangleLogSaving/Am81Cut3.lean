import Mathlib

theorem Conjectures.TriangleLogSaving.Am81Cut3 : (∀ (f : ℕ → ℝ) (m : ℕ), 1 ≤ m →
  let F := fun x : ℕ => ∑ a ∈ Finset.Icc 1 x, f a
  let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n - a), f a * f b
  S (2 * m) = (F m) ^ 2 + 2 * ∑ a ∈ Finset.Icc (m + 1) (2 * m - 1), f a * F (2 * m - a) ∧
  ∀ M : ℝ, 0 ≤ M → (∀ k ∈ Finset.Icc 1 (m - 1), |F k| ≤ M) →
    (F m) ^ 2 - 2 * M * ∑ a ∈ Finset.Icc (m + 1) (2 * m - 1), |f a| ≤ |S (2 * m)|) := by
  intro f m hm F S
  let I := Finset.Icc 1 (2*m)
  let u := fun a : ℕ => if a ≤ m then f a else 0
  let g := fun a b : ℕ => if m < a ∧ a+b ≤ 2*m then f a * f b else 0
  have fu : ∑ a ∈ I, u a = F m := by
    unfold u F
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp [I]; omega
  have gg : (∑ a ∈ I, ∑ b ∈ I, g a b) =
      ∑ a ∈ Finset.Icc (m+1) (2*m-1), f a * F (2*m-a) := by
    have row (a : ℕ) : ∑ b ∈ I, g a b =
        if m+1 ≤ a ∧ a ≤ 2*m-1 then f a * F (2*m-a) else 0 := by
      split
      · unfold g F
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext b
        simp [I]; omega
      · apply Finset.sum_eq_zero
        intro b hb
        have := Finset.mem_Icc.mp hb
        exact if_neg (by omega : ¬(m < a ∧ a+b ≤ 2*m))
    simp_rw [row]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp [I]; omega
  have eq : S (2*m) = (F m)^2 + 2 * ∑ a ∈ Finset.Icc (m+1) (2*m-1), f a * F (2*m-a) := by
    have hrow (a : ℕ) : (∑ b ∈ Finset.Icc 1 (2*m-a), f a*f b) =
        ∑ b ∈ I, (u a*u b + g a b + g b a) := by
      have e : Finset.Icc 1 (2*m-a) = I.filter (fun b => a+b ≤ 2*m) := by
        ext b; simp [I]; omega
      rw [e, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      unfold u g
      split_ifs <;> first | omega | ring
    change (∑ a ∈ I, ∑ b ∈ Finset.Icc 1 (2*m-a), f a*f b) = _
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, fu]
    rw [← Finset.sum_mul, fu, gg, Finset.sum_comm (f := fun a b => g b a), gg]
    ring
  refine ⟨eq, ?_⟩
  intro M hM h
  have he : -(M * ∑ a ∈ Finset.Icc (m+1) (2*m-1), |f a|) ≤
      ∑ a ∈ Finset.Icc (m+1) (2*m-1), f a * F (2*m-a) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp ha
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul, mul_comm M]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (h _ (Finset.mem_Icc.mpr (by omega))) (abs_nonneg _))
  linarith [le_abs_self (S (2*m))]
