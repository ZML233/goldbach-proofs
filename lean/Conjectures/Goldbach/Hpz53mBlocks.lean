import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz53mBlocks : (by
  classical
  exact
    ∀ (I S : Finset ℕ) (g : ℕ → ℕ) (A : ℕ → Finset ℕ)
        (p q x : ℕ → ℝ) (K : ℕ → ℕ → ℝ),
      (∀ s ∈ S, 0 ≤ p s ∧ ∀ i ∈ I, ((A s ∩ I).filter (fun j => g j = g i)).card = 1) →
      (∑ s ∈ S, p s) = 1 →
      (∀ i ∈ I, 0 < q i ∧ (∑ s ∈ S.filter (fun s => i ∈ A s), p s) = q i) →
      (∀ i ∈ I, ∀ j ∈ I, g i ≠ g j →
        (∑ s ∈ S.filter (fun s => i ∈ A s ∧ j ∈ A s), p s) = q i * q j) →
      let Q := fun y : ℕ → ℝ => ∑ i ∈ I, ∑ j ∈ I, K i j * y i * y j
      (∑ s ∈ S, p s * Q (fun i => if i ∈ A s then x i / q i else 0)) =
        Q x + (∑ i ∈ I, K i i * x i ^ 2 * (1 / q i - 1)) -
          ∑ i ∈ I, ∑ j ∈ I.filter (fun j => g i = g j ∧ i ≠ j), K i j * x i * x j) := by
  classical
  intro I S g A p q x K hs _ hq hpair Q
  let v (s i : ℕ) := if i ∈ A s then x i / q i else 0
  have row (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      (∑ s ∈ S, p s * (K i j * v s i * v s j)) =
        K i j * x i * x j + (if j=i then K i i * x i ^ 2 * (1 / q i - 1) else 0) -
          (if g i = g j ∧ i ≠ j then K i j * x i * x j else 0) := by
    have hn := (hq i hi).1.ne'
    have hn' := (hq j hj).1.ne'
    have pull : (∑ s ∈ S, p s * (K i j * v s i * v s j)) =
        (∑ s ∈ S.filter (fun s => i ∈ A s ∧ j ∈ A s), p s) *
          (K i j * (x i / q i) * (x j / q j)) := by
      rw [sum_mul,sum_filter]
      apply sum_congr rfl
      intro s _
      by_cases h : i ∈ A s <;> by_cases h' : j ∈ A s <;> simp [v,h,h']
    rw [pull]
    by_cases he : j = i
    · subst j
      simp only [and_self,ite_true,ne_eq,not_true_eq_false,and_false,ite_false,sub_zero,(hq i hi).2]
      field_simp
      ring
    by_cases hg : g i = g j
    · have ht : S.filter (fun s => i ∈ A s ∧ j ∈ A s) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro s h
        obtain ⟨h,ha,hb⟩ := mem_filter.mp h
        have ht := card_le_one.mp ((hs s h).2 i hi).le
        exact he (ht j (mem_filter.mpr ⟨mem_inter.mpr ⟨hb,hj⟩,hg.symm⟩) i
          (mem_filter.mpr ⟨mem_inter.mpr ⟨ha,hi⟩,rfl⟩))
      simp [he,hg,Ne.symm he,ht]
    rw [hpair i hi j hj hg,ite_eq_right he,ite_eq_right (show ¬(g i = g j ∧ i ≠ j) from fun h => hg h.1)]
    field_simp
    <;> ring
  unfold Q
  simp only [mul_sum]
  rw [sum_comm (s:=S) (t:=I),← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have he := sum_congr (show I = I from rfl) (row i hi)
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left hi,← sum_filter] at he
  exact he
