import Mathlib

theorem Conjectures.Goldbach.Hpz40aBoundary : (by
  classical
  exact
    ∀ (I : Finset ℕ) (q s v : ℕ → ℚ),
      (∀ i ∈ I, 0 < i ∧ (i = 1 ∨ i / 2 ∈ I)) →
      let F := (insert 1 ((I.image (fun i => 2*i)) ∪ (I.image (fun i => 2*i+1)))) \ I
      (∑ i ∈ I, q i) + (∑ i ∈ F, s i) - v 1 =
        (∑ i ∈ I, (q i + v (2*i) + v (2*i+1) - v i)) +
          ∑ i ∈ F, (s i - v i)) := by
  classical
  intro I q s v hI
  let C : Finset ℕ := (I.image (fun i => 2*i)) ∪ (I.image (fun i => 2*i+1))
  let F : Finset ℕ := (insert 1 C) \ I
  change (∑ i ∈ I, q i) + (∑ i ∈ F, s i) - v 1 =
    (∑ i ∈ I, (q i + v (2*i) + v (2*i+1) - v i)) +
      ∑ i ∈ F, (s i - v i)
  have hsubI : I ⊆ insert 1 C := by
    intro i hi
    have hi_pos : 0 < i := (hI i hi).1
    rcases (hI i hi).2 with rfl | hpar
    · exact Finset.mem_insert_self 1 C
    · have hdivmod := Nat.div_add_mod i 2
      have hmodlt : i % 2 < 2 := Nat.mod_lt i (by norm_num)
      have hmem : i ∈ C := by
        rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h0 | h1
        · refine Finset.mem_union_left _ ?_
          exact Finset.mem_image.mpr ⟨i / 2, hpar, by omega⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨i / 2, hpar, by omega⟩
      exact Finset.mem_insert_of_mem hmem
  have hone_not_C : (1 : ℕ) ∉ C := by
    intro h1
    rcases Finset.mem_union.mp h1 with h1e | h1o
    · rcases Finset.mem_image.mp h1e with ⟨a, ha, hEq⟩
      have hapos : 0 < a := (hI a ha).1
      omega
    · rcases Finset.mem_image.mp h1o with ⟨a, ha, hEq⟩
      have hapos : 0 < a := (hI a ha).1
      omega
  have hImgDisj : Disjoint (I.image (fun i => 2*i)) (I.image (fun i => 2*i+1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, hEq⟩
    omega
  have hF_eq : F = (insert 1 C) \ I := rfl
  have hpart : I ∪ F = insert 1 C := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxI | hxF
      · exact hsubI hxI
      · exact (Finset.mem_sdiff.mp hxF).1
    · intro hx
      by_cases hxI : x ∈ I
      · exact Finset.mem_union_left _ hxI
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxI⟩)
  have hdisjIF : Disjoint I F := by
    rw [Finset.disjoint_left]
    intro x hxI hxF
    exact (Finset.mem_sdiff.mp hxF).2 hxI
  have hsum_even : (∑ x ∈ I.image (fun i => 2*i), v x) =
      ∑ i ∈ I, v (2*i) := by
    exact Finset.sum_image (fun a ha b hb heq => by omega)
  have hsum_odd : (∑ x ∈ I.image (fun i => 2*i+1), v x) =
      ∑ i ∈ I, v (2*i+1) := by
    exact Finset.sum_image (fun a ha b hb heq => by omega)
  have hsumC : (∑ x ∈ C, v x) =
      ∑ i ∈ I, (v (2*i) + v (2*i+1)) := by
    dsimp only [C]
    rw [Finset.sum_union hImgDisj, hsum_even, hsum_odd, Finset.sum_add_distrib]
  have hsumInsert : (∑ x ∈ insert 1 C, v x) = v 1 + ∑ x ∈ C, v x := by
    rw [Finset.sum_insert hone_not_C]
  have hkey : (∑ i ∈ I, (v (2*i) + v (2*i+1))) + v 1 =
      (∑ i ∈ I, v i) + ∑ i ∈ F, v i := by
    calc
      (∑ i ∈ I, (v (2*i) + v (2*i+1))) + v 1 =
          (∑ x ∈ C, v x) + v 1 := by rw [hsumC]
      _ = v 1 + ∑ x ∈ C, v x := by rw [add_comm]
      _ = ∑ x ∈ insert 1 C, v x := hsumInsert.symm
      _ = ∑ x ∈ I ∪ F, v x := by rw [hpart]
      _ = (∑ x ∈ I, v x) + ∑ x ∈ F, v x := Finset.sum_union hdisjIF
  have h1 : (∑ i ∈ I, (q i + v (2*i) + v (2*i+1))) =
      (∑ i ∈ I, q i) + (∑ i ∈ I, (v (2*i) + v (2*i+1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hRHS : (∑ i ∈ I, (q i + v (2*i) + v (2*i+1) - v i)) +
      ∑ i ∈ F, (s i - v i) =
      (∑ i ∈ I, q i) + (∑ i ∈ I, (v (2*i) + v (2*i+1))) +
        (∑ i ∈ F, s i) - (∑ i ∈ I, v i) - (∑ i ∈ F, v i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1]
    ring
  rw [hRHS]
  linear_combination -hkey

