import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomExpand : (by classical exact ∀ {I : Type*} [Fintype I] (t : I → I → I → I → ℝ), (∀ i j k l, t i j k l ≠ 0 → (l = j ∧ k = i) ∨ (l = i ∧ k = j)) → ∀ {p q : ℝ}, (∀ i j, i ≠ j → t i j i j = p) → (∀ i j, i ≠ j → t i j j i = q) → ∀ (X Y Z W : I → ℝ), (∑ i, ∑ j, ∑ k, ∑ l, X i * Y j * Z k * W l * t i j k l) = (∑ i, X i * Y i * Z i * W i * ((t i i i i - p) - q)) + (∑ i, X i * Z i) * (∑ j, Y j * W j) * p + (∑ i, X i * W i) * (∑ j, Y j * Z j) * q) := by
  classical
  intro I instI t ht p q hp hq X Y Z W
  have hinner : ∀ i j : I,
      (∑ k, ∑ l, X i * Y j * Z k * W l * t i j k l) =
        (if i = j then X i * Y i * Z i * W i * ((t i i i i - p) - q) else 0) +
        X i * Y j * Z i * W j * p +
        X i * Y j * Z j * W i * q := by
    intro i j
    by_cases hij : i = j
    · rcases hij with rfl
      rw [if_pos rfl]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · ring
        · intro l _ hli
          by_cases hne : t i i i l = 0
          · simp [hne]
          · rcases ht i i i l hne with ⟨hl, _⟩ | ⟨hl, _⟩ <;> exact absurd hl hli
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · intro k _ hki
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hne : t i i k l = 0
        · simp [hne]
        · rcases ht i i k l hne with ⟨_, hk⟩ | ⟨_, hk⟩ <;> exact absurd hk hki
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [if_neg hij, zero_add]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hmem_j : j ∈ (Finset.univ : Finset I).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hmem_j]
      have hrest : ∑ k ∈ ((Finset.univ : Finset I).erase i).erase j,
          ∑ l, X i * Y j * Z k * W l * t i j k l = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hne : t i j k l = 0
        · simp [hne]
        · rcases ht i j k l hne with ⟨_, hkeq⟩ | ⟨_, hkeq⟩
          · exact absurd hkeq hki
          · exact absurd hkeq hkj
      rw [hrest, add_zero]
      have h1 : (∑ l, X i * Y j * Z i * W l * t i j i l) = X i * Y j * Z i * W j * p := by
        rw [Finset.sum_eq_single j]
        · rw [hp i j hij]
        · intro l _ hlj
          by_cases hne : t i j i l = 0
          · simp [hne]
          · rcases ht i j i l hne with ⟨hl, _⟩ | ⟨_, heq⟩
            · exact absurd hl hlj
            · exact absurd heq hij
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have h2 : (∑ l, X i * Y j * Z j * W l * t i j j l) = X i * Y j * Z j * W i * q := by
        rw [Finset.sum_eq_single i]
        · rw [hq i j hij]
        · intro l _ hli
          by_cases hne : t i j j l = 0
          · simp [hne]
          · rcases ht i j j l hne with ⟨_, heq⟩ | ⟨hl, _⟩
            · exact absurd heq.symm hij
            · exact absurd hl hli
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [h1, h2]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hdiag : (∑ i : I, ∑ j : I,
      if i = j then X i * Y i * Z i * W i * ((t i i i i - p) - q) else 0) =
      ∑ i : I, X i * Y i * Z i * W i * ((t i i i i - p) - q) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hp_sum : (∑ i : I, ∑ j : I, X i * Y j * Z i * W j * p) =
      (∑ i : I, X i * Z i) * (∑ j : I, Y j * W j) * p := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hq_sum : (∑ i : I, ∑ j : I, X i * Y j * Z j * W i * q) =
      (∑ i : I, X i * W i) * (∑ j : I, Y j * Z j) * q := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdiag, hp_sum, hq_sum]
