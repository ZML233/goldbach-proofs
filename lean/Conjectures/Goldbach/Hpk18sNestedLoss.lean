import Mathlib

open scoped BigOperators

namespace NestedLossAux

private lemma exists_bounded_sum (s : Finset ℕ) (cap : ℕ → ℕ) {m : ℕ}
    (hm : m ≤ ∑ x ∈ s, cap x) :
    ∃ y : ℕ → ℕ, (∀ x ∈ s, y x ≤ cap x) ∧ (∑ x ∈ s, y x) = m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
      have hm0 : m = 0 := by simpa using hm
      subst m
      exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
      have hsum : (∑ x ∈ insert a s, cap x) = cap a + ∑ x ∈ s, cap x := by
        rw [Finset.sum_insert ha]
      rw [hsum] at hm
      by_cases hma : m ≤ cap a
      · refine ⟨fun x => if x = a then m else 0, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp [hma]
          · have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [hxa]
        · rw [Finset.sum_insert ha]
          have hzero : (∑ x ∈ s, if x = a then m else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [hxa]
          simp [hzero]
      · have hrem : m - cap a ≤ ∑ x ∈ s, cap x := by omega
        obtain ⟨y, hycap, hysum⟩ := ih hrem
        refine ⟨fun x => if x = a then cap a else y x, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp
          · have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [hxa, hycap x hx]
        · rw [Finset.sum_insert ha]
          have hsame : (∑ x ∈ s, if x = a then cap a else y x) = ∑ x ∈ s, y x := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [hxa]
          rw [hsame, hysum]
          simp
          omega

private lemma sum_fiberwise_nat {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (g : ι → κ) (val : ι → ℕ) (h : ∀ x ∈ s, g x ∈ t) :
    (∑ y ∈ t, ∑ x ∈ s.filter (fun x => g x = y), val x) = ∑ x ∈ s, val x := by
  classical
  calc
    (∑ y ∈ t, ∑ x ∈ s.filter (fun x => g x = y), val x)
        = ∑ y ∈ t, ∑ x ∈ s, if g x = y then val x else 0 := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.sum_filter]
    _ = ∑ x ∈ s, ∑ y ∈ t, if g x = y then val x else 0 := Finset.sum_comm
    _ = ∑ x ∈ s, val x := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_eq_single (g x)]
          · simp
          · intro y hy hyne
            have hne : g x ≠ y := fun he => hyne he.symm
            simp [hne]
          · intro hnot
            exact absurd (h x hx) hnot

private lemma coarse_partition (T I J : Finset ℕ) (f h : ℕ → ℕ) (val : ℕ → ℕ)
    (hf : ∀ t ∈ T, f t ∈ I) (hh : ∀ i ∈ I, h i ∈ J) (j : ℕ) :
    (∑ t ∈ T.filter (fun t => h (f t) = j), val t) =
      ∑ i ∈ I.filter (fun i => h i = j),
        ∑ t ∈ T.filter (fun t => f t = i), val t := by
  classical
  have hmap : ∀ t ∈ T.filter (fun t => h (f t) = j),
      f t ∈ I.filter (fun i => h i = j) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_filter]
    exact ⟨hf t ht.1, ht.2⟩
  have hfib := sum_fiberwise_nat (s := T.filter (fun t => h (f t) = j))
    (t := I.filter (fun i => h i = j)) (g := f) (val := val) hmap
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro i hi
  have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
  have hij : h i = j := (Finset.mem_filter.mp hi).2
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨ht, hh'⟩, hft⟩
    exact ⟨ht, hft⟩
  · rintro ⟨ht, hft⟩
    refine ⟨⟨ht, ?_⟩, hft⟩
    rw [hft, hij]

end NestedLossAux

theorem Conjectures.Goldbach.Hpk18sNestedLoss : (by
  classical
  exact
    ∀ (T I J : Finset ℕ) (f h u b c : ℕ → ℕ),
    (∀ t ∈ T, f t ∈ I) → (∀ i ∈ I, h i ∈ J) →
    let B := fun i : ℕ => min (b i) (∑ t ∈ T.filter (fun t => f t = i), u t)
    ∀ m : ℕ,
    ((∃ x : ℕ → ℕ, (∀ t ∈ T, x t ≤ u t) ∧
      (∀ i ∈ I, (∑ t ∈ T.filter (fun t => f t = i), x t) ≤ b i) ∧
      (∀ j ∈ J, (∑ t ∈ T.filter (fun t => h (f t) = j), x t) ≤ c j) ∧
      (∑ t ∈ T, x t) = m) ↔
     m ≤ ∑ j ∈ J, min (c j) (∑ i ∈ I.filter (fun i => h i = j), B i))) := by
  classical
  intro T I J f h u b c hf hh
  dsimp only
  let B : ℕ → ℕ := fun i => min (b i) (∑ t ∈ T.filter (fun t => f t = i), u t)
  intro m
  constructor
  · rintro ⟨x, hxu, hxb, hxc, hxsum⟩
    rw [← hxsum]
    have htot : (∑ j ∈ J, ∑ t ∈ T.filter (fun t => h (f t) = j), x t) =
        ∑ t ∈ T, x t := by
      exact NestedLossAux.sum_fiberwise_nat (s := T) (t := J)
        (g := fun t => h (f t)) (val := x)
        (fun t ht => hh (f t) (hf t ht))
    rw [← htot]
    apply Finset.sum_le_sum
    intro j hj
    apply le_min
    · exact hxc j hj
    · rw [NestedLossAux.coarse_partition T I J f h x hf hh j]
      apply Finset.sum_le_sum
      intro i hi
      have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
      apply le_min
      · exact hxb i hiI
      · exact Finset.sum_le_sum (fun t ht => hxu t (Finset.mem_filter.mp ht).1)
  · intro hm
    let capJ : ℕ → ℕ := fun j =>
      min (c j) (∑ i ∈ I.filter (fun i => h i = j), B i)
    have hmJ : m ≤ ∑ j ∈ J, capJ j := hm
    obtain ⟨mj, hmj_le, hmj_sum⟩ := NestedLossAux.exists_bounded_sum J capJ hmJ
    have hy_ex : ∀ j : ℕ, ∃ yj : ℕ → ℕ,
        (j ∈ J → (∀ i ∈ I.filter (fun i => h i = j), yj i ≤ B i) ∧
          (∑ i ∈ I.filter (fun i => h i = j), yj i) = mj j) := by
      intro j
      by_cases hj : j ∈ J
      · have hle : mj j ≤ ∑ i ∈ I.filter (fun i => h i = j), B i := by
          have h1 := hmj_le j hj
          dsimp only [capJ] at h1
          exact le_trans h1 (min_le_right _ _)
        obtain ⟨yj, hy1, hy2⟩ :=
          NestedLossAux.exists_bounded_sum (I.filter (fun i => h i = j)) B hle
        exact ⟨yj, fun _ => ⟨hy1, hy2⟩⟩
      · exact ⟨fun _ => 0, fun h => absurd h hj⟩
    let Y : ℕ → ℕ → ℕ := fun j => Classical.choose (hy_ex j)
    have hY : ∀ j ∈ J,
        (∀ i ∈ I.filter (fun i => h i = j), Y j i ≤ B i) ∧
          (∑ i ∈ I.filter (fun i => h i = j), Y j i) = mj j := by
      intro j hj
      exact (Classical.choose_spec (hy_ex j)) hj
    let y : ℕ → ℕ := fun i => if hi : i ∈ I then Y (h i) i else 0
    have hy_le_B : ∀ i ∈ I, y i ≤ B i := by
      intro i hi
      have hiJ : h i ∈ J := hh i hi
      have hspec := (hY (h i) hiJ).1 i (Finset.mem_filter.mpr ⟨hi, rfl⟩)
      simpa [y, hi] using hspec
    have hy_fiber : ∀ j ∈ J,
        (∑ i ∈ I.filter (fun i => h i = j), y i) = mj j := by
      intro j hj
      rw [← (hY j hj).2]
      apply Finset.sum_congr rfl
      intro i hi
      have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
      have hij : h i = j := (Finset.mem_filter.mp hi).2
      simp [y, hiI, hij]
    have hx_ex : ∀ i : ℕ, ∃ xi : ℕ → ℕ,
        (i ∈ I → (∀ t ∈ T.filter (fun t => f t = i), xi t ≤ u t) ∧
          (∑ t ∈ T.filter (fun t => f t = i), xi t) = y i) := by
      intro i
      by_cases hi : i ∈ I
      · have hy1 : y i ≤ B i := hy_le_B i hi
        have hy2 : y i ≤ ∑ t ∈ T.filter (fun t => f t = i), u t := by
          dsimp only [B] at hy1
          exact le_trans hy1 (min_le_right _ _)
        obtain ⟨xi, hx1, hx2⟩ :=
          NestedLossAux.exists_bounded_sum (T.filter (fun t => f t = i)) u hy2
        exact ⟨xi, fun _ => ⟨hx1, hx2⟩⟩
      · exact ⟨fun _ => 0, fun h => absurd h hi⟩
    let X : ℕ → ℕ → ℕ := fun i => Classical.choose (hx_ex i)
    have hX : ∀ i ∈ I,
        (∀ t ∈ T.filter (fun t => f t = i), X i t ≤ u t) ∧
          (∑ t ∈ T.filter (fun t => f t = i), X i t) = y i := by
      intro i hi
      exact (Classical.choose_spec (hx_ex i)) hi
    let x : ℕ → ℕ := fun t => if ht : t ∈ T then X (f t) t else 0
    have hx_t : ∀ t ∈ T, x t = X (f t) t := by
      intro t ht
      simp [x, ht]
    have hxu : ∀ t ∈ T, x t ≤ u t := by
      intro t ht
      rw [hx_t t ht]
      have hft : f t ∈ I := hf t ht
      exact (hX (f t) hft).1 t (Finset.mem_filter.mpr ⟨ht, rfl⟩)
    have hfine : ∀ i ∈ I, (∑ t ∈ T.filter (fun t => f t = i), x t) ≤ b i := by
      intro i hi
      have hsum : (∑ t ∈ T.filter (fun t => f t = i), x t) = y i := by
        rw [← (hX i hi).2]
        apply Finset.sum_congr rfl
        intro t ht
        have hft : f t = i := (Finset.mem_filter.mp ht).2
        simpa [hft] using hx_t t (Finset.mem_filter.mp ht).1
      rw [hsum]
      have hy1 := hy_le_B i hi
      dsimp only [B] at hy1
      exact le_trans hy1 (min_le_left _ _)
    have hcoarse : ∀ j ∈ J, (∑ t ∈ T.filter (fun t => h (f t) = j), x t) ≤ c j := by
      intro j hj
      rw [NestedLossAux.coarse_partition T I J f h x hf hh j]
      have hsum_i : (∑ i ∈ I.filter (fun i => h i = j),
          ∑ t ∈ T.filter (fun t => f t = i), x t) =
          ∑ i ∈ I.filter (fun i => h i = j), y i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
        rw [← (hX i hiI).2]
        apply Finset.sum_congr rfl
        intro t ht
        have hft : f t = i := (Finset.mem_filter.mp ht).2
        simpa [hft] using hx_t t (Finset.mem_filter.mp ht).1
      rw [hsum_i, hy_fiber j hj]
      have hle := hmj_le j hj
      dsimp only [capJ] at hle
      exact le_trans hle (min_le_left _ _)
    have htotal : (∑ t ∈ T, x t) = m := by
      have hfib1 : (∑ i ∈ I, ∑ t ∈ T.filter (fun t => f t = i), x t) =
          ∑ t ∈ T, x t := by
        exact NestedLossAux.sum_fiberwise_nat (s := T) (t := I) (g := f) (val := x) hf
      have hsum1 : (∑ i ∈ I, ∑ t ∈ T.filter (fun t => f t = i), x t) =
          ∑ i ∈ I, y i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← (hX i hi).2]
        apply Finset.sum_congr rfl
        intro t ht
        have hft : f t = i := (Finset.mem_filter.mp ht).2
        simpa [hft] using hx_t t (Finset.mem_filter.mp ht).1
      have hfib2 : (∑ j ∈ J, ∑ i ∈ I.filter (fun i => h i = j), y i) =
          ∑ i ∈ I, y i := by
        exact NestedLossAux.sum_fiberwise_nat (s := I) (t := J) (g := h) (val := y) hh
      have hsum2 : (∑ j ∈ J, ∑ i ∈ I.filter (fun i => h i = j), y i) =
          ∑ j ∈ J, mj j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hy_fiber j hj
      rw [← hfib1, hsum1, ← hfib2, hsum2, hmj_sum]
    exact ⟨x, hxu, hfine, hcoarse, htotal⟩

