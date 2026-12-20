import Mathlib

private theorem scaled_gap {x y : ℚ} (h : x < y) {d M : ℕ}
    (hd : 0 < d) (hb : x.den * y.den ≤ d * M) :
    1 / (d : ℝ) ≤ (M : ℝ) * (y : ℝ) - M * (x : ℝ) := by
  have hx : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hy : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : x.num * (y.den : ℤ) + 1 ≤ y.num * (x.den : ℤ) :=
    by
      have h' : (x : ℝ) < y := by exact_mod_cast h
      rw [Rat.cast_def, Rat.cast_def, div_lt_div_iff₀ hx hy] at h'
      apply Int.add_one_le_of_lt
      exact_mod_cast h'
  have hr : (x.num : ℝ) * y.den + 1 ≤ (y.num : ℝ) * x.den := by exact_mod_cast hi
  rw [← mul_sub, div_le_iff₀ hd']
  calc
    1 ≤ ((x.den : ℝ) * y.den) * ((y : ℝ) - x) := by
      rw [Rat.cast_def, Rat.cast_def]
      field_simp
      linarith only [hr]
    _ ≤ ((d : ℝ) * M) * ((y : ℝ) - x) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb)
        (sub_nonneg.mpr (by exact_mod_cast h.le))
    _ = _ := by ring

private theorem scaled_sum (M : ℕ) (a : ℚ) (S : Finset ℚ) (l u : ℝ) (ha : a ∈ S)
    (hs : ∀ x ∈ S, l ≤ M * (x : ℝ) ∧ M * (x : ℝ) ≤ u ∧ x.den ≤ M) :
    (∑ x ∈ S.erase a, (1 : ℝ) / x.den) ≤ u - l := by
  induction S using Finset.strongInductionOn generalizing l u with
  | _ S ih =>
    have hn : S.Nonempty := ⟨a, ha⟩
    let b := S.min' hn
    let c := S.max' hn
    have step (x : ℚ) (hx : x ∈ S) (hne : x ≠ a) (v w : ℝ)
        (hw : w - v = u - l - 1 / (x.den : ℝ))
        (ht : ∀ y ∈ S.erase x, v ≤ M * (y : ℝ) ∧ M * (y : ℝ) ≤ w ∧ y.den ≤ M) :
        (∑ y ∈ S.erase a, (1 : ℝ) / y.den) ≤ u - l := by
      have hi := ih _ (Finset.erase_ssubset hx) v w (Finset.mem_erase.mpr ⟨hne.symm, ha⟩) ht
      rw [hw, Finset.erase_right_comm] at hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, hx⟩)]
      linarith only [hi]
    by_cases hb : b = a
    · by_cases hc : c = a
      · have he : S.erase a = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
          exact hne (le_antisymm ((S.le_max' y hy).trans_eq hc) (hb.symm.trans_le (S.min'_le y hy)))
        rw [he, Finset.sum_empty]
        exact sub_nonneg.mpr ((hs a ha).1.trans (hs a ha).2.1)
      have hcm : c ∈ S := S.max'_mem hn
      apply step c hcm hc l (u - 1 / c.den) (by ring)
      intro y hy
      obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
      have hgap := scaled_gap (lt_of_le_of_ne (S.le_max' y hy) hne) c.den_pos
        (M := M) (by rw [Nat.mul_comm y.den]; exact Nat.mul_le_mul_left _ (hs y hy).2.2)
      exact ⟨(hs y hy).1, by linarith only [hgap, (hs c hcm).2.1], (hs y hy).2.2⟩
    · have hbm : b ∈ S := S.min'_mem hn
      apply step b hbm hb (l + 1 / b.den) u (by ring)
      intro y hy
      obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
      have hgap := scaled_gap (lt_of_le_of_ne (S.min'_le y hy) hne.symm) b.den_pos
        (Nat.mul_le_mul_left _ (hs y hy).2.2)
      exact ⟨by linarith only [hgap, (hs b hbm).1], (hs y hy).2⟩

theorem Conjectures.Goldbach.Hpz64sSpacing : (by
  classical
  exact
    ∀ (M : ℕ) (S : Finset ℚ) (a : ℚ) (l u : ℝ), 0 < M → a ∈ S →
      (∀ x ∈ S, l ≤ (x : ℝ) ∧ (x : ℝ) ≤ u ∧ x.den ≤ M) →
      (∑ x ∈ S.erase a, (1 : ℝ) / (x.den : ℝ)) ≤ (M : ℝ) * (u-l)) := by
  intro M S a l u _ ha hs
  rw [mul_sub]
  apply scaled_sum M a S _ _ ha
  intro x hx
  obtain ⟨hl, hu, hd⟩ := hs x hx
  exact ⟨mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _), hd⟩
