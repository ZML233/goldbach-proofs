import Mathlib

theorem Conjectures.Goldbach.Hpz29mTiltCount : (by
  classical
  exact
    ∀ (I E : Finset ℕ) (F : ℕ → Finset ℕ) (l k H : ℤ),
      l ≤ k → k < H →
      (∀ i ∈ I, F i ⊆ E ∧ l ≤ ((F i).card : ℤ) ∧ ((F i).card : ℤ) ≤ H) →
      let S := ∑ t ∈ E, ((I.filter (fun i => t ∈ F i)).card : ℤ)
      let P := ∑ t ∈ E, ∑ u ∈ E.erase t, ((I.filter (fun i => t ∈ F i ∧ u ∈ F i)).card : ℤ)
      P + (I.card : ℤ) * H * (k+1) - (H+k)*S ≤
        ((I.filter (fun i => ((F i).card : ℤ) ≤ k)).card : ℤ) * (H-l) * (k+1-l)) := by
  classical
  intro I E F l k H hl hk hF S P
  let m := fun i => ((F i).card : ℤ)
  have one (i : ℕ) (hi : i ∈ I) :
      (∑ t ∈ E, if t ∈ F i then (1 : ℤ) else 0) = m i := by
    rw [← Finset.sum_filter]
    have he : E.filter (fun t => t ∈ F i) = F i := by
      ext t
      exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(hF i hi).1 h,h⟩⟩
    simp [he,m]
  have s : S = ∑ i ∈ I, m i := by
    calc
      S = ∑ t ∈ E, ∑ i ∈ I, if t ∈ F i then (1 : ℤ) else 0 := by
        simp [S, ← Finset.sum_filter]
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl one
  have p : P + S = ∑ i ∈ I, m i * m i := by
    calc
      P + S = ∑ t ∈ E, ∑ u ∈ E, ((I.filter (fun i => t ∈ F i ∧ u ∈ F i)).card : ℤ) := by
        dsimp only [P,S]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro t ht
        simpa only [and_self] using Finset.sum_erase_add _ (fun u =>
          ((I.filter (fun i => t ∈ F i ∧ u ∈ F i)).card : ℤ)) ht
      _ = ∑ t ∈ E, ∑ u ∈ E, ∑ i ∈ I,
          if t ∈ F i ∧ u ∈ F i then (1 : ℤ) else 0 := by simp [← Finset.sum_filter]
      _ = ∑ t ∈ E, ∑ i ∈ I, ∑ u ∈ E,
          if t ∈ F i ∧ u ∈ F i then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro i hi
        conv_rhs => lhs; rw [← one i hi]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro t ht
        by_cases h : t ∈ F i
        · simpa [h] using one i hi
        · simp [h]
  have hbound : (∑ i ∈ I, (m i * m i + H*(k+1) - (H+k+1)*m i)) ≤
      ∑ i ∈ I, if m i ≤ k then (H-l)*(k+1-l) else 0 := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have lo : l ≤ m i := (hF i hi).2.1
    have up : m i ≤ H := (hF i hi).2.2
    split
    · next h =>
        nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ H+k+1-l-m i by omega)]
    · next h =>
        nlinarith [mul_nonneg (sub_nonneg.mpr up) (show 0 ≤ m i-(k+1) by omega)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, ← s, ← p] at hbound
  change _ ≤ ((I.filter (fun i => m i ≤ k)).card : ℤ) * _ * _
  linarith only [hbound]
