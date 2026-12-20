import Mathlib

private lemma mul_choose_pred (m k : ℕ) :
    m * (m - 1).choose k = (k + 1) * m.choose (k + 1) := by
  cases m with
  | zero =>
      simp
  | succ n =>
      have h := Nat.add_one_mul_choose_eq n k
      simpa [Nat.mul_comm] using h

private lemma branch_sum_eq
    (H : Finset ℤ) (I : Finset ℕ) (A : ℕ → Finset ℤ) (w : ℕ → ℚ) (k : ℕ) :
    (∑ x ∈ H, ∑ i ∈ I.filter (fun i => x ∉ A i),
        w i * (((H.erase x) \ A i).card.choose k : ℚ)) =
      ((k + 1 : ℕ) : ℚ) *
        (∑ i ∈ I, w i * ((H \ A i).card.choose (k + 1) : ℚ)) := by
  have hinner : ∀ i : ℕ,
      (∑ x ∈ H, if x ∉ A i then
          w i * (((H.erase x) \ A i).card.choose k : ℚ) else 0) =
        ((k + 1 : ℕ) : ℚ) *
          (w i * ((H \ A i).card.choose (k + 1) : ℚ)) := by
    intro i
    rw [← Finset.sum_filter]
    rw [← Finset.sdiff_eq_filter]
    rw [← Finset.mul_sum]
    have hcard : ∀ x ∈ H \ A i,
        (((H.erase x) \ A i).card.choose k : ℚ) =
          (((H \ A i).card - 1).choose k : ℚ) := by
      intro x hx
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hx]
    rw [Finset.sum_congr rfl hcard]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hchoose := congrArg (fun z : ℕ => (z : ℚ))
      (mul_choose_pred (H \ A i).card k)
    push_cast at hchoose
    rw [hchoose]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  calc
    (∑ x ∈ H, ∑ i ∈ I.filter (fun i => x ∉ A i),
        w i * (((H.erase x) \ A i).card.choose k : ℚ))
        = ∑ x ∈ H, ∑ i ∈ I,
            if x ∉ A i then
              w i * (((H.erase x) \ A i).card.choose k : ℚ) else 0 := by
          simp_rw [Finset.sum_filter]
    _ = ∑ i ∈ I, ∑ x ∈ H,
          if x ∉ A i then
            w i * (((H.erase x) \ A i).card.choose k : ℚ) else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ i ∈ I, ((k + 1 : ℕ) : ℚ) *
          (w i * ((H \ A i).card.choose (k + 1) : ℚ)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hinner i
    _ = ((k + 1 : ℕ) : ℚ) *
          (∑ i ∈ I, w i * ((H \ A i).card.choose (k + 1) : ℚ)) := by
          rw [← Finset.mul_sum]

private lemma erased_sum_eq (H : Finset ℤ) (k : ℕ) :
    (∑ x ∈ H, ((H.erase x).card.choose k : ℚ)) =
      ((k + 1 : ℕ) : ℚ) * (H.card.choose (k + 1) : ℚ) := by
  calc
    (∑ x ∈ H, ((H.erase x).card.choose k : ℚ))
        = ∑ x ∈ H, ((H.card - 1).choose k : ℚ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.card_erase_of_mem hx]
    _ = (H.card : ℚ) * ((H.card - 1).choose k : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((k + 1 : ℕ) : ℚ) * (H.card.choose (k + 1) : ℚ) := by
          exact_mod_cast (mul_choose_pred H.card k)

theorem Conjectures.Goldbach.Hpz39sNext : (by
  classical
  exact
    ∀ (H : Finset ℤ) (I : Finset ℕ) (A : ℕ → Finset ℤ) (w : ℕ → ℚ) (k : ℕ),
      (∀ i ∈ I, 0 ≤ w i) →
      (∑ i ∈ I, w i * ((H \ A i).card.choose (k+1) : ℚ)) < (H.card.choose (k+1) : ℚ) →
      ∃ x ∈ H, (∑ i ∈ I.filter (fun i => x ∉ A i),
          w i * (((H.erase x) \ A i).card.choose k : ℚ)) <
        ((H.erase x).card.choose k : ℚ)) := by
  classical
  intro H I A w k _h_nonneg h
  by_contra hno
  have hpoint : ∀ x ∈ H, ((H.erase x).card.choose k : ℚ) ≤
      ∑ i ∈ I.filter (fun i => x ∉ A i),
        w i * (((H.erase x) \ A i).card.choose k : ℚ) := by
    intro x hx
    by_contra hnot
    exact hno ⟨x, hx, lt_of_not_ge hnot⟩
  have hsum_le :
      (∑ x ∈ H, ((H.erase x).card.choose k : ℚ)) ≤
        ∑ x ∈ H, ∑ i ∈ I.filter (fun i => x ∉ A i),
          w i * (((H.erase x) \ A i).card.choose k : ℚ) :=
    Finset.sum_le_sum hpoint
  rw [erased_sum_eq H k, branch_sum_eq H I A w k] at hsum_le
  have hpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  nlinarith [hsum_le, hpos, h]
