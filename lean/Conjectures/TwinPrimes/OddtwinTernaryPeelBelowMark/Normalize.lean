import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Tail

namespace Below
open EightSecondProof Finset Polynomial FqtShort TubeSieve
open scoped Classical
noncomputable section

def normPeel (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if (2 : ℝ) ^ m.card ≤ (κ⁻¹ ^ 12) ^ 8 then
    peeled n m / (14 * (κ⁻¹ ^ 12) ^ 8)
  else 0

lemma normPeel_bound {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (m : Multiset ℕ) :
    |normPeel κ n m| ≤ 1 := by
  have hM : 0 < 14 * (κ⁻¹ ^ 12) ^ 8 := by positivity
  unfold normPeel
  split_ifs with hle
  · rw [abs_div, abs_of_pos hM]
    exact div_le_one_of_le₀ ((peel_bound n m).trans
      (mul_le_mul_of_nonneg_left hle (by norm_num))) hM.le
  · norm_num

lemma cutoff_eq_floor {κ : ℝ} {n : ℕ} (hκ : 0 < κ) (hκ1 : κ < 1) (hn : 1 ≤ n) :
    cutoff κ n = ⌊κ * (n : ℝ)⌋₊ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlt : ⌊κ * (n : ℝ)⌋₊ < n :=
    (Nat.floor_lt (mul_nonneg hκ.le hn'.le)).mpr (mul_lt_of_lt_one_left hn' hκ1)
  exact min_eq_left (by omega)

private lemma peeled_eq_zero {n : ℕ} (hn : 1 ≤ n) (m : Multiset ℕ)
    (h : ¬ ∃ j ∈ m, (j : ℝ) < 61 / 200 * (n : ℝ)) :
    peeled n m = 0 := by
  have hno : ¬ ∃ i : ↥(mLabels m), mWt n m i < 61 / 200 := by
    rintro ⟨⟨⟨j, k⟩, hjk⟩, hi⟩
    have hcount : k < m.count j := (mem_mLabels m (j, k)).mp hjk
    have hj : j ∈ m := Multiset.count_pos.mp ((Nat.zero_le k).trans_lt hcount)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact h ⟨j, hj, (div_lt_iff₀ hn').mp hi⟩
  unfold peeled
  exact ite_eq_right hno

private lemma keep_condition {A B C D E P : Prop} (h : A ∧ B ∧ C ∧ D ∧ E) (hp : P) :
    A ∧ B ∧ C ∧ D ∧ E ∧ P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hp⟩

private lemma drop_condition {A B C D E P : Prop} (h : ¬ (A ∧ B ∧ C ∧ D ∧ E)) :
    ¬ (A ∧ B ∧ C ∧ D ∧ E ∧ P) :=
  fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩

private lemma drop_extra {A B C D E P : Prop} (h : ¬ P) :
    ¬ (A ∧ B ∧ C ∧ D ∧ E ∧ P) :=
  fun hc => h hc.2.2.2.2.2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma mon_split {κ : ℝ} {n : ℕ} (hκ : 0 < κ) (hn : 1 ≤ n) (s : Fˣ) (h : F[X]) :
    (∑ P ∈ mon F n,
      let Q := C (s : F) * P + h
      if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
          (∀ j ∈ shape P, cutoff κ n < j) ∧ (∀ j ∈ shape Q, cutoff κ n < j)
      then peeled n (shape P) * side n (shape P) (shape Q) else 0) =
    14 * (κ⁻¹ ^ 12) ^ 8 *
      (∑ P ∈ mon F n,
        let Q := C (s : F) * P + h
        if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
            (∀ j ∈ shape P, cutoff κ n < j) ∧ (∀ j ∈ shape Q, cutoff κ n < j) ∧
            (∃ j ∈ shape P, (j : ℝ) < 61 / 200 * (n : ℝ))
        then normPeel κ n (shape P) * side n (shape P) (shape Q) else 0) +
      tailSum κ n s h := by
  have hM : 0 < 14 * (κ⁻¹ ^ 12) ^ 8 := by positivity
  unfold tailSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  dsimp only
  by_cases hc : (C (s : F) * P + h).Monic ∧ (C (s : F) * P + h).natDegree = n ∧
      Squarefree (P * (C (s : F) * P + h)) ∧ (∀ j ∈ shape P, cutoff κ n < j) ∧
      (∀ j ∈ shape (C (s : F) * P + h), cutoff κ n < j)
  · rw [ite_eq_left hc]
    by_cases hle : (2 : ℝ) ^ (shape P).card ≤ (κ⁻¹ ^ 12) ^ 8
    · have hnot := not_lt.mpr hle
      rw [ite_eq_right (drop_extra hnot), add_zero]
      by_cases hex : ∃ j ∈ shape P, (j : ℝ) < 61 / 200 * (n : ℝ)
      · rw [ite_eq_left (keep_condition hc hex), normPeel, ite_eq_left hle,
          ← mul_assoc, mul_div_cancel₀ _ hM.ne']
      · rw [ite_eq_right (drop_extra hex), mul_zero,
          peeled_eq_zero hn _ hex, zero_mul]
    · have hgt := lt_of_not_ge hle
      rw [ite_eq_left (keep_condition hc hgt)]
      simp only [normPeel, hle, ↓reduceIte, zero_mul, ite_self, mul_zero, zero_add]
  · rw [ite_eq_right hc, ite_eq_right (drop_condition hc), ite_eq_right (drop_condition hc),
      mul_zero, add_zero]

lemma weighted_split {κ : ℝ} {n : ℕ} (hκ : 0 < κ) (hn : 1 ≤ n) (s : Fˣ) (h : F[X]) :
    (n : ℝ) ^ 2 / (orderF F ^ n * TubeSieve.series h) *
      (∑ x : Fin n → F,
        let P := TubeSieve.enc n x
        let Q := C (s : F) * P + h
        if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
            (∀ j ∈ shape P, cutoff κ n < j) ∧ (∀ j ∈ shape Q, cutoff κ n < j)
        then peeled n (shape P) * side n (shape P) (shape Q) else 0) =
    (n : ℝ) ^ 2 / (orderF F ^ n * sing h) *
      (14 * (κ⁻¹ ^ 12) ^ 8 *
        (∑ P ∈ mon F n,
          let Q := C (s : F) * P + h
          if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
              (∀ j ∈ shape P, cutoff κ n < j) ∧ (∀ j ∈ shape Q, cutoff κ n < j) ∧
              (∃ j ∈ shape P, (j : ℝ) < 61 / 200 * (n : ℝ))
          then normPeel κ n (shape P) * side n (shape P) (shape Q) else 0) +
        tailSum κ n s h) := by
  rw [TubeSieve.series_eq h]
  refine congrArg ((n : ℝ) ^ 2 / (orderF F ^ n * sing h) * ·) ?_
  exact (TubeSieve.mon_sum n (fun P : F[X] =>
    let Q := C (s : F) * P + h
    if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
        (∀ j ∈ shape P, cutoff κ n < j) ∧ (∀ j ∈ shape Q, cutoff κ n < j)
    then peeled n (shape P) * side n (shape P) (shape Q) else 0)).trans
      (mon_split hκ hn s h)

end
end Below
