import Mathlib

/-!
# Coefficient cancellation in the bilateral identity for A380681–A380686

The two summands are the expanded coefficients of `q^k y^j` in Section 1
of the prime integrality note. Each coefficient sum uses a finite interval
that contains every contributing index.
-/

open scoped BigOperators

namespace A380681.SeriesCancellation

/-- The contribution of the term indexed by `n ≥ 0` to `q^k y^j`. -/
def nonnegativeTerm (j k n : ℕ) : ℤ :=
  if j ≤ n ∧ n * (n - j + 1) = k then
    (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ)
  else 0

/-- The contribution of the term indexed by `-m`, with `m ≥ 1`, to `q^k y^j`. -/
def negativeTerm (j k m : ℕ) : ℤ :=
  if 1 ≤ m ∧ m * (m + j - 1) = k then
    (-1 : ℤ) ^ m * ((m + j - 1).choose j : ℤ)
  else 0

/-- The exponent of a contributing nonnegative index is at least that index. -/
theorem nonnegative_index_le {j k n : ℕ} (hdegree : n * (n - j + 1) = k) : n ≤ k := by
  rw [← hdegree]
  exact Nat.le_mul_of_pos_right n (Nat.zero_lt_succ (n - j))

/-- The exponent of a contributing negative index is at least `m - 1`. -/
theorem negative_index_le {j k m : ℕ} (hm : 1 ≤ m)
    (hdegree : m * (m + j - 1) = k) : m ≤ k + 1 := by
  have hbound : m + j - 1 ≤ k := by
    rw [← hdegree, Nat.mul_comm m (m + j - 1)]
    exact Nat.le_mul_of_pos_right (m + j - 1) hm
  omega

/-- All nonnegative indices outside `0, …, k` contribute zero. -/
theorem nonnegativeTerm_eq_zero_of_notMem {j k n : ℕ} (hn : n ∉ Finset.range (k + 1)) :
    nonnegativeTerm j k n = 0 := by
  unfold nonnegativeTerm
  apply if_neg
  intro h
  exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (nonnegative_index_le h.2)))

/-- All indices outside `1, …, k + 1` contribute zero on the negative side. -/
theorem negativeTerm_eq_zero_of_notMem {j k m : ℕ} (hm : m ∉ Finset.Icc 1 (k + 1)) :
    negativeTerm j k m = 0 := by
  unfold negativeTerm
  apply if_neg
  intro h
  exact hm (Finset.mem_Icc.mpr ⟨h.1, negative_index_le h.1 h.2⟩)

/-- The full nonnegative contribution to `q^k y^j`. -/
def nonnegativeCoeff (j k : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (k + 1), nonnegativeTerm j k n

/-- The full negative contribution to `q^k y^j`. -/
def negativeCoeff (j k : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 (k + 1), negativeTerm j k m

/-- Under `n = m + j - 1`, the degrees and binomials agree and the signs cancel. -/
theorem paired_terms_add_eq_zero (j k m : ℕ) (hm : 1 ≤ m) :
    nonnegativeTerm j k (m + j - 1) + negativeTerm j k m = 0 := by
  have hj : j ≤ m + j - 1 := by omega
  have hdiff : m + j - 1 - j = m - 1 := by omega
  have hsucc : m - 1 + 1 = m := by omega
  have hsign : (-1 : ℤ) ^ m = -((-1 : ℤ) ^ (m - 1)) := calc
    (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m - 1 + 1) :=
      congrArg (fun exponent : ℕ => (-1 : ℤ) ^ exponent) hsucc.symm
    _ = _ := by rw [pow_succ, mul_neg_one]
  unfold nonnegativeTerm negativeTerm
  rw [hdiff, hsucc, Nat.mul_comm (m + j - 1) m]
  by_cases hdegree : m * (m + j - 1) = k
  · simp [hj, hm, hdegree, hsign]
  · simp [hdegree]

/-- Pad the nonnegative sum with zeros, then shift its lower index to `j`. -/
theorem nonnegativeCoeff_eq_shifted_sum (j k : ℕ) :
    nonnegativeCoeff j k = ∑ d ∈ Finset.range (k + 1), nonnegativeTerm j k (j + d) := by
  have hbelow : (∑ n ∈ Finset.range j, nonnegativeTerm j k n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hj : ¬ j ≤ n := Nat.not_le_of_lt (Finset.mem_range.mp hn)
    simp [nonnegativeTerm, hj]
  unfold nonnegativeCoeff
  calc
    (∑ n ∈ Finset.range (k + 1), nonnegativeTerm j k n) =
        ∑ n ∈ Finset.range (j + (k + 1)), nonnegativeTerm j k n := by
      apply Finset.sum_subset
      · intro n hn
        simp only [Finset.mem_range] at hn ⊢
        omega
      · intro n _ hn
        exact nonnegativeTerm_eq_zero_of_notMem hn
    _ = ∑ d ∈ Finset.range (k + 1), nonnegativeTerm j k (j + d) := by
      rw [Finset.sum_range_add (nonnegativeTerm j k) j (k + 1), hbelow, zero_add]

/-- The negative indices `1, …, k + 1` are `1 + d` for `d = 0, …, k`. -/
theorem negativeCoeff_eq_shifted_sum (j k : ℕ) :
    negativeCoeff j k = ∑ d ∈ Finset.range (k + 1), negativeTerm j k (1 + d) := by
  unfold negativeCoeff
  rw [← Finset.Ico_add_one_right_eq_Icc]
  simpa only [Nat.add_sub_cancel] using
    (Finset.sum_Ico_eq_sum_range (negativeTerm j k) 1 (k + 1 + 1))

/-- The two coefficient contributions cancel for all `j` and `k`. -/
theorem coefficients_add_eq_zero (j k : ℕ) : nonnegativeCoeff j k + negativeCoeff j k = 0 := by
  rw [nonnegativeCoeff_eq_shifted_sum, negativeCoeff_eq_shifted_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro d _
  have hindex : 1 + d + j - 1 = j + d := by omega
  have hd : 1 ≤ 1 + d := by omega
  simpa only [hindex] using paired_terms_add_eq_zero j k (1 + d) hd

/-- The nonnegative contribution is the additive inverse of the negative contribution. -/
theorem coefficients_opposite (j k : ℕ) : nonnegativeCoeff j k = -negativeCoeff j k :=
  eq_neg_of_add_eq_zero_left (coefficients_add_eq_zero j k)

/-- At `q^0 y^0`, the two surviving terms come from `n = 0` and `m = 1`. -/
theorem coefficients_at_origin : nonnegativeCoeff 0 0 = 1 ∧ negativeCoeff 0 0 = -1 := by
  constructor
  · simp [nonnegativeCoeff, nonnegativeTerm, Finset.sum_range_one]
  · simp [negativeCoeff_eq_shifted_sum, negativeTerm, Finset.sum_range_one]

end A380681.SeriesCancellation
