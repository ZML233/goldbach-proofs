import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

private lemma pow_sub_one_dvd_pow_mul_sub_one (m q : ℕ) :
    ((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣ ((Polynomial.X : Polynomial ℚ) ^ m) ^ q - 1 := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have h :
        ((Polynomial.X : Polynomial ℚ) ^ m) ^ (q + 1) - 1 =
          ((Polynomial.X : Polynomial ℚ) ^ m) ^ q * ((Polynomial.X : Polynomial ℚ) ^ m - 1) +
            (((Polynomial.X : Polynomial ℚ) ^ m) ^ q - 1) := by
      rw [pow_succ, mul_sub, mul_one, sub_add_sub_cancel]
    rw [h]
    exact dvd_add (dvd_mul_left _ _) ih

theorem Conjectures.Goldbach.Hpz40vFold : (by
  classical
  exact
    ∀ (L m : ℕ) (f : ℕ → ℚ), 0 < m →
      ((∀ r ∈ Finset.range m,
        (∑ i ∈ (Finset.range L).filter (fun i => i % m = r), f i) = 0) ↔
      ((Polynomial.X : Polynomial ℚ)^m - 1) ∣
        (∑ i ∈ Finset.range L, Polynomial.C (f i) * Polynomial.X^i))) := by
  intro L m f hm
  let P : Polynomial ℚ := ∑ i ∈ Finset.range L, Polynomial.C (f i) * Polynomial.X ^ i
  let c : ℕ → ℚ := fun r => ∑ i ∈ (Finset.range L).filter (fun i => i % m = r), f i
  let R : Polynomial ℚ := ∑ r ∈ Finset.range m, Polynomial.C (c r) * Polynomial.X ^ r
  have hR_eq : R = ∑ i ∈ Finset.range L, Polynomial.C (f i) * Polynomial.X ^ (i % m) := by
    change (∑ r ∈ Finset.range m,
      Polynomial.C (∑ i ∈ (Finset.range L).filter (fun i => i % m = r), f i) * Polynomial.X ^ r) = _
    have h1 :
        (∑ r ∈ Finset.range m,
          Polynomial.C (∑ i ∈ (Finset.range L).filter (fun i => i % m = r), f i) * Polynomial.X ^ r) =
        ∑ r ∈ Finset.range m,
          ∑ i ∈ (Finset.range L).filter (fun i => i % m = r), Polynomial.C (f i) * Polynomial.X ^ (i % m) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i % m = r := (Finset.mem_filter.mp hi).2
      rw [hir]
    rw [h1]
    exact Finset.sum_fiberwise_of_maps_to
      (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i hm))
      (fun i => Polynomial.C (f i) * Polynomial.X ^ (i % m))
  have hdvd_diff : ((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣ P - R := by
    rw [hR_eq]
    change ((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣
      (∑ i ∈ Finset.range L, Polynomial.C (f i) * Polynomial.X ^ i) -
        (∑ i ∈ Finset.range L, Polynomial.C (f i) * Polynomial.X ^ (i % m))
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    have hterm :
        Polynomial.C (f i) * (Polynomial.X : Polynomial ℚ) ^ i -
          Polynomial.C (f i) * (Polynomial.X : Polynomial ℚ) ^ (i % m) =
        (Polynomial.C (f i) * (Polynomial.X : Polynomial ℚ) ^ (i % m)) *
          (((Polynomial.X : Polynomial ℚ) ^ m) ^ (i / m) - 1) := by
      have hi : i % m + m * (i / m) = i := Nat.mod_add_div i m
      rw [mul_sub, mul_one, mul_assoc, ← pow_mul, ← pow_add, hi]
    rw [hterm]
    exact dvd_mul_of_dvd_right (pow_sub_one_dvd_pow_mul_sub_one m (i / m)) _
  constructor
  · intro hc
    have hR0 : R = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp [c, hc r hr]
    simpa [P, hR0] using hdvd_diff
  · intro hP
    have hdivR : ((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣ R := by
      have hsub : P - (P - R) = R := sub_sub_cancel P R
      rw [← hsub]
      exact dvd_sub hP hdvd_diff
    have hcoeff_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℚ) (n : ℕ),
        (∑ r ∈ s, g r).coeff n = ∑ r ∈ s, (g r).coeff n := by
      intro s g n
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
    have hR_coeff : ∀ n : ℕ, R.coeff n = if n < m then c n else 0 := by
      intro n
      change (∑ r ∈ Finset.range m, Polynomial.C (c r) * (Polynomial.X : Polynomial ℚ) ^ r).coeff n = _
      rw [hcoeff_sum]
      have h2 :
          (∑ r ∈ Finset.range m, (Polynomial.C (c r) * (Polynomial.X : Polynomial ℚ) ^ r).coeff n) =
          ∑ r ∈ Finset.range m, if n = r then c r else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs <;> simp
      rw [h2, Finset.sum_ite_eq]
      simp [Finset.mem_range]
    have hR0 : R = 0 := by
      by_contra hRne
      have hm_le_div : m ≤ ((Polynomial.X : Polynomial ℚ) ^ m - 1).natDegree := by
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have hm0 : m ≠ 0 := Nat.ne_of_gt hm
        simp [hm0]
      have hdiv_le_R : ((Polynomial.X : Polynomial ℚ) ^ m - 1).natDegree ≤ R.natDegree :=
        Polynomial.natDegree_le_of_dvd hdivR hRne
      have hm_le_R : m ≤ R.natDegree := le_trans hm_le_div hdiv_le_R
      have hlead_zero : R.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, hR_coeff R.natDegree]
        simp [not_lt.mpr hm_le_R]
      exact Polynomial.leadingCoeff_ne_zero.mpr hRne hlead_zero
    intro r hr
    have hcr := hR_coeff r
    rw [hR0, Polynomial.coeff_zero] at hcr
    have hrm : r < m := Finset.mem_range.mp hr
    simp [hrm] at hcr
    exact hcr.symm
