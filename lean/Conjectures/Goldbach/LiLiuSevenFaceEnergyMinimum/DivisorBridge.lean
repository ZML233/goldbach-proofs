import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
For a weight supported on the squarefree, smooth, truncated columns of the
window-sieve question, the actual divisor row depends only on the small radical.
All sums and weights in this file are in the rational coefficient field.
-/

namespace GoldbachDivisorBridge

def Legal (n : ℕ) (w : ℕ →₀ ℚ) : Prop :=
  ∀ d ∈ w.support, d^2 ≤ n ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, r^3 ≤ n

def smallFactors (n m : ℕ) : Finset ℕ := m.primeFactors.filter (fun r => r^3 ≤ n)

def smallRad (n m : ℕ) : ℕ := ∏ r ∈ smallFactors n m, r

def columns (n rad : ℕ) : Finset ℕ := rad.divisors.filter (fun d => d^2 ≤ n)

def reducedRow (n rad : ℕ) (w : ℕ →₀ ℚ) : ℚ := ∑ d ∈ columns n rad, w d

theorem smallRad_dvd (n m : ℕ) : smallRad n m ∣ m :=
  dvd_trans
    (Finset.prod_dvd_prod_of_subset (smallFactors n m) m.primeFactors
      (fun r => r) (Finset.filter_subset _ _))
    (Nat.prod_primeFactors_dvd m)

theorem divisor_row {n m : ℕ} (hm : m ≠ 0) (w : ℕ →₀ ℚ) (hw : Legal n w) :
    ∑ d ∈ m.divisors, w d = reducedRow n (smallRad n m) w := by
  have hrad := smallRad_dvd n m
  have hne : smallRad n m ≠ 0 := by
    intro hz
    rw [hz] at hrad
    exact hm (by simpa using hrad)
  have incl : columns n (smallRad n m) ⊆ m.divisors :=
    (Finset.filter_subset _ _).trans (Nat.divisors_subset_of_dvd hm hrad)
  unfold reducedRow
  apply (Finset.sum_subset incl ?_).symm
  intro d hd hnot
  by_contra hpos
  have hw' := hw d (Finsupp.mem_support_iff.mpr hpos)
  have hsub : d.primeFactors ⊆ smallFactors n m := by
    intro r hr
    exact Finset.mem_filter.mpr
      ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hm hr, hw'.2.2 r hr⟩
  have hdvd := Finset.prod_dvd_prod_of_subset d.primeFactors (smallFactors n m) (fun r => r) hsub
  rw [Nat.prod_primeFactors_of_squarefree hw'.2.1] at hdvd
  exact hnot (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hne⟩, hw'.1⟩)

theorem row_of_rad {n m r : ℕ} (hm : m ≠ 0) (w : ℕ →₀ ℚ)
    (hw : Legal n w) (h : smallRad n m = r) :
    ∑ d ∈ m.divisors, w d = reducedRow n r w := by
  rw [divisor_row hm w hw, h]

/-- Comparison with an independently defined small-prime list or set. -/
theorem smallRad_eq_prod {n m : ℕ} (T : Finset ℕ) (hm : m ≠ 0)
    (hf : ∀ r, r ∈ T ↔ r.Prime ∧ r^3 ≤ n ∧ r ∣ m) :
    smallRad n m = ∏ r ∈ T, r := by
  have h : smallFactors n m = T := by
    ext r
    simp only [smallFactors, Finset.mem_filter, Nat.mem_primeFactors]
    rw [hf]
    tauto
  rw [smallRad, h]


/-- The full three-prime row on the original divisor sum for n=32768. -/
theorem triple32768 {m : ℕ} (hm : m ≠ 0) (w : ℕ →₀ ℚ) (hw : Legal 32768 w)
    (h1 : w 1 = 1) (hclass : smallRad 32768 m = 195) :
    ∑ d ∈ m.divisors, w d =
      1+w 3+w 5+w 13+w 15+w 39+w 65 := by
  rw [row_of_rad hm w hw hclass, reducedRow,
      show columns 32768 195 = {1, 3, 5, 13, 15, 39, 65} by decide]
  norm_num [Finset.sum_insert, h1]
  ring

/-- The full three-prime row on the original divisor sum for n=32772. -/
theorem triple32772 {m : ℕ} (hm : m ≠ 0) (w : ℕ →₀ ℚ) (hw : Legal 32772 w)
    (h1 : w 1 = 1) (hclass : smallRad 32772 m = 385) :
    ∑ d ∈ m.divisors, w d =
      1+w 5+w 7+w 11+w 35+w 55+w 77 := by
  rw [row_of_rad hm w hw hclass, reducedRow,
      show columns 32772 385 = {1, 5, 7, 11, 35, 55, 77} by decide]
  norm_num [Finset.sum_insert, h1]
  ring

end GoldbachDivisorBridge
