import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.ClassSumBridge
import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.FaceEnergy

/-!
For the two concrete even targets, a normalized legal weight has energy strictly
greater than two on actual central primes whose complement has a small factor.
The window and all row sums use the original rational coefficients.
-/

namespace GoldbachActualSieve

open GoldbachClassSum GoldbachWindowCounts GoldbachDivisorBridge GoldbachFaceEnergy

def nonemptyEnergy (n : ℕ) (w : ℕ →₀ ℚ) : ℚ :=
  ∑ p ∈ (window n).filter (fun p => p.Prime ∧ face n p ≠ []),
    (∑ d ∈ (n-p).divisors, w d)^2

private def supportedRow (n : ℕ) (w : ℕ →₀ ℚ) (p : ℕ) : ℚ :=
  if face n p ≠ [] then ∑ d ∈ (n-p).divisors, w d else 0

private theorem window_eq (n : ℕ) (w : ℕ →₀ ℚ) :
    windowEnergy n (supportedRow n w) = nonemptyEnergy n w := by
  rw [nonemptyEnergy, Finset.sum_filter, windowEnergy]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : p.Prime <;> by_cases ht : face n p = [] <;> simp [h, ht, supportedRow]

theorem actual_row {n p : ℕ} (hn : n = 32768 ∨ n = 32772)
    (hp : p ∈ window n) (w : ℕ →₀ ℚ) (hw : Legal n w) :
    ∑ d ∈ (n-p).divisors, w d = faceValue n w (face n p) := by
  have hp' := (Finset.mem_Ico.mp hp).2
  have hsub : n - p ≠ 0 := by
    rcases hn with rfl | rfl <;> norm_num at hp' <;> omega
  apply row_of_rad hsub w hw
  apply smallRad_eq_prod _ hsub
  intro r
  simpa only [List.mem_toFinset] using mem_face (p := p) (r := r) hn

private theorem row_matches {n : ℕ} (hn : n = 32768 ∨ n = 32772)
    (w : ℕ →₀ ℚ) (hw : Legal n w) {ts : Finset (List ℕ)} (hne : [] ∉ ts) :
    ∀ p ∈ window n, p.Prime → face n p ∈ ts →
      supportedRow n w p = faceValue n w (face n p) := by
  intro p hp _ ht
  have hface : face n p ≠ [] := fun he => hne (he ▸ ht)
  simpa [supportedRow, hface] using actual_row hn hp w hw

theorem first_gt_two (w : ℕ →₀ ℚ) (hw : Legal 32768 w) (h1 : w 1 = 1) :
    2 < nonemptyEnergy 32768 w := by
  have lower := first_class_lower (faceValue 32768 w) (supportedRow 32768 w)
    (row_matches (Or.inl rfl) w hw (by decide))
  rw [first_energy w hw, window_eq] at lower
  exact lt_of_lt_of_le
    (GoldbachSevenFaces.first_rational_gt_two w h1 (fun i hi => (hw i hi).1)) lower

theorem second_gt_two (w : ℕ →₀ ℚ) (hw : Legal 32772 w) (h1 : w 1 = 1) :
    2 < nonemptyEnergy 32772 w := by
  have lower := second_class_lower (faceValue 32772 w) (supportedRow 32772 w)
    (row_matches (Or.inr rfl) w hw (by decide))
  rw [second_energy w hw, window_eq] at lower
  exact lt_of_lt_of_le
    (GoldbachSevenFaces.second_rational_gt_two w h1 (fun i hi => (hw i hi).1)) lower

end GoldbachActualSieve
