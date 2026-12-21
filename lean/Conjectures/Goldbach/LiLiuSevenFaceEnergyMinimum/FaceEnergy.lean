import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.DivisorBridge
import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.SevenFaces

namespace GoldbachFaceEnergy

open GoldbachDivisorBridge GoldbachSevenFaces

def faceValue (n : ℕ) (w : ℕ →₀ ℚ) (t : List ℕ) : ℚ :=
  reducedRow n (∏ r ∈ t.toFinset, r) w

theorem first_energy (w : ℕ →₀ ℚ) (hw : Legal 32768 w) :
    224 * (faceValue 32768 w [3])^2 +
    76 * (faceValue 32768 w [5])^2 +
    16 * (faceValue 32768 w [13])^2 +
    68 * (faceValue 32768 w [3, 5])^2 +
    26 * (faceValue 32768 w [3, 13])^2 +
    14 * (faceValue 32768 w [5, 13])^2 +
    4 * (faceValue 32768 w [3, 5, 13])^2 =
      rationalEnergy w 3 5 13 224 76 16 68 26 14 4 := by
  have r3 : faceValue 32768 w [3] = w 1 + w 3 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([3] : List ℕ).toFinset, r) = 3 by decide,
        show columns 32768 3 = {1, 3} by decide]
    norm_num [Finset.sum_insert]
  have r5 : faceValue 32768 w [5] = w 1 + w 5 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([5] : List ℕ).toFinset, r) = 5 by decide,
        show columns 32768 5 = {1, 5} by decide]
    norm_num [Finset.sum_insert]
  have r13 : faceValue 32768 w [13] = w 1 + w 13 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([13] : List ℕ).toFinset, r) = 13 by decide,
        show columns 32768 13 = {1, 13} by decide]
    norm_num [Finset.sum_insert]
  have r15 : faceValue 32768 w [3, 5] = w 1 + w 3 + w 5 + w 15 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([3, 5] : List ℕ).toFinset, r) = 15 by decide,
        show columns 32768 15 = {1, 3, 5, 15} by decide]
    norm_num [Finset.sum_insert]
    ring
  have r39 : faceValue 32768 w [3, 13] = w 1 + w 3 + w 13 + w 39 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([3, 13] : List ℕ).toFinset, r) = 39 by decide,
        show columns 32768 39 = {1, 3, 13, 39} by decide]
    norm_num [Finset.sum_insert]
    ring
  have r65 : faceValue 32768 w [5, 13] = w 1 + w 5 + w 13 + w 65 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([5, 13] : List ℕ).toFinset, r) = 65 by decide,
        show columns 32768 65 = {1, 5, 13, 65} by decide]
    norm_num [Finset.sum_insert]
    ring
  have r195 : faceValue 32768 w [3, 5, 13] = w 1 + w 3 + w 5 + w 13 + w 15 + w 39 + w 65 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([3, 5, 13] : List ℕ).toFinset, r) = 195 by decide,
        show columns 32768 195 = {1, 3, 5, 13, 15, 39, 65} by decide]
    norm_num [Finset.sum_insert]
    ring
  have hz : w 195 = 0 := by
    by_contra hn
    have h := (hw 195 (Finsupp.mem_support_iff.mpr hn)).1
    norm_num at h
  rw [r3, r5, r13, r15, r39, r65, r195]
  norm_num [rationalEnergy, hz]

theorem second_energy (w : ℕ →₀ ℚ) (hw : Legal 32772 w) :
    154 * (faceValue 32772 w [5])^2 +
    82 * (faceValue 32772 w [7])^2 +
    52 * (faceValue 32772 w [11])^2 +
    33 * (faceValue 32772 w [5, 7])^2 +
    20 * (faceValue 32772 w [5, 11])^2 +
    10 * (faceValue 32772 w [7, 11])^2 +
    4 * (faceValue 32772 w [5, 7, 11])^2 =
      rationalEnergy w 5 7 11 154 82 52 33 20 10 4 := by
  have r5 : faceValue 32772 w [5] = w 1 + w 5 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([5] : List ℕ).toFinset, r) = 5 by decide,
        show columns 32772 5 = {1, 5} by decide]
    norm_num [Finset.sum_insert]
  have r7 : faceValue 32772 w [7] = w 1 + w 7 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([7] : List ℕ).toFinset, r) = 7 by decide,
        show columns 32772 7 = {1, 7} by decide]
    norm_num [Finset.sum_insert]
  have r11 : faceValue 32772 w [11] = w 1 + w 11 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([11] : List ℕ).toFinset, r) = 11 by decide,
        show columns 32772 11 = {1, 11} by decide]
    norm_num [Finset.sum_insert]
  have r35 : faceValue 32772 w [5, 7] = w 1 + w 5 + w 7 + w 35 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([5, 7] : List ℕ).toFinset, r) = 35 by decide,
        show columns 32772 35 = {1, 5, 7, 35} by decide]
    norm_num [Finset.sum_insert]
    ring
  have r55 : faceValue 32772 w [5, 11] = w 1 + w 5 + w 11 + w 55 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([5, 11] : List ℕ).toFinset, r) = 55 by decide,
        show columns 32772 55 = {1, 5, 11, 55} by decide]
    norm_num [Finset.sum_insert]
    ring
  have r77 : faceValue 32772 w [7, 11] = w 1 + w 7 + w 11 + w 77 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([7, 11] : List ℕ).toFinset, r) = 77 by decide,
        show columns 32772 77 = {1, 7, 11, 77} by decide]
    norm_num [Finset.sum_insert]
    ring
  have r385 : faceValue 32772 w [5, 7, 11] = w 1 + w 5 + w 7 + w 11 + w 35 + w 55 + w 77 := by
    unfold faceValue reducedRow
    rw [show (∏ r ∈ ([5, 7, 11] : List ℕ).toFinset, r) = 385 by decide,
        show columns 32772 385 = {1, 5, 7, 11, 35, 55, 77} by decide]
    norm_num [Finset.sum_insert]
    ring
  have hz : w 385 = 0 := by
    by_contra hn
    have h := (hw 385 (Finsupp.mem_support_iff.mpr hn)).1
    norm_num at h
  rw [r5, r7, r11, r35, r55, r77, r385]
  norm_num [rationalEnergy, hz]

end GoldbachFaceEnergy
