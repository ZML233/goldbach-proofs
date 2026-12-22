import Conjectures.Goldbach.DswStepCellSumFive.Checks
namespace FiveGrid
open Finset

theorem valid_aux (l n j : ℕ) (h : allOk l n = true) (hl : l ≤ j) (hr : j < l+n) :
    g j = -(G j : ℚ) / 10000000 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allOk,Bool.and_eq_true] at h
    by_cases hj : j = l+n
    · rw [hj]; exact of_decide_eq_true h.2
    exact ih h.1 (by omega)

theorem acc_sum (f : ℕ → ℕ) (l n : ℕ) : acc f l n = ∑ i ∈ Ico l (l+n), f i := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc,ih, ← Nat.add_assoc, sum_Ico_succ_top (by omega)]

def test (j i : ℕ) : Prop :=
  i ≤ 4*(j+1)-7200 ∧ 5*i+2*j ≤ 21600 ∧ 5*(i+1) ≥ 7200 + 3*j ∧
    (14*j+8*i ≤ 64800 ∨ j+6*i ≤ 21600)

lemma window {j i : ℕ} (hl : 2400 ≤ j) (hr : j < 3420) :
    (j ≤ i ∧ i < 3420 ∧ test j i) ↔
      (2540 ≤ j ∧ j < 2835 ∧ bot j ≤ i ∧ i < top j + 1) := by
  unfold test bot top
  omega

lemma total : ∑ j ∈ Ico 2540 2835, tally j = 20589130969095928023 := by
  have h0 := seg0
  rw [acc_sum, show 2540 + 20 = 2560 by rfl] at h0
  have h1 := seg1
  rw [acc_sum, show 2560 + 20 = 2580 by rfl] at h1
  have h2 := seg2
  rw [acc_sum, show 2580 + 20 = 2600 by rfl] at h2
  have h3 := seg3
  rw [acc_sum, show 2600 + 20 = 2620 by rfl] at h3
  have h4 := seg4
  rw [acc_sum, show 2620 + 20 = 2640 by rfl] at h4
  have h5 := seg5
  rw [acc_sum, show 2640 + 20 = 2660 by rfl] at h5
  have h6 := seg6
  rw [acc_sum, show 2660 + 20 = 2680 by rfl] at h6
  have h7 := seg7
  rw [acc_sum, show 2680 + 20 = 2700 by rfl] at h7
  have h8 := seg8
  rw [acc_sum, show 2700 + 20 = 2720 by rfl] at h8
  have h9 := seg9
  rw [acc_sum, show 2720 + 20 = 2740 by rfl] at h9
  have h10 := seg10
  rw [acc_sum, show 2740 + 20 = 2760 by rfl] at h10
  have h11 := seg11
  rw [acc_sum, show 2760 + 20 = 2780 by rfl] at h11
  have h12 := seg12
  rw [acc_sum, show 2780 + 20 = 2800 by rfl] at h12
  have h13 := seg13
  rw [acc_sum, show 2800 + 20 = 2820 by rfl] at h13
  have h14 := seg14
  rw [acc_sum, show 2820 + 15 = 2835 by rfl] at h14
  have e0 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2560 by decide) (show 2560 ≤ 2580 by decide)
  have e1 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2580 by decide) (show 2580 ≤ 2600 by decide)
  have e2 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2600 by decide) (show 2600 ≤ 2620 by decide)
  have e3 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2620 by decide) (show 2620 ≤ 2640 by decide)
  have e4 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2640 by decide) (show 2640 ≤ 2660 by decide)
  have e5 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2660 by decide) (show 2660 ≤ 2680 by decide)
  have e6 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2680 by decide) (show 2680 ≤ 2700 by decide)
  have e7 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2700 by decide) (show 2700 ≤ 2720 by decide)
  have e8 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2720 by decide) (show 2720 ≤ 2740 by decide)
  have e9 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2740 by decide) (show 2740 ≤ 2760 by decide)
  have e10 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2760 by decide) (show 2760 ≤ 2780 by decide)
  have e11 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2780 by decide) (show 2780 ≤ 2800 by decide)
  have e12 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2800 by decide) (show 2800 ≤ 2820 by decide)
  have e13 := sum_Ico_consecutive (f := tally) (show 2540 ≤ 2820 by decide) (show 2820 ≤ 2835 by decide)
  omega

end FiveGrid

