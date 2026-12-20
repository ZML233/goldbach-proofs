import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

namespace QuarterFifth.Transfer16
open Finset
noncomputable section

def clipped (k : ℕ) (w : ℝ) := w - if 3 ≤ k then max 0 w else 0

theorem high {k : ℕ} (hk : 3 ≤ k) (w : ℝ) : clipped k w ≤ 0 := by
  rw [clipped, if_pos hk]
  exact sub_nonpos.mpr (le_max_right _ _)

variable (I : Finset ℕ) (C : ℕ → Prop) [DecidablePred C] (k : ℕ → ℕ) (w : ℕ → ℝ)

def bill (i : ℕ) := if C i then (0 : ℝ) else max 0 (clipped (k i) (w i))
def gain (i : ℕ) := (if C i then (1 : ℝ) else 0) -
  clipped (k i) (w i) + bill C k w i

theorem transfer :
    ((I.filter C).card : ℝ) =
    (∑ i ∈ I, clipped (k i) (w i)) + (∑ i ∈ I, gain C k w i) -
      ∑ i ∈ I, bill C k w i := by
  rw [← sum_add_distrib, ← sum_sub_distrib]
  simp only [gain, add_sub_cancel, ← add_assoc, add_sub_cancel_right,
    add_sub_cancel_left]
  simp [← sum_filter]

theorem outsideHigh (i : ℕ) (hk : 3 ≤ k i) : bill C k w i = 0 := by
  simp [bill, max_eq_left (high hk (w i))]

theorem gainLower (i : ℕ) (hw : k i < 3 → w i ≤ 1) :
    (if C i ∧ 3 ≤ k i then (1 : ℝ) else 0) ≤ gain C k w i := by
  unfold gain bill
  by_cases hc : C i
  · by_cases h : 3 ≤ k i
    · simp only [hc,h,and_self,if_true]
      linarith [high h (w i)]
    · simp [hc,h,clipped,hw (by omega)]
  · simp only [hc, false_and, if_false]
    linarith [le_max_right (0:ℝ) (clipped (k i) (w i))]

theorem threshold {T W G B mass η : ℝ}
    (hid : mass = W + G - B)
    (hl : (2.516771-η)*T ≤ W)
    (hg : (0.083229+η)*T ≤ G-B) : 2.60*T ≤ mass := by
  linarith

theorem halfGap {T W G B mass η : ℝ}
    (hid : mass = W + G - B)
    (hl : (2.516771-η)*T ≤ W)
    (hb : B ≤ W/2)
    (hg : (1.3416145+η/2)*T ≤ G) : 2.60*T ≤ mass := by
  linarith

end
end QuarterFifth.Transfer16
