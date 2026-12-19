import QuarterSupport15
namespace QuarterFifth.Dyadic11
open Finset Mass12
open scoped Classical
noncomputable section

/-- Four-factor crossings on the same least-prime strip. -/
def even15 (N n : ℕ) : ℝ :=
  if gate N n.minFac ∧ N ≤ 4*n ∧ 4*n ≤ 3*N then
    ((parent15 N n).filter fun Q => cutoff14 N < n.minFac * prodPair Q ∧
        ∀ a ∈ Q, a.Coprime N).card
  else 0

def kept15 (N : ℕ) (E : ℕ → ℝ) (n : ℕ) := max (odd15 N n - E n) 0
def matched15 (N : ℕ) (E : ℕ → ℝ) (n : ℕ) := min (odd15 N n) (E n)
def isolated15 (N n : ℕ) := if (small15 N n).card ≤ 4 then odd15 N n else 0

def actual15 (N : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ Icc 1 N with (N-n).Prime, f n * Real.log (N-n : ℕ)

theorem signed15 (N : ℕ) (E : ℕ → ℝ) (M₃ M₄ : ℝ) :
    (logPrime14 N - M₃) - (actual15 N E - M₄) =
      actual15 N (kept15 N E) - actual15 N (fun n => max (E n - odd15 N n) 0)
        - M₃ + M₄ := by
  have he : logPrime14 N - actual15 N E =
      actual15 N (kept15 N E) - actual15 N (fun n => max (E n - odd15 N n) 0) := by
    unfold actual15 logPrime14
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    rw [← sub_mul, ← sub_mul]
    unfold kept15 odd15
    congr 1
    dsimp only
    rcases le_total (canonical12 N (cutoff14 N) n) (E n) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      ring
  linarith only [he]

theorem split15 (N : ℕ) (E : ℕ → ℝ) :
    total N (kept15 N E) + total N (matched15 N E) = total N (odd15 N) := by
  unfold total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  unfold kept15 matched15
  rcases le_total (odd15 N n) (E n) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left h,zero_add]
  · rw [max_eq_left (sub_nonneg.mpr h),min_eq_right h,sub_add_cancel]

theorem retained15 (N : ℕ) (E : ℕ → ℝ)
    (he : ∀ n, parent15 N n = ∅ → E n = 0) :
    total N (isolated15 N) ≤ total N (kept15 N E) := by
  apply sum_le_sum
  intro n _
  unfold isolated15 kept15
  split
  next hc =>
    by_cases ho : odd15 N n = 0
    · rw [ho]; exact le_max_right _ _
    rw [he n (noFour15 hc ho),sub_zero]
    exact le_max_left _ _
  next => exact le_max_right _ _

theorem evenRetained15 (N : ℕ) :
    total N (isolated15 N) ≤ total N (kept15 N (even15 N)) :=
  retained15 N _ (fun n hn => by simp [even15, hn])

theorem priceFloor15 {b M₃ M₄ Tiso Tkeep : ℝ} (hb : 0 < b)
    (hm : 0.03069*b ≤ M₃) (h4 : 0 ≤ M₄) (hi : 0.587*M₃ ≤ Tiso)
    (hk : Tiso ≤ Tkeep) :
    0.04146*b < 4.005*Tkeep - M₃ + M₄ := by
  linarith

theorem creditNeeded15 {b M₃ M₄ Tiso Tkeep credit : ℝ} (hb : 0 < b)
    (hm : 0.03069*b ≤ M₃) (h4 : 0 ≤ M₄) (hi : 0.587*M₃ ≤ Tiso)
    (hk : Tiso ≤ Tkeep)
    (budget : 4.005*Tkeep - M₃ + M₄ - credit ≤ 0.01203679*b) :
    0.02942321*b < credit := by
  linarith only [priceFloor15 hb hm h4 hi hk,budget]

end
end QuarterFifth.Dyadic11
