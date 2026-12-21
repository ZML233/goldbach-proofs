import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs

namespace Hat
open Finset EightSecondProof
open scoped Classical
noncomputable section

def gate {m : ℕ} (d alpha : Fin m → ℝ) (n : ℕ) (X : Multiset ℕ) (r : Fin m) : ℝ :=
  if ∀ x ∈ X, d r ≤ (x : ℝ) / n then alpha r else 0

def PX (i a : ℕ) (cutX : ℝ) (n : ℕ) (X : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels X),
    if (∀ x ∈ S, cutX ≤ (x.1.1 : ℝ) / n) ∧ mass n X S ∈ box i then
      hat i a (mass n X S) else 0

def signed (i j a b : ℕ) (cutX cutY gap : ℝ) {m : ℕ} (height d alpha : Fin m → ℝ)
    (n : ℕ) (X Y : Multiset ℕ) : ℝ :=
  plain i a cutX n X * ∑ U : Finset ↥(mLabels Y),
    if (∀ x ∈ U, cutY ≤ (x.1.1 : ℝ) / n) ∧ mass n Y U ∈ box j then
      hat j b (mass n Y U) * (-1 : ℝ)^Uᶜ.card *
        (∑ r : Fin m, gate d alpha n X r * P (height r) gap n Y U)^2
    else 0

def major (i j a b : ℕ) (cutX cutY gap : ℝ) {m : ℕ} (height d alpha : Fin m → ℝ)
    (n : ℕ) (X Y : Multiset ℕ) : ℝ :=
  PX i a cutX n X * ∑ U : Finset ↥(mLabels Y),
    if (∀ x ∈ U, cutY ≤ (x.1.1 : ℝ) / n) ∧ mass n Y U ∈ box j then
      hat j b (mass n Y U) * (∑ r : Fin m, gate d alpha n X r * P (height r) gap n Y U)^2
    else 0

lemma signed_bound (i j a b : ℕ) (cutX cutY gap : ℝ) {m : ℕ} (height d alpha : Fin m → ℝ)
    (n : ℕ) (X Y : Multiset ℕ) :
    |signed i j a b cutX cutY gap height d alpha n X Y| ≤
      major i j a b cutX cutY gap height d alpha n X Y := by
  have hx : |plain i a cutX n X| ≤ PX i a cutX n X := by
    unfold plain PX
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
    split
    next hs =>
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (hat_nonneg i a hs.2)]
    next => norm_num
  rw [signed, major, abs_mul]
  refine mul_le_mul hx ?_ (abs_nonneg _) ((abs_nonneg _).trans hx)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U _ => ?_)
  split
  next hu =>
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (hat_nonneg j b hu.2), abs_of_nonneg (sq_nonneg _)]
  next => norm_num

private lemma gate_pair {m : ℕ} (d : Fin m → ℝ) (n : ℕ) (X : Multiset ℕ) (r s : Fin m) :
    (∀ x ∈ X, max (d r) (d s) ≤ (x : ℝ) / n) ↔
      (∀ x ∈ X, d r ≤ (x : ℝ) / n) ∧ (∀ x ∈ X, d s ≤ (x : ℝ) / n) := by
  constructor
  · intro h
    exact ⟨fun x hx => (max_le_iff.mp (h x hx)).1, fun x hx => (max_le_iff.mp (h x hx)).2⟩
  · rintro ⟨hr, hs⟩ x hx
    exact max_le (hr x hx) (hs x hx)

private lemma reorder {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (G : α → β → γ → ℝ) :
    (∑ x, ∑ y, ∑ z, G x y z) = ∑ z, ∑ x, ∑ y, G x y z := by
  calc
    _ = ∑ x, ∑ z, ∑ y, G x y z := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

lemma signed_eq (i j a b : ℕ) (cutX cutY gap : ℝ) {m : ℕ} (height d alpha : Fin m → ℝ)
    (n : ℕ) (X Y : Multiset ℕ) :
    signed i j a b cutX cutY gap height d alpha n X Y =
      ∑ r : Fin m, ∑ s : Fin m, (alpha r * alpha s) *
        ((if ∀ x ∈ X, max (d r) (d s) ≤ (x : ℝ) / n then plain i a cutX n X else 0) *
          piece j b cutY (height r) (height s) gap n Y) := by
  unfold signed piece
  simp only [Finset.mul_sum]
  rw [reorder]
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : (∀ x ∈ U, cutY ≤ (x.1.1 : ℝ) / n) ∧ mass n Y U ∈ box j
  · rw [ite_eq_left hu, pow_two, Finset.sum_mul_sum]
    simp only [ite_eq_left hu, Finset.mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    simp only [gate_pair d n X r s, gate]
    by_cases hr : ∀ x ∈ X, d r ≤ (x : ℝ) / n
    · by_cases hs : ∀ x ∈ X, d s ≤ (x : ℝ) / n
      · rw [ite_eq_left hr, ite_eq_left hs, ite_eq_left (And.intro hr hs)]
        ring
      · have hno : ¬ ((∀ x ∈ X, d r ≤ (x : ℝ) / n) ∧ (∀ x ∈ X, d s ≤ (x : ℝ) / n)) :=
          fun h => hs h.2
        rw [ite_eq_right hs, ite_eq_right hno]
        simp only [zero_mul, mul_zero]
    · have hno : ¬ ((∀ x ∈ X, d r ≤ (x : ℝ) / n) ∧ (∀ x ∈ X, d s ≤ (x : ℝ) / n)) :=
        fun h => hr h.1
      rw [ite_eq_right hr, ite_eq_right hno]
      simp only [zero_mul, mul_zero]
  · simp only [ite_eq_right hu, mul_zero, sum_const_zero]

end
end Hat
