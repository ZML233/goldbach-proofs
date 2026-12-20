import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma window_diff {n : ℕ} (r : ℕ) (f : ZMod n → ℤ) (x : ZMod n) :
    (∑ j ∈ Finset.range r, f (x - (j : ZMod n))) -
      (∑ j ∈ Finset.range r, f ((x - 1) - (j : ZMod n))) =
    f x - f (x - (r : ZMod n)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsub : (x - 1) - (r : ZMod n) = x - ((r + 1 : ℕ) : ZMod n) := by
      push_cast
      ring
    rw [hsub]
    linarith [ih]

private lemma int_abs_overlap_eq (a b : ℤ) :
    |a - b| + 2 * (if a * b > 0 then min |a| |b| else 0) = |a| + |b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · split_ifs with h
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
      rcases le_total a b with hab | hba
      · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]; ring
    · have h0 : a = 0 ∨ b = 0 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · exact Or.inr rfl
          · exact absurd (mul_pos ha' hb') h
      rcases h0 with rfl | rfl <;> simp [abs_of_nonneg, ha, hb]
  · push_neg at hb
    have hmul : ¬ (a * b > 0) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha (le_of_lt hb))
    rw [if_neg hmul, abs_of_nonneg ha, abs_of_neg hb, abs_of_nonneg (by linarith)]
    ring
  · push_neg at ha
    have hmul : ¬ (a * b > 0) := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hb)
    rw [if_neg hmul, abs_of_neg ha, abs_of_nonneg hb, abs_of_nonpos (by linarith)]
    ring
  · push_neg at ha hb
    have hmul : a * b > 0 := mul_pos_of_neg_of_neg ha hb
    rw [if_pos hmul, abs_of_neg ha, abs_of_neg hb]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_right (by linarith)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_left (by linarith)]; ring

theorem Conjectures.Goldbach.Hpz58aCancel : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (r : ℕ) (f : ZMod n → ℤ) (q : ℤ),
      let S := fun x : ZMod n => (∑ j ∈ Finset.range r, f (x - (j : ZMod n))) - q
      let B := fun x : ZMod n =>
        if S x * S (x-1) > 0 then min |S x| |S (x-1)| else 0
      (∑ x : ZMod n, |f x - f (x - (r : ZMod n))|) +
        2 * (∑ x : ZMod n, B x) = 2 * ∑ x : ZMod n, |S x|) := by
  intro n _ r f q S B
  have hdiff : ∀ x : ZMod n, f x - f (x - (r : ZMod n)) = S x - S (x - 1) := by
    intro x
    dsimp only [S]
    have h := window_diff r f x
    linarith
  have hpoint : ∀ x : ZMod n, |f x - f (x - (r : ZMod n))| + 2 * B x = |S x| + |S (x - 1)| := by
    intro x
    rw [hdiff x]
    exact int_abs_overlap_eq (S x) (S (x - 1))
  have hsum :
      (∑ x : ZMod n, |f x - f (x - (r : ZMod n))|) + 2 * (∑ x : ZMod n, B x) =
        (∑ x : ZMod n, |S x|) + (∑ x : ZMod n, |S (x - 1)|) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => hpoint x)
  have hshift : (∑ x : ZMod n, |S (x - 1)|) = ∑ x : ZMod n, |S x| := by
    exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) (fun x => |S (x - 1)|) (fun y => |S y|)
      (fun _ => rfl)
  rw [hsum, hshift, two_mul]
