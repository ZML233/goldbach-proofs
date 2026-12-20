import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz45aContrast : (by
  classical
  exact
    ∀ (I K : Finset ℕ) (x y w a e : ℕ → ℚ) (F : ℕ → ℕ → ℚ) (l h B : ℚ),
      let L := fun u v : ℕ → ℚ => ∑ i ∈ I, u i * v i
      let z := fun i => x i - y i
      let r := fun i => w i - ∑ k ∈ K, a k * F k i
      l ≤ h → (∑ i ∈ I, z i) = 0 → (∑ i ∈ I, |z i|) ≤ B →
      (∀ k ∈ K, |L (F k) z| ≤ e k) →
      (∀ i ∈ I, l ≤ r i ∧ r i ≤ h) →
      |max 0 (-(L w x)) - max 0 (-(L w y))| ≤
        (h-l)/2 * B + ∑ k ∈ K, |a k| * e k) := by
  classical
  intro I K x y w a e F l h B L z r hl hz hb he hr
  let c := (l+h)/2
  have dec : L w x - L w y =
      (∑ i ∈ I, (r i - c) * z i) + ∑ k ∈ K, a k * L (F k) z := by
    have swap : (∑ k ∈ K, a k * L (F k) z) =
        ∑ i ∈ I, (∑ k ∈ K, a k * F k i) * z i := by
      simp only [L, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [swap, ← Finset.sum_add_distrib, ← sub_zero (L w x - L w y),
      ← mul_zero c, ← hz, Finset.mul_sum]
    unfold L
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [r,z]
    ring
  have clip (u v : ℚ) : |max 0 (-u) - max 0 (-v)| ≤ |u-v| := by
    have a := le_abs_self (u-v)
    have b := neg_le_abs (u-v)
    apply abs_le.mpr
    rcases le_total 0 (-u) with hu|hu <;> rcases le_total 0 (-v) with hv|hv <;>
      (first | rw [max_eq_left hu] | rw [max_eq_right hu]) <;>
      (first | rw [max_eq_left hv] | rw [max_eq_right hv]) <;> constructor <;> linarith
  refine (clip _ _).trans ?_
  rw [dec]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (show 0 ≤ (h-l)/2 by linarith))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    obtain ⟨h1,h2⟩ := hr i hi
    dsimp [c]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
    intro k hk
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he k hk) (abs_nonneg _)
