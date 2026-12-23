import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

private theorem zeroOutlierBound {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (b : ℝ) (hb : 0 ≤ b) :
    (max 0 (|∑ i ∈ s, x i| - (s.card : ℝ) * b)) ^ 4 ≤
      ((s.filter (fun i => b < |x i|)).card : ℝ) ^ 3 *
        ∑ i ∈ s.filter (fun i => b < |x i|), (x i) ^ 4 := by
  classical
  let H := s.filter (fun i => b < |x i|)
  let K := s.filter (fun i => ¬ b < |x i|)
  change (max 0 (|∑ i ∈ s, x i| - (s.card : ℝ) * b)) ^ 4 ≤
    (H.card : ℝ) ^ 3 * ∑ i ∈ H, (x i) ^ 4
  have hpart : (∑ i ∈ H, |x i|) + (∑ i ∈ K, |x i|) = ∑ i ∈ s, |x i| :=
    Finset.sum_filter_add_sum_filter_not s (fun i => b < |x i|) (fun i => |x i|)
  have hk : (∑ i ∈ K, |x i|) ≤ (s.card : ℝ) * b := calc
    _ ≤ ∑ i ∈ K, b := Finset.sum_le_sum fun i hi =>
      le_of_not_gt (Finset.mem_filter.mp hi).2
    _ = (K.card : ℝ) * b := by simp
    _ ≤ (s.card : ℝ) * b := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_filter_le s (fun i => ¬ b < |x i|)) hb
  have habs : |∑ i ∈ s, x i| ≤ ∑ i ∈ s, |x i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hmax : max 0 (|∑ i ∈ s, x i| - (s.card : ℝ) * b) ≤ ∑ i ∈ H, |x i| :=
    max_le (Finset.sum_nonneg fun i _ => abs_nonneg (x i)) (by linarith)
  have h₁ : (∑ i ∈ H, |x i|) ^ 2 ≤ (H.card : ℝ) * ∑ i ∈ H, (x i) ^ 2 := by
    simpa [sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq H (fun (_ : ι) => (1 : ℝ)) (fun i => |x i|))
  have h₂ : (∑ i ∈ H, (x i) ^ 2) ^ 2 ≤ (H.card : ℝ) * ∑ i ∈ H, (x i) ^ 4 := by
    convert Finset.sum_mul_sq_le_sq_mul_sq H (fun (_ : ι) => (1 : ℝ))
      (fun i => (x i) ^ 2) using 1 <;> simp [← pow_mul]
  calc
    _ ≤ (∑ i ∈ H, |x i|) ^ 4 := pow_le_pow_left₀ (le_max_left _ _) hmax 4
    _ = ((∑ i ∈ H, |x i|) ^ 2) ^ 2 := by ring
    _ ≤ ((H.card : ℝ) * ∑ i ∈ H, (x i) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (H.card : ℝ) ^ 2 * (∑ i ∈ H, (x i) ^ 2) ^ 2 := by ring
    _ ≤ (H.card : ℝ) ^ 2 * ((H.card : ℝ) * ∑ i ∈ H, (x i) ^ 4) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

theorem Conjectures.Goldbach.ExplorepEZeroCutOutliers : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let I := (Finset.range N).filter (fun m => 3*m > N ∧ 2*m < N ∧ m.Coprime N)
    let w := fun m : ℕ => (1 - (6*(m:ℝ)/(N:ℝ)-3)^2)^2
    let v := fun m : ℕ => if m.Prime then Real.log (m:ℝ) else 0
    let A := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)
    let B := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v (N-m) : ℝ) : ℂ) * χ (m : ZMod N)
    let X := fun χ : DirichletCharacter ℂ N => (A χ * star (B χ)).re
    let M := ∑ χ ∈ O, X χ
    let g := fun χ : DirichletCharacter ℂ N => sInf (insert (1:ℝ) {t : ℝ | ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0 ∧ t = |s.im| * Real.log (N:ℝ)})
    let L := fun t : ℝ => O.filter (fun χ => g χ ≤ t)
    let C := fun t : ℝ => ∑ χ ∈ L t, X χ
    ∀ (t b : ℝ), 0 ≤ b →
    let H := (L t).filter (fun χ => b < |X χ|)
    (max 0 (|C t| - ((L t).card:ℝ)*b))^4 ≤ (H.card:ℝ)^3 * ∑ χ ∈ H, (X χ)^4) := by
  classical
  intro N _ _ _ O I w v A B X M g L C t b hb H
  exact zeroOutlierBound (L t) X b hb
