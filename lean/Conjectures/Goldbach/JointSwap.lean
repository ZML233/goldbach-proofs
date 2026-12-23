import Mathlib

theorem Conjectures.Goldbach.JointSwap : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let W := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
    let A := fun S : Finset ℕ => ((S.filter Nat.Prime).card : ℝ)
    let B := fun S : Finset ℕ => ((S.filter (fun m => (N-m).Prime)).card : ℝ)
    let H := fun S : Finset ℕ => ((S.filter (fun m => m.Prime ∧ (N-m).Prime)).card : ℝ)
    let E := fun S : Finset ℕ => A S * B S / (S.card:ℝ)
    let L := fun S : Finset ℕ => if H S < E S then E S - H S + H S * Real.log (H S / E S) else 0
    let T := fun q r : ℕ => W.filter (fun m => m % q = r)
    let M := fun q : ℕ => ∑ r ∈ Finset.range q, E (T q r)
    let D := fun q : ℕ => ∑ r ∈ Finset.range q, L (T q r)
    ∀ S ⊆ W,
    let X := fun m : ℕ => if m.Prime then (1:ℝ) else 0
    let Y := fun m : ℕ => if (N-m).Prime then (1:ℝ) else 0
    (∑ i ∈ S, ∑ j ∈ S, (X i-X j)*(Y i-Y j)) = 2*((S.card:ℝ)*H S-A S*B S)) := by
  classical
  intro N hN hEven
  dsimp only
  intro S hS
  let f : ℕ → ℝ := fun m => if m.Prime then (1 : ℝ) else 0
  let g : ℕ → ℝ := fun m => if (N - m).Prime then (1 : ℝ) else 0
  have hsumX : (∑ i ∈ S, f i) = ((S.filter Nat.Prime).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  have hsumY : (∑ i ∈ S, g i) = ((S.filter (fun m => (N - m).Prime)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  have hsumXY : (∑ i ∈ S, f i * g i) =
      ((S.filter (fun m => m.Prime ∧ (N - m).Prime)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f, g]
    by_cases h1 : i.Prime <;> by_cases h2 : (N - i).Prime <;> simp [h1, h2]
  have hmain : (∑ i ∈ S, ∑ j ∈ S, (f i - f j) * (g i - g j)) =
      2 * ((S.card : ℝ) * (∑ i ∈ S, f i * g i) -
        (∑ i ∈ S, f i) * (∑ i ∈ S, g i)) := by
    have hstep : (∑ i ∈ S, ∑ j ∈ S, (f i - f j) * (g i - g j)) =
        ∑ i ∈ S, ∑ j ∈ S, (f i * g i + f j * g j - f i * g j - f j * g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hstep]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ S, ∑ j ∈ S, f i * g i) = (S.card : ℝ) * (∑ i ∈ S, f i * g i) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.mul_sum]
    have h2 : (∑ i ∈ S, ∑ j ∈ S, f j * g j) = (S.card : ℝ) * (∑ j ∈ S, f j * g j) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ i ∈ S, ∑ j ∈ S, f i * g j) = (∑ i ∈ S, f i) * (∑ j ∈ S, g j) :=
      (Finset.sum_mul_sum S S f g).symm
    have h4 : (∑ i ∈ S, ∑ j ∈ S, f j * g i) = (∑ j ∈ S, f j) * (∑ i ∈ S, g i) := by
      rw [Finset.sum_comm]
      exact (Finset.sum_mul_sum S S f g).symm
    rw [h1, h2, h3, h4]
    ring
  rw [← hsumXY, ← hsumX, ← hsumY]
  exact hmain
