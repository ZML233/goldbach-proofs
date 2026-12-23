import Mathlib

theorem Conjectures.Goldbach.ExplorepDOctantGram : (by
  classical
  exact ∀ N : ℕ, Even N → 24 ≤ N →
    let P := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
    let R := fun m : ℕ => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
    let X := R 5
    let Y := R 7
    let Z := R 11
    let T := fun x y z : ℕ => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
    let B := fun (f : ℕ → ℕ → ℕ → ℤ) (x y z a b c : ℕ) =>
      f x y z * f a y z * f x b z * f x y c * f a b z * f a y c * f x b c * f a b c
    let L := fun (f : ℕ → ℕ → ℕ → ℤ) => ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, B f x y z a b c
    let t := fun x y z : ℕ => (T x y z : ℤ)
    L t = ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, (∑ z ∈ Z, t x y z * t a y z * t x b z * t a b z)^2) := by
  classical
  intro N _ _ P R X Y Z T B L t
  have reorder (x : ℕ) :
      (∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, B t x y z a b c) =
      ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z, B t x y z a b c := by
    calc
      _ = ∑ y ∈ Y, ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, B t x y z a b c :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ a ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, B t x y z a b c :=
        Finset.sum_comm
      _ = _ :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  dsimp only [L]
  calc
    _ = ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z, B t x y z a b c :=
      Finset.sum_congr rfl fun x _ => reorder x
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [B]
      ring
