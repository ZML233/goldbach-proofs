import Mathlib

theorem Conjectures.Goldbach.ExplorepDOctantSignBound : (by
  classical
  exact ∀ N : ℕ, Even N → 24 ≤ N →
    let P := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
    let R := fun m : ℕ => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
    let X := R 5
    let Y := R 7
    let Z := R 11
    let T := fun x y z : ℕ => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
    let M := X.card * Y.card * Z.card
    let S := fun x y z : ℕ => if T x y z = 0 then (-1 : ℤ) else 1
    let B := fun (f : ℕ → ℕ → ℕ → ℤ) (x y z a b c : ℕ) =>
      f x y z * f a y z * f x b z * f x y c * f a b z * f a y c * f x b c * f a b c
    let K := fun (f : ℕ → ℕ → ℕ → ℤ) => ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, if B f x y z a b c < 0 then (1 : ℕ) else 0
    2 * K S ≤ M^2) := by
  classical
  intro N _ _ P R X Y Z T M S B K
  have gram (f : ℕ → ℕ → ℕ → ℤ) :
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, B f x y z a b c) =
      ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, (∑ z ∈ Z, f x y z * f a y z * f x b z * f a b z)^2 := by
    have reorder (x : ℕ) :
        (∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, B f x y z a b c) =
        ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z, B f x y z a b c := by
      calc
        _ = ∑ y ∈ Y, ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, B f x y z a b c :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = ∑ a ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, B f x y z a b c :=
          Finset.sum_comm
        _ = _ :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    calc
      _ = ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z, B f x y z a b c :=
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
  have hsign (x y z : ℕ) : (S x y z)^2 = 1 := by
    unfold S
    split <;> norm_num
  have term (x y z a b c : ℕ) :
      (2 : ℤ) * ((if B S x y z a b c < 0 then (1 : ℕ) else 0) : ℤ) =
        1-B S x y z a b c := by
    have h : (B S x y z a b c)^2=1 := by
      dsimp only [B]
      simp only [mul_pow, hsign, mul_one]
    rcases sq_eq_one_iff.mp h with h | h <;> rw [h] <;> norm_num
  have hzero : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, B S x y z a b c := by
    rw [gram S]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have count :
      2*(K S:ℤ) = (M:ℤ)^2 -
        ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, B S x y z a b c := by
    calc
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
          (2:ℤ) * ((if B S x y z a b c < 0 then (1:ℕ) else 0):ℤ) := by
        dsimp only [K]
        simp only [Nat.cast_sum, Nat.cast_ite, Finset.mul_sum, Nat.cast_zero]
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
          ((1:ℤ) - B S x y z a b c) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => term x y z a b c
      _ = _ := by
        dsimp only [M]
        simp only [Nat.cast_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring
  have hbound : (2:ℤ)*(K S:ℤ) ≤ (M:ℤ)^2 := by
    rw [count]
    exact sub_le_self _ hzero
  exact_mod_cast hbound
