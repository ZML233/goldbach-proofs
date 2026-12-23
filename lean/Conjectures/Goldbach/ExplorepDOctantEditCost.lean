import Mathlib

private theorem epPairL (A : Finset ℕ) (F : ℕ → ℕ) :
    (∑ x ∈ A, ∑ _y ∈ A, F x) = A.card * ∑ x ∈ A, F x := by
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.mul_sum]

private theorem epPairR (A : Finset ℕ) (F : ℕ → ℕ) :
    (∑ _x ∈ A, ∑ y ∈ A, F y) = A.card * ∑ x ∈ A, F x := by
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

private theorem epShuffle (X Y Z : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, F x y z a b c) =
    ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z, F x y z a b c := by
  apply Finset.sum_congr rfl
  intro x hx
  calc
    _ = ∑ y ∈ Y, ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, F x y z a b c := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
    _ = ∑ a ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, F x y z a b c := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]

private theorem epCnt (X Y Z : Finset ℕ) (D : ℕ → ℕ → ℕ → ℕ) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
      (D x y z + D a y z + D x b z + D x y c + D a b z + D a y c + D x b c + D a b c)) =
    8 * (X.card * Y.card * Z.card) * (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, D x y z) := by
  rw [epShuffle]
  simp only [Finset.sum_add_distrib, epPairL, epPairR, ← Finset.mul_sum]
  ring

private theorem epZero (s t : ℤ) : ((if s ≠ t then 1 else 0 : ℕ) = 0) ↔ s = t := by
  by_cases q : s = t <;> simp [q]

private theorem epLocal (S : ℕ → ℕ → ℕ → ℤ) (f g h : ℕ → ℕ → ℤ)
    (hf : ∀ i j, (f i j)^2 = 1) (hg : ∀ i j, (g i j)^2 = 1) (hh : ∀ i j, (h i j)^2 = 1)
    (x y z a b c : ℕ) :
    let D := fun x y z => if S x y z ≠ f x y * g y z * h z x then (1 : ℕ) else 0
    (if S x y z * S a y z * S x b z * S x y c * S a b z * S a y c * S x b c * S a b c < 0 then (1 : ℕ) else 0) ≤
      D x y z + D a y z + D x b z + D x y c + D a b z + D a y c + D x b c + D a b c := by
  dsimp only
  by_cases hbox : S x y z * S a y z * S x b z * S x y c * S a b z * S a y c * S x b c * S a b c < 0
  · simp only [ite_eq_left hbox]
    by_contra! q
    simp only [Nat.lt_one_iff, Nat.add_eq_zero_iff, epZero] at q
    obtain ⟨⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,e8⟩ := q
    have heq : (f x y * g y z * h z x) * (f a y * g y z * h z a) * (f x b * g b z * h z x) * (f x y * g y c * h c x) * (f a b * g b z * h z a) * (f a y * g y c * h c a) * (f x b * g b c * h c x) * (f a b * g b c * h c a) =
        (f x y)^2 * (f a y)^2 * (f x b)^2 * (f a b)^2 * (g y z)^2 * (g b z)^2 * (g y c)^2 * (g b c)^2 * (h z x)^2 * (h z a)^2 * (h c x)^2 * (h c a)^2 := by ring
    rw [e1,e2,e3,e4,e5,e6,e7,e8,heq] at hbox
    simp [hf,hg,hh] at hbox
  · simp [hbox]

private theorem epBound (X Y Z : Finset ℕ) (S : ℕ → ℕ → ℕ → ℤ) :
    ∀ f g h : ℕ → ℕ → ℤ,
    (∀ i j, (f i j)^2 = 1) → (∀ i j, (g i j)^2 = 1) → (∀ i j, (h i j)^2 = 1) →
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
     if S x y z * S a y z * S x b z * S x y c * S a b z * S a y c * S x b c * S a b c < 0 then (1 : ℕ) else 0)
    ≤ 8 * (X.card * Y.card * Z.card) *
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if S x y z ≠ f x y * g y z * h z x then (1 : ℕ) else 0) := by
  intro f g h hf hg hh
  let D := fun x y z => if S x y z ≠ f x y * g y z * h z x then (1 : ℕ) else 0
  apply le_trans _ (epCnt X Y Z D).le
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro z _
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro c _
  exact epLocal S f g h hf hg hh x y z a b c


theorem Conjectures.Goldbach.ExplorepDOctantEditCost : (by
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
    let G := fun (f g h : ℕ → ℕ → ℤ) (x y z : ℕ) => f x y * g y z * h z x
    let sign := fun f : ℕ → ℕ → ℤ => ∀ i j : ℕ, (f i j)^2 = 1
    ∀ f g h : ℕ → ℕ → ℤ, sign f → sign g → sign h → K S ≤ 8 * M * (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if S x y z ≠ G f g h x y z then (1 : ℕ) else 0)) := by
  intro N _ _
  exact epBound _ _ _ _
