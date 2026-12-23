import Mathlib

private lemma sum_T_le_card (P X Y Z : Finset ℕ) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
      (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card) ≤ P.card := by
  have hcard : ∀ x y z : ℕ,
      (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card =
      ∑ p ∈ P, if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then 1 else 0 := fun x y z =>
    Finset.card_filter _ _
  simp_rw [hcard]
  have hcomm :
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ p ∈ P, if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then 1 else 0) =
      ∑ p ∈ P, ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then 1 else 0 := by
    trans ∑ x ∈ X, ∑ y ∈ Y, ∑ p ∈ P, ∑ z ∈ Z, if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then 1 else 0
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · trans ∑ x ∈ X, ∑ p ∈ P, ∑ y ∈ Y, ∑ z ∈ Z, if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then 1 else 0
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
  rw [hcomm]
  calc (∑ p ∈ P, ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then 1 else 0)
      ≤ ∑ _p ∈ P, (1 : ℕ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hinner :
            (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then 1 else 0) =
            (if p % 5 ∈ X then (1 : ℕ) else 0) * (if p % 7 ∈ Y then 1 else 0) * (if p % 11 ∈ Z then 1 else 0) := by
          have h1 : ∀ x y z : ℕ,
              (if p % 5 = x ∧ p % 7 = y ∧ p % 11 = z then (1 : ℕ) else 0) =
              (if x = p % 5 then 1 else 0) * ((if y = p % 7 then 1 else 0) * (if z = p % 11 then 1 else 0)) := by
            intro x y z; split_ifs <;> omega
          simp_rw [h1, ← Finset.mul_sum]
          simp [Finset.sum_ite_eq', mul_assoc]
        rw [hinner]
        split_ifs <;> norm_num
    _ = P.card := by simp

private lemma octant_sparse_bound (X Y Z : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ) :
    let S := fun x y z : ℕ => if T x y z = 0 then (-1 : ℤ) else 1
    let B := fun (x y z a b c : ℕ) =>
      S x y z * S a y z * S x b z * S x y c * S a b z * S a y c * S x b c * S a b c
    let K := ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
      if B x y z a b c < 0 then (1 : ℕ) else 0
    K ≤ 8 * (X.card * Y.card * Z.card) * (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, T x y z) := by
  intro S B K
  have hpt : ∀ x y z a b c : ℕ,
      (if B x y z a b c < 0 then (1 : ℕ) else 0) ≤
      T x y z + T a y z + T x b z + T x y c + T a b z + T a y c + T x b c + T a b c := by
    intro x y z a b c
    by_cases h0 : T x y z = 0 ∧ T a y z = 0 ∧ T x b z = 0 ∧ T x y c = 0 ∧
                  T a b z = 0 ∧ T a y c = 0 ∧ T x b c = 0 ∧ T a b c = 0
    · rcases h0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hB1 : B x y z a b c = 1 := by
        simp [B, S, h1, h2, h3, h4, h5, h6, h7, h8]
      simp [hB1]
    · split_ifs
      · push_neg at h0
        omega
      · exact Nat.zero_le _
  let sumT := ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, T x y z
  let M := X.card * Y.card * Z.card
  have hsum_le : K ≤
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T x y z) +
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T a y z) +
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T x b z) +
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T x y c) +
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T a b z) +
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T a y c) +
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T x b c) +
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T a b c) := by
    dsimp only [K]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hpt x y z a b c
  have h1 : (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ _a ∈ X, ∑ _b ∈ Y, ∑ _c ∈ Z, T x y z) = M * sumT := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    dsimp only [M, sumT]; ring
  have h2 : (∑ _x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ _b ∈ Y, ∑ _c ∈ Z, T a y z) = M * sumT := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    have hsw : (∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, T a y z) = sumT := by
      calc (∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, T a y z)
          = ∑ y ∈ Y, ∑ a ∈ X, ∑ z ∈ Z, T a y z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = sumT := Finset.sum_comm
    rw [hsw]; dsimp only [M]; ring
  have h3 : (∑ x ∈ X, ∑ _y ∈ Y, ∑ z ∈ Z, ∑ _a ∈ X, ∑ b ∈ Y, ∑ _c ∈ Z, T x b z) = M * sumT := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    have hsw : (∑ x ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, T x b z) = sumT :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]; dsimp only [M]; ring
  have h4 : (∑ x ∈ X, ∑ y ∈ Y, ∑ _z ∈ Z, ∑ _a ∈ X, ∑ _b ∈ Y, ∑ c ∈ Z, T x y c) = M * sumT := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    dsimp only [M, sumT]; ring
  have h5 : (∑ _x ∈ X, ∑ _y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ _c ∈ Z, T a b z) = M * sumT := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    have hsw : (∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, T a b z) = sumT := by
      calc (∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, T a b z)
          = ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, T a b z := Finset.sum_comm
        _ = sumT := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]; dsimp only [M]; ring
  have h6 : (∑ _x ∈ X, ∑ y ∈ Y, ∑ _z ∈ Z, ∑ a ∈ X, ∑ _b ∈ Y, ∑ c ∈ Z, T a y c) = M * sumT := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    have hsw : (∑ y ∈ Y, ∑ a ∈ X, ∑ c ∈ Z, T a y c) = sumT := Finset.sum_comm
    rw [hsw]; dsimp only [M]; ring
  have h7 : (∑ x ∈ X, ∑ _y ∈ Y, ∑ _z ∈ Z, ∑ _a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T x b c) = M * sumT := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    dsimp only [M, sumT]; ring
  have h8 : (∑ _x ∈ X, ∑ _y ∈ Y, ∑ _z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, T a b c) = M * sumT := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    dsimp only [M, sumT]; ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8] at hsum_le
  calc K ≤ M * sumT + M * sumT + M * sumT + M * sumT + M * sumT + M * sumT + M * sumT + M * sumT := hsum_le
    _ = 8 * M * sumT := by ring

theorem Conjectures.Goldbach.ExplorepDOctantSparse : (by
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
    K S ≤ 8 * M * P.card) := by
  classical
  intro N _hEven _hN P R X Y Z T M S B K
  calc K S ≤ 8 * M * (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, T x y z) := octant_sparse_bound X Y Z T
    _ ≤ 8 * M * P.card := Nat.mul_le_mul_left (8 * M) (sum_T_le_card P X Y Z)
