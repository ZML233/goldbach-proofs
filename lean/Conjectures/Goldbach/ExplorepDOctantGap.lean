import Mathlib

theorem Conjectures.Goldbach.ExplorepDOctantGap : (by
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
    0 < K S → M ≤ K S) := by
  classical
  intro N _ _ P R X Y Z T M S B K hKpos
  have hSsq : ∀ x y z : ℕ, (S x y z) ^ 2 = 1 := by
    intro x y z; dsimp only [S]; split_ifs <;> norm_num
  have hBneg : ∃ x0 ∈ X, ∃ y0 ∈ Y, ∃ z0 ∈ Z, ∃ a0 ∈ X, ∃ b0 ∈ Y, ∃ c0 ∈ Z,
      B S x0 y0 z0 a0 b0 c0 < 0 := by
    by_contra hall
    push Not at hall
    have hK0 : K S = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
        Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun a ha =>
        Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc =>
          ite_eq_right (not_lt.mpr (hall x hx y hy z hz a ha b hb c hc))
    omega
  obtain ⟨x0, hx0, y0, hy0, z0, hz0, a0, ha0, b0, hb0, c0, hc0, hneg0⟩ := hBneg
  have hcell_ge1 : ∀ u ∈ X, ∀ v ∈ Y, ∀ w ∈ Z,
      1 ≤ ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, if B S u v w a b c < 0 then (1 : ℕ) else 0 := by
    intro u _ v _ w _
    have hprod :
        B S u v w x0 y0 z0 * B S u v w a0 y0 z0 * B S u v w x0 b0 z0 * B S u v w x0 y0 c0 *
        B S u v w a0 b0 z0 * B S u v w a0 y0 c0 * B S u v w x0 b0 c0 * B S u v w a0 b0 c0 =
        B S x0 y0 z0 a0 b0 c0 := by
      dsimp only [B]
      calc _ =
            (S u v w) ^ 8 *
            (S x0 v w) ^ 4 * (S a0 v w) ^ 4 * (S u y0 w) ^ 4 * (S u b0 w) ^ 4 *
            (S u v z0) ^ 4 * (S u v c0) ^ 4 *
            (S x0 y0 w) ^ 2 * (S a0 y0 w) ^ 2 * (S x0 b0 w) ^ 2 * (S a0 b0 w) ^ 2 *
            (S x0 v z0) ^ 2 * (S a0 v z0) ^ 2 * (S x0 v c0) ^ 2 * (S a0 v c0) ^ 2 *
            (S u y0 z0) ^ 2 * (S u b0 z0) ^ 2 * (S u y0 c0) ^ 2 * (S u b0 c0) ^ 2 *
            (S x0 y0 z0 * S a0 y0 z0 * S x0 b0 z0 * S x0 y0 c0 *
              S a0 b0 z0 * S a0 y0 c0 * S x0 b0 c0 * S a0 b0 c0) := by ring
        _ = ((S u v w) ^ 2) ^ 4 *
            ((S x0 v w) ^ 2) ^ 2 * ((S a0 v w) ^ 2) ^ 2 * ((S u y0 w) ^ 2) ^ 2 *
            ((S u b0 w) ^ 2) ^ 2 * ((S u v z0) ^ 2) ^ 2 * ((S u v c0) ^ 2) ^ 2 *
            (S x0 y0 w) ^ 2 * (S a0 y0 w) ^ 2 * (S x0 b0 w) ^ 2 * (S a0 b0 w) ^ 2 *
            (S x0 v z0) ^ 2 * (S a0 v z0) ^ 2 * (S x0 v c0) ^ 2 * (S a0 v c0) ^ 2 *
            (S u y0 z0) ^ 2 * (S u b0 z0) ^ 2 * (S u y0 c0) ^ 2 * (S u b0 c0) ^ 2 *
            (S x0 y0 z0 * S a0 y0 z0 * S x0 b0 z0 * S x0 y0 c0 *
              S a0 b0 z0 * S a0 y0 c0 * S x0 b0 c0 * S a0 b0 c0) := by ring
        _ = S x0 y0 z0 * S a0 y0 z0 * S x0 b0 z0 * S x0 y0 c0 *
            S a0 b0 z0 * S a0 y0 c0 * S x0 b0 c0 * S a0 b0 c0 := by
              simp only [hSsq, one_pow, one_mul]
    have hex : ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, B S u v w a b c < 0 := by
      by_contra hall
      push Not at hall
      have hge : ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z, 0 ≤ B S u v w a b c := hall
      have hnn : 0 ≤ B S u v w x0 y0 z0 * B S u v w a0 y0 z0 * B S u v w x0 b0 z0 *
          B S u v w x0 y0 c0 * B S u v w a0 b0 z0 * B S u v w a0 y0 c0 *
          B S u v w x0 b0 c0 * B S u v w a0 b0 c0 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (hge _ hx0 _ hy0 _ hz0) (hge _ ha0 _ hy0 _ hz0))
          (hge _ hx0 _ hb0 _ hz0)) (hge _ hx0 _ hy0 _ hc0))
          (hge _ ha0 _ hb0 _ hz0)) (hge _ ha0 _ hy0 _ hc0))
          (hge _ hx0 _ hb0 _ hc0)) (hge _ ha0 _ hb0 _ hc0)
      linarith
    obtain ⟨a, ha, b, hb, c, hc, hneg⟩ := hex
    calc (1 : ℕ) = if B S u v w a b c < 0 then 1 else 0 := (ite_eq_left hneg).symm
      _ ≤ ∑ c' ∈ Z, if B S u v w a b c' < 0 then 1 else 0 :=
          Finset.single_le_sum (f := fun c' => if B S u v w a b c' < 0 then 1 else 0)
            (fun _ _ => Nat.zero_le _) hc
      _ ≤ ∑ b' ∈ Y, ∑ c' ∈ Z, if B S u v w a b' c' < 0 then 1 else 0 :=
          Finset.single_le_sum (f := fun b' => ∑ c' ∈ Z, if B S u v w a b' c' < 0 then 1 else 0)
            (fun _ _ => Nat.zero_le _) hb
      _ ≤ ∑ a' ∈ X, ∑ b' ∈ Y, ∑ c' ∈ Z, if B S u v w a' b' c' < 0 then 1 else 0 :=
          Finset.single_le_sum
            (f := fun a' => ∑ b' ∈ Y, ∑ c' ∈ Z, if B S u v w a' b' c' < 0 then 1 else 0)
            (fun _ _ => Nat.zero_le _) ha
  have hsum := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv =>
    Finset.sum_le_sum fun w hw => hcell_ge1 u hu v hv w hw
  have hM : (∑ _u ∈ X, ∑ _v ∈ Y, ∑ _w ∈ Z, (1 : ℕ)) = M := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]; dsimp only [M]; ring
  exact hM ▸ hsum
