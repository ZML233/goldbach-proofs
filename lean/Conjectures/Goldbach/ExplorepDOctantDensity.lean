import Mathlib

private lemma cs_triple_sum (X Y Z : Finset ℕ) (t : ℕ → ℕ → ℕ → ℤ) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, t x y z) ^ 8 ≤
      ((X.card * Y.card * Z.card : ℕ) : ℤ) ^ 6 *
        ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
          t x y z * t a y z * t x b z * t x y c * t a b z * t a y c * t x b c * t a b c := by
  let S : ℤ := ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, t x y z
  let S1 : ℤ := ∑ x ∈ X, ∑ a ∈ X, ∑ z ∈ Z, ∑ y ∈ Y, t x y z * t a y z
  let S2 : ℤ := ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, ∑ z ∈ Z,
    t x y z * t a y z * t x b z * t a b z
  let L : ℤ := ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
    t x y z * t a y z * t x b z * t x y c * t a b z * t a y c * t x b c * t a b c
  have hS1_eq : ∑ yz ∈ Y ×ˢ Z, (∑ x ∈ X, t x yz.1 yz.2) ^ 2 = S1 := by
    rw [Finset.sum_product]
    simp_rw [sq, Finset.sum_mul_sum]
    dsimp only [S1]
    conv_lhs =>
      arg 2; ext y
      rw [Finset.sum_comm]
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  have h1 : S ^ 2 ≤ ((Y.card * Z.card : ℕ) : ℤ) * S1 := by
    have hS_eq : S = ∑ yz ∈ Y ×ˢ Z, ∑ x ∈ X, t x yz.1 yz.2 := by
      rw [Finset.sum_product]
      dsimp only [S]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
    rw [hS_eq]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Y ×ˢ Z) (f := fun yz => ∑ x ∈ X, t x yz.1 yz.2)
    rw [Finset.card_product, hS1_eq] at hcs
    exact hcs
  have hS2_eq : ∑ xaz ∈ (X ×ˢ X) ×ˢ Z, (∑ y ∈ Y, t xaz.1.1 y xaz.2 * t xaz.1.2 y xaz.2) ^ 2 = S2 := by
    rw [Finset.sum_product, Finset.sum_product]
    simp_rw [sq, Finset.sum_mul_sum]
    dsimp only [S2]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have h2 : S1 ^ 2 ≤ ((X.card * X.card * Z.card : ℕ) : ℤ) * S2 := by
    have hS1_prod : S1 = ∑ xaz ∈ (X ×ˢ X) ×ˢ Z, ∑ y ∈ Y, t xaz.1.1 y xaz.2 * t xaz.1.2 y xaz.2 := by
      rw [Finset.sum_product, Finset.sum_product]
    rw [hS1_prod]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (X ×ˢ X) ×ˢ Z)
      (f := fun xaz => ∑ y ∈ Y, t xaz.1.1 y xaz.2 * t xaz.1.2 y xaz.2)
    rw [Finset.card_product, Finset.card_product, hS2_eq] at hcs
    exact hcs
  have hL_eq : ∑ xayb ∈ (X ×ˢ X) ×ˢ (Y ×ˢ Y),
      (∑ z ∈ Z, t xayb.1.1 xayb.2.1 z * t xayb.1.2 xayb.2.1 z *
                t xayb.1.1 xayb.2.2 z * t xayb.1.2 xayb.2.2 z) ^ 2 = L := by
    rw [Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_product, sq, Finset.sum_mul_sum]
    dsimp only [L]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hswap1 :
        ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z,
          (t x y z * t a y z * t x b z * t a b z) *
          (t x y c * t a y c * t x b c * t a b c) =
        ∑ y ∈ Y, ∑ a ∈ X, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z,
          (t x y z * t a y z * t x b z * t a b z) *
          (t x y c * t a y c * t x b c * t a b c) :=
      Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hswap2 :
        ∑ a ∈ X, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z,
          (t x y z * t a y z * t x b z * t a b z) *
          (t x y c * t a y c * t x b c * t a b c) =
        ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
          (t x y z * t a y z * t x b z * t a b z) *
          (t x y c * t a y c * t x b c * t a b c) := by
      calc ∑ a ∈ X, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z,
              (t x y z * t a y z * t x b z * t a b z) *
              (t x y c * t a y c * t x b c * t a b c)
          = ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z,
              (t x y z * t a y z * t x b z * t a b z) *
              (t x y c * t a y c * t x b c * t a b c) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
              (t x y z * t a y z * t x b z * t a b z) *
              (t x y c * t a y c * t x b c * t a b c) := Finset.sum_comm
    rw [hswap2]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have h3 : S2 ^ 2 ≤ ((X.card * X.card * (Y.card * Y.card) : ℕ) : ℤ) * L := by
    have hS2_prod : S2 = ∑ xayb ∈ (X ×ˢ X) ×ˢ (Y ×ˢ Y),
        ∑ z ∈ Z, t xayb.1.1 xayb.2.1 z * t xayb.1.2 xayb.2.1 z *
                 t xayb.1.1 xayb.2.2 z * t xayb.1.2 xayb.2.2 z := by
      rw [Finset.sum_product, Finset.sum_product]
      simp_rw [Finset.sum_product]
      rfl
    rw [hS2_prod]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (X ×ˢ X) ×ˢ (Y ×ˢ Y))
      (f := fun xayb => ∑ z ∈ Z, t xayb.1.1 xayb.2.1 z * t xayb.1.2 xayb.2.1 z *
                                 t xayb.1.1 xayb.2.2 z * t xayb.1.2 xayb.2.2 z)
    rw [Finset.card_product, Finset.card_product, Finset.card_product, hL_eq] at hcs
    exact hcs
  have hS1_nn : 0 ≤ S1 := by
    rw [← hS1_eq]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hS2_nn : 0 ≤ S2 := by
    rw [← hS2_eq]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hstep1 : S ^ 4 ≤ ((Y.card * Z.card : ℕ) : ℤ) ^ 2 * S1 ^ 2 := by
    have := mul_self_le_mul_self (sq_nonneg S) h1
    nlinarith
  have hstep2 : S ^ 4 ≤ ((Y.card * Z.card : ℕ) : ℤ) ^ 2 * ((X.card * X.card * Z.card : ℕ) : ℤ) * S2 := by
    have hc_nn : 0 ≤ ((Y.card * Z.card : ℕ) : ℤ) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left h2 hc_nn
    linarith
  have hstep3 : S ^ 8 ≤ (((Y.card * Z.card : ℕ) : ℤ) ^ 2 * ((X.card * X.card * Z.card : ℕ) : ℤ)) ^ 2 * S2 ^ 2 := by
    have h4_nn : 0 ≤ S ^ 4 := by positivity
    have := mul_self_le_mul_self h4_nn hstep2
    nlinarith
  have hc2_nn : 0 ≤ (((Y.card * Z.card : ℕ) : ℤ) ^ 2 * ((X.card * X.card * Z.card : ℕ) : ℤ)) ^ 2 :=
    sq_nonneg _
  have hstep4 := mul_le_mul_of_nonneg_left h3 hc2_nn
  calc S ^ 8
      ≤ (((Y.card * Z.card : ℕ) : ℤ) ^ 2 * ((X.card * X.card * Z.card : ℕ) : ℤ)) ^ 2 *
          (((X.card * X.card * (Y.card * Y.card) : ℕ) : ℤ) * L) := le_trans hstep3 hstep4
    _ = ((X.card * Y.card * Z.card : ℕ) : ℤ) ^ 6 * L := by push_cast; ring

theorem Conjectures.Goldbach.ExplorepDOctantDensity : (by
  classical
  exact ∀ N : ℕ, Even N → 24 ≤ N →
    let P := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
    let R := fun m : ℕ => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
    let X := R 5
    let Y := R 7
    let Z := R 11
    let T := fun x y z : ℕ => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
    let M := X.card * Y.card * Z.card
    let B := fun (f : ℕ → ℕ → ℕ → ℤ) (x y z a b c : ℕ) =>
      f x y z * f a y z * f x b z * f x y c * f a b z * f a y c * f x b c * f a b c
    let L := fun (f : ℕ → ℕ → ℕ → ℤ) => ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, B f x y z a b c
    let t := fun x y z : ℕ => (T x y z : ℤ)
    (P.card : ℤ)^8 ≤ (M : ℤ)^6 * L t) := by
  classical
  intro N _ _ P R X Y Z T M B L t
  have hmod : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≤ 11 → p % q ∈ R q := by
    intro p hp q hq hq11
    have hp' := (Finset.mem_filter.mp hp).2
    have hlt11 : 11 < p := hp'.1
    have h2p : 2 * p < N := hp'.2.1
    have hp_prime : p.Prime := hp'.2.2.1
    have hnp_prime : (N - p).Prime := hp'.2.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hq.pos), ?_, ?_⟩
    · intro h0
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hdvd
      omega
    · intro heq_mod
      have hdvd : q ∣ N - p :=
        (Nat.modEq_iff_dvd' (by omega : p ≤ N)).mp heq_mod
      have heq : q = N - p := (Nat.prime_dvd_prime_iff_eq hq hnp_prime).mp hdvd
      omega
  have hsum_nat : ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, T x y z = P.card := by
    have hmap : ∑ xyz ∈ (X ×ˢ Y) ×ˢ Z,
        (P.filter fun p => (p % 5, p % 7, p % 11) = ((xyz.1.1, xyz.1.2, xyz.2))).card = P.card := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (s := P) (t := (X ×ˢ Y) ×ˢ Z) (f := fun p => ((p % 5, p % 7), p % 11)) ?_
      · rw [hcard]
        refine Finset.sum_congr rfl fun xyz _ => ?_
        congr 1; ext p; simp [Prod.ext_iff, and_assoc]
      · intro p hp
        refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact hmod p hp 5 (by decide) (by decide)
        · exact hmod p hp 7 (by decide) (by decide)
        · exact hmod p hp 11 (by decide) (by decide)
    rw [← hmap, Finset.sum_product, Finset.sum_product]
    simp only [T, Prod.ext_iff]
  have hsum_int : ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, t x y z = (P.card : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hsum_nat
    simpa [t] using this
  rw [← hsum_int]
  exact cs_triple_sum X Y Z t
