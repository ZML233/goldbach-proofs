import Mathlib

private lemma power_taylor_remainder (a y : ℚ) :
    ∀ m : ℕ,
      a ^ (m + 2) - y ^ (m + 2) - ((m + 2 : ℕ) : ℚ) * y ^ (m + 1) * (a - y) =
        (a - y) ^ 2 * ∑ j ∈ Finset.range (m + 1), ((j : ℚ) + 1) * y ^ j * a ^ (m - j) := by
  intro m
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ j ∈ Finset.range (m + 1), ((j : ℚ) + 1) * y ^ j * a ^ (m + 1 - j) =
          a * ∑ j ∈ Finset.range (m + 1), ((j : ℚ) + 1) * y ^ j * a ^ (m - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.sub_add_comm hj', pow_succ]
      ring
    rw [hsum]
    have hmul :
        (a - y) ^ 2 * (a * ∑ j ∈ Finset.range (m + 1), ((j : ℚ) + 1) * y ^ j * a ^ (m - j)) =
          a * (a ^ (m + 2) - y ^ (m + 2) - ((m + 2 : ℕ) : ℚ) * y ^ (m + 1) * (a - y)) := by
      rw [ih]
      ring
    rw [mul_add, hmul]
    simp only [Nat.sub_self, pow_zero, mul_one, pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

theorem Conjectures.Goldbach.Hpz61aExcess : (by
  classical
  exact
    ∀ (n k : ℕ) (x : Fin n → ℚ) (Z μ : ℚ),
      0 < n → 2 ≤ k → (∀ i, 0 ≤ x i ∧ x i ≤ Z) → (∑ i, x i) = (n : ℚ)*μ →
      let y := Z - μ
      let E := (∑ i, (Z-x i)^k) - (n : ℚ)*y^k
      let C := ∑ j ∈ Finset.range (k-1), ((j : ℚ)+1)*y^j*Z^(k-2-j)
      0 ≤ E ∧ E ≤ C * ∑ i, (x i - μ)^2) := by
  intro n k x Z μ hn hk hx hmean
  dsimp only
  set y : ℚ := Z - μ
  set E : ℚ := (∑ i, (Z - x i) ^ k) - (n : ℚ) * y ^ k
  set C : ℚ := ∑ j ∈ Finset.range (k - 1), ((j : ℚ) + 1) * y ^ j * Z ^ (k - 2 - j)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hsum_dev : ∑ i : Fin n, ((Z - x i) - y) = 0 := by
    have h1 : ∀ i : Fin n, (Z - x i) - y = μ - x i := fun i => by dsimp only [y]; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hmean, sub_self]
  have hy_nonneg : 0 ≤ y := by
    have hpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    have hle : ∑ i : Fin n, x i ≤ ∑ _i : Fin n, Z :=
      Finset.sum_le_sum fun i _ => (hx i).2
    rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    have hμZ : μ ≤ Z := le_of_mul_le_mul_left hle hpos
    dsimp only [y]
    linarith
  have hE_eq : E = ∑ i : Fin n, ((Z - x i) ^ (m + 2) - y ^ (m + 2) -
      ((m + 2 : ℕ) : ℚ) * y ^ (m + 1) * ((Z - x i) - y)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_dev, mul_zero, sub_zero, E]
  have hE_ident : E = ∑ i : Fin n, ((x i - μ) ^ 2 *
      ∑ j ∈ Finset.range (m + 1), ((j : ℚ) + 1) * y ^ j * (Z - x i) ^ (m - j)) := by
    rw [hE_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [power_taylor_remainder (Z - x i) y m]
    have hsq : ((Z - x i) - y) ^ 2 = (x i - μ) ^ 2 := by
      dsimp only [y]
      ring
    rw [hsq]
  have hC_eq : C = ∑ j ∈ Finset.range (m + 1), ((j : ℚ) + 1) * y ^ j * Z ^ (m - j) := by
    dsimp only [C]
    have h1 : m + 2 - 1 = m + 1 := by omega
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : m + 2 - 2 - j = m - j := by omega
    rw [h2]
  constructor
  · rw [hE_ident]
    refine Finset.sum_nonneg fun i _ => ?_
    refine mul_nonneg (sq_nonneg _) ?_
    refine Finset.sum_nonneg fun j _ => ?_
    have ha : 0 ≤ Z - x i := sub_nonneg.mpr (hx i).2
    positivity
  · rw [hE_ident, hC_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine Finset.sum_le_sum fun j _ => ?_
    have ha0 : 0 ≤ Z - x i := sub_nonneg.mpr (hx i).2
    have haZ : Z - x i ≤ Z := sub_le_self Z (hx i).1
    have hpow : (Z - x i) ^ (m - j) ≤ Z ^ (m - j) := pow_le_pow_left₀ ha0 haZ (m - j)
    have hcoeff : 0 ≤ ((j : ℚ) + 1) * y ^ j := by positivity
    exact mul_le_mul_of_nonneg_left hpow hcoeff
