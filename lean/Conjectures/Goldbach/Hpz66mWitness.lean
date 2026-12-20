import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.Hpz66mWitness : (by
  classical
  exact
    ∀ (N : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) (δ η : ℝ),
      ‖z‖ = 1 → 0 ≤ δ → 0 ≤ η →
      (∀ k ∈ S, ‖1+z^k‖ ≤ 2*δ) →
      (∀ i ∈ Finset.range (N+1), ‖1 - ∑ k ∈ S, c k * (z^i)^k‖ ≤ η) →
      1-η ≤ δ^N * ∑ k ∈ S, ‖c k‖) := by
  classical
  intro N S c z δ η _ hδ _ hzk hi_err
  let E : ℂ := ∑ i ∈ Finset.range (N + 1),
    (Nat.choose N i : ℂ) * (1 - ∑ k ∈ S, c k * (z ^ i) ^ k)
  let A : ℂ := ∑ k ∈ S, c k * (1 + z ^ k) ^ N
  have hbinom_one_c : (∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℂ)) = (2 : ℂ) ^ N := by
    have h := add_pow (1 : ℂ) 1 N
    have h2 : (1 + 1 : ℂ) ^ N = (2 : ℂ) ^ N := by norm_num
    rw [h2] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hbinom_one_r : (∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ)) = (2 : ℝ) ^ N := by
    have h := add_pow (1 : ℝ) 1 N
    have h2 : (1 + 1 : ℝ) ^ N = (2 : ℝ) ^ N := by norm_num
    rw [h2] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hbinom_zk : ∀ k : ℕ,
      (∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℂ) * (z ^ i) ^ k) = (1 + z ^ k) ^ N := by
    intro k
    have h := add_pow (z ^ k) 1 N
    rw [add_comm (z ^ k) 1] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, ← pow_mul, ← pow_mul, mul_comm i k, mul_comm]
  have hEA : E + A = (2 : ℂ) ^ N := by
    have hE_split :
        E = (∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℂ)) -
            ∑ i ∈ Finset.range (N + 1), ∑ k ∈ S, (Nat.choose N i : ℂ) * (c k * (z ^ i) ^ k) := by
      dsimp only [E]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_sub, mul_one, Finset.mul_sum]
    have hswap :
        (∑ i ∈ Finset.range (N + 1), ∑ k ∈ S, (Nat.choose N i : ℂ) * (c k * (z ^ i) ^ k)) = A := by
      rw [Finset.sum_comm]
      dsimp only [A]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hbinom_zk k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hE_split, hbinom_one_c, hswap, sub_add_cancel]
  have hE_norm : ‖E‖ ≤ (2 : ℝ) ^ N * η := by
    calc
      ‖E‖ ≤ ∑ i ∈ Finset.range (N + 1),
          ‖(Nat.choose N i : ℂ) * (1 - ∑ k ∈ S, c k * (z ^ i) ^ k)‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (N + 1),
          (Nat.choose N i : ℝ) * ‖1 - ∑ k ∈ S, c k * (z ^ i) ^ k‖ := by
          refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_natCast]
      _ ≤ ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * η := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_left (hi_err i hi) (Nat.cast_nonneg _)
      _ = (∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ)) * η := (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ N * η := by rw [hbinom_one_r]
  have hA_norm : ‖A‖ ≤ (2 : ℝ) ^ N * (δ ^ N * ∑ k ∈ S, ‖c k‖) := by
    calc
      ‖A‖ ≤ ∑ k ∈ S, ‖c k * (1 + z ^ k) ^ N‖ := norm_sum_le _ _
      _ = ∑ k ∈ S, ‖c k‖ * ‖1 + z ^ k‖ ^ N := by
          refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ S, ‖c k‖ * (2 * δ) ^ N := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hzk k hk) N)
            (norm_nonneg _)
      _ = (∑ k ∈ S, ‖c k‖) * (2 * δ) ^ N := (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ N * (δ ^ N * ∑ k ∈ S, ‖c k‖) := by rw [mul_pow]; ring
  have h2N : (2 : ℝ) ^ N ≤ ‖E‖ + ‖A‖ := by
    have hnorm2 : ‖(2 : ℂ) ^ N‖ = (2 : ℝ) ^ N := by
      rw [norm_pow]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
    calc
      (2 : ℝ) ^ N = ‖(2 : ℂ) ^ N‖ := hnorm2.symm
      _ = ‖E + A‖ := by rw [← hEA]
      _ ≤ ‖E‖ + ‖A‖ := norm_add_le E A
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  nlinarith
