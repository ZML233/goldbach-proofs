import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz69vRamp : (by
  classical
  exact
    ∀ (L r : ℕ) (c : ℝ), 0 < L → 0 < r →
      let k := (L+1)/2
      let d := (L : ℝ) + k
      let E := ∑ i ∈ Finset.range (L+r), (c-(i : ℝ))^2
      let B := (d^3-d)*(r : ℝ)
      B ≤ 12*(k : ℝ)*E ∧
        (B = 12*(k : ℝ)*E ↔ 2*c+1 = (L : ℝ)+r ∧ (r = k ∨ r = L/2))) := by
  intro L r c hL hr k d E B
  have hk : 0 < k := by unfold k; omega
  have sums (m : ℕ) : 12 * ∑ i ∈ range m, (c-(i : ℝ))^2 =
      (m : ℝ)^3-m + 3*m*(2*c+1-m)^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  let R := (r : ℝ)
  let K := (k : ℝ)
  have kr : 1 ≤ K := by unfold K; exact_mod_cast hk
  have rr : 0 < R := by unfold R; positivity
  let F := K * (((L : ℝ)+R)^3-((L : ℝ)+R)) - B
  have aux : 0 ≤ F ∧ (F = 0 ↔ r = k ∨ r = L/2) := by
    rcases (show L = 2*k ∨ L+1 = 2*k by unfold k; omega) with h|h
    · have e : (L : ℝ) = 2*K := by unfold K; exact_mod_cast h
      have eq : F = K*(R-K)*((R-K)*(R+8*K)+2) := by
        unfold F B d
        rw [e]
        unfold R K
        ring
      rw [eq]
      rcases lt_trichotomy r k with a|a|a
      · have u : R+1 ≤ K := by unfold R K; exact_mod_cast a
        have neg : (R-K)*(R+8*K)+2 < 0 := by nlinarith
        have v := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith : 0 < K) (by linarith : R-K < 0)) neg
        exact ⟨v.le, iff_of_false v.ne' (by omega)⟩
      · have u : R = K := by unfold R K; rw [a]
        simp [u,a]
      · have u : K < R := by unfold R K; exact_mod_cast a
        have v : 0 < K*(R-K)*((R-K)*(R+8*K)+2) := by
          have := sub_pos.mpr u
          have : 0 < K := by linarith
          positivity
        exact ⟨v.le, iff_of_false v.ne' (by omega)⟩
    · have e : (L : ℝ) = 2*K-1 := by
        have u : (L : ℝ)+1 = 2*K := by unfold K; exact_mod_cast h
        linarith
      have eq : F = (R-K)*(R+1-K)*(K*(R+8*K-4)) := by
        unfold F B d
        rw [e]
        unfold R K
        ring
      rw [eq]
      have v : 0 < K*(R+8*K-4) := mul_pos (by linarith) (by linarith)
      constructor
      · apply mul_nonneg _ v.le
        rcases le_or_gt k r with a|a
        · have u : K ≤ R := by unfold R K; exact_mod_cast a
          exact mul_nonneg (by linarith) (by linarith)
        · have u : R+1 ≤ K := by unfold R K; exact_mod_cast a
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      simp only [mul_eq_zero, v.ne', or_false, sub_eq_zero]
      unfold R K
      norm_cast
      omega
  have eq : 12*(k : ℝ)*E-B = F + (3*K*((L : ℝ)+R))*(2*c+1-((L : ℝ)+R))^2 := by
    unfold E F K R
    rw [mul_right_comm, sums, Nat.cast_add]
    ring
  have v : 0 < 3*K*((L : ℝ)+R) := by unfold K R; positivity
  constructor
  · apply sub_nonneg.mp
    rw [eq]
    exact add_nonneg aux.1 (mul_nonneg v.le (sq_nonneg _))
  rw [eq_comm, ← sub_eq_zero, eq, add_eq_zero_iff_of_nonneg aux.1 (mul_nonneg v.le (sq_nonneg _)),
    aux.2, mul_eq_zero, or_iff_right v.ne', sq_eq_zero_iff, sub_eq_zero, and_comm]


