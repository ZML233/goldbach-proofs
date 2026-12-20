import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open PowerSeries Finset

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLinearTerm : (∀ {R : Type*} [CommRing R] (F G : PowerSeries R) (d N : ℕ),
    (∀ i < N, PowerSeries.coeff i F = PowerSeries.coeff i G) →
    ∀ u v : (PowerSeries R)ˣ,
    (u : PowerSeries R) = 1 - PowerSeries.X * F →
    (v : PowerSeries R) = 1 - PowerSeries.X * G →
    PowerSeries.coeff (N + 1) (↑((u⁻¹) ^ (d + 1)) : PowerSeries R) -
      PowerSeries.coeff (N + 1) (↑((v⁻¹) ^ (d + 1)) : PowerSeries R) =
      ((d + 1 : ℕ) : R) * (PowerSeries.coeff N F - PowerSeries.coeff N G)) := by
  intro R _ F G d N hFG u v hu hv
  set A : PowerSeries R := ↑(u⁻¹)
  set B : PowerSeries R := ↑(v⁻¹)
  have hAu : (u : PowerSeries R) * A = 1 := by simp [A]
  have hBv : (v : PowerSeries R) * B = 1 := by simp [B]
  have hcA : constantCoeff A = 1 := by
    have h1 := congrArg constantCoeff hAu
    rw [map_mul, map_one, hu, map_sub, map_one, map_mul, constantCoeff_X, zero_mul, sub_zero,
      one_mul] at h1
    exact h1
  have hcB : constantCoeff B = 1 := by
    have h1 := congrArg constantCoeff hBv
    rw [map_mul, map_one, hv, map_sub, map_one, map_mul, constantCoeff_X, zero_mul, sub_zero,
      one_mul] at h1
    exact h1
  have hsub : A - B = X * ((F - G) * (A * B)) := by
    have h1 : A * (u : PowerSeries R) = 1 := by rw [mul_comm]; exact hAu
    calc
      A - B = A * ((v : PowerSeries R) * B) - (A * (u : PowerSeries R)) * B := by
        rw [hBv, h1, mul_one, one_mul]
      _ = A * B * ((v : PowerSeries R) - (u : PowerSeries R)) := by ring
      _ = A * B * ((1 - X * G) - (1 - X * F)) := by rw [hu, hv]
      _ = X * ((F - G) * (A * B)) := by ring
  have hpow : ∀ n : ℕ, A ^ (n + 1) - B ^ (n + 1) =
      (A - B) * ∑ k ∈ range (n + 1), A ^ k * B ^ (n - k) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hstep : A ^ (n + 2) - B ^ (n + 2) =
          (A ^ (n + 1) - B ^ (n + 1)) * B + A ^ (n + 1) * (A - B) := by ring
      rw [hstep, ih]
      have hsum : (∑ k ∈ range (n + 1), A ^ k * B ^ (n - k)) * B + A ^ (n + 1) =
          ∑ k ∈ range (n + 2), A ^ k * B ^ (n + 1 - k) := by
        rw [sum_mul, sum_range_succ (fun k => A ^ k * B ^ (n + 1 - k)) (n + 1),
          Nat.sub_self, pow_zero, mul_one]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hpowB : B ^ (n - k) * B = B ^ (n + 1 - k) := by
          rw [← pow_succ, Nat.sub_add_comm hk']
        rw [mul_assoc, hpowB]
      rw [← hsum]
      ring
  set Q : PowerSeries R := ∑ k ∈ range (d + 1), A ^ k * B ^ (d - k)
  have hdiff : (↑((u⁻¹) ^ (d + 1)) : PowerSeries R) - (↑((v⁻¹) ^ (d + 1)) : PowerSeries R) =
      X * ((F - G) * (A * B * Q)) := by
    have hAu_pow : (↑((u⁻¹) ^ (d + 1)) : PowerSeries R) = A ^ (d + 1) := by simp [A]
    have hBv_pow : (↑((v⁻¹) ^ (d + 1)) : PowerSeries R) = B ^ (d + 1) := by simp [B]
    rw [hAu_pow, hBv_pow, hpow d, hsub]
    ring
  rw [← map_sub, hdiff, coeff_succ_X_mul, coeff_mul]
  have hsum_single : ∑ p ∈ antidiagonal N, coeff p.1 (F - G) * coeff p.2 (A * B * Q) =
      coeff N (F - G) * coeff 0 (A * B * Q) := by
    refine Finset.sum_eq_single (N, 0) ?_ ?_
    · intro p hp hpne
      rw [mem_antidiagonal] at hp
      have hplt : p.1 < N := by
        by_contra hge
        have hpeq : p.1 = N := by omega
        have hp2 : p.2 = 0 := by omega
        apply hpne
        ext <;> assumption
      have hc0 : coeff p.1 (F - G) = 0 := by
        rw [map_sub, hFG p.1 hplt, sub_self]
      rw [hc0, zero_mul]
    · intro hmem
      exfalso
      apply hmem
      rw [mem_antidiagonal, add_zero]
  rw [hsum_single, coeff_zero_eq_constantCoeff]
  have hcW : constantCoeff (A * B * Q) = ((d + 1 : ℕ) : R) := by
    dsimp [Q]
    rw [map_mul, map_mul, hcA, hcB, one_mul, one_mul, map_sum]
    have hterm : ∀ k ∈ range (d + 1), constantCoeff (A ^ k * B ^ (d - k)) = (1 : R) := by
      intro k _
      rw [map_mul, map_pow, map_pow, hcA, hcB, one_pow, one_pow, mul_one]
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [hcW, map_sub, mul_comm]
