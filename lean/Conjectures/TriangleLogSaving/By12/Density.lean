import Conjectures.TriangleLogSaving.By12.Layout

noncomputable section
namespace BY
open scoped Classical
open Finset Filter

private theorem density_power {x M η C R : ℝ}
    (hx : 0 ≤ x) (hM : 0 ≤ M) (hC : 1 ≤ C)
    (hR : 32 * C * x^(1+η) ≤ (M*R)^2)
    (m : ℕ) (hm : 1 ≤ m) :
    (4:ℝ)^m * (C * (x^m)^(1+η) * (m.factorial:ℝ)^2 * M^m) ≤
      (M/2)^(3*m) * ((m:ℝ)*R)^(2*m) := by
  have hfac : (m.factorial:ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
  have hpow : (x^m)^(1+η) = (x^(1+η))^m := by
    rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCm : C ≤ C^m := le_self_pow₀ hC (by omega)
  calc
    _ ≤ (4:ℝ)^m * (C^m * (x^m)^(1+η) * ((m:ℝ)^m)^2 * M^m) := by gcongr
    _ = (4 * C * x^(1+η) * (m:ℝ)^2 * M)^m := by
      rw [hpow, ← pow_mul, Nat.mul_comm m 2, pow_mul]
      simp only [mul_pow, mul_assoc]
    _ ≤ ((M/2)^3 * ((m:ℝ)*R)^2)^m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      calc
        _ = (32 * C * x^(1+η)) * ((m:ℝ)^2 * M / 8) := by ring
        _ ≤ (M*R)^2 * ((m:ℝ)^2 * M / 8) := mul_le_mul_of_nonneg_right hR (by positivity)
        _ = _ := by ring
    _ = _ := by rw [pow_mul, pow_mul, mul_pow]

private theorem density_log {η D : ℝ} (he : 0 < η) (hD : 0 < D) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (Real.log n)^2 ≤ D * (n:ℝ)^(η / 2) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (half_pos he)).bound hD
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N, fun n hn => ?_⟩
  simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log n)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (η / 2))] using hN n hn

private theorem density_transfer {x M k η c u K : ℝ}
    (hx : 0 < x) (hM : 0 ≤ M) (hc : 0 < c) (hK : 0 < K)
    (hl : (Real.log x)^2 ≤ (u*c/K)*x^(η/2)) (hd : c*x ≤ M * (Real.log x)^2)
    (hs : k ≤ x^(1/2-η)) :
    k * (K * x^((1+η)/2)) ≤ u*M := by
  have hb : c*x ≤ M * ((u*c/K)*x^(η/2)) :=
    hd.trans (mul_le_mul_of_nonneg_left hl hM)
  have hp : x^(1/2-η) * x^((1+η)/2) * x^(η/2) = x := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, show 1/2-η+(1+η)/2+η/2 = 1 by ring,
      Real.rpow_one]
  apply (mul_le_mul_iff_left₀ (mul_pos hc hx)).mp
  calc
    _ ≤ x^(1/2-η) * (K * x^((1+η)/2)) * (c*x) := by gcongr
    _ ≤ x^(1/2-η) * (K * x^((1+η)/2)) * (M * ((u*c/K)*x^(η/2))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = u*M * (c * (x^(1/2-η) * x^((1+η)/2) * x^(η/2))) := by
      field_simp
    _ = _ := by rw [hp]

theorem saving (c η C : ℝ) (hc : 0 < c) (he : 0 < η) (hh : η < 1/2) (hC : 1 ≤ C) :
    ∀ t : ℝ, 0 < t → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → valid c η n k →
      1 ≤ n ∧ 2*k ≤ (Q n).card ∧ ∃ R : ℝ, 0 < R ∧ (k:ℝ)*R ≤ t ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ k →
         (4:ℝ)^m * (C * ((n:ℝ)^m)^(1+η) * (m.factorial:ℝ)^2 * ((Q n).card:ℝ)^m) ≤
           ((Q n).card / (2:ℝ))^(3*m) * ((m:ℝ) * R)^(2*m) := by
  intro t ht
  let u := min t 1
  have hu : 0 < u := lt_min ht zero_lt_one
  have hK : 0 < 8*C := by linarith
  obtain ⟨N, hN⟩ := density_log he (div_pos (mul_pos hu hc) hK)
  refine ⟨max 1 N, ?_⟩
  intro n k hn hv
  obtain ⟨hn1, hnN⟩ := max_le_iff.mp hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn'
  obtain ⟨_, _, hs, hd, _⟩ := hv
  let M : ℝ := (Q n).card
  have hM : 0 < M := by
    exact pos_of_mul_pos_left ((mul_pos hc hn0).trans_le hd) (sq_nonneg _)
  let X := (n:ℝ)^((1+η)/2)
  have hX : 1 ≤ X := Real.one_le_rpow hn' (by linarith)
  have hB : (k:ℝ)*(8*C*X) ≤ u*M := density_transfer hn0 hM.le hc hK (hN n hnN) hd hs
  have h2 : (2:ℝ)*k ≤ M := by
    calc
      _ = (k:ℝ)*2 := mul_comm _ _
      _ ≤ (k:ℝ)*(8*C*X) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        exact (show (2:ℝ) ≤ 8*C by linarith).trans (le_mul_of_one_le_right hK.le hX)
      _ ≤ u*M := hB
      _ ≤ M := mul_le_of_le_one_left hM.le (min_le_right t 1)
  dsimp only [M] at h2
  refine ⟨hn1, by exact_mod_cast h2, (8*C*X)/M,
    div_pos (mul_pos hK (zero_lt_one.trans_le hX)) hM, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact ((div_le_iff₀ hM).mpr hB).trans (min_le_left t 1)
  intro m hm _
  apply density_power hn0.le hM.le hC _ m hm
  have hX2 : X^2 = (n:ℝ)^(1+η) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn0.le, div_mul_cancel₀ _ (two_ne_zero' ℝ)]
  rw [mul_div_cancel₀ _ hM.ne', mul_pow, hX2]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith

end BY
end
