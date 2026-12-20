import Mathlib

/- Two scale comparisons for the centered weight and the arc sum.
   The exponents leave a positive power of N in the first comparison
   and five powers of the logarithm in the second. -/

noncomputable section
open Filter
namespace PD334

private theorem large_power {δ : ℝ} (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      96 * Real.log (N : ℝ) ^ D ≤ (N : ℝ) ^ (15 * δ / 2) := by
  have ho := isLittleO_log_rpow_rpow_atTop D (show 0 < 15 * δ / 2 by positivity)
  have he := (ho.const_mul_left (96 : ℝ)).bound (show (0 : ℝ) < 1 by norm_num)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually he] with n hn
  simp only [Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (15 * δ / 2))] at hn
  exact (le_abs_self _).trans hn

private theorem divisor_error {X L δ M A₀ H : ℝ}
    (hX : 1 ≤ X) (hL : 0 < L) (hd : δ ≤ 1 / 10)
    (hm : X ^ (1 - δ) / 32 ≤ M)
    (hp : 96 * L ^ (A₀ + H) ≤ X ^ (15 * δ / 2)) :
    L ^ A₀ * (X ^ (1 - 9 * δ) + 2) * X ^ (δ / 2) ≤ M * L ^ (-H) := by
  have hx : 0 < X := by linarith
  have hu : 1 ≤ X ^ (1 - 9 * δ) := Real.one_le_rpow hX (by linarith)
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL H)]
  calc
    _ ≤ L ^ A₀ * (3 * X ^ (1 - 9 * δ)) * X ^ (δ / 2) * L ^ H := by
      gcongr
      linarith
    _ = (96 * L ^ (A₀ + H)) * X ^ (1 - 9 * δ) * X ^ (δ / 2) / 32 := by
      rw [Real.rpow_add hL]
      ring
    _ ≤ X ^ (15 * δ / 2) * X ^ (1 - 9 * δ) * X ^ (δ / 2) / 32 := by
      gcongr
    _ = X ^ (1 - δ) / 32 := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 2
      ring
    _ ≤ M := hm

private theorem phase_error {L M A₁ : ℝ}
    (hL : 2 ≤ L) (hM : 0 ≤ M) (hA₁ : 0 < A₁) :
    (5 * M * L ^ (-(2 * A₁ + 12))) * (1 + L ^ A₁) ≤ M * L ^ (-A₁) := by
  have hl : 0 < L := by linarith
  have hu : 1 ≤ L ^ A₁ := Real.one_le_rpow (by linarith) hA₁.le
  have hv : 10 ≤ L ^ (12 : ℝ) := by
    have hp : (2 : ℝ) ^ (12 : ℕ) ≤ L ^ (12 : ℕ) := by gcongr
    rw [Real.rpow_ofNat]
    norm_num at hp
    linarith
  calc
    _ ≤ (5 * M * L ^ (-(2 * A₁ + 12))) * (2 * L ^ A₁) := by
      gcongr
      linarith
    _ = M * 10 * (L ^ (-(2 * A₁ + 12)) * L ^ A₁) := by ring
    _ ≤ M * L ^ (12 : ℝ) * (L ^ (-(2 * A₁ + 12)) * L ^ A₁) := by gcongr
    _ = M * L ^ (-A₁) := by
      rw [mul_assoc M, ← Real.rpow_add hl, ← Real.rpow_add hl]
      congr 2
      ring

theorem eventually_cond_bound {δ A₁ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1 / 10)
    (A₀ : ℝ) (hA₁ : 0 < A₁) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, (N : ℝ) ^ (1 - δ) / 32 ≤ M →
      let L := Real.log (N : ℝ)
      (4 * (M : ℝ) * L ^ (-(2 * A₁ + 12)) +
        L ^ A₀ * ((N : ℝ) ^ (1 - 9 * δ) + 2) * (N : ℝ) ^ (δ / 2)) *
          (1 + L ^ A₁) ≤ (M : ℝ) * L ^ (-A₁) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large_power hδ (A₀ + (2 * A₁ + 12)),
    eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop 2] with N hp hn hL
  intro M hm
  let L := Real.log (N : ℝ)
  have hl : 0 < L := by change 2 ≤ L at hL; linarith
  have he := divisor_error (by exact_mod_cast hn : 1 ≤ (N : ℝ)) hl hd hm hp
  refine le_trans ?_ (phase_error hL (Nat.cast_nonneg M) hA₁)
  apply mul_le_mul_of_nonneg_right _ (by change 0 ≤ 1 + L ^ A₁; positivity)
  linarith only [he]

private lemma scale_identity {L : ℝ} (hl : 0 < L) {h : ℕ} (hh : 2 ≤ h) :
    L ^ (-(2 * (h : ℝ) + 21)) * L ^ (5 : ℕ) =
      (L ^ (-9 : ℝ)) ^ 2 * ((L ^ (h - 1))⁻¹) ^ 2 := by
  rw [← Real.rpow_natCast L (h - 1), ← Real.rpow_neg hl.le,
    ← Real.rpow_mul_natCast hl.le, ← Real.rpow_mul_natCast hl.le,
    ← Real.rpow_natCast L 5, ← Real.rpow_add hl, ← Real.rpow_add hl]
  have h1 : 1 ≤ h := by omega
  rw [Nat.cast_sub h1]
  push_cast
  congr 1
  ring

private theorem arc_error {X L M B C : ℝ} {h k : ℕ} (hh : 2 ≤ h)
    (hx : 0 < X) (hl : 0 < L) (hm : 1 / 64 * X ≤ M * B)
    (hC : C < ((1 / 30 : ℝ) ^ k * (((8 : ℝ) ^ (h - 1))⁻¹) ^ 2 / 256) * L ^ 5) :
    C * X * L ^ (-(2 * (h : ℝ) + 21)) <
      M * B * (L ^ (-9 : ℝ)) ^ 2 * (1 / 30 : ℝ) ^ k *
        (((8 * L) ^ (h - 1))⁻¹) ^ 2 / 4 := by
  calc
    _ < (((1 / 30 : ℝ) ^ k * (((8 : ℝ) ^ (h - 1))⁻¹) ^ 2 / 256) * L ^ 5) *
        X * L ^ (-(2 * (h : ℝ) + 21)) := by gcongr
    _ = (1 / 64 * X) * (L ^ (-9 : ℝ)) ^ 2 * (1 / 30 : ℝ) ^ k *
        (((8 * L) ^ (h - 1))⁻¹) ^ 2 / 4 := by
      rw [mul_pow (8 : ℝ), mul_inv, mul_pow ((_ : ℝ)⁻¹)]
      linear_combination
        X * (1 / 30 : ℝ) ^ k * (((8 : ℝ) ^ (h - 1))⁻¹) ^ 2 / 256 *
          scale_identity hl hh
    _ ≤ _ := by gcongr

theorem eventually_arc_bound {h : ℕ} (hh : 2 ≤ h) (k : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ M B : ℕ, 1 / 64 * (N : ℝ) ≤ M * (B : ℝ) →
      let L := Real.log (N : ℝ)
      C * (N : ℝ) * L ^ (-(2 * (h : ℝ) + 21)) <
        (M : ℝ) * B * (L ^ (-9 : ℝ)) ^ 2 * (1 / 30 : ℝ) ^ k *
          (((8 * L) ^ (h - 1))⁻¹) ^ 2 / 4 := by
  let K := (1 / 30 : ℝ) ^ k * (((8 : ℝ) ^ (h - 1))⁻¹) ^ 2 / 256
  have hk : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (C / K), ht.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℕ)] with N hC hL hN
  intro M B hm
  refine arc_error hh (by exact_mod_cast hN) (by linarith) hm ?_
  calc
    C < K * Real.log (N : ℝ) := (div_lt_iff₀' hk).mp hC
    _ ≤ K * Real.log (N : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) hk.le

end PD334
