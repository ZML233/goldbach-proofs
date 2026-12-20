import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.ThreeAdicCurveX

/-!
# 3-Adic Chabauty-Coleman Main Export Module for Curves C and X

This module proves Disk 1 uniqueness and `X_rat_points_of_rank_le_one` on the horizontal-pair
curve `X`, and transitively re-exports `C_rat_points_of_rank_le_one` and `A_z_infinite_order`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open PowerSeries

private lemma omega0Num_neg {R : Type*} [CommRing R] (a b c d : R) :
    omega0Num a b (-c) (-d) = -omega0Num a b c d := by simp [omega0Num]; ring

private lemma omega1Num_neg {R : Type*} [CommRing R] (a b c d e f : R) :
    omega1Num a b c d (-e) (-f) = -omega1Num a b c d e f := by simp [omega1Num]; ring

private lemma abel_div_eq {R : Type*} [CommRing R] {a b r1 r2 i1 i2 : R}
    (h : a * r2 + (-b) * r1 = 0) (hi1 : r1 * i1 = 1) (hi2 : r2 * i2 = 1) :
    b * i2 = a * i1 := by
  linear_combination -i2 * i1 * h + a * i1 * hi2 - b * i2 * hi1

private lemma sub_neg_lin {R : Type*} [CommRing R] (A B C D : R) :
    A - ((-B) * C + (-D)) = A + (B * C + D) := by ring

/-! ### Section 4: Disk 1 `(u, Y, v) ≡ (0, 1, 2) (mod 3)` (Base `(0, 1, -1)`) -/

/-- Algebra for Disk 1: cubic `C₁ = (c₃ z + c₂) U_X + v` through `Phi(u, Y, v)`, `(0, 0)`, `(1, 1)`. -/
lemma c1_spec {R : Type*} [CommRing R] (u Y v inv2 invU0 invU1 invC3 : R)
    (h2 : 2 * inv2 = 1)
    (hU0 : (Y + 6 * u ^ 2) * invU0 = 1)
    (hU1 : (Y + 6 * u ^ 2 - 4 * u) * invU1 = 1)
    (hC3 : (4 * (1 - v) * invU1 - (-4 * v * invU0)) * invC3 = 1)
    (hY : Y ^ 2 = 20 * u ^ 4 - 16 * u ^ 3 + 1)
    (hv : v ^ 2 = 1 - WPolyR u Y) :
    let c2 : R := -4 * v * invU0
    let c3 : R := 4 * (1 - v) * invU1 - c2
    let w1 : R := (2 * c2 * c3 - c3 ^ 2 * u + 16) * invC3 ^ 2
    let w0 : R := (Y * c3 ^ 2 * inv2 ^ 2 + c2 ^ 2 - 2 * c2 * c3 * u +
      3 * c3 ^ 2 * u ^ 2 * inv2 - c3 ^ 2 * u + 16 * u - 16) * invC3 ^ 2
    let b2 : R := c2 - c3 * (u + 1)
    let b1 : R := c3 * ((Y + 6 * u ^ 2) * inv2 ^ 2) - c2 * (u + 1)
    let b0 : R := c2 * ((Y + 6 * u ^ 2) * inv2 ^ 2) + v
    let v1 : R := -(c3 * (w1 ^ 2 - w0) - b2 * w1 + b1)
    let v0 : R := -(c3 * w1 * w0 - b2 * w0 + b0)
    let C1 : Polynomial R := (Polynomial.C c3 * Polynomial.X + Polynomial.C c2) * PhiU u Y inv2 +
      Polynomial.C v
    let W1 : Polynomial R := Polynomial.X ^ 2 + Polynomial.C w1 * Polynomial.X + Polynomial.C w0
    let V1 : Polynomial R := Polynomial.C v1 * Polynomial.X + Polynomial.C v0
    C1 ^ 2 - fCurvePoly R =
      Polynomial.C (c3 ^ 2) * PhiU u Y inv2 * W1 * (Polynomial.X * (Polynomial.X - 1)) ∧
    C1 + V1 = (Polynomial.C c3 * Polynomial.X + Polynomial.C (b2 - c3 * w1)) * W1 ∧
    C1 - Polynomial.X =
      (Polynomial.C c3 * Polynomial.X + Polynomial.C (c2 - c3 * u)) *
        (Polynomial.X * (Polynomial.X - 1)) ∧
    W1 ∣ fCurvePoly R - V1 ^ 2 := by
  intro c2 c3 w1 w0 b2 b1 b0 v1 v0 C1 W1 V1
  have h4 : 4 * inv2 ^ 2 = 1 := by linear_combination (2 * inv2 + 1) * h2
  have hC3_sq : c3 ^ 2 * invC3 ^ 2 = 1 := by
    calc c3 ^ 2 * invC3 ^ 2 = (c3 * invC3) ^ 2 := by ring
      _ = 1 := by rw [hC3, one_pow]
  have hPhi_0 : (PhiU u Y inv2).eval 0 = (Y + 6 * u ^ 2) * inv2 ^ 2 := by
    simp [PhiU]
  have hPhi_1 : (PhiU u Y inv2).eval 1 = (Y + 6 * u ^ 2 - 4 * u) * inv2 ^ 2 := by
    simp only [PhiU, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, one_pow, mul_one]
    linear_combination u * h4
  have hc2_U0 : c2 * ((Y + 6 * u ^ 2) * inv2 ^ 2) + v = 0 := by
    simp only [c2]
    linear_combination -v * invU0 * (Y + 6 * u ^ 2) * h4 - v * hU0
  have hc32_U1 : (c3 + c2) * ((Y + 6 * u ^ 2 - 4 * u) * inv2 ^ 2) + v = 1 := by
    have hsum : c3 + c2 = 4 * (1 - v) * invU1 := by simp only [c3]; ring
    rw [hsum]
    linear_combination (1 - v) * invU1 * (Y + 6 * u ^ 2 - 4 * u) * h4 + (1 - v) * hU1
  have hC1_0 : C1.eval 0 = 0 := by
    simp only [C1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, zero_add, hPhi_0]
    exact hc2_U0
  have hC1_1 : C1.eval 1 = 1 := by
    simp only [C1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one, hPhi_1]
    exact hc32_U1
  have hC1_exp : C1 = Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
      Polynomial.C b1 * Polynomial.X + Polynomial.C b0 := by
    simp only [C1, PhiU, b2, b1, b0, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
      map_ofNat]; ring
  have hC1_V1 : C1 + V1 = (Polynomial.C c3 * Polynomial.X + Polynomial.C (b2 - c3 * w1)) * W1 := by
    rw [hC1_exp]
    simp only [V1, W1, v1, v0, map_add, map_sub, map_mul, map_neg, map_pow]; ring
  have hC1_mX : C1 - Polynomial.X =
      (Polynomial.C c3 * Polynomial.X + Polynomial.C (c2 - c3 * u)) *
        (Polynomial.X * (Polynomial.X - 1)) := by
    have hlin : b1 - 1 + (c2 - c3 * u) = 0 := by
      have h1 := hc32_U1
      have h2' := hc2_U0
      simp only [b1]
      linear_combination h1 - h2' + (c3 + c2) * u * h4
    have hdiff : C1 - Polynomial.X -
        (Polynomial.C c3 * Polynomial.X + Polynomial.C (c2 - c3 * u)) *
          (Polynomial.X * (Polynomial.X - 1)) =
        Polynomial.C (b1 - 1 + (c2 - c3 * u)) * Polynomial.X + Polynomial.C b0 := by
      rw [hC1_exp]
      simp only [b2, map_add, map_sub, map_mul, map_one]; ring
    have hb0 : b0 = 0 := hc2_U0
    exact sub_eq_zero.mp (by rw [hdiff, hlin, hb0]; simp)
  have hPhiQ_eq := Phi_eq u Y v inv2 h2 hY hv
  have hC1_sq_fac : C1 ^ 2 - fCurvePoly R =
      PhiU u Y inv2 * (-PhiQ u Y +
        Polynomial.C (2 * v) * (Polynomial.C c3 * Polynomial.X + Polynomial.C c2) +
        (Polynomial.C c3 * Polynomial.X + Polynomial.C c2) ^ 2 * PhiU u Y inv2) := by
    have h1 : C1 ^ 2 - fCurvePoly R =
        -(fCurvePoly R - (Polynomial.C v) ^ 2) +
          PhiU u Y inv2 * (Polynomial.C (2 * v) * (Polynomial.C c3 * Polynomial.X + Polynomial.C c2) +
            (Polynomial.C c3 * Polynomial.X + Polynomial.C c2) ^ 2 * PhiU u Y inv2) := by
      simp only [C1, map_mul, map_ofNat]; ring
    rw [h1, hPhiQ_eq]; ring
  set Δ : Polynomial R :=
    (-PhiQ u Y + Polynomial.C (2 * v) * (Polynomial.C c3 * Polynomial.X + Polynomial.C c2) +
      (Polynomial.C c3 * Polynomial.X + Polynomial.C c2) ^ 2 * PhiU u Y inv2) -
    Polynomial.C (c3 ^ 2) * W1 * (Polynomial.X * (Polynomial.X - 1))
  have hΔ_lin : Δ = Polynomial.C (Δ.coeff 1) * Polynomial.X + Polynomial.C (Δ.coeff 0) := by
    have hΔ_exp : Δ =
        Polynomial.C (-( -16) + 2 * c2 * c3 - c3 ^ 2 * (u + 1) - c3 ^ 2 * (w1 - 1)) * Polynomial.X ^ 3 +
        Polynomial.C (-(32 - 16 * u) + c2 ^ 2 - 2 * c2 * c3 * (u + 1) +
          c3 ^ 2 * ((Y + 6 * u ^ 2) * inv2 ^ 2) - c3 ^ 2 * (w0 - w1)) * Polynomial.X ^ 2 +
        Polynomial.C (-(4 * Y + 8 * u ^ 2 + 16 * u - 16) + 2 * v * c3 - c2 ^ 2 * (u + 1) +
          2 * c2 * c3 * ((Y + 6 * u ^ 2) * inv2 ^ 2) + c3 ^ 2 * w0) * Polynomial.X +
        Polynomial.C (-(8 * Y * u - 4 * Y + 32 * u ^ 3 - 24 * u ^ 2) + 2 * v * c2 +
          c2 ^ 2 * ((Y + 6 * u ^ 2) * inv2 ^ 2)) := by
      simp only [Δ, PhiQ, PhiU, W1, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
        map_ofNat]; ring
    have hc3_coeff : -(-16) + 2 * c2 * c3 - c3 ^ 2 * (u + 1) - c3 ^ 2 * (w1 - 1) = 0 := by
      simp only [w1]
      linear_combination -(2 * c2 * c3 - c3 ^ 2 * u + 16) * hC3_sq
    have hc2_coeff : -(32 - 16 * u) + c2 ^ 2 - 2 * c2 * c3 * (u + 1) +
        c3 ^ 2 * ((Y + 6 * u ^ 2) * inv2 ^ 2) - c3 ^ 2 * (w0 - w1) = 0 := by
      simp only [w0, w1]
      linear_combination -(Y * c3 ^ 2 * inv2 ^ 2 + c2 ^ 2 - 2 * c2 * c3 * u +
        3 * c3 ^ 2 * u ^ 2 * inv2 - c3 ^ 2 * u + 16 * u - 16) * hC3_sq +
        (2 * c2 * c3 - c3 ^ 2 * u + 16) * hC3_sq +
        3 * c3 ^ 2 * u ^ 2 * inv2 * h2
    rw [hΔ_exp, hc3_coeff, hc2_coeff]
    simp only [map_zero, zero_mul, zero_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      mul_one, mul_zero, add_zero]
  have hPhiΔ_rel : PhiU u Y inv2 * Δ =
      (C1 ^ 2 - fCurvePoly R) -
        Polynomial.C (c3 ^ 2) * PhiU u Y inv2 * W1 * (Polynomial.X * (Polynomial.X - 1)) := by
    calc PhiU u Y inv2 * Δ
        = PhiU u Y inv2 * (-PhiQ u Y +
            Polynomial.C (2 * v) * (Polynomial.C c3 * Polynomial.X + Polynomial.C c2) +
            (Polynomial.C c3 * Polynomial.X + Polynomial.C c2) ^ 2 * PhiU u Y inv2) -
          Polynomial.C (c3 ^ 2) * PhiU u Y inv2 * W1 * (Polynomial.X * (Polynomial.X - 1)) := by
            simp only [Δ]; ring
      _ = _ := by rw [← hC1_sq_fac]
  have hΔ_eval0 : Δ.eval 0 = 0 := by
    have he := congrArg (Polynomial.eval 0) hPhiΔ_rel
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hC1_0, zero_mul, mul_zero, sub_zero, hPhi_0] at he
    have hf0 : (fCurvePoly R).eval 0 = 0 := by simp [fCurvePoly]
    rw [hf0, zero_pow (by decide : 2 ≠ 0), sub_self] at he
    have hunit : (4 * invU0) * ((Y + 6 * u ^ 2) * inv2 ^ 2) = 1 := by
      calc (4 * invU0) * ((Y + 6 * u ^ 2) * inv2 ^ 2)
          = (4 * inv2 ^ 2) * ((Y + 6 * u ^ 2) * invU0) := by ring
        _ = 1 := by rw [h4, hU0, mul_one]
    calc Δ.eval 0 = 1 * Δ.eval 0 := (one_mul _).symm
      _ = ((4 * invU0) * ((Y + 6 * u ^ 2) * inv2 ^ 2)) * Δ.eval 0 := by rw [hunit]
      _ = (4 * invU0) * (((Y + 6 * u ^ 2) * inv2 ^ 2) * Δ.eval 0) := by ring
      _ = 0 := by rw [he, mul_zero]
  have hΔ_eval1 : Δ.eval 1 = 0 := by
    have he := congrArg (Polynomial.eval 1) hPhiΔ_rel
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, hC1_1, sub_self, mul_zero, sub_zero, hPhi_1] at he
    have hf1 : (fCurvePoly R).eval 1 = 1 := by simp [fCurvePoly]
    rw [hf1, one_pow, sub_self] at he
    have hunit : (4 * invU1) * ((Y + 6 * u ^ 2 - 4 * u) * inv2 ^ 2) = 1 := by
      calc (4 * invU1) * ((Y + 6 * u ^ 2 - 4 * u) * inv2 ^ 2)
          = (4 * inv2 ^ 2) * ((Y + 6 * u ^ 2 - 4 * u) * invU1) := by ring
        _ = 1 := by rw [h4, hU1, mul_one]
    calc Δ.eval 1 = 1 * Δ.eval 1 := (one_mul _).symm
      _ = ((4 * invU1) * ((Y + 6 * u ^ 2 - 4 * u) * inv2 ^ 2)) * Δ.eval 1 := by rw [hunit]
      _ = (4 * invU1) * (((Y + 6 * u ^ 2 - 4 * u) * inv2 ^ 2) * Δ.eval 1) := by ring
      _ = 0 := by rw [he, mul_zero]
  have hΔ0 : Δ.coeff 0 = 0 := by
    rw [hΔ_lin] at hΔ_eval0; simpa using hΔ_eval0
  have hΔ1 : Δ.coeff 1 = 0 := by
    rw [hΔ_lin, hΔ0] at hΔ_eval1; simpa using hΔ_eval1
  have hΔ_zero : Δ = 0 := by rw [hΔ_lin, hΔ1, hΔ0]; simp
  have hfac : C1 ^ 2 - fCurvePoly R =
      Polynomial.C (c3 ^ 2) * PhiU u Y inv2 * W1 * (Polynomial.X * (Polynomial.X - 1)) := by
    rw [hC1_sq_fac]
    have h := sub_eq_zero.mp hΔ_zero
    rw [h]; ring
  have hdvd : W1 ∣ fCurvePoly R - V1 ^ 2 := by
    refine ⟨(Polynomial.C c3 * Polynomial.X + Polynomial.C (b2 - c3 * w1)) * (C1 - V1) -
      Polynomial.C (c3 ^ 2) * PhiU u Y inv2 * (Polynomial.X * (Polynomial.X - 1)), ?_⟩
    linear_combination -hfac + (C1 - V1) * hC1_V1
  exact ⟨hfac, hC1_V1, hC1_mX, hdvd⟩

/-- Canonical `ChartW` point associated to `(uZ, YZ, vZ)` in Disk 1 `(0, 1, 2)`. -/
noncomputable def c1_chartW (uZ YZ vZ : Z3)
    (hu_mod : PadicInt.toZMod uZ = 0)
    (hY_mod : PadicInt.toZMod YZ = 1)
    (hv_mod : PadicInt.toZMod vZ = 2)
    (hYZ_sq : YZ ^ 2 = 20 * uZ ^ 4 - 16 * uZ ^ 3 + 1)
    (hvZ_sq : vZ ^ 2 = 1 - WPolyR uZ YZ) : ChartW :=
  have hU0_mod : PadicInt.toZMod (YZ + 6 * uZ ^ 2) = 1 := by
    simp only [map_add, map_mul, map_pow, map_ofNat, hu_mod, hY_mod]; decide
  have hU1_mod : PadicInt.toZMod (YZ + 6 * uZ ^ 2 - 4 * uZ) = 1 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hu_mod, hY_mod]; decide
  have hU0_ne : PadicInt.toZMod (YZ + 6 * uZ ^ 2) ≠ 0 := by rw [hU0_mod]; decide
  have hU1_ne : PadicInt.toZMod (YZ + 6 * uZ ^ 2 - 4 * uZ) ≠ 0 := by rw [hU1_mod]; decide
  let invU0Z := invUnitZ3 hU0_ne
  let invU1Z := invUnitZ3 hU1_ne
  have hi0_m : PadicInt.toZMod invU0Z = 1 := toZMod_invUnitZ3_of_eq_one hU0_mod hU0_ne
  have hi1_m : PadicInt.toZMod invU1Z = 1 := toZMod_invUnitZ3_of_eq_one hU1_mod hU1_ne
  let c2Z := -4 * vZ * invU0Z
  let c3Z := 4 * (1 - vZ) * invU1Z - c2Z
  have hc2_m : PadicInt.toZMod c2Z = 1 := by
    simp only [c2Z, map_mul, map_neg, map_ofNat, hv_mod, hi0_m]; decide
  have hc3_m : PadicInt.toZMod c3Z = 1 := by
    simp only [c3Z, map_sub, map_mul, map_one, map_ofNat, hv_mod, hi1_m, hc2_m]; decide
  have hc3_ne : PadicInt.toZMod c3Z ≠ 0 := by rw [hc3_m]; decide
  let invC3Z := invUnitZ3 hc3_ne
  have hi3_m : PadicInt.toZMod invC3Z = 1 := toZMod_invUnitZ3_of_eq_one hc3_m hc3_ne
  let w1Z := (2 * c2Z * c3Z - c3Z ^ 2 * uZ + 16) * invC3Z ^ 2
  let w0Z := (YZ * c3Z ^ 2 * inv2Z3 ^ 2 + c2Z ^ 2 - 2 * c2Z * c3Z * uZ +
    3 * c3Z ^ 2 * uZ ^ 2 * inv2Z3 - c3Z ^ 2 * uZ + 16 * uZ - 16) * invC3Z ^ 2
  let b2Z := c2Z - c3Z * (uZ + 1)
  let b1Z := c3Z * ((YZ + 6 * uZ ^ 2) * inv2Z3 ^ 2) - c2Z * (uZ + 1)
  let b0Z := c2Z * ((YZ + 6 * uZ ^ 2) * inv2Z3 ^ 2) + vZ
  let v1Z := -(c3Z * (w1Z ^ 2 - w0Z) - b2Z * w1Z + b1Z)
  let v0Z := -(c3Z * w1Z * w0Z - b2Z * w0Z + b0Z)
  have hw1_m : PadicInt.toZMod w1Z = 0 := by
    simp only [w1Z, map_add, map_sub, map_mul, map_pow, map_ofNat, hc2_m, hc3_m, hu_mod, hi3_m]; decide
  have hw0_m : PadicInt.toZMod w0Z = 1 := by
    simp only [w0Z, map_add, map_sub, map_mul, map_pow, map_ofNat, hY_mod, hc2_m, hc3_m, hu_mod,
      toZMod_inv2Z3, hi3_m]; decide
  have hb2_m : PadicInt.toZMod b2Z = 0 := by
    simp only [b2Z, map_sub, map_mul, map_add, map_one, hc2_m, hc3_m, hu_mod]; decide
  have hb1_m : PadicInt.toZMod b1Z = 0 := by
    simp only [b1Z, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, hc2_m, hc3_m, hY_mod,
      hu_mod, toZMod_inv2Z3]; decide
  have hb0_m : PadicInt.toZMod b0Z = 0 := by
    simp only [b0Z, map_add, map_mul, map_pow, map_ofNat, hc2_m, hY_mod, hu_mod, toZMod_inv2Z3,
      hv_mod]; decide
  have hv1_m : PadicInt.toZMod v1Z = 1 := by
    simp only [v1Z, map_neg, map_add, map_sub, map_mul, map_pow, hc3_m, hw1_m, hw0_m, hb2_m, hb1_m]; decide
  have hv0_m : PadicInt.toZMod v0Z = 0 := by
    simp only [v0Z, map_neg, map_add, map_sub, map_mul, hc3_m, hw1_m, hw0_m, hb2_m, hb0_m]; decide
  have hspecZ := c1_spec uZ YZ vZ inv2Z3 invU0Z invU1Z invC3Z two_mul_inv2Z3
    (mul_invUnitZ3 hU0_ne) (mul_invUnitZ3 hU1_ne) (mul_invUnitZ3 hc3_ne) hYZ_sq hvZ_sq
  { w₁ := w1Z, w₀ := w0Z, v₁ := v1Z, v₀ := v0Z
    hw₁ := hw1_m, hw₀ := hw0_m, hv₁ := hv1_m, hv₀ := hv0_m
    hdvd := hspecZ.2.2.2 }

/-- Reusable Chart-`W` + `ChartUQ` lift for any rational point in Disk 1 `(0, 1, 2)`. -/
lemma c1_point_lift {u Y v : ℚ} (hon : OnCurveX u Y v)
    (hu_int : ‖(u : Q3)‖ ≤ 1) (hY_int : ‖(Y : Q3)‖ ≤ 1) (hv_int : ‖(v : Q3)‖ ≤ 1)
    (hu_mod : PadicInt.toZMod (ratToZ3 u hu_int) = 0)
    (hY_mod : PadicInt.toZMod (ratToZ3 Y hY_int) = 1)
    (hv_mod : PadicInt.toZMod (ratToZ3 v hv_int) = 2)
    (hYZ_sq : (ratToZ3 Y hY_int) ^ 2 = 20 * (ratToZ3 u hu_int) ^ 4 - 16 * (ratToZ3 u hu_int) ^ 3 + 1)
    (hvZ_sq : (ratToZ3 v hv_int) ^ 2 = 1 - WPolyR (ratToZ3 u hu_int) (ratToZ3 Y hY_int)) :
    ∃ r : ChartUQ,
      r.toChartU = step2_W_U (c1_chartW (ratToZ3 u hu_int) (ratToZ3 Y hY_int) (ratToZ3 v hv_int)
        hu_mod hY_mod hv_mod hYZ_sq hvZ_sq) ∧
      IdealEquiv
        (mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) *
          (mumfordIdeal (Polynomial.X * (Polynomial.X - 1)) Polynomial.X *
           mumfordIdeal E0UQ.U (-E0UQ.V)))
        r.toIdeal := by
  set uZ := ratToZ3 u hu_int
  set YZ := ratToZ3 Y hY_int
  set vZ := ratToZ3 v hv_int
  have hinv2_Q : ((1 / 2 : ℚ) : Q3) = (inv2Z3 : Q3) := by
    have h2 := two_mul_inv2Z3_Q3; push_cast; linear_combination -(1 / 2 : Q3) * h2
  have hU0_mod : PadicInt.toZMod (YZ + 6 * uZ ^ 2) = 1 := by
    simp only [map_add, map_mul, map_pow, map_ofNat, hu_mod, hY_mod]; decide
  have hU1_mod : PadicInt.toZMod (YZ + 6 * uZ ^ 2 - 4 * uZ) = 1 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hu_mod, hY_mod]; decide
  have hU0_ne : PadicInt.toZMod (YZ + 6 * uZ ^ 2) ≠ 0 := by rw [hU0_mod]; decide
  have hU1_ne : PadicInt.toZMod (YZ + 6 * uZ ^ 2 - 4 * uZ) ≠ 0 := by rw [hU1_mod]; decide
  set invU0Z := invUnitZ3 hU0_ne
  set invU1Z := invUnitZ3 hU1_ne
  have hi0_m : PadicInt.toZMod invU0Z = 1 := toZMod_invUnitZ3_of_eq_one hU0_mod hU0_ne
  have hi1_m : PadicInt.toZMod invU1Z = 1 := toZMod_invUnitZ3_of_eq_one hU1_mod hU1_ne
  set c2Z := -4 * vZ * invU0Z
  set c3Z := 4 * (1 - vZ) * invU1Z - c2Z
  have hc2_m : PadicInt.toZMod c2Z = 1 := by
    simp only [c2Z, map_mul, map_neg, map_ofNat, hv_mod, hi0_m]; decide
  have hc3_m : PadicInt.toZMod c3Z = 1 := by
    simp only [c3Z, map_sub, map_mul, map_one, map_ofNat, hv_mod, hi1_m, hc2_m]; decide
  have hc3_ne : PadicInt.toZMod c3Z ≠ 0 := by rw [hc3_m]; decide
  set invC3Z := invUnitZ3 hc3_ne
  set w1Z := (2 * c2Z * c3Z - c3Z ^ 2 * uZ + 16) * invC3Z ^ 2
  set w0Z := (YZ * c3Z ^ 2 * inv2Z3 ^ 2 + c2Z ^ 2 - 2 * c2Z * c3Z * uZ +
    3 * c3Z ^ 2 * uZ ^ 2 * inv2Z3 - c3Z ^ 2 * uZ + 16 * uZ - 16) * invC3Z ^ 2
  set b2Z := c2Z - c3Z * (uZ + 1)
  set b1Z := c3Z * ((YZ + 6 * uZ ^ 2) * inv2Z3 ^ 2) - c2Z * (uZ + 1)
  set b0Z := c2Z * ((YZ + 6 * uZ ^ 2) * inv2Z3 ^ 2) + vZ
  set v1Z := -(c3Z * (w1Z ^ 2 - w0Z) - b2Z * w1Z + b1Z)
  set v0Z := -(c3Z * w1Z * w0Z - b2Z * w0Z + b0Z)
  set wZ : ChartW := c1_chartW uZ YZ vZ hu_mod hY_mod hv_mod hYZ_sq hvZ_sq
  have hwZ_fields : wZ.w₁ = w1Z ∧ wZ.w₀ = w0Z ∧ wZ.v₁ = v1Z ∧ wZ.v₀ = v0Z :=
    ⟨rfl, rfl, rfl, rfl⟩
  -- Rational counterparts
  set U0Q : ℚ := Y + 6 * u ^ 2
  set U1Q : ℚ := Y + 6 * u ^ 2 - 4 * u
  have hU0_Q : (U0Q : Q3) = ((YZ + 6 * uZ ^ 2 : Z3) : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [U0Q, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      map_add, map_mul, map_pow, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, uZ, YZ]
  have hU1_Q : (U1Q : Q3) = ((YZ + 6 * uZ ^ 2 - 4 * uZ : Z3) : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [U1Q, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      map_add, map_sub, map_mul, map_pow, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, uZ, YZ]
  have hU0Q_ne : U0Q ≠ 0 := fun h0 => by
    have hZ : YZ + 6 * uZ ^ 2 = 0 := PadicInt.coe_inj.mp (by rw [← hU0_Q, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hU0_ne (by rw [hZ, map_zero])
  have hU1Q_ne : U1Q ≠ 0 := fun h0 => by
    have hZ : YZ + 6 * uZ ^ 2 - 4 * uZ = 0 := PadicInt.coe_inj.mp (by rw [← hU1_Q, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hU1_ne (by rw [hZ, map_zero])
  have hinvU0_Q : ((U0Q⁻¹ : ℚ) : Q3) = (invU0Z : Q3) := by
    have hmul : (U0Q : Q3) * (invU0Z : Q3) = 1 := by
      rw [hU0_Q, ← PadicInt.coe_mul, mul_invUnitZ3 hU0_ne, PadicInt.coe_one]
    have hq : (U0Q : Q3) * ((U0Q⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hU0Q_ne, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  have hinvU1_Q : ((U1Q⁻¹ : ℚ) : Q3) = (invU1Z : Q3) := by
    have hmul : (U1Q : Q3) * (invU1Z : Q3) = 1 := by
      rw [hU1_Q, ← PadicInt.coe_mul, mul_invUnitZ3 hU1_ne, PadicInt.coe_one]
    have hq : (U1Q : Q3) * ((U1Q⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hU1Q_ne, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  set c2Q : ℚ := -4 * v * U0Q⁻¹
  set c3Q : ℚ := 4 * (1 - v) * U1Q⁻¹ - c2Q
  have hc2_Q : (c2Q : Q3) = (c2Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [c2Q, c2Z, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, map_mul, map_neg, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hinvU0_Q, vZ]
  have hc3_Q : (c3Q : Q3) = (c3Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [c3Q, c3Z, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat,
      map_sub, map_mul, map_one, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hinvU1_Q, hc2_Q, vZ]
  have hc3Q_ne : c3Q ≠ 0 := fun h0 => by
    have hZ : c3Z = 0 := PadicInt.coe_inj.mp (by rw [← hc3_Q, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hc3_ne (by rw [hZ, map_zero])
  have hinvC3_Q : ((c3Q⁻¹ : ℚ) : Q3) = (invC3Z : Q3) := by
    have hmul : (c3Q : Q3) * (invC3Z : Q3) = 1 := by
      rw [hc3_Q, ← PadicInt.coe_mul, mul_invUnitZ3 hc3_ne, PadicInt.coe_one]
    have hq : (c3Q : Q3) * ((c3Q⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hc3Q_ne, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  set w1Q : ℚ := (2 * c2Q * c3Q - c3Q ^ 2 * u + 16) * c3Q⁻¹ ^ 2
  set w0Q : ℚ := (Y * c3Q ^ 2 * (1 / 2 : ℚ) ^ 2 + c2Q ^ 2 - 2 * c2Q * c3Q * u +
    3 * c3Q ^ 2 * u ^ 2 * (1 / 2 : ℚ) - c3Q ^ 2 * u + 16 * u - 16) * c3Q⁻¹ ^ 2
  set b2Q : ℚ := c2Q - c3Q * (u + 1)
  set b1Q : ℚ := c3Q * ((Y + 6 * u ^ 2) * (1 / 2 : ℚ) ^ 2) - c2Q * (u + 1)
  set b0Q : ℚ := c2Q * ((Y + 6 * u ^ 2) * (1 / 2 : ℚ) ^ 2) + v
  set v1Q : ℚ := -(c3Q * (w1Q ^ 2 - w0Q) - b2Q * w1Q + b1Q)
  set v0Q : ℚ := -(c3Q * w1Q * w0Q - b2Q * w0Q + b0Q)
  have hw1_Q : (w1Q : Q3) = (w1Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [w1Q, w1Z, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      map_add, map_sub, map_mul, map_pow, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hc2_Q, hc3_Q, hinvC3_Q, uZ]
  have hw0_Q : (w0Q : Q3) = (w0Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [w0Q, w0Z, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      map_add, map_sub, map_mul, map_pow, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hc2_Q, hc3_Q, hinvC3_Q, hinv2_Q, uZ, YZ]
  have hb2_Q : (b2Q : Q3) = (b2Z : Q3) := by
    simp only [b2Q, b2Z, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_one,
      PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_one,
      ratToZ3_coe, hc2_Q, hc3_Q, uZ]
  have hb1_Q : (b1Q : Q3) = (b1Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [b1Q, b1Z, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_one,
      Rat.cast_ofNat, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hc2_Q, hc3_Q, hinv2_Q, uZ, YZ]
  have hb0_Q : (b0Q : Q3) = (b0Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [b0Q, b0Z, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      map_add, map_mul, map_pow, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hc2_Q, hinv2_Q, uZ, YZ, vZ]
  have hv1_Q : (v1Q : Q3) = (v1Z : Q3) := by
    simp only [v1Q, v1Z, Rat.cast_neg, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      PadicInt.coe_neg, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow,
      hc3_Q, hw1_Q, hw0_Q, hb2_Q, hb1_Q]
  have hv0_Q : (v0Q : Q3) = (v0Z : Q3) := by
    simp only [v0Q, v0Z, Rat.cast_neg, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      PadicInt.coe_neg, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul,
      hc3_Q, hw1_Q, hw0_Q, hb2_Q, hb0_Q]
  have hspecQ := c1_spec u Y v (1 / 2 : ℚ) U0Q⁻¹ U1Q⁻¹ c3Q⁻¹
    (by norm_num) (mul_inv_cancel₀ hU0Q_ne) (mul_inv_cancel₀ hU1Q_ne) (mul_inv_cancel₀ hc3Q_ne)
    hon.1 hon.2
  dsimp only at hspecQ
  set WQ : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C w1Q * Polynomial.X + Polynomial.C w0Q
  set VWQ : Polynomial ℚ := Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q
  obtain ⟨r, hr_U, hr_id⟩ := step2_ChartW_to_ChartUQ (w1Q := w1Q) (w0Q := w0Q)
    (v1Q := v1Q) (v0Q := v0Q) wZ
    (by rw [hwZ_fields.1]; exact hw1_Q) (by rw [hwZ_fields.2.1]; exact hw0_Q)
    (by rw [hwZ_fields.2.2.1]; exact hv1_Q) (by rw [hwZ_fields.2.2.2]; exact hv0_Q)
    (by rw [fCurve_eq_fCurvePoly]; exact hspecQ.2.2.2)
  refine ⟨r, hr_U, ?_⟩
  -- Step 1 ideal equivalence: `mumfordIdeal PhiU v * mumfordIdeal (X*(X-1)) X ~ mumfordIdeal WQ VWQ`
  set C1Q : Polynomial ℚ :=
    (Polynomial.C c3Q * Polynomial.X + Polynomial.C c2Q) * PhiU u Y (1 / 2 : ℚ) + Polynomial.C v
  have hcopQ : ∃ S₁ S₂ : Polynomial ℚ,
      S₁ * PhiU u Y (1 / 2 : ℚ) + S₂ * (Polynomial.X * (Polynomial.X - 1)) = 1 := by
    have hX1 : Polynomial.X * (Polynomial.X - 1 : Polynomial ℚ) =
        Polynomial.X ^ 2 + Polynomial.C (-1 : ℚ) * Polynomial.X + Polynomial.C (0 : ℚ) := by
      simp; ring
    have hres : quadRes (-1 : ℚ) 0 (-(u + 1) - (-1)) ((Y + 6 * u ^ 2) * (1 / 2 : ℚ) ^ 2 - 0) *
        (16 * U0Q⁻¹ * U1Q⁻¹) = 1 := by
      have hq : quadRes (-1 : ℚ) 0 (-(u + 1) - (-1)) ((Y + 6 * u ^ 2) * (1 / 2 : ℚ) ^ 2 - 0) =
          U0Q * U1Q / 16 := by
        simp only [quadRes, U0Q, U1Q]; ring
      rw [hq]
      calc U0Q * U1Q / 16 * (16 * U0Q⁻¹ * U1Q⁻¹)
          = (U0Q * U0Q⁻¹) * (U1Q * U1Q⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hU0Q_ne, mul_inv_cancel₀ hU1Q_ne, mul_one]
    have hcop := quad_coprime_of_res_unit (-(u + 1)) ((Y + 6 * u ^ 2) * (1 / 2 : ℚ) ^ 2) (-1) 0
      (16 * U0Q⁻¹ * U1Q⁻¹) hres
    rw [← hX1] at hcop
    exact ⟨_, _, hcop⟩
  obtain ⟨S1Q, S2Q, hcopQ'⟩ := hcopQ
  have hfacQ : C1Q ^ 2 - fCurve =
      Polynomial.C (c3Q ^ 2) * (PhiU u Y (1 / 2 : ℚ) * (Polynomial.X * (Polynomial.X - 1))) * WQ := by
    have h := hspecQ.1
    rw [← fCurve_eq_fCurvePoly] at h
    linear_combination h
  have hmulQ : mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) *
      mumfordIdeal (Polynomial.X * (Polynomial.X - 1)) Polynomial.X =
      mumfordIdeal (PhiU u Y (1 / 2 : ℚ) * (Polynomial.X * (Polynomial.X - 1))) C1Q := by
    exact mumfordIdeal_mul_of_coprime (S₁ := S1Q) (S₂ := S2Q) (S₃ := 0)
      ⟨Polynomial.C c3Q * Polynomial.X + Polynomial.C c2Q, by simp only [C1Q]; ring⟩
      ⟨Polynomial.C c3Q * Polynomial.X + Polynomial.C (c2Q - c3Q * u), by
        rw [mul_comm]; exact hspecQ.2.2.1⟩
      ⟨-Polynomial.C (c3Q ^ 2) * WQ, by linear_combination -hfacQ⟩
      (by rw [zero_mul, add_zero]; exact hcopQ')
  have hWQ_ne : WQ ≠ 0 := fun h0 => by
    have h := congrArg (fun P => P.coeff 2) h0
    simp only [WQ, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h
    norm_num at h
  have hstep1 : IdealEquiv
      (mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) *
        mumfordIdeal (Polynomial.X * (Polynomial.X - 1)) Polynomial.X)
      (mumfordIdeal WQ VWQ) := by
    rw [hmulQ]
    exact mumfordIdeal_reduce (pow_ne_zero 2 hc3Q_ne) hWQ_ne hfacQ
      ⟨-(Polynomial.C c3Q * Polynomial.X + Polynomial.C (b2Q - c3Q * w1Q)), by
        linear_combination -hspecQ.2.1⟩
  rw [← mul_assoc]
  exact ta_idealEquiv_trans (ta_idealEquiv_mul hstep1 (ta_idealEquiv_refl _)) hr_id

/-- Ideal relation in Disk 1: proves `logOmega (step2_W_U (c1_chartW R)) = logOmega (step2_W_U (c1_chartW R₀))`. -/
lemma X_disk1_ideal_log (hrank : RankLeOneOnFZ) {u Y v : ℚ} (hon : OnCurveX u Y v)
    (hu_int : ‖(u : Q3)‖ ≤ 1) (hY_int : ‖(Y : Q3)‖ ≤ 1) (hv_int : ‖(v : Q3)‖ ≤ 1)
    (hu_mod : PadicInt.toZMod (ratToZ3 u hu_int) = 0)
    (hY_mod : PadicInt.toZMod (ratToZ3 Y hY_int) = 1)
    (hv_mod : PadicInt.toZMod (ratToZ3 v hv_int) = 2)
    (hYZ_sq : (ratToZ3 Y hY_int) ^ 2 = 20 * (ratToZ3 u hu_int) ^ 4 - 16 * (ratToZ3 u hu_int) ^ 3 + 1)
    (hvZ_sq : (ratToZ3 v hv_int) ^ 2 = 1 - WPolyR (ratToZ3 u hu_int) (ratToZ3 Y hY_int)) :
    logOmega (step2_W_U (c1_chartW (ratToZ3 u hu_int) (ratToZ3 Y hY_int) (ratToZ3 v hv_int)
        hu_mod hY_mod hv_mod hYZ_sq hvZ_sq)) -
      logOmega (step2_W_U (c1_chartW 0 1 (-1) (by simp) (by simp)
        (by rw [map_neg, map_one]; decide) (by ring) (by simp [WPolyR]))) = 0 := by
  obtain ⟨rR, hrR_U, hrR_id⟩ :=
    c1_point_lift hon hu_int hY_int hv_int hu_mod hY_mod hv_mod hYZ_sq hvZ_sq
  have h0_int : ‖((0 : ℚ) : Q3)‖ ≤ 1 := by simp
  have h1_int : ‖((1 : ℚ) : Q3)‖ ≤ 1 := by simp
  have hm1_int : ‖((-1 : ℚ) : Q3)‖ ≤ 1 := by simp
  have h0Z : ratToZ3 (0 : ℚ) h0_int = 0 := PadicInt.coe_inj.mp (by simp)
  have h1Z : ratToZ3 (1 : ℚ) h1_int = 1 := PadicInt.coe_inj.mp (by simp)
  have hm1Z : ratToZ3 (-1 : ℚ) hm1_int = -1 := PadicInt.coe_inj.mp (by simp)
  have h0_mod : PadicInt.toZMod (ratToZ3 (0 : ℚ) h0_int) = 0 := by rw [h0Z, map_zero]
  have h1_mod : PadicInt.toZMod (ratToZ3 (1 : ℚ) h1_int) = 1 := by rw [h1Z, map_one]
  have hm1_mod : PadicInt.toZMod (ratToZ3 (-1 : ℚ) hm1_int) = 2 := by
    rw [hm1Z, map_neg, map_one]; decide
  have hon0 : OnCurveX 0 1 (-1) := by simp [OnCurveX, WPoly]
  obtain ⟨hY0_sq, hv0_sq⟩ := X_eq_Z3 hon0 h0_int h1_int hm1_int
  obtain ⟨r0, hr0_U, hr0_id⟩ :=
    c1_point_lift hon0 h0_int h1_int hm1_int h0_mod h1_mod hm1_mod hY0_sq hv0_sq
  set PhiU0 : Polynomial ℚ := PhiU 0 1 (1 / 2 : ℚ)
  have hPhiU_ne : PhiU u Y (1 / 2 : ℚ) ≠ 0 := fun h0 => by
    have h := congrArg (fun P => P.coeff 2) h0
    simp only [PhiU, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h
    norm_num at h
  have hPhiU0_ne : PhiU0 ≠ 0 := fun h0 => by
    have h := congrArg (fun P => P.coeff 2) h0
    simp only [PhiU0, PhiU, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h
    norm_num at h
  set I : Ideal (CoordRing fCurve) :=
    mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) * mumfordIdeal PhiU0 (Polynomial.C (1 : ℚ))
  have hI_ne : I ≠ ⊥ := ideal_mul_ne_bot (mumfordIdeal_ne_bot hPhiU_ne) (mumfordIdeal_ne_bot hPhiU0_ne)
  set M1 : Ideal (CoordRing fCurve) :=
    mumfordIdeal (Polynomial.X * (Polynomial.X - 1)) Polynomial.X * mumfordIdeal E0UQ.U (-E0UQ.V)
  have hrel : IdealEquiv (I * r0.toIdeal) rR.toIdeal := by
    have h1 := ta_idealEquiv_mul (ta_idealEquiv_refl I) (ta_idealEquiv_symm hr0_id)
    have hrew : I * (mumfordIdeal PhiU0 (Polynomial.C (-1 : ℚ)) * M1) =
        (mumfordIdeal PhiU0 (Polynomial.C (1 : ℚ)) * mumfordIdeal PhiU0 (Polynomial.C (-1 : ℚ))) *
        (mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) * M1) := by
      simp only [I]; ring
    have hconj0 : mumfordIdeal PhiU0 (Polynomial.C (1 : ℚ)) *
        mumfordIdeal PhiU0 (Polynomial.C (-1 : ℚ)) = Ideal.span {CoordRing.ofPoly PhiU0} := by
      have hm : Polynomial.C (-1 : ℚ) = -Polynomial.C (1 : ℚ) := by rw [map_neg]
      rw [hm]
      exact mumfordIdeal_mul_conj (S := 0) (T := Polynomial.C (1 / 2 : ℚ))
        (by rw [zero_mul, zero_add, map_one, mul_one,
              show (2 : Polynomial ℚ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
              ← map_mul]; norm_num)
        (by
          rw [fCurve_eq_fCurvePoly]
          have h := Phi_dvd (0 : ℚ) 1 1 (1 / 2 : ℚ) (by norm_num) (by norm_num) (by simp [WPolyR])
          simpa [PhiU0] using h)
    have h2 : IdealEquiv (I * (mumfordIdeal PhiU0 (Polynomial.C (-1 : ℚ)) * M1))
        (mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) * M1) := by
      rw [hrew, hconj0]
      exact idealEquiv_principal_mul_left (ofPoly_ne_zero hPhiU0_ne) _
    exact ta_idealEquiv_trans (ta_idealEquiv_trans h1 h2) hrR_id
  have h := logOmega_eq_of_idealEquiv_mul hrank hI_ne hrel
  have hc1_0 : c1_chartW (ratToZ3 (0 : ℚ) h0_int) (ratToZ3 (1 : ℚ) h1_int) (ratToZ3 (-1 : ℚ) hm1_int)
      h0_mod h1_mod hm1_mod hY0_sq hv0_sq =
      c1_chartW 0 1 (-1) (by simp) (by simp) (by rw [map_neg, map_one]; decide)
        (by ring) (by simp [WPolyR]) := by
    simp only [h0Z, h1Z, hm1Z]
  rw [hrR_U, hr0_U, hc1_0] at h
  linear_combination -h

lemma X_disk1 (hrank : RankLeOneOnFZ) {u Y v : ℚ} (hon : OnCurveX u Y v)
    (hu_int : ‖(u : Q3)‖ ≤ 1) (hY_int : ‖(Y : Q3)‖ ≤ 1) (hv_int : ‖(v : Q3)‖ ≤ 1)
    (hu_mod : PadicInt.toZMod (ratToZ3 u hu_int) = 0)
    (hY_mod : PadicInt.toZMod (ratToZ3 Y hY_int) = 1)
    (hv_mod : PadicInt.toZMod (ratToZ3 v hv_int) = 2) : u = 0 := by
  set uZ := ratToZ3 u hu_int
  set YZ := ratToZ3 Y hY_int
  set vZ := ratToZ3 v hv_int
  obtain ⟨hYZ_sq, hvZ_sq⟩ := X_eq_Z3 hon hu_int hY_int hv_int
  set wZ_R : ChartW := c1_chartW uZ YZ vZ hu_mod hY_mod hv_mod hYZ_sq hvZ_sq
  set wZ_0 : ChartW := c1_chartW 0 1 (-1) (by simp) (by simp)
    (by rw [map_neg, map_one]; decide) (by ring) (by simp [WPolyR])
  have hlog_eq : logOmega (step2_W_U wZ_R) - logOmega (step2_W_U wZ_0) = 0 :=
    X_disk1_ideal_log hrank hon hu_int hY_int hv_int hu_mod hY_mod hv_mod hYZ_sq hvZ_sq
  -- Power series family around `u₀ = 0`, `Y₀ = 1`, `v₀ = -1`
  have hu_lt : ‖uZ‖ < 1 := norm_lt_one_iff_toZMod_eq_zero.mpr hu_mod
  set uS : PowerSeries Z3 := PowerSeries.C (0 : Z3) + PowerSeries.X
  have huS_eq : uS = PowerSeries.X := by simp [uS]
  set gY : PowerSeries Z3 := 20 * uS ^ 4 - 16 * uS ^ 3 + 1
  have hgY : PadicInt.toZMod (PowerSeries.constantCoeff gY) = 1 := by
    simp only [gY, huS_eq, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_X, map_zero]; decide
  set YS : PowerSeries Z3 := sqrtPS gY hgY
  have hYS_sq : YS ^ 2 = gY := sqrtPS_sq gY hgY
  have hYS_0 : PowerSeries.constantCoeff YS = 1 := by
    rw [constantCoeff_sqrtPS]
    apply (eq_sqrtUnit3_of_sq _ _).symm
    · simp [gY, huS_eq]
    · simp
  have hYS_mod : PadicInt.toZMod (PowerSeries.constantCoeff YS) = 1 := by rw [hYS_0, map_one]
  set gv : PowerSeries Z3 := 1 - WPolyR uS YS
  have hgv : PadicInt.toZMod (PowerSeries.constantCoeff gv) = 1 := by
    simp only [gv, WPolyR, huS_eq, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X,
      mul_zero, zero_mul, sub_zero]
  set vS : PowerSeries Z3 := -sqrtPS gv hgv
  have hvS_sq : vS ^ 2 = gv := by simp only [vS, neg_sq]; exact sqrtPS_sq gv hgv
  have hvS_0 : PowerSeries.constantCoeff vS = -1 := by
    have h0 : PowerSeries.constantCoeff (sqrtPS gv hgv) = 1 := by
      rw [constantCoeff_sqrtPS]
      apply (eq_sqrtUnit3_of_sq _ _).symm
      · simp only [gv, WPolyR, huS_eq, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X,
          mul_zero, zero_mul, sub_zero, one_pow]
      · simp
    simp only [vS, map_neg, h0]
  have hvS_mod : PadicInt.toZMod (PowerSeries.constantCoeff vS) = 2 := by
    rw [hvS_0, map_neg, map_one]; decide
  have huS_ev : eval3 uS uZ = uZ := by rw [huS_eq, eval3_X]
  have hYS_ev : eval3 YS uZ = YZ := by
    have hgY_ev : eval3 gY uZ = YZ ^ 2 := by
      rw [hYZ_sq, eval3_eq_hom _ hu_lt]
      simp only [gY, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
      rw [← eval3_eq_hom _ hu_lt, huS_ev]
    have h1 := eq_sqrtUnit3_of_sq hgY_ev.symm hY_mod
    rw [eval3_sqrtPS _ hgY hu_lt, ← h1]
  have hvS_ev : eval3 vS uZ = vZ := by
    have hgv_ev : eval3 gv uZ = vZ ^ 2 := by
      rw [hvZ_sq, eval3_eq_hom _ hu_lt]
      simp only [gv, WPolyR, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
      rw [← eval3_eq_hom _ hu_lt, ← eval3_eq_hom _ hu_lt, huS_ev, hYS_ev]
    have h1 := eq_sqrtUnit3_of_sq (by rw [neg_sq, hgv_ev] : (-vZ) ^ 2 = eval3 gv uZ)
      (by rw [map_neg, hv_mod]; decide)
    simp only [vS, eval3_neg, eval3_sqrtPS _ hgv hu_lt, ← h1, neg_neg]
  set inv2PS : PowerSeries Z3 := PowerSeries.C inv2Z3
  have h2PS : (2 : PowerSeries Z3) * inv2PS = 1 := by
    rw [show (2 : PowerSeries Z3) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul, two_mul_inv2Z3, map_one]
  set U0S : PowerSeries Z3 := YS + 6 * uS ^ 2
  set U1S_v : PowerSeries Z3 := YS + 6 * uS ^ 2 - 4 * uS
  have hU0S_mod : PadicInt.toZMod (PowerSeries.constantCoeff U0S) = 1 := by
    simp only [U0S, huS_eq, map_add, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_X,
      map_zero, hYS_mod]; decide
  have hU1Sv_mod : PadicInt.toZMod (PowerSeries.constantCoeff U1S_v) = 1 := by
    simp only [U1S_v, huS_eq, map_add, map_sub, map_mul, map_pow, map_ofNat,
      PowerSeries.constantCoeff_X, map_zero, hYS_mod]; decide
  have hU0S_ne : PadicInt.toZMod (PowerSeries.constantCoeff U0S) ≠ 0 := by rw [hU0S_mod]; decide
  have hU1Sv_ne : PadicInt.toZMod (PowerSeries.constantCoeff U1S_v) ≠ 0 := by rw [hU1Sv_mod]; decide
  set invU0S := invUnitPS hU0S_ne
  set invU1S := invUnitPS hU1Sv_ne
  have hi0S_m : PadicInt.toZMod (PowerSeries.constantCoeff invU0S) = 1 :=
    toZMod_constantCoeff_invUnitPS_of_eq_one hU0S_mod hU0S_ne
  have hi1S_m : PadicInt.toZMod (PowerSeries.constantCoeff invU1S) = 1 :=
    toZMod_constantCoeff_invUnitPS_of_eq_one hU1Sv_mod hU1Sv_ne
  set c2S : PowerSeries Z3 := -4 * vS * invU0S
  set c3S : PowerSeries Z3 := 4 * (1 - vS) * invU1S - c2S
  have hc2S_m : PadicInt.toZMod (PowerSeries.constantCoeff c2S) = 1 := by
    simp only [c2S, map_mul, map_neg, map_ofNat, hvS_mod, hi0S_m]; decide
  have hc3S_m : PadicInt.toZMod (PowerSeries.constantCoeff c3S) = 1 := by
    simp only [c3S, map_sub, map_mul, map_one, map_ofNat, hvS_mod, hi1S_m, hc2S_m]; decide
  have hc3S_ne : PadicInt.toZMod (PowerSeries.constantCoeff c3S) ≠ 0 := by rw [hc3S_m]; decide
  set invC3S := invUnitPS hc3S_ne
  have hi3S_m : PadicInt.toZMod (PowerSeries.constantCoeff invC3S) = 1 :=
    toZMod_constantCoeff_invUnitPS_of_eq_one hc3S_m hc3S_ne
  set W1S : PowerSeries Z3 := (2 * c2S * c3S - c3S ^ 2 * uS + 16) * invC3S ^ 2
  set W0S : PowerSeries Z3 := (YS * c3S ^ 2 * inv2PS ^ 2 + c2S ^ 2 - 2 * c2S * c3S * uS +
    3 * c3S ^ 2 * uS ^ 2 * inv2PS - c3S ^ 2 * uS + 16 * uS - 16) * invC3S ^ 2
  set b2S : PowerSeries Z3 := c2S - c3S * (uS + 1)
  set b1S : PowerSeries Z3 := c3S * ((YS + 6 * uS ^ 2) * inv2PS ^ 2) - c2S * (uS + 1)
  set b0S : PowerSeries Z3 := c2S * ((YS + 6 * uS ^ 2) * inv2PS ^ 2) + vS
  set V1S : PowerSeries Z3 := -(c3S * (W1S ^ 2 - W0S) - b2S * W1S + b1S)
  set V0S : PowerSeries Z3 := -(c3S * W1S * W0S - b2S * W0S + b0S)
  have hW1S_m : PadicInt.toZMod (PowerSeries.constantCoeff W1S) = 0 := by
    simp only [W1S, huS_eq, map_add, map_sub, map_mul, map_pow, map_ofNat,
      PowerSeries.constantCoeff_X, map_zero, hc2S_m, hc3S_m, hi3S_m]; decide
  have hW0S_m : PadicInt.toZMod (PowerSeries.constantCoeff W0S) = 1 := by
    simp only [W0S, huS_eq, inv2PS, map_add, map_sub, map_mul, map_pow, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, hYS_mod, hc2S_m, hc3S_m,
      toZMod_inv2Z3, hi3S_m]; decide
  have hb2S_m : PadicInt.toZMod (PowerSeries.constantCoeff b2S) = 0 := by
    simp only [b2S, huS_eq, map_sub, map_mul, map_add, map_one, PowerSeries.constantCoeff_X,
      map_zero, hc2S_m, hc3S_m]; decide
  have hb1S_m : PadicInt.toZMod (PowerSeries.constantCoeff b1S) = 0 := by
    simp only [b1S, huS_eq, inv2PS, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, hc2S_m, hc3S_m,
      hYS_mod, toZMod_inv2Z3]; decide
  have hb0S_m : PadicInt.toZMod (PowerSeries.constantCoeff b0S) = 0 := by
    simp only [b0S, huS_eq, inv2PS, map_add, map_mul, map_pow, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, hc2S_m, hYS_mod,
      toZMod_inv2Z3, hvS_mod]; decide
  have hV1S_m : PadicInt.toZMod (PowerSeries.constantCoeff V1S) = 1 := by
    simp only [V1S, map_neg, map_add, map_sub, map_mul, map_pow, hc3S_m, hW1S_m, hW0S_m,
      hb2S_m, hb1S_m]; decide
  have hV0S_m : PadicInt.toZMod (PowerSeries.constantCoeff V0S) = 0 := by
    simp only [V0S, map_neg, map_add, map_sub, map_mul, hc3S_m, hW1S_m, hW0S_m,
      hb2S_m, hb0S_m]; decide
  have hspecPS :
      ((Polynomial.C c3S * Polynomial.X + Polynomial.C c2S) * PhiU uS YS inv2PS + Polynomial.C vS) ^ 2 -
        fCurvePoly (PowerSeries Z3) =
        Polynomial.C (c3S ^ 2) * PhiU uS YS inv2PS *
          (Polynomial.X ^ 2 + Polynomial.C W1S * Polynomial.X + Polynomial.C W0S) *
          (Polynomial.X * (Polynomial.X - 1)) ∧
      ((Polynomial.C c3S * Polynomial.X + Polynomial.C c2S) * PhiU uS YS inv2PS + Polynomial.C vS) +
        (Polynomial.C V1S * Polynomial.X + Polynomial.C V0S) =
        (Polynomial.C c3S * Polynomial.X + Polynomial.C (b2S - c3S * W1S)) *
          (Polynomial.X ^ 2 + Polynomial.C W1S * Polynomial.X + Polynomial.C W0S) ∧
      ((Polynomial.C c3S * Polynomial.X + Polynomial.C c2S) * PhiU uS YS inv2PS + Polynomial.C vS) -
        Polynomial.X =
        (Polynomial.C c3S * Polynomial.X + Polynomial.C (c2S - c3S * uS)) *
          (Polynomial.X * (Polynomial.X - 1)) ∧
      (Polynomial.X ^ 2 + Polynomial.C W1S * Polynomial.X + Polynomial.C W0S) ∣
        fCurvePoly (PowerSeries Z3) - (Polynomial.C V1S * Polynomial.X + Polynomial.C V0S) ^ 2 :=
    c1_spec uS YS vS inv2PS invU0S invU1S invC3S h2PS
      (mul_invUnitPS hU0S_ne) (mul_invUnitPS hU1Sv_ne) (mul_invUnitPS hc3S_ne) hYS_sq hvS_sq
  let w_at : ∀ r : Z3, ‖r‖ < 1 → ChartW := fun r hr =>
    { w₁ := eval3 W1S r, w₀ := eval3 W0S r, v₁ := eval3 V1S r, v₀ := eval3 V0S r
      hw₁ := by rw [toZMod_eval3 _ hr, hW1S_m]
      hw₀ := by rw [toZMod_eval3 _ hr, hW0S_m]
      hv₁ := by rw [toZMod_eval3 _ hr, hV1S_m]
      hv₀ := by rw [toZMod_eval3 _ hr, hV0S_m]
      hdvd := by
        have h := Polynomial.map_dvd (eval3Hom hr) hspecPS.2.2.2
        rw [Polynomial.map_sub, Polynomial.map_pow, fCurvePoly_map] at h
        simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, ← eval3_eq_hom _ hr] using h }
  have hstep2 := step2_W_U_log_eq W1S W0S V1S V0S hW1S_m hW0S_m hV1S_m hV0S_m
    hspecPS.2.2.2 w_at (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hu_lt
  -- Match `w_at r hr` with `c1_chartW u1 Y1 v1 ...`
  have hw_match : ∀ (r u1 Y1 v1 : Z3) (hr : ‖r‖ < 1)
      (hu1_m : PadicInt.toZMod u1 = 0) (hY1_m : PadicInt.toZMod Y1 = 1) (hv1_m : PadicInt.toZMod v1 = 2)
      (hY1_sq : Y1 ^ 2 = 20 * u1 ^ 4 - 16 * u1 ^ 3 + 1) (hv1_sq : v1 ^ 2 = 1 - WPolyR u1 Y1)
      (hu_e : eval3 uS r = u1) (hY_e : eval3 YS r = Y1) (hv_e : eval3 vS r = v1),
      w_at r hr = c1_chartW u1 Y1 v1 hu1_m hY1_m hv1_m hY1_sq hv1_sq := by
    intro r u1 Y1 v1 hr hu1_m hY1_m hv1_m hY1_sq hv1_sq hu_e hY_e hv_e
    have hU0_m : PadicInt.toZMod (Y1 + 6 * u1 ^ 2) = 1 := by
      simp only [map_add, map_mul, map_pow, map_ofNat, hu1_m, hY1_m]; decide
    have hU1_m : PadicInt.toZMod (Y1 + 6 * u1 ^ 2 - 4 * u1) = 1 := by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hu1_m, hY1_m]; decide
    have hU0_neZ : PadicInt.toZMod (Y1 + 6 * u1 ^ 2) ≠ 0 := by rw [hU0_m]; decide
    have hU1_neZ : PadicInt.toZMod (Y1 + 6 * u1 ^ 2 - 4 * u1) ≠ 0 := by rw [hU1_m]; decide
    have hi0_m : PadicInt.toZMod (invUnitZ3 hU0_neZ) = 1 := toZMod_invUnitZ3_of_eq_one hU0_m hU0_neZ
    have hi1_m : PadicInt.toZMod (invUnitZ3 hU1_neZ) = 1 := toZMod_invUnitZ3_of_eq_one hU1_m hU1_neZ
    set c2 := -4 * v1 * invUnitZ3 hU0_neZ
    set c3 := 4 * (1 - v1) * invUnitZ3 hU1_neZ - c2
    have hc3_m : PadicInt.toZMod c3 = 1 := by
      simp only [c3, c2, map_sub, map_mul, map_neg, map_one, map_ofNat, hv1_m, hi0_m, hi1_m]; decide
    have hc3_neZ : PadicInt.toZMod c3 ≠ 0 := by rw [hc3_m]; decide
    set ic3 := invUnitZ3 hc3_neZ
    set w1 := (2 * c2 * c3 - c3 ^ 2 * u1 + 16) * ic3 ^ 2
    set w0 := (Y1 * c3 ^ 2 * inv2Z3 ^ 2 + c2 ^ 2 - 2 * c2 * c3 * u1 +
      3 * c3 ^ 2 * u1 ^ 2 * inv2Z3 - c3 ^ 2 * u1 + 16 * u1 - 16) * ic3 ^ 2
    set b2 := c2 - c3 * (u1 + 1)
    set b1 := c3 * ((Y1 + 6 * u1 ^ 2) * inv2Z3 ^ 2) - c2 * (u1 + 1)
    set b0 := c2 * ((Y1 + 6 * u1 ^ 2) * inv2Z3 ^ 2) + v1
    have hU0_ev : eval3 U0S r = Y1 + 6 * u1 ^ 2 := by
      rw [eval3_eq_hom _ hr]; simp only [U0S, map_add, map_mul, map_pow, map_ofNat]
      rw [← eval3_eq_hom _ hr, ← eval3_eq_hom _ hr, hY_e, hu_e]
    have hU1_ev : eval3 U1S_v r = Y1 + 6 * u1 ^ 2 - 4 * u1 := by
      rw [eval3_eq_hom _ hr]; simp only [U1S_v, map_add, map_sub, map_mul, map_pow, map_ofNat]
      rw [← eval3_eq_hom _ hr, ← eval3_eq_hom _ hr, hY_e, hu_e]
    have hi0_ev : eval3 invU0S r = invUnitZ3 hU0_neZ := eval3_invUnitPS_eq hU0S_ne hr hU0_ev hU0_neZ
    have hi1_ev : eval3 invU1S r = invUnitZ3 hU1_neZ := eval3_invUnitPS_eq hU1Sv_ne hr hU1_ev hU1_neZ
    have hc2_ev : eval3 c2S r = c2 := by
      rw [eval3_eq_hom _ hr]; simp only [c2S, c2, map_mul, map_neg, map_ofNat]
      rw [← eval3_eq_hom _ hr, ← eval3_eq_hom _ hr, hv_e, hi0_ev]
    have hc3_ev : eval3 c3S r = c3 := by
      rw [eval3_eq_hom _ hr]; simp only [c3S, c3, map_sub, map_mul, map_one, map_ofNat]
      rw [← eval3_eq_hom _ hr, ← eval3_eq_hom _ hr, ← eval3_eq_hom _ hr, hv_e, hi1_ev, hc2_ev]
    have hi3_ev : eval3 invC3S r = ic3 := eval3_invUnitPS_eq hc3S_ne hr hc3_ev hc3_neZ
    have hC : eval3Hom hr inv2PS = inv2Z3 := eval3_C inv2Z3 r
    have hu_h : eval3Hom hr uS = u1 := (eval3_eq_hom _ hr).symm.trans hu_e
    have hY_h : eval3Hom hr YS = Y1 := (eval3_eq_hom _ hr).symm.trans hY_e
    have hv_h : eval3Hom hr vS = v1 := (eval3_eq_hom _ hr).symm.trans hv_e
    have hc2_h : eval3Hom hr c2S = c2 := (eval3_eq_hom _ hr).symm.trans hc2_ev
    have hc3_h : eval3Hom hr c3S = c3 := (eval3_eq_hom _ hr).symm.trans hc3_ev
    have hi3_h : eval3Hom hr invC3S = ic3 := (eval3_eq_hom _ hr).symm.trans hi3_ev
    set wZ := c1_chartW u1 Y1 v1 hu1_m hY1_m hv1_m hY1_sq hv1_sq
    have hw1_e : (w_at r hr).w₁ = wZ.w₁ := by
      change eval3 W1S r = w1; rw [eval3_eq_hom _ hr]
      simp only [W1S, w1, map_add, map_sub, map_mul, map_pow, map_ofNat, hu_h, hc2_h, hc3_h, hi3_h]
    have hw0_e : (w_at r hr).w₀ = wZ.w₀ := by
      change eval3 W0S r = w0; rw [eval3_eq_hom _ hr]
      simp only [W0S, w0, map_add, map_sub, map_mul, map_pow, map_ofNat, hu_h, hY_h, hc2_h, hc3_h, hi3_h, hC]
    have hv1_e : (w_at r hr).v₁ = wZ.v₁ := by
      change eval3 V1S r = -(c3 * (w1 ^ 2 - w0) - b2 * w1 + b1); rw [eval3_eq_hom _ hr]
      have hW1_h : eval3Hom hr W1S = w1 := (eval3_eq_hom _ hr).symm.trans hw1_e
      have hW0_h : eval3Hom hr W0S = w0 := (eval3_eq_hom _ hr).symm.trans hw0_e
      simp only [V1S, b2S, b1S, b2, b1, map_neg, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        hu_h, hY_h, hc2_h, hc3_h, hC, hW1_h, hW0_h]
    have hv0_e : (w_at r hr).v₀ = wZ.v₀ := by
      change eval3 V0S r = -(c3 * w1 * w0 - b2 * w0 + b0); rw [eval3_eq_hom _ hr]
      have hW1_h : eval3Hom hr W1S = w1 := (eval3_eq_hom _ hr).symm.trans hw1_e
      have hW0_h : eval3Hom hr W0S = w0 := (eval3_eq_hom _ hr).symm.trans hw0_e
      simp only [V0S, b2S, b0S, b2, b0, map_neg, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        hu_h, hY_h, hv_h, hc2_h, hc3_h, hC, hW1_h, hW0_h]
    cases h1 : w_at r hr
    cases h2 : wZ
    rw [h1, h2] at hw1_e hw0_e hv1_e hv0_e
    simp only at hw1_e hw0_e hv1_e hv0_e
    subst hw1_e hw0_e hv1_e hv0_e; rfl
  have hw_at_u : w_at uZ hu_lt = wZ_R :=
    hw_match uZ uZ YZ vZ hu_lt hu_mod hY_mod hv_mod hYZ_sq hvZ_sq huS_ev hYS_ev hvS_ev
  have hw_at_0 : w_at 0 (by simp) = wZ_0 :=
    hw_match 0 0 1 (-1) (by simp) (by simp) (by simp) (by rw [map_neg, map_one]; decide)
      (by ring) (by simp [WPolyR]) (by rw [huS_eq, eval3_X]) (by rw [eval3_at_zero, hYS_0])
      (by rw [eval3_at_zero, hvS_0])
  -- Step-1 Abel transport via `abel_const_factor`
  set U1X : PowerSeries Z3 := -(uS + 1)
  set U0X : PowerSeries Z3 := (YS + 6 * uS ^ 2) * inv2PS ^ 2
  have hU1X_mod : PadicInt.toZMod (PowerSeries.constantCoeff U1X) = 2 := by
    simp only [U1X, huS_eq, map_neg, map_add, map_one, PowerSeries.constantCoeff_X, map_zero]; decide
  have hU0X_mod : PadicInt.toZMod (PowerSeries.constantCoeff U0X) = 1 := by
    simp only [U0X, huS_eq, inv2PS, map_add, map_mul, map_pow, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, hYS_mod, toZMod_inv2Z3]; decide
  have hcop_res_ne : PadicInt.toZMod (PowerSeries.constantCoeff
      (quadRes W1S W0S (U1X - W1S) (U0X - W0S))) ≠ 0 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, hW1S_m, hW0S_m,
      hU1X_mod, hU0X_mod]; decide
  have hcopPS := quad_coprime_of_res_unit U1X U0X W1S W0S (invUnitPS hcop_res_ne)
    (mul_invUnitPS hcop_res_ne)
  have hresX_ne : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes U1X U0X 0 vS)) ≠ 0 := by
    simp only [quadRes, map_pow, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_zero, zero_add, hvS_mod]; decide
  have hresW_ne : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes W1S W0S V1S V0S)) ≠ 0 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, hW1S_m, hW0S_m, hV1S_m, hV0S_m]; decide
  have hresX_nz : quadRes U1X U0X 0 vS ≠ 0 := fun h0 => hresX_ne (by rw [h0, map_zero, map_zero])
  have hresW_nz : quadRes W1S W0S (-V1S) (-V0S) ≠ 0 := fun h0 => by
    have h : quadRes W1S W0S (-V1S) (-V0S) = quadRes W1S W0S V1S V0S := by simp [quadRes]
    rw [h] at h0; exact hresW_ne (by rw [h0, map_zero, map_zero])
  have hc3sq_nz : c3S ^ 2 ≠ 0 := fun h0 => by
    have hm := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
    simp only [map_pow, map_zero, hc3S_m] at hm
    exact (by decide : (1 : ZMod 3) ^ 2 ≠ 0) hm
  have hP2_map : (Polynomial.X * (Polynomial.X - 1) : Polynomial Z3).map PowerSeries.C =
      Polynomial.X * (Polynomial.X - 1) := by simp
  have hV2_map : (Polynomial.X : Polynomial Z3).map PowerSeries.C = Polynomial.X := by simp
  have hP2_ne : (Polynomial.X * (Polynomial.X - 1) : Polynomial Z3).map PowerSeries.C ≠ 0 := fun h0 => by
    have h1 := congrArg (fun P => P.coeff 2) h0
    rw [hP2_map] at h1
    have h2 : (Polynomial.X * (Polynomial.X - 1) : Polynomial (PowerSeries Z3)) =
        Polynomial.X ^ 2 - Polynomial.X := by ring
    rw [h2] at h1; simp [Polynomial.coeff_X] at h1
  have hQdeg : (Polynomial.C c3S * Polynomial.X + Polynomial.C (c2S - c3S * uS)).degree ≤ 1 :=
    (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le _)
      (Polynomial.degree_C_le.trans (by decide)))
  have habel := abel_const_factor
    (w₁ := U1X) (w₀ := U0X) (u₁ := W1S) (u₀ := W0S)
    (v₁ := 0) (v₀ := vS) (t₁ := -V1S) (t₀ := -V0S) (c := c3S ^ 2)
    (A := (Polynomial.C c3S * Polynomial.X + Polynomial.C c2S) * PhiU uS YS inv2PS + Polynomial.C vS)
    (Q := Polynomial.C c3S * Polynomial.X + Polynomial.C (c2S - c3S * uS))
    (P₂_Z := Polynomial.X * (Polynomial.X - 1)) (V₂_Z := Polynomial.X)
    hc3sq_nz hresX_nz hresW_nz hP2_ne hQdeg
    (by rw [hV2_map, hP2_map]; exact hspecPS.2.2.1)
    hcopPS
    ⟨Polynomial.C c3S * Polynomial.X + Polynomial.C c2S, by
      rw [map_zero, zero_mul, zero_add, add_sub_cancel_right, mul_comm]; rfl⟩
    ⟨Polynomial.C c3S * Polynomial.X + Polynomial.C (b2S - c3S * W1S), by
      rw [map_neg Polynomial.C V1S, map_neg Polynomial.C V0S, sub_neg_lin,
        mul_comm (Polynomial.X ^ 2 + Polynomial.C W1S * Polynomial.X + Polynomial.C W0S)]
      exact hspecPS.2.1⟩
    (by rw [hP2_map]; exact hspecPS.1)
  have hresW_even : quadRes W1S W0S (-V1S) (-V0S) = quadRes W1S W0S V1S V0S := by simp [quadRes]
  have hom0_odd : omega0Num (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) (-V1S) (-V0S) =
      -omega0Num (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S :=
    omega0Num_neg _ _ _ _
  have hom1_odd : omega1Num W1S W0S (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) (-V1S) (-V0S) =
      -omega1Num W1S W0S (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S :=
    omega1Num_neg _ _ _ _ _ _
  have habel0 : omega0Num (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
      invUnitPS hresW_ne =
      omega0Num (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
      invUnitPS hresX_ne := by
    have h := habel.1
    rw [hresW_even, hom0_odd] at h
    exact abel_div_eq h (mul_invUnitPS hresX_ne) (mul_invUnitPS hresW_ne)
  have habel1 : omega1Num W1S W0S (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
      invUnitPS hresW_ne =
      omega1Num U1X U0X (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
      invUnitPS hresX_ne := by
    have h := habel.2
    rw [hresW_even, hom1_odd] at h
    exact abel_div_eq h (mul_invUnitPS hresX_ne) (mul_invUnitPS hresW_ne)
  have huZ0 : uZ = 0 := by
    apply X_omega_unique (0 : Z3) YS vS hYS_sq (by rw [hYS_mod]; decide) (by rw [hvS_mod]; decide)
      (by simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_C,
            PowerSeries.constantCoeff_X, map_zero, hYS_mod]; decide) hu_lt
    have hs1 : log0 (step2_W_U wZ_R) - log0 (step2_W_U wZ_0) =
        intEval3 (PowerSeries.C inv2Z3 *
          omega0Num (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
          invUnitPS hresX_ne) uZ := by
      have h := hstep2.1
      rw [hw_at_u, hw_at_0, mul_assoc, habel0, ← mul_assoc] at h
      exact h
    have hs2 : log1 (step2_W_U wZ_R) - log1 (step2_W_U wZ_0) =
        intEval3 (PowerSeries.C inv2Z3 *
          omega1Num U1X U0X (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
          invUnitPS hresX_ne) uZ := by
      have h := hstep2.2
      rw [hw_at_u, hw_at_0, mul_assoc, habel1, ← mul_assoc] at h
      exact h
    rw [← hs1, ← hs2]
    unfold logOmega at hlog_eq
    linear_combination hlog_eq
  exact Rat.cast_injective (α := Q3) (by
    have h := congrArg (fun x : Z3 => (x : Q3)) huZ0; simpa [uZ] using h)

/-! ### Section 5: Main Theorem for Curve `X` -/

/-- Complete 3-adic Chabauty-Coleman determination of `X(ℚ)` under `RankLeOneOnFZ`. -/
theorem X_rat_points_of_rank_le_one (hrank : RankLeOneOnFZ) :
    ∀ u Y v : ℚ, OnCurveX u Y v → v = 1 ∨ v = -1 := by
  intro u Y v hon
  obtain ⟨hu_int, hY_int, hv_int⟩ := X_three_adic_integral hon
  set uZ := ratToZ3 u hu_int
  set YZ := ratToZ3 Y hY_int
  set vZ := ratToZ3 v hv_int
  obtain ⟨hYZ_sq, hvZ_sq⟩ := X_eq_Z3 hon hu_int hY_int hv_int
  have hY_mod : PadicInt.toZMod YZ ^ 2 =
      20 * PadicInt.toZMod uZ ^ 4 - 16 * PadicInt.toZMod uZ ^ 3 + 1 := by
    have hm := congrArg PadicInt.toZMod hYZ_sq
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using hm
  have hv_mod : PadicInt.toZMod vZ ^ 2 =
      1 - WPolyR (PadicInt.toZMod uZ) (PadicInt.toZMod YZ) := by
    have hm := congrArg PadicInt.toZMod hvZ_sq
    simpa only [WPolyR, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using hm
  have hcases := X_mod3_cases (PadicInt.toZMod uZ) (PadicInt.toZMod YZ) (PadicInt.toZMod vZ)
    hY_mod hv_mod
  have hon_neg : OnCurveX u Y (-v) := ⟨hon.1, by simpa [neg_sq] using hon.2⟩
  have hnv_int : ‖((-v : ℚ) : Q3)‖ ≤ 1 := by simpa using hv_int
  have hnvZ : ratToZ3 (-v) hnv_int = -vZ := PadicInt.coe_inj.mp (by simp [vZ])
  rcases hcases with ⟨hu0, hY1, hv1⟩ | ⟨hu0, hY1, hv2⟩ |
      ⟨hu0, hY2, hv1⟩ | ⟨hu0, hY2, hv2⟩ | ⟨hu2, hY2, hv1⟩ | ⟨hu2, hY2, hv2⟩
  · have hnv2 : PadicInt.toZMod (ratToZ3 (-v) hnv_int) = 2 := by rw [hnvZ, map_neg, hv1]; decide
    have huQ0 : u = 0 := X_disk1 hrank hon_neg hu_int hY_int hnv_int hu0 hY1 hnv2
    have hvsq : v ^ 2 = 1 := by rw [hon.2, huQ0]; simp [WPoly]
    exact sq_eq_one_iff.mp hvsq
  · have huQ0 : u = 0 := X_disk1 hrank hon hu_int hY_int hv_int hu0 hY1 hv2
    have hvsq : v ^ 2 = 1 := by rw [hon.2, huQ0]; simp [WPoly]
    exact sq_eq_one_iff.mp hvsq
  · have hnv2 : PadicInt.toZMod (ratToZ3 (-v) hnv_int) = 2 := by rw [hnvZ, map_neg, hv1]; decide
    have huQ0 : u = 0 := X_disk2 hrank hon_neg hu_int hY_int hnv_int hu0 hY2 hnv2
    have hvsq : v ^ 2 = 1 := by rw [hon.2, huQ0]; simp [WPoly]
    exact sq_eq_one_iff.mp hvsq
  · have huQ0 : u = 0 := X_disk2 hrank hon hu_int hY_int hv_int hu0 hY2 hv2
    have hvsq : v ^ 2 = 1 := by rw [hon.2, huQ0]; simp [WPoly]
    exact sq_eq_one_iff.mp hvsq
  · have huQ : u = 1 / 2 := X_disk3 hrank hon hu_int hY_int hv_int hu2 hY2 hv1
    have hYsq : Y ^ 2 = (1 / 2 : ℚ) ^ 2 := by rw [hon.1, huQ]; norm_num
    have hYQ : Y = 1 / 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with h1 | h2
      · exact h1
      · exfalso
        have hY1 : YZ = -inv2Z3 := PadicInt.coe_inj.mp (by
          rw [ratToZ3_coe, h2, PadicInt.coe_neg]
          have h2' := two_mul_inv2Z3_Q3; push_cast; linear_combination (1 / 2 : Q3) * h2')
        rw [hY1, map_neg, toZMod_inv2Z3] at hY2
        exact (by decide : -(2 : ZMod 3) ≠ 2) hY2
    have hvsq : v ^ 2 = 1 := by rw [hon.2, huQ, hYQ]; simp [WPoly]; norm_num
    exact sq_eq_one_iff.mp hvsq
  · have hnv1 : PadicInt.toZMod (ratToZ3 (-v) hnv_int) = 1 := by rw [hnvZ, map_neg, hv2]; decide
    have huQ : u = 1 / 2 := X_disk3 hrank hon_neg hu_int hY_int hnv_int hu2 hY2 hnv1
    have hYsq : Y ^ 2 = (1 / 2 : ℚ) ^ 2 := by rw [hon.1, huQ]; norm_num
    have hYQ : Y = 1 / 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with h1 | h2
      · exact h1
      · exfalso
        have hY1 : YZ = -inv2Z3 := PadicInt.coe_inj.mp (by
          rw [ratToZ3_coe, h2, PadicInt.coe_neg]
          have h2' := two_mul_inv2Z3_Q3; push_cast; linear_combination (1 / 2 : Q3) * h2')
        rw [hY1, map_neg, toZMod_inv2Z3] at hY2
        exact (by decide : -(2 : ZMod 3) ≠ 2) hY2
    have hvsq : v ^ 2 = 1 := by rw [hon.2, huQ, hYQ]; simp [WPoly]; norm_num
    exact sq_eq_one_iff.mp hvsq

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
