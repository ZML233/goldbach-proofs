import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.ThreeAdicCurveC

/-!
# 3-Adic Chabauty-Coleman Theorem for the Horizontal-Pair Curve X

This module proves `X_rat_points_of_rank_le_one`, completing the 3-adic Chabauty-Coleman
determination of rational points on both `C` (via `ThreeAdicCurveC`) and `X` (as well as
re-exporting `A_z_infinite_order` from `ThreeAdicChabauty`).
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open PowerSeries

lemma coe_ofNat_Z3 (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : Z3) : Q3) = OfNat.ofNat n := by
  rw [coe_eq_ringHom_Z3, map_ofNat]

private lemma coe_eq_Z3_of_Q3_aux {a : Z3} : (a : Q3) = PadicInt.Coe.ringHom a :=
  coe_eq_ringHom_Z3 a

/-! ### Section 1: Shared Algebra, Parameterization, and Integrality on `X` -/

/-- Ring-polymorphic double-cover polynomial `W(u, Y)`. -/
def WPolyR {R : Type*} [CommRing R] (u Y : R) : R :=
  2 * u * (10 * Y * u ^ 2 - 6 * Y * u + 44 * u ^ 4 - 44 * u ^ 3 + 8 * u ^ 2 + 1)

/-- Monic quadratic `U_X(z) = z^2 - (u + 1) z + (Y + 6 u^2) / 4` of the Mumford map `Phi`. -/
noncomputable def PhiU {R : Type*} [CommRing R] (u Y inv2 : R) : Polynomial R :=
  Polynomial.X ^ 2 + Polynomial.C (-(u + 1)) * Polynomial.X +
    Polynomial.C ((Y + 6 * u ^ 2) * inv2 ^ 2)

/-- Cubic cofactor `Q_X(z)` satisfying `fCurve(z) - v^2 = U_X(z) * Q_X(z)` on `X`. -/
noncomputable def PhiQ {R : Type*} [CommRing R] (u Y : R) : Polynomial R :=
  Polynomial.C (-16) * Polynomial.X ^ 3 +
    Polynomial.C (32 - 16 * u) * Polynomial.X ^ 2 +
    Polynomial.C (4 * Y + 8 * u ^ 2 + 16 * u - 16) * Polynomial.X +
    Polynomial.C (8 * Y * u - 4 * Y + 32 * u ^ 3 - 24 * u ^ 2)

lemma Phi_eq {R : Type*} [CommRing R] (u Y v inv2 : R)
    (h2 : 2 * inv2 = 1)
    (hY : Y ^ 2 = 20 * u ^ 4 - 16 * u ^ 3 + 1)
    (hv : v ^ 2 = 1 - WPolyR u Y) :
    fCurvePoly R - (Polynomial.C v) ^ 2 = PhiU u Y inv2 * PhiQ u Y := by
  have h4 : 4 * inv2 ^ 2 = 1 := by linear_combination (2 * inv2 + 1) * h2
  have hL : fCurvePoly R - (Polynomial.C v) ^ 2 =
      Polynomial.C (-16) * Polynomial.X ^ 5 + Polynomial.C 48 * Polynomial.X ^ 4 +
      Polynomial.C (-48) * Polynomial.X ^ 3 + Polynomial.C 16 * Polynomial.X ^ 2 +
      Polynomial.C 1 * Polynomial.X + Polynomial.C (-v ^ 2) := by
    simp only [fCurvePoly, map_neg, map_pow, map_one]; ring
  have hR : PhiU u Y inv2 * PhiQ u Y =
      Polynomial.C (-16) * Polynomial.X ^ 5 +
      Polynomial.C ((32 - 16 * u) + (-(u + 1)) * (-16)) * Polynomial.X ^ 4 +
      Polynomial.C ((4 * Y + 8 * u ^ 2 + 16 * u - 16) + (-(u + 1)) * (32 - 16 * u) +
        ((Y + 6 * u ^ 2) * inv2 ^ 2) * (-16)) * Polynomial.X ^ 3 +
      Polynomial.C ((8 * Y * u - 4 * Y + 32 * u ^ 3 - 24 * u ^ 2) +
        (-(u + 1)) * (4 * Y + 8 * u ^ 2 + 16 * u - 16) +
        ((Y + 6 * u ^ 2) * inv2 ^ 2) * (32 - 16 * u)) * Polynomial.X ^ 2 +
      Polynomial.C ((-(u + 1)) * (8 * Y * u - 4 * Y + 32 * u ^ 3 - 24 * u ^ 2) +
        ((Y + 6 * u ^ 2) * inv2 ^ 2) * (4 * Y + 8 * u ^ 2 + 16 * u - 16)) * Polynomial.X +
      Polynomial.C (((Y + 6 * u ^ 2) * inv2 ^ 2) *
        (8 * Y * u - 4 * Y + 32 * u ^ 3 - 24 * u ^ 2)) := by
    simp only [PhiU, PhiQ, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; ring
  rw [hL, hR]
  have hc4 : (32 - 16 * u) + -(u + 1) * -16 = 48 := by ring
  have hc3 : (4 * Y + 8 * u ^ 2 + 16 * u - 16) + -(u + 1) * (32 - 16 * u) +
      (Y + 6 * u ^ 2) * inv2 ^ 2 * -16 = -48 := by
    linear_combination -4 * (Y + 6 * u ^ 2) * h4
  have hc2 : (8 * Y * u - 4 * Y + 32 * u ^ 3 - 24 * u ^ 2) +
      -(u + 1) * (4 * Y + 8 * u ^ 2 + 16 * u - 16) +
      (Y + 6 * u ^ 2) * inv2 ^ 2 * (32 - 16 * u) = 16 := by
    linear_combination (8 - 4 * u) * (Y + 6 * u ^ 2) * h4
  have hc1 : -(u + 1) * (8 * Y * u - 4 * Y + 32 * u ^ 3 - 24 * u ^ 2) +
      (Y + 6 * u ^ 2) * inv2 ^ 2 * (4 * Y + 8 * u ^ 2 + 16 * u - 16) = 1 := by
    linear_combination (Y + 6 * u ^ 2) * (Y + 2 * u ^ 2 + 4 * u - 4) * h4 + hY
  have hc0 : (Y + 6 * u ^ 2) * inv2 ^ 2 *
      (8 * Y * u - 4 * Y + 32 * u ^ 3 - 24 * u ^ 2) = -v ^ 2 := by
    unfold WPolyR at hv
    linear_combination (Y + 6 * u ^ 2) * (2 * Y * u - Y + 8 * u ^ 3 - 6 * u ^ 2) * h4 +
      (2 * u - 1) * hY + hv
  rw [hc4, hc3, hc2, hc1, hc0]

lemma Phi_dvd {R : Type*} [CommRing R] (u Y v inv2 : R)
    (h2 : 2 * inv2 = 1)
    (hY : Y ^ 2 = 20 * u ^ 4 - 16 * u ^ 3 + 1)
    (hv : v ^ 2 = 1 - WPolyR u Y) :
    PhiU u Y inv2 ∣ fCurvePoly R - (Polynomial.C (0 : R) * Polynomial.X + Polynomial.C v) ^ 2 := by
  rw [map_zero, zero_mul, zero_add]
  exact ⟨PhiQ u Y, Phi_eq u Y v inv2 h2 hY hv⟩

/-- Helper: `2` is nonzero in `PowerSeries Z3`. -/
lemma two_ne_zero_PS : (2 : PowerSeries Z3) ≠ 0 := fun h0 => by
  have hm := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
  rw [map_ofNat, map_ofNat, map_zero, map_zero] at hm
  exact (by decide : (2 : ZMod 3) ≠ 0) hm

/-- Shared differential formula and Lemma 3 uniqueness along the `u`-parameterized family on `X`. -/
theorem X_omega_unique (u₀ : Z3) (YS vS : PowerSeries Z3)
    (hYS : YS ^ 2 = 20 * (PowerSeries.C u₀ + PowerSeries.X) ^ 4 -
      16 * (PowerSeries.C u₀ + PowerSeries.X) ^ 3 + 1)
    (hY_ne : PadicInt.toZMod (PowerSeries.constantCoeff YS) ≠ 0)
    (hv_ne : PadicInt.toZMod (PowerSeries.constantCoeff vS) ≠ 0)
    (hnum_ne : PadicInt.toZMod (PowerSeries.constantCoeff
      (YS - 2 * (PowerSeries.C u₀ + PowerSeries.X) * YS -
       10 * (PowerSeries.C u₀ + PowerSeries.X) ^ 3 +
       6 * (PowerSeries.C u₀ + PowerSeries.X) ^ 2)) ≠ 0)
    {tZ : Z3} (ht_lt : ‖tZ‖ < 1) :
    let uS : PowerSeries Z3 := PowerSeries.C u₀ + PowerSeries.X
    let U1X : PowerSeries Z3 := -(uS + 1)
    let U0X : PowerSeries Z3 := (YS + 6 * uS ^ 2) * PowerSeries.C inv2Z3 ^ 2
    let hres_ne : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes U1X U0X 0 vS)) ≠ 0 := by
      simp only [quadRes, map_sub, map_add, map_mul, map_pow, map_zero, zero_pow (by decide : 2 ≠ 0),
        zero_mul, sub_zero, zero_add]
      exact pow_ne_zero 2 hv_ne
    (aChab : Q3) * intEval3 (PowerSeries.C inv2Z3 *
        omega0Num (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
        invUnitPS hres_ne) tZ +
      intEval3 (PowerSeries.C inv2Z3 *
        omega1Num U1X U0X (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
        invUnitPS hres_ne) tZ = 0 →
    tZ = 0 := by
  intro uS U1X U0X hres_ne hint
  set inv2PS : PowerSeries Z3 := PowerSeries.C inv2Z3
  have h2PS : (2 : PowerSeries Z3) * inv2PS = 1 := by
    rw [show (2 : PowerSeries Z3) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul, two_mul_inv2Z3, map_one]
  have h4PS : (4 : PowerSeries Z3) * inv2PS ^ 2 = 1 := by
    linear_combination (2 * inv2PS + 1) * h2PS
  have hduS : PowerSeries.derivative uS = 1 := by
    simp [uS, PowerSeries.derivative_C, PowerSeries.derivative_X]
  have hdU1X : PowerSeries.derivative U1X = -1 := by
    have h1 : PowerSeries.derivative (1 : PowerSeries Z3) = 0 := by
      rw [show (1 : PowerSeries Z3) = PowerSeries.C 1 from rfl, PowerSeries.derivative_C]
    simp only [U1X, map_neg, map_add, hduS, h1, add_zero]
  have hdU2 : PowerSeries.derivative (uS ^ 2) = 2 * uS := by
    rw [sq, Derivation.leibniz, hduS]; simp only [smul_eq_mul]; ring
  have hdU0X : PowerSeries.derivative U0X =
      (PowerSeries.derivative YS + 12 * uS) * inv2PS ^ 2 := by
    have hC2 : PowerSeries.derivative (inv2PS ^ 2) = 0 := by
      rw [← map_pow, PowerSeries.derivative_C]
    have h6 : PowerSeries.derivative (6 * uS ^ 2) = 12 * uS := by
      rw [show (6 : PowerSeries Z3) = PowerSeries.C 6 from (map_ofNat PowerSeries.C 6).symm,
        Derivation.leibniz, PowerSeries.derivative_C, hdU2]
      simp only [smul_eq_mul, zero_mul, add_zero, map_ofNat]; ring
    change PowerSeries.derivative ((YS + 6 * uS ^ 2) * inv2PS ^ 2) = _
    rw [Derivation.leibniz, hC2, map_add, h6]
    simp only [smul_eq_mul, mul_zero, zero_add]; ring
  have hYdY : YS * PowerSeries.derivative YS = 40 * uS ^ 3 - 24 * uS ^ 2 := by
    have hd := congrArg PowerSeries.derivative hYS
    have hdL : PowerSeries.derivative (YS ^ 2) = 2 * YS * PowerSeries.derivative YS := by
      rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    have hd3 : PowerSeries.derivative (uS ^ 3) = 3 * uS ^ 2 := by
      rw [show uS ^ 3 = uS ^ 2 * uS by ring, Derivation.leibniz, hdU2, hduS]
      simp only [smul_eq_mul]; ring
    have hd4 : PowerSeries.derivative (uS ^ 4) = 4 * uS ^ 3 := by
      rw [show uS ^ 4 = uS ^ 3 * uS by ring, Derivation.leibniz, hd3, hduS]
      simp only [smul_eq_mul]; ring
    have hC20 : (20 : PowerSeries Z3) = PowerSeries.C 20 := (map_ofNat PowerSeries.C 20).symm
    have hC16 : (16 : PowerSeries Z3) = PowerSeries.C 16 := (map_ofNat PowerSeries.C 16).symm
    have hC1 : (1 : PowerSeries Z3) = PowerSeries.C 1 := rfl
    rw [hdL, map_add, map_sub, hC20, hC16, hC1, Derivation.leibniz, Derivation.leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_C, PowerSeries.derivative_C,
      hd4, hd3] at hd
    simp only [smul_eq_mul, zero_mul, add_zero, map_ofNat] at hd
    apply mul_left_cancel₀ two_ne_zero_PS
    linear_combination hd
  have hres_eq : quadRes U1X U0X 0 vS = vS ^ 2 := by simp [quadRes]
  have hinv_res : invUnitPS hres_ne = invUnitPS hv_ne ^ 2 := by
    have h1 : vS ^ 2 * invUnitPS hres_ne = 1 := by rw [← hres_eq]; exact mul_invUnitPS hres_ne
    have h2 := mul_invUnitPS hv_ne
    have hsq : vS ^ 2 * invUnitPS hv_ne ^ 2 = 1 := by
      rw [← mul_pow, h2, one_pow]
    linear_combination invUnitPS hv_ne ^ 2 * h1 - invUnitPS hres_ne * hsq
  have hom0 : PowerSeries.C inv2Z3 *
      omega0Num (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
      invUnitPS hres_ne = inv2PS * invUnitPS hv_ne := by
    have hnum : omega0Num (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS = vS := by
      simp [omega0Num, hdU1X]
    rw [hnum, hinv_res]
    have h2 := mul_invUnitPS hv_ne
    change inv2PS * vS * invUnitPS hv_ne ^ 2 = inv2PS * invUnitPS hv_ne
    linear_combination inv2PS * invUnitPS hv_ne * h2
  set numS : PowerSeries Z3 := YS - 2 * uS * YS - 10 * uS ^ 3 + 6 * uS ^ 2
  have hom1 : PowerSeries.C inv2Z3 *
      omega1Num U1X U0X (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
      invUnitPS hres_ne = inv2PS * numS * invUnitPS hY_ne * invUnitPS hv_ne := by
    have hnum : YS * omega1Num U1X U0X (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS =
        vS * numS := by
      simp only [omega1Num, U1X, hdU1X, hdU0X, numS]
      linear_combination -vS * inv2PS ^ 2 * hYdY - vS * (10 * uS ^ 3 - 6 * uS ^ 2 + 3 * uS * YS) * h4PS
    have hv1 := mul_invUnitPS hv_ne
    have hY1 := mul_invUnitPS hY_ne
    rw [hinv_res]
    change inv2PS * omega1Num U1X U0X (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
      invUnitPS hv_ne ^ 2 = inv2PS * numS * invUnitPS hY_ne * invUnitPS hv_ne
    linear_combination inv2PS * invUnitPS hY_ne * invUnitPS hv_ne ^ 2 * hnum +
      inv2PS * numS * invUnitPS hY_ne * invUnitPS hv_ne * hv1 -
      inv2PS * omega1Num U1X U0X (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
        invUnitPS hv_ne ^ 2 * hY1
  set F : PowerSeries Z3 :=
    PowerSeries.C aChab * (inv2PS * invUnitPS hv_ne) +
      inv2PS * numS * invUnitPS hY_ne * invUnitPS hv_ne
  have hF0 : intEval3 F tZ = 0 := by
    simp only [F]
    rw [intEval3_add _ _ ht_lt, intEval3_C_mul _ _ ht_lt, ← hom0, ← hom1]
    exact hint
  have hF_unit : IsUnit (PowerSeries.constantCoeff F) := by
    apply isUnit_of_toZMod_ne_zero
    have hinvY_ne : PadicInt.toZMod (PowerSeries.constantCoeff (invUnitPS hY_ne)) ≠ 0 := by
      have h := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) (mul_invUnitPS hY_ne)
      rw [map_mul, map_mul, map_one, map_one] at h
      intro h0; rw [h0, mul_zero] at h; exact (by decide : (0 : ZMod 3) ≠ 1) h
    have hinvv_ne : PadicInt.toZMod (PowerSeries.constantCoeff (invUnitPS hv_ne)) ≠ 0 := by
      have h := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) (mul_invUnitPS hv_ne)
      rw [map_mul, map_mul, map_one, map_one] at h
      intro h0; rw [h0, mul_zero] at h; exact (by decide : (0 : ZMod 3) ≠ 1) h
    have hinv2_ne : PadicInt.toZMod inv2Z3 ≠ 0 := by rw [toZMod_inv2Z3]; decide
    simp only [F, inv2PS, map_add, map_mul, PowerSeries.constantCoeff_C, toZMod_aChab,
      zero_mul, zero_add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hinv2_ne hnum_ne) hinvY_ne) hinvv_ne
  exact intEval3_eq_zero_imp ht_lt hF_unit hF0

/-- 3-adic integrality of every rational point on `X`. -/
lemma X_three_adic_integral {u Y v : ℚ} (hon : OnCurveX u Y v) :
    ‖(u : Q3)‖ ≤ 1 ∧ ‖(Y : Q3)‖ ≤ 1 ∧ ‖(v : Q3)‖ ≤ 1 := by
  have hu_int : ‖(u : Q3)‖ ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hu_ne : (u : Q3) ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    set tQ : Q3 := (u : Q3)⁻¹
    have ht_lt : ‖tQ‖ < 1 := by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    let tZ : Z3 := ⟨tQ, le_of_lt ht_lt⟩
    have htZ_coe : (tZ : Q3) = tQ := rfl
    have htZ_mod : PadicInt.toZMod tZ = 0 :=
      norm_lt_one_iff_toZMod_eq_zero.mp (by rw [← PadicInt.norm_coe, htZ_coe]; exact ht_lt)
    have hsq_eq : ((Y : Q3) * tQ ^ 2) ^ 2 = ((20 - 16 * tZ + tZ ^ 4 : Z3) : Q3) := by
      have hY_Q3 : (Y : Q3) ^ 2 = 20 * (u : Q3) ^ 4 - 16 * (u : Q3) ^ 3 + 1 := by
        have h := congrArg (fun r : ℚ => (r : Q3)) hon.1
        simpa using h
      simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow,
        coe_ofNat_Z3, htZ_coe]
      have hut : (u : Q3) * tQ = 1 := mul_inv_cancel₀ hu_ne
      calc ((Y : Q3) * tQ ^ 2) ^ 2
          = (Y : Q3) ^ 2 * tQ ^ 4 := by ring
        _ = (20 * (u : Q3) ^ 4 - 16 * (u : Q3) ^ 3 + 1) * tQ ^ 4 := by rw [hY_Q3]
        _ = 20 * ((u : Q3) * tQ) ^ 4 - 16 * ((u : Q3) * tQ) ^ 3 * tQ + tQ ^ 4 := by ring
        _ = 20 - 16 * tQ + tQ ^ 4 := by rw [hut]; ring
    have hw_int : ‖(Y : Q3) * tQ ^ 2‖ ≤ 1 := by
      have hsq_le : ‖(Y : Q3) * tQ ^ 2‖ ^ 2 ≤ 1 := by
        rw [← norm_pow, hsq_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
      nlinarith [norm_nonneg ((Y : Q3) * tQ ^ 2)]
    let wZ : Z3 := ⟨(Y : Q3) * tQ ^ 2, hw_int⟩
    have hw_sq : wZ ^ 2 = 20 - 16 * tZ + tZ ^ 4 := PadicInt.coe_inj.mp (by
      rw [PadicInt.coe_pow]; exact hsq_eq)
    have hm := congrArg PadicInt.toZMod hw_sq
    simp only [map_pow, map_add, map_sub, map_mul, map_ofNat, htZ_mod, mul_zero, sub_zero,
      zero_pow (by decide : 4 ≠ 0), add_zero] at hm
    have hno : ∀ a : ZMod 3, a ^ 2 ≠ (20 : ZMod 3) := by decide
    exact hno (PadicInt.toZMod wZ) hm
  set uZ := ratToZ3 u hu_int
  have hY_int : ‖(Y : Q3)‖ ≤ 1 := by
    have hval : ((20 * u ^ 4 - 16 * u ^ 3 + 1 : ℚ) : Q3) =
        ((20 * uZ ^ 4 - 16 * uZ ^ 3 + 1 : Z3) : Q3) := by
      rw [coe_eq_ringHom_Z3]
      simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_one,
        Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
      simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, uZ]
    have hsq_le : ‖(Y : Q3)‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, ← Rat.cast_pow, hon.1, hval, PadicInt.norm_coe]
      exact PadicInt.norm_le_one _
    nlinarith [norm_nonneg (Y : Q3)]
  set YZ := ratToZ3 Y hY_int
  have hv_int : ‖(v : Q3)‖ ≤ 1 := by
    have hval : ((1 - WPoly u Y : ℚ) : Q3) = ((1 - WPolyR uZ YZ : Z3) : Q3) := by
      rw [WPoly, WPolyR, coe_eq_ringHom_Z3]
      simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_one,
        Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
      simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, uZ, YZ]
    have hsq_le : ‖(v : Q3)‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, ← Rat.cast_pow, hon.2, hval, PadicInt.norm_coe]
      exact PadicInt.norm_le_one _
    nlinarith [norm_nonneg (v : Q3)]
  exact ⟨hu_int, hY_int, hv_int⟩

lemma X_mod3_cases : ∀ a b c : ZMod 3,
    b ^ 2 = 20 * a ^ 4 - 16 * a ^ 3 + 1 →
    c ^ 2 = 1 - WPolyR a b →
    (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 2) ∨
    (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 0 ∧ b = 2 ∧ c = 2) ∨
    (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2) := by
  decide

lemma X_eq_Z3 {u Y v : ℚ} (hon : OnCurveX u Y v)
    (hu : ‖(u : Q3)‖ ≤ 1) (hY : ‖(Y : Q3)‖ ≤ 1) (hv : ‖(v : Q3)‖ ≤ 1) :
    let uZ := ratToZ3 u hu
    let YZ := ratToZ3 Y hY
    let vZ := ratToZ3 v hv
    YZ ^ 2 = 20 * uZ ^ 4 - 16 * uZ ^ 3 + 1 ∧ vZ ^ 2 = 1 - WPolyR uZ YZ := by
  intro uZ YZ vZ
  have hcoe : ∀ x y : Z3, PadicInt.Coe.ringHom x = PadicInt.Coe.ringHom y → x = y :=
    fun x y h => PadicInt.coe_inj.mp (by rw [coe_eq_ringHom_Z3, coe_eq_ringHom_Z3]; exact h)
  constructor
  · apply hcoe
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, ← coe_eq_ringHom_Z3,
      ratToZ3_coe, uZ, YZ]
    have h := congrArg (fun r : ℚ => (r : Q3)) hon.1; simpa using h
  · apply hcoe
    simp only [WPolyR, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      ← coe_eq_ringHom_Z3, ratToZ3_coe, uZ, YZ, vZ]
    have h := congrArg (fun r : ℚ => (r : Q3)) hon.2; simpa [WPoly] using h

/-! ### Section 2: Disk 3 `(u, Y, v) ≡ (2, 2, 1) (mod 3)` (Base `(1/2, 1/2, 1)`) -/

lemma X_disk3 (hrank : RankLeOneOnFZ) {u Y v : ℚ} (hon : OnCurveX u Y v)
    (hu_int : ‖(u : Q3)‖ ≤ 1) (hY_int : ‖(Y : Q3)‖ ≤ 1) (hv_int : ‖(v : Q3)‖ ≤ 1)
    (hu_mod : PadicInt.toZMod (ratToZ3 u hu_int) = 2)
    (hY_mod : PadicInt.toZMod (ratToZ3 Y hY_int) = 2)
    (hv_mod : PadicInt.toZMod (ratToZ3 v hv_int) = 1) : u = 1 / 2 := by
  set uZ := ratToZ3 u hu_int
  set YZ := ratToZ3 Y hY_int
  set vZ := ratToZ3 v hv_int
  have hinv2_Q : ((1 / 2 : ℚ) : Q3) = (inv2Z3 : Q3) := by
    have h2 := two_mul_inv2Z3_Q3; push_cast; linear_combination -(1 / 2 : Q3) * h2
  obtain ⟨hYZ_sq, hvZ_sq⟩ := X_eq_Z3 hon hu_int hY_int hv_int
  -- `Phi(u, Y, v)` lies directly in `ChartUQ`
  set u1Q : ℚ := -(u + 1)
  set u0Q : ℚ := (Y + 6 * u ^ 2) * (1 / 2 : ℚ) ^ 2
  set u1Z : Z3 := -(uZ + 1)
  set u0Z : Z3 := (YZ + 6 * uZ ^ 2) * inv2Z3 ^ 2
  have hu1_eq : (u1Q : Q3) = (u1Z : Q3) := by
    simp only [u1Q, u1Z, Rat.cast_neg, Rat.cast_add, Rat.cast_one, PadicInt.coe_neg,
      PadicInt.coe_add, PadicInt.coe_one, ratToZ3_coe, uZ]
  have hu0_eq : (u0Q : Q3) = (u0Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [u0Q, u0Z, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      map_add, map_mul, map_pow, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hinv2_Q, uZ, YZ]
  have hu1_int : ‖(u1Q : Q3)‖ ≤ 1 := by rw [hu1_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu0_int : ‖(u0Q : Q3)‖ ≤ 1 := by rw [hu0_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu1_r : ratToZ3 u1Q hu1_int = u1Z := PadicInt.coe_inj.mp hu1_eq
  have hu0_r : ratToZ3 u0Q hu0_int = u0Z := PadicInt.coe_inj.mp hu0_eq
  have h0_int : ‖((0 : ℚ) : Q3)‖ ≤ 1 := by simp
  have h0_mod : PadicInt.toZMod (ratToZ3 (0 : ℚ) h0_int) = 0 := by
    have : ratToZ3 (0 : ℚ) h0_int = 0 := PadicInt.coe_inj.mp (by simp)
    rw [this, map_zero]
  have hu1_mod : PadicInt.toZMod u1Z = 0 := by
    simp only [u1Z, map_neg, map_add, map_one, hu_mod]; decide
  have hu0_mod : PadicInt.toZMod u0Z = 2 := by
    simp only [u0Z, map_add, map_mul, map_pow, map_ofNat, hu_mod, hY_mod, toZMod_inv2Z3]; decide
  let pP : ChartUQ :=
    { u₁ := u1Q, u₀ := u0Q, v₁ := 0, v₀ := v
      hu₁_int := hu1_int, hu₀_int := hu0_int, hv₁_int := h0_int, hv₀_int := hv_int
      hu₁_mod := by rw [hu1_r]; exact hu1_mod
      hu₀_mod := by rw [hu0_r]; exact hu0_mod
      hv₁_mod := h0_mod
      hv₀_mod := hv_mod
      hdvd := by
        rw [fCurve_eq_fCurvePoly]
        simpa only [PhiU, u1Q, u0Q] using Phi_dvd u Y v (1 / 2 : ℚ) (by norm_num) hon.1 hon.2 }
  -- Ideal relation: `(pP.toIdeal * mumfordIdeal E0UQ.U (-E0UQ.V)) * E0UQ.toIdeal ~ pP.toIdeal`
  have hI_ne : pP.toIdeal * mumfordIdeal E0UQ.U (-E0UQ.V) ≠ ⊥ :=
    ideal_mul_ne_bot (mumfordIdeal_ne_bot pP.U_monic.ne_zero)
      (mumfordIdeal_ne_bot E0UQ.U_monic.ne_zero)
  have hrel : IdealEquiv ((pP.toIdeal * mumfordIdeal E0UQ.U (-E0UQ.V)) * E0UQ.toIdeal) pP.toIdeal := by
    have hconj : mumfordIdeal E0UQ.U (-E0UQ.V) * E0UQ.toIdeal =
        Ideal.span {CoordRing.ofPoly E0UQ.U} := by
      rw [mul_comm]
      exact mumfordIdeal_mul_conj (S := 0) (T := Polynomial.C (1 / 2 : ℚ))
        (by rw [E0UQ_V_eq, zero_mul, zero_add, map_one, mul_one,
              show (2 : Polynomial ℚ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
              ← map_mul]; norm_num) E0UQ.hdvd
    rw [mul_assoc, hconj, mul_comm pP.toIdeal]
    exact idealEquiv_principal_mul_left (ofPoly_ne_zero E0UQ.U_monic.ne_zero) pP.toIdeal
  have hlogP : logOmega pP.toChartU = 0 := by
    have h := logOmega_eq_of_idealEquiv_mul hrank hI_ne hrel
    rw [E0UQ_toChartU, logOmega_E0U] at h
    exact h.symm
  -- Power series parameterization around `u₀ = 1/2`
  set tZ : Z3 := uZ - inv2Z3
  have ht_lt : ‖tZ‖ < 1 := norm_lt_one_iff_toZMod_eq_zero.mpr (by
    simp only [tZ, map_sub, hu_mod, toZMod_inv2Z3]; decide)
  set uS : PowerSeries Z3 := PowerSeries.C inv2Z3 + PowerSeries.X
  set gY : PowerSeries Z3 := 20 * uS ^ 4 - 16 * uS ^ 3 + 1
  have hgY : PadicInt.toZMod (PowerSeries.constantCoeff gY) = 1 := by
    simp only [gY, uS, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, add_zero,
      toZMod_inv2Z3]; decide
  set YS : PowerSeries Z3 := -sqrtPS gY hgY
  have hYS_sq : YS ^ 2 = gY := by simp only [YS, neg_sq]; exact sqrtPS_sq gY hgY
  have hYS_0 : PowerSeries.constantCoeff YS = inv2Z3 := by
    have h0 : PowerSeries.constantCoeff (sqrtPS gY hgY) = -inv2Z3 := by
      rw [constantCoeff_sqrtPS]
      apply (eq_sqrtUnit3_of_sq _ _).symm
      · simp only [gY, uS, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
          PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        have h4 : (4 : Z3) * inv2Z3 ^ 2 = 1 := by linear_combination (2 * inv2Z3 + 1) * two_mul_inv2Z3
        have h8 : (8 : Z3) * inv2Z3 ^ 3 = 1 := by linear_combination (4 * inv2Z3 ^ 2 + 2 * inv2Z3 + 1) * two_mul_inv2Z3
        linear_combination -5 * inv2Z3 ^ 2 * h4 + 2 * h8 - h4
      · simp only [map_neg, toZMod_inv2Z3]; decide
    simp only [YS, map_neg, h0, neg_neg]
  have hYS_mod : PadicInt.toZMod (PowerSeries.constantCoeff YS) = 2 := by
    rw [hYS_0, toZMod_inv2Z3]
  set gv : PowerSeries Z3 := 1 - WPolyR uS YS
  have hgv : PadicInt.toZMod (PowerSeries.constantCoeff gv) = 1 := by
    simp only [gv, WPolyR, uS, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, add_zero,
      toZMod_inv2Z3, hYS_mod]; decide
  set vS : PowerSeries Z3 := sqrtPS gv hgv
  have hvS_sq : vS ^ 2 = gv := sqrtPS_sq gv hgv
  have hvS_mod : PadicInt.toZMod (PowerSeries.constantCoeff vS) = 1 := by
    rw [constantCoeff_sqrtPS]; exact toZMod_sqrtUnit3 hgv
  have huS_ev : eval3 uS tZ = uZ := by
    simp only [uS, eval3_add _ _ ht_lt, eval3_C, eval3_X, tZ]; ring
  have hYS_ev : eval3 YS tZ = YZ := by
    have hgY_ev : eval3 gY tZ = YZ ^ 2 := by
      rw [hYZ_sq, eval3_eq_hom _ ht_lt]
      simp only [gY, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
      rw [← eval3_eq_hom _ ht_lt, huS_ev]
    have hsq : (-YZ) ^ 2 = eval3 gY tZ := by rw [neg_sq, hgY_ev]
    have hm1 : PadicInt.toZMod (-YZ) = 1 := by rw [map_neg, hY_mod]; decide
    have h1 := eq_sqrtUnit3_of_sq hsq hm1
    simp only [YS, eval3_neg, eval3_sqrtPS _ hgY ht_lt, ← h1, neg_neg]
  have hvS_ev : eval3 vS tZ = vZ := by
    have hgv_ev : eval3 gv tZ = vZ ^ 2 := by
      rw [hvZ_sq, eval3_eq_hom _ ht_lt]
      simp only [gv, WPolyR, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
      rw [← eval3_eq_hom _ ht_lt, ← eval3_eq_hom _ ht_lt, huS_ev, hYS_ev]
    have h1 := eq_sqrtUnit3_of_sq hgv_ev.symm hv_mod
    rw [eval3_sqrtPS _ hgv ht_lt, ← h1]
  set inv2PS : PowerSeries Z3 := PowerSeries.C inv2Z3
  have h2PS : (2 : PowerSeries Z3) * inv2PS = 1 := by
    rw [show (2 : PowerSeries Z3) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul, two_mul_inv2Z3, map_one]
  set U1X : PowerSeries Z3 := -(uS + 1)
  set U0X : PowerSeries Z3 := (YS + 6 * uS ^ 2) * inv2PS ^ 2
  have hU1X_mod : PadicInt.toZMod (PowerSeries.constantCoeff U1X) = 0 := by
    simp only [U1X, uS, map_neg, map_add, map_one, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, map_zero, add_zero, toZMod_inv2Z3]; decide
  have hU0X_mod : PadicInt.toZMod (PowerSeries.constantCoeff U0X) = 2 := by
    simp only [U0X, uS, inv2PS, map_add, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, map_zero, add_zero, toZMod_inv2Z3, hYS_mod]; decide
  have hdvdPS := Phi_dvd uS YS vS inv2PS h2PS hYS_sq hvS_sq
  have hch := chartU_roots_log_eq U1X U0X 0 vS hU1X_mod hU0X_mod (by simp) hvS_mod hdvdPS ht_lt
  have hU1X_ev : eval3 U1X tZ = u1Z := by
    simp only [U1X, u1Z, eval3_neg, eval3_add _ _ ht_lt, eval3_one, huS_ev]
  have hU0X_ev : eval3 U0X tZ = u0Z := by
    rw [eval3_eq_hom _ ht_lt]
    simp only [U0X, u0Z, inv2PS, map_add, map_mul, map_pow, map_ofNat]
    rw [← eval3_eq_hom _ ht_lt, ← eval3_eq_hom _ ht_lt, ← eval3_eq_hom _ ht_lt,
      hYS_ev, huS_ev, eval3_C]
  have hpq_eq : rootsToChartU (eval3 U1X tZ) (eval3 U0X tZ)
      (by rw [toZMod_eval3 _ ht_lt, hU1X_mod]) (by rw [toZMod_eval3 _ ht_lt, hU0X_mod]) =
      pP.toChartU := by
    apply ChartU.ext
    · change (-eval3 U1X tZ - sqrtUnit3 (eval3 U1X tZ ^ 2 - 4 * eval3 U0X tZ)) * inv2Z3 =
        (-ratToZ3 u1Q hu1_int - sqrtUnit3 (ratToZ3 u1Q hu1_int ^ 2 - 4 * ratToZ3 u0Q hu0_int)) * inv2Z3
      rw [hU1X_ev, hU0X_ev, hu1_r, hu0_r]
    · change (-eval3 U1X tZ + sqrtUnit3 (eval3 U1X tZ ^ 2 - 4 * eval3 U0X tZ)) * inv2Z3 =
        (-ratToZ3 u1Q hu1_int + sqrtUnit3 (ratToZ3 u1Q hu1_int ^ 2 - 4 * ratToZ3 u0Q hu0_int)) * inv2Z3
      rw [hU1X_ev, hU0X_ev, hu1_r, hu0_r]
  have hp0_eq : rootsToChartU (PowerSeries.constantCoeff U1X) (PowerSeries.constantCoeff U0X)
      hU1X_mod hU0X_mod = E0U := by
    apply rootsToChartU_eq_of_sum_prod
    · change (1 : Z3) + inv2Z3 = -(PowerSeries.constantCoeff U1X)
      simp only [U1X, uS, map_neg, map_add, map_one, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X, add_zero, neg_neg]; ring
    · change (1 : Z3) * inv2Z3 = PowerSeries.constantCoeff U0X
      simp only [U0X, uS, inv2PS, map_add, map_mul, map_pow, map_ofNat,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero, hYS_0]
      have h4 : (4 : Z3) * inv2Z3 ^ 2 = 1 := by linear_combination (2 * inv2Z3 + 1) * two_mul_inv2Z3
      linear_combination -inv2Z3 * h4 - 3 * inv2Z3 ^ 3 * two_mul_inv2Z3
  have ht0 : tZ = 0 := by
    apply X_omega_unique inv2Z3 YS vS hYS_sq (by rw [hYS_mod]; decide) (by rw [hvS_mod]; decide)
      (by simp only [uS, map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_C,
            PowerSeries.constantCoeff_X, map_zero, add_zero, toZMod_inv2Z3, hYS_mod]; decide) ht_lt
    have h1 := hch.1
    have h2 := hch.2
    rw [hpq_eq, hp0_eq, log0_E0U, sub_zero] at h1
    rw [hpq_eq, hp0_eq, log1_E0U, sub_zero] at h2
    rw [← h1, ← h2]
    exact hlogP
  have huZ_eq : uZ = inv2Z3 := sub_eq_zero.mp ht0
  have huQ_eq : (u : Q3) = ((1 / 2 : ℚ) : Q3) := by
    rw [hinv2_Q, ← huZ_eq, ratToZ3_coe]
  exact Rat.cast_injective (α := Q3) huQ_eq

/-! ### Section 3: Disk 2 `(u, Y, v) ≡ (0, 2, 2) (mod 3)` (Base `(0, -1, -1)`) -/

/-- Algebra for Disk 2: quadratic `Q₂ = v + c₂ U_X` through `Phi(u, Y, v)` and `(1/2, -1)`. -/
lemma c2_spec {R : Type*} [CommRing R] (u Y v inv2 invD : R)
    (h2 : 2 * inv2 = 1)
    (hD : (Y + 6 * u ^ 2 - 2 * u - 1) * invD = 1)
    (hY : Y ^ 2 = 20 * u ^ 4 - 16 * u ^ 3 + 1)
    (hv : v ^ 2 = 1 - WPolyR u Y) :
    let c2 : R := -4 * (1 + v) * invD
    let u1 : R := c2 ^ 2 * inv2 ^ 4 + u - 3 * inv2
    let u0 : R := -Y * inv2 ^ 2 - c2 ^ 2 * u * inv2 ^ 4 - c2 ^ 2 * inv2 ^ 5 -
      u ^ 2 * inv2 - u * inv2 + inv2 ^ 2
    let v1 : R := c2 * (u + 1 + u1)
    let v0 : R := -v - c2 * ((Y + 6 * u ^ 2) * inv2 ^ 2 - u0)
    let Q2 : Polynomial R := Polynomial.C v + Polynomial.C c2 * PhiU u Y inv2
    let U2 : Polynomial R := Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0
    let V2 : Polynomial R := Polynomial.C v1 * Polynomial.X + Polynomial.C v0
    Q2 ^ 2 - fCurvePoly R = Polynomial.C 16 * PhiU u Y inv2 * U2 * (Polynomial.X - Polynomial.C inv2) ∧
    Q2 + V2 = Polynomial.C c2 * U2 ∧
    Q2 - Polynomial.C (-1 : R) =
      (Polynomial.C c2 * (Polynomial.X + Polynomial.C (inv2 - u - 1))) *
        (Polynomial.X - Polynomial.C inv2) ∧
    U2 ∣ fCurvePoly R - V2 ^ 2 := by
  intro c2 u1 u0 v1 v0 Q2 U2 V2
  have h4 : 4 * inv2 ^ 2 = 1 := by linear_combination (2 * inv2 + 1) * h2
  have h8 : 8 * inv2 ^ 3 = 1 := by linear_combination (4 * inv2 ^ 2 + 2 * inv2 + 1) * h2
  have h16 : 16 * inv2 ^ 4 = 1 := by linear_combination (4 * inv2 ^ 2 + 1) * h4
  have h32' : 32 * inv2 ^ 5 = 1 := by
    calc 32 * inv2 ^ 5 = (2 * inv2) ^ 5 := by ring
      _ = 1 := by rw [h2, one_pow]
  have hPhi_half : (PhiU u Y inv2).eval inv2 = (Y + 6 * u ^ 2 - 2 * u - 1) * inv2 ^ 2 := by
    simp only [PhiU, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    linear_combination (u + 1) * inv2 * h2
  have hQ2_half : Q2.eval inv2 = -1 := by
    simp only [Q2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hPhi_half]
    simp only [c2]
    linear_combination -(1 + v) * invD * (Y + 6 * u ^ 2 - 2 * u - 1) * h4 - (1 + v) * hD
  have hQ2_m1 : Q2 - Polynomial.C (-1 : R) =
      (Polynomial.C c2 * (Polynomial.X + Polynomial.C (inv2 - u - 1))) *
        (Polynomial.X - Polynomial.C inv2) := by
    have hrem : v + 1 + c2 * ((Y + 6 * u ^ 2 - 2 * u - 1) * inv2 ^ 2) = 0 := by
      simp only [c2]
      linear_combination -(1 + v) * invD * (Y + 6 * u ^ 2 - 2 * u - 1) * h4 - (1 + v) * hD
    have hdiff : Q2 - Polynomial.C (-1 : R) -
        (Polynomial.C c2 * (Polynomial.X + Polynomial.C (inv2 - u - 1))) *
          (Polynomial.X - Polynomial.C inv2) =
        Polynomial.C (v + 1 + c2 * ((Y + 6 * u ^ 2 - 2 * u - 1) * inv2 ^ 2) +
          c2 * inv2 * (u + 1) * (2 * inv2 - 1)) := by
      simp only [Q2, PhiU, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
      ring
    exact sub_eq_zero.mp (by rw [hdiff, hrem, h2]; simp)
  have hQ2_V2 : Q2 + V2 = Polynomial.C c2 * U2 := by
    simp only [Q2, V2, U2, PhiU, v1, v0, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
      map_ofNat]
    ring
  have hPhiQ_eq := Phi_eq u Y v inv2 h2 hY hv
  have hQ2_sq_fac : Q2 ^ 2 - fCurvePoly R =
      PhiU u Y inv2 * (-PhiQ u Y + Polynomial.C (2 * v * c2) + Polynomial.C (c2 ^ 2) * PhiU u Y inv2) := by
    have h1 : Q2 ^ 2 - fCurvePoly R =
        -(fCurvePoly R - (Polynomial.C v) ^ 2) +
          PhiU u Y inv2 * (Polynomial.C (2 * v * c2) + Polynomial.C (c2 ^ 2) * PhiU u Y inv2) := by
      simp only [Q2, map_mul, map_pow, map_ofNat]; ring
    rw [h1, hPhiQ_eq]; ring
  -- Compare cubic cofactor with `C 16 * U2 * (X - C inv2)`
  set Δ : Polynomial R :=
    (-PhiQ u Y + Polynomial.C (2 * v * c2) + Polynomial.C (c2 ^ 2) * PhiU u Y inv2) -
      Polynomial.C 16 * U2 * (Polynomial.X - Polynomial.C inv2)
  have hΔ_const : Δ = Polynomial.C (Δ.coeff 0) := by
    have hΔ_exp : Δ =
        Polynomial.C (-(32 - 16 * u) + c2 ^ 2 - 16 * (u1 - inv2)) * Polynomial.X ^ 2 +
        Polynomial.C (-(4 * Y + 8 * u ^ 2 + 16 * u - 16) - c2 ^ 2 * (u + 1) -
          16 * (u0 - u1 * inv2)) * Polynomial.X +
        Polynomial.C (-(8 * Y * u - 4 * Y + 32 * u ^ 3 - 24 * u ^ 2) + 2 * v * c2 +
          c2 ^ 2 * ((Y + 6 * u ^ 2) * inv2 ^ 2) + 16 * u0 * inv2) := by
      simp only [Δ, PhiQ, PhiU, U2, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
        map_ofNat]; ring
    have hc2 : -(32 - 16 * u) + c2 ^ 2 - 16 * (u1 - inv2) = 0 := by
      simp only [u1]
      linear_combination -c2 ^ 2 * h16 + 32 * h2
    have hc1 : -(4 * Y + 8 * u ^ 2 + 16 * u - 16) - c2 ^ 2 * (u + 1) -
        16 * (u0 - u1 * inv2) = 0 := by
      simp only [u0, u1]
      linear_combination (4 * Y - 4) * h4 + c2 ^ 2 * u * h16 + c2 ^ 2 * h32' +
        (8 * u ^ 2 + 16 * u - 12 - 24 * inv2) * h2
    rw [hΔ_exp, hc2, hc1]
    simp only [map_zero, zero_mul, zero_add, Polynomial.coeff_C_zero]
  have hf_half' : (fCurvePoly R).eval inv2 = 1 := by
    simp only [fCurvePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    linear_combination -inv2 * h16 + 3 * h16 - 6 * h8 + 4 * h4
  have hPhiΔ_eval : (PhiU u Y inv2 * Δ).eval inv2 = 0 := by
    have hrel : PhiU u Y inv2 * Δ =
        (Q2 ^ 2 - fCurvePoly R) - Polynomial.C 16 * PhiU u Y inv2 * U2 * (Polynomial.X - Polynomial.C inv2) := by
      calc PhiU u Y inv2 * Δ
          = PhiU u Y inv2 * (-PhiQ u Y + Polynomial.C (2 * v * c2) +
              Polynomial.C (c2 ^ 2) * PhiU u Y inv2) -
            Polynomial.C 16 * PhiU u Y inv2 * U2 * (Polynomial.X - Polynomial.C inv2) := by
              simp only [Δ]; ring
        _ = _ := by rw [← hQ2_sq_fac]
    rw [hrel]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, hQ2_half, hf_half', sub_self, mul_zero]
    ring
  have hΔ0 : Δ.coeff 0 = 0 := by
    rw [Polynomial.eval_mul, hPhi_half, hΔ_const, Polynomial.eval_C] at hPhiΔ_eval
    have hunit : (4 * invD) * ((Y + 6 * u ^ 2 - 2 * u - 1) * inv2 ^ 2) = 1 := by
      calc (4 * invD) * ((Y + 6 * u ^ 2 - 2 * u - 1) * inv2 ^ 2)
          = (4 * inv2 ^ 2) * ((Y + 6 * u ^ 2 - 2 * u - 1) * invD) := by ring
        _ = 1 := by rw [h4, hD, mul_one]
    calc Δ.coeff 0 = 1 * Δ.coeff 0 := (one_mul _).symm
      _ = ((4 * invD) * ((Y + 6 * u ^ 2 - 2 * u - 1) * inv2 ^ 2)) * Δ.coeff 0 := by rw [hunit]
      _ = (4 * invD) * (((Y + 6 * u ^ 2 - 2 * u - 1) * inv2 ^ 2) * Δ.coeff 0) := by ring
      _ = 0 := by rw [hPhiΔ_eval, mul_zero]
  have hΔ_zero : Δ = 0 := by rw [hΔ_const, hΔ0, map_zero]
  have hfac : Q2 ^ 2 - fCurvePoly R =
      Polynomial.C 16 * PhiU u Y inv2 * U2 * (Polynomial.X - Polynomial.C inv2) := by
    rw [hQ2_sq_fac]
    have h := sub_eq_zero.mp hΔ_zero
    rw [h]; ring
  have hdvd : U2 ∣ fCurvePoly R - V2 ^ 2 := by
    refine ⟨Polynomial.C c2 * (Q2 - V2) - Polynomial.C 16 * PhiU u Y inv2 * (Polynomial.X - Polynomial.C inv2), ?_⟩
    linear_combination -hfac + (Q2 - V2) * hQ2_V2
  exact ⟨hfac, hQ2_V2, hQ2_m1, hdvd⟩

lemma X_disk2 (hrank : RankLeOneOnFZ) {u Y v : ℚ} (hon : OnCurveX u Y v)
    (hu_int : ‖(u : Q3)‖ ≤ 1) (hY_int : ‖(Y : Q3)‖ ≤ 1) (hv_int : ‖(v : Q3)‖ ≤ 1)
    (hu_mod : PadicInt.toZMod (ratToZ3 u hu_int) = 0)
    (hY_mod : PadicInt.toZMod (ratToZ3 Y hY_int) = 2)
    (hv_mod : PadicInt.toZMod (ratToZ3 v hv_int) = 2) : u = 0 := by
  set uZ := ratToZ3 u hu_int
  set YZ := ratToZ3 Y hY_int
  set vZ := ratToZ3 v hv_int
  have hinv2_Q : ((1 / 2 : ℚ) : Q3) = (inv2Z3 : Q3) := by
    have h2 := two_mul_inv2Z3_Q3; push_cast; linear_combination -(1 / 2 : Q3) * h2
  obtain ⟨hYZ_sq, hvZ_sq⟩ := X_eq_Z3 hon hu_int hY_int hv_int
  -- Rational point `pP : ChartUQ` from `c2_spec`
  set D2Q : ℚ := Y + 6 * u ^ 2 - 2 * u - 1
  set D2Z : Z3 := YZ + 6 * uZ ^ 2 - 2 * uZ - 1
  have hD2_mod : PadicInt.toZMod D2Z = 1 := by
    simp only [D2Z, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hu_mod, hY_mod]; decide
  have hD2_ne_Z : PadicInt.toZMod D2Z ≠ 0 := by rw [hD2_mod]; decide
  have hD2_Q_eq : (D2Q : Q3) = (D2Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [D2Q, D2Z, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_one,
      Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, uZ, YZ]
  have hD2_ne_Q : D2Q ≠ 0 := fun h0 => by
    have hZ : D2Z = 0 := PadicInt.coe_inj.mp (by rw [← hD2_Q_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hD2_ne_Z (by rw [hZ, map_zero])
  set invD2Z := invUnitZ3 hD2_ne_Z
  have hinvD2_mod : PadicInt.toZMod invD2Z = 1 := toZMod_invUnitZ3_of_eq_one hD2_mod hD2_ne_Z
  have hinvD2_Q : ((D2Q⁻¹ : ℚ) : Q3) = (invD2Z : Q3) := by
    have hmul : (D2Q : Q3) * (invD2Z : Q3) = 1 := by
      rw [hD2_Q_eq, ← PadicInt.coe_mul, mul_invUnitZ3 hD2_ne_Z, PadicInt.coe_one]
    have hq : (D2Q : Q3) * ((D2Q⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hD2_ne_Q, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  set c2Q : ℚ := -4 * (1 + v) * D2Q⁻¹
  set u1Q : ℚ := c2Q ^ 2 * (1 / 2 : ℚ) ^ 4 + u - 3 * (1 / 2 : ℚ)
  set u0Q : ℚ := -Y * (1 / 2 : ℚ) ^ 2 - c2Q ^ 2 * u * (1 / 2 : ℚ) ^ 4 -
    c2Q ^ 2 * (1 / 2 : ℚ) ^ 5 - u ^ 2 * (1 / 2 : ℚ) - u * (1 / 2 : ℚ) + (1 / 2 : ℚ) ^ 2
  set v1Q : ℚ := c2Q * (u + 1 + u1Q)
  set v0Q : ℚ := -v - c2Q * ((Y + 6 * u ^ 2) * (1 / 2 : ℚ) ^ 2 - u0Q)
  set c2Z : Z3 := -4 * (1 + vZ) * invD2Z
  set u1Z : Z3 := c2Z ^ 2 * inv2Z3 ^ 4 + uZ - 3 * inv2Z3
  set u0Z : Z3 := -YZ * inv2Z3 ^ 2 - c2Z ^ 2 * uZ * inv2Z3 ^ 4 -
    c2Z ^ 2 * inv2Z3 ^ 5 - uZ ^ 2 * inv2Z3 - uZ * inv2Z3 + inv2Z3 ^ 2
  set v1Z : Z3 := c2Z * (uZ + 1 + u1Z)
  set v0Z : Z3 := -vZ - c2Z * ((YZ + 6 * uZ ^ 2) * inv2Z3 ^ 2 - u0Z)
  have hc2_eq : (c2Q : Q3) = (c2Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [c2Q, c2Z, Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat,
      map_add, map_mul, map_neg, map_one, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hinvD2_Q, vZ]
  have hu1_eq : (u1Q : Q3) = (u1Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [u1Q, u1Z, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      map_add, map_sub, map_mul, map_pow, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hinv2_Q, hc2_eq, uZ]
  have hu0_eq : (u0Q : Q3) = (u0Z : Q3) := by
    simp only [u0Q, u0Z, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_neg,
      ratToZ3_coe, hinv2_Q, hc2_eq, uZ, YZ]
  have hv1_eq : (v1Q : Q3) = (v1Z : Q3) := by
    simp only [v1Q, v1Z, Rat.cast_add, Rat.cast_mul, Rat.cast_one,
      PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_one, ratToZ3_coe, hc2_eq, hu1_eq, uZ]
  have hv0_eq : (v0Q : Q3) = (v0Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [v0Q, v0Z, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    simp only [← coe_eq_ringHom_Z3, ratToZ3_coe, hinv2_Q, hc2_eq, hu0_eq, uZ, YZ, vZ]
  have hu1_int : ‖(u1Q : Q3)‖ ≤ 1 := by rw [hu1_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu0_int : ‖(u0Q : Q3)‖ ≤ 1 := by rw [hu0_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hv1_int : ‖(v1Q : Q3)‖ ≤ 1 := by rw [hv1_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hv0_int : ‖(v0Q : Q3)‖ ≤ 1 := by rw [hv0_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu1_r : ratToZ3 u1Q hu1_int = u1Z := PadicInt.coe_inj.mp hu1_eq
  have hu0_r : ratToZ3 u0Q hu0_int = u0Z := PadicInt.coe_inj.mp hu0_eq
  have hv1_r : ratToZ3 v1Q hv1_int = v1Z := PadicInt.coe_inj.mp hv1_eq
  have hv0_r : ratToZ3 v0Q hv0_int = v0Z := PadicInt.coe_inj.mp hv0_eq
  have hc2_mod : PadicInt.toZMod c2Z = 0 := by
    simp only [c2Z, map_mul, map_neg, map_add, map_one, map_ofNat, hv_mod, hinvD2_mod]; decide
  have hu1_mod : PadicInt.toZMod u1Z = 0 := by
    simp only [u1Z, map_add, map_sub, map_mul, map_pow, map_ofNat, hc2_mod, hu_mod, toZMod_inv2Z3]; decide
  have hu0_mod : PadicInt.toZMod u0Z = 2 := by
    simp only [u0Z, map_add, map_sub, map_mul, map_pow, map_neg, hc2_mod, hu_mod, hY_mod, toZMod_inv2Z3]; decide
  have hv1_mod : PadicInt.toZMod v1Z = 0 := by
    simp only [v1Z, map_mul, map_add, map_one, hc2_mod, hu_mod, hu1_mod]; decide
  have hv0_mod : PadicInt.toZMod v0Z = 1 := by
    simp only [v0Z, map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat, hv_mod, hc2_mod, hY_mod,
      hu_mod, hu0_mod, toZMod_inv2Z3]; decide
  have hspecQ := c2_spec u Y v (1 / 2 : ℚ) D2Q⁻¹ (by norm_num) (mul_inv_cancel₀ hD2_ne_Q) hon.1 hon.2
  dsimp only at hspecQ
  let pP : ChartUQ :=
    { u₁ := u1Q, u₀ := u0Q, v₁ := v1Q, v₀ := v0Q
      hu₁_int := hu1_int, hu₀_int := hu0_int, hv₁_int := hv1_int, hv₀_int := hv0_int
      hu₁_mod := by rw [hu1_r]; exact hu1_mod
      hu₀_mod := by rw [hu0_r]; exact hu0_mod
      hv₁_mod := by rw [hv1_r]; exact hv1_mod
      hv₀_mod := by rw [hv0_r]; exact hv0_mod
      hdvd := by rw [fCurve_eq_fCurvePoly]; exact hspecQ.2.2.2 }
  -- Ideal relation for general `R` and base `R₀ = (0, -1, -1)`
  set Q2Q : Polynomial ℚ := Polynomial.C v + Polynomial.C c2Q * PhiU u Y (1 / 2 : ℚ)
  have hPhi_half_ne : (PhiU u Y (1 / 2 : ℚ)).eval (1 / 2 : ℚ) ≠ 0 := by
    have h : (PhiU u Y (1 / 2 : ℚ)).eval (1 / 2 : ℚ) = D2Q / 4 := by
      simp only [PhiU, D2Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]; ring
    rw [h]; exact div_ne_zero hD2_ne_Q (by norm_num)
  have hcopQ : ∃ S₁ S₂ : Polynomial ℚ,
      S₁ * PhiU u Y (1 / 2 : ℚ) + S₂ * (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) = 1 := by
    obtain ⟨K, hK⟩ := (Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot.def]) :
      (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) ∣
        PhiU u Y (1 / 2 : ℚ) - Polynomial.C ((PhiU u Y (1 / 2 : ℚ)).eval (1 / 2 : ℚ)))
    refine ⟨Polynomial.C ((PhiU u Y (1 / 2 : ℚ)).eval (1 / 2 : ℚ))⁻¹,
      -Polynomial.C ((PhiU u Y (1 / 2 : ℚ)).eval (1 / 2 : ℚ))⁻¹ * K, ?_⟩
    have hinv : Polynomial.C ((PhiU u Y (1 / 2 : ℚ)).eval (1 / 2 : ℚ))⁻¹ *
        Polynomial.C ((PhiU u Y (1 / 2 : ℚ)).eval (1 / 2 : ℚ)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hPhi_half_ne, map_one]
    linear_combination Polynomial.C ((PhiU u Y (1 / 2 : ℚ)).eval (1 / 2 : ℚ))⁻¹ * hK + hinv
  obtain ⟨S1Q, S2Q, hcopQ'⟩ := hcopQ
  have hfacQ : Q2Q ^ 2 - fCurve =
      Polynomial.C 16 * (PhiU u Y (1 / 2 : ℚ) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ))) * pP.U := by
    have h := hspecQ.1
    rw [← fCurve_eq_fCurvePoly] at h
    change Q2Q ^ 2 - fCurve = Polynomial.C 16 * (PhiU u Y (1 / 2 : ℚ) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ))) *
      (Polynomial.X ^ 2 + Polynomial.C u1Q * Polynomial.X + Polynomial.C u0Q)
    linear_combination h
  have hmulQ : mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) * pointIdeal (1 / 2 : ℚ) (-1) =
      mumfordIdeal (PhiU u Y (1 / 2 : ℚ) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ))) Q2Q := by
    rw [pointIdeal_eq_mumfordIdeal]
    exact mumfordIdeal_mul_of_coprime (S₁ := S1Q) (S₂ := S2Q) (S₃ := 0)
      ⟨Polynomial.C c2Q, by simp only [Q2Q]; ring⟩
      ⟨Polynomial.C c2Q * (Polynomial.X + Polynomial.C ((1 / 2 : ℚ) - u - 1)), by
        rw [mul_comm]; exact hspecQ.2.2.1⟩
      ⟨-Polynomial.C 16 * pP.U, by linear_combination -hfacQ⟩
      (by rw [zero_mul, add_zero]; exact hcopQ')
  have hstepR : IdealEquiv
      (mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) * pointIdeal (1 / 2 : ℚ) (-1))
      pP.toIdeal := by
    rw [hmulQ]
    exact mumfordIdeal_reduce (c := 16) (by norm_num) pP.U_monic.ne_zero hfacQ
      ⟨-Polynomial.C c2Q, by
        change -Q2Q - (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q) =
          (Polynomial.X ^ 2 + Polynomial.C u1Q * Polynomial.X + Polynomial.C u0Q) * -Polynomial.C c2Q
        linear_combination -hspecQ.2.1⟩
  -- Base point `R₀ = (0, -1, -1)` gives `mumfordIdeal PhiU0 (-1) * pointIdeal (1/2) (-1) ~ E0UQ.toIdeal`
  set PhiU0 : Polynomial ℚ := PhiU 0 (-1) (1 / 2 : ℚ)
  have hspec0 := c2_spec (0 : ℚ) (-1) (-1) (1 / 2 : ℚ) (-2 : ℚ)⁻¹
    (by norm_num) (by norm_num) (by norm_num) (by simp [WPolyR])
  dsimp only at hspec0
  have hE0_from_0 : IdealEquiv
      (mumfordIdeal PhiU0 (Polynomial.C (-1 : ℚ)) * pointIdeal (1 / 2 : ℚ) (-1))
      E0UQ.toIdeal := by
    have hc2_0 : (-4 : ℚ) * (1 + (-1 : ℚ)) * (-2 : ℚ)⁻¹ = 0 := by ring
    have hQ2_0 : Polynomial.C (-1 : ℚ) + Polynomial.C ((-4 : ℚ) * (1 + (-1 : ℚ)) * (-2 : ℚ)⁻¹) * PhiU0 =
        Polynomial.C (-1 : ℚ) := by rw [hc2_0, map_zero, zero_mul, add_zero]
    have hU2_0 : Polynomial.X ^ 2 + Polynomial.C (((-4 : ℚ) * (1 + -1) * (-2 : ℚ)⁻¹) ^ 2 * (1 / 2 : ℚ) ^ 4 +
        (0 : ℚ) - 3 * (1 / 2 : ℚ)) * Polynomial.X +
        Polynomial.C (-(-1 : ℚ) * (1 / 2 : ℚ) ^ 2 - ((-4 : ℚ) * (1 + -1) * (-2 : ℚ)⁻¹) ^ 2 * 0 * (1 / 2 : ℚ) ^ 4 -
          ((-4 : ℚ) * (1 + -1) * (-2 : ℚ)⁻¹) ^ 2 * (1 / 2 : ℚ) ^ 5 - (0 : ℚ) ^ 2 * (1 / 2 : ℚ) -
          0 * (1 / 2 : ℚ) + (1 / 2 : ℚ) ^ 2) = E0UQ.U := by
      rw [E0UQ_U_eq]; congr 1 <;> congr 1 <;> norm_num
    have hfac0 : (Polynomial.C (-1 : ℚ)) ^ 2 - fCurve =
        Polynomial.C 16 * (PhiU0 * (Polynomial.X - Polynomial.C (1 / 2 : ℚ))) * E0UQ.U := by
      have h := hspec0.1
      rw [← fCurve_eq_fCurvePoly, hQ2_0, hU2_0] at h
      linear_combination h
    have hcop0 : (Polynomial.C (-2 : ℚ)) * PhiU0 +
        (Polynomial.C 2 * Polynomial.X + Polynomial.C (-1 : ℚ)) *
          (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) = 1 := by
      have h0 : PhiU0 = Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (-1 / 4 : ℚ) := by
        simp only [PhiU0, PhiU, zero_add, map_neg, map_one]
        have h : (((-1 : ℚ) + 6 * 0 ^ 2) * (1 / 2 : ℚ) ^ 2 : ℚ) = -1 / 4 := by norm_num
        rw [h]; ring
      rw [h0]
      have hC2m : Polynomial.C (-2 : ℚ) = -2 := by rw [map_neg, map_ofNat]
      have hC2p : Polynomial.C (2 : ℚ) = 2 := map_ofNat Polynomial.C 2
      have hCm1 : Polynomial.C (-1 : ℚ) = -1 := by rw [map_neg, map_one]
      have h1 : Polynomial.C (-1 / 4 : ℚ) * (-2 : Polynomial ℚ) = Polynomial.C (1 / 2 : ℚ) := by
        rw [← hC2m, ← map_mul]; norm_num
      have h3 : (2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
        rw [← hC2p, ← map_mul]; norm_num
      rw [hC2m, hC2p, hCm1]
      linear_combination h1 - Polynomial.X * h3 + h3
    have hmul0 : mumfordIdeal PhiU0 (Polynomial.C (-1 : ℚ)) * pointIdeal (1 / 2 : ℚ) (-1) =
        mumfordIdeal (PhiU0 * (Polynomial.X - Polynomial.C (1 / 2 : ℚ))) (Polynomial.C (-1 : ℚ)) := by
      rw [pointIdeal_eq_mumfordIdeal]
      exact mumfordIdeal_mul_of_coprime (S₁ := Polynomial.C (-2 : ℚ))
        (S₂ := Polynomial.C 2 * Polynomial.X + Polynomial.C (-1 : ℚ)) (S₃ := 0)
        ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨-Polynomial.C 16 * E0UQ.U, by linear_combination -hfac0⟩
        (by rw [zero_mul, add_zero]; exact hcop0)
    rw [hmul0]
    exact mumfordIdeal_reduce (c := 16) (by norm_num) E0UQ.U_monic.ne_zero hfac0
      ⟨0, by rw [E0UQ_V_eq, map_neg, map_one]; ring⟩
  set I : Ideal (CoordRing fCurve) :=
    mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) * mumfordIdeal PhiU0 (Polynomial.C (1 : ℚ))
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
  have hI_ne : I ≠ ⊥ := ideal_mul_ne_bot (mumfordIdeal_ne_bot hPhiU_ne) (mumfordIdeal_ne_bot hPhiU0_ne)
  have hrel : IdealEquiv (I * E0UQ.toIdeal) pP.toIdeal := by
    have h1 := ta_idealEquiv_mul (ta_idealEquiv_refl I) (ta_idealEquiv_symm hE0_from_0)
    have hrew : I * (mumfordIdeal PhiU0 (Polynomial.C (-1 : ℚ)) * pointIdeal (1 / 2 : ℚ) (-1)) =
        (mumfordIdeal PhiU0 (Polynomial.C (1 : ℚ)) * mumfordIdeal PhiU0 (Polynomial.C (-1 : ℚ))) *
        (mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) * pointIdeal (1 / 2 : ℚ) (-1)) := by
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
          have h := Phi_dvd (0 : ℚ) (-1) 1 (1 / 2 : ℚ) (by norm_num) (by norm_num) (by simp [WPolyR])
          simpa [PhiU0] using h)
    have h2 : IdealEquiv
        (I * (mumfordIdeal PhiU0 (Polynomial.C (-1 : ℚ)) * pointIdeal (1 / 2 : ℚ) (-1)))
        (mumfordIdeal (PhiU u Y (1 / 2 : ℚ)) (Polynomial.C v) * pointIdeal (1 / 2 : ℚ) (-1)) := by
      rw [hrew, hconj0]
      exact idealEquiv_principal_mul_left (ofPoly_ne_zero hPhiU0_ne) _
    exact ta_idealEquiv_trans (ta_idealEquiv_trans h1 h2) hstepR
  have hlogP : logOmega pP.toChartU = 0 := by
    have h := logOmega_eq_of_idealEquiv_mul hrank hI_ne hrel
    rw [E0UQ_toChartU, logOmega_E0U] at h
    exact h.symm
  -- Power series family around `u₀ = 0`, `Y₀ = -1`, `v₀ = -1`
  have hu_lt : ‖uZ‖ < 1 := norm_lt_one_iff_toZMod_eq_zero.mpr hu_mod
  set uS : PowerSeries Z3 := PowerSeries.C (0 : Z3) + PowerSeries.X
  have huS_eq : uS = PowerSeries.X := by simp [uS]
  set gY : PowerSeries Z3 := 20 * uS ^ 4 - 16 * uS ^ 3 + 1
  have hgY : PadicInt.toZMod (PowerSeries.constantCoeff gY) = 1 := by
    simp only [gY, huS_eq, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_X, map_zero]; decide
  set YS : PowerSeries Z3 := -sqrtPS gY hgY
  have hYS_sq : YS ^ 2 = gY := by simp only [YS, neg_sq]; exact sqrtPS_sq gY hgY
  have hYS_0 : PowerSeries.constantCoeff YS = -1 := by
    have h0 : PowerSeries.constantCoeff (sqrtPS gY hgY) = 1 := by
      rw [constantCoeff_sqrtPS]
      apply (eq_sqrtUnit3_of_sq _ _).symm
      · simp [gY, huS_eq]
      · simp
    simp only [YS, map_neg, h0]
  have hYS_mod : PadicInt.toZMod (PowerSeries.constantCoeff YS) = 2 := by
    rw [hYS_0, map_neg, map_one]; decide
  set gv : PowerSeries Z3 := 1 - WPolyR uS YS
  have hgv : PadicInt.toZMod (PowerSeries.constantCoeff gv) = 1 := by
    simp only [gv, WPolyR, huS_eq, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_X, map_zero, mul_zero, zero_mul, sub_zero]
  set vS : PowerSeries Z3 := -sqrtPS gv hgv
  have hvS_sq : vS ^ 2 = gv := by simp only [vS, neg_sq]; exact sqrtPS_sq gv hgv
  have hvS_0 : PowerSeries.constantCoeff vS = -1 := by
    have h0 : PowerSeries.constantCoeff (sqrtPS gv hgv) = 1 := by
      rw [constantCoeff_sqrtPS]
      apply (eq_sqrtUnit3_of_sq _ _).symm
      · simp [gv, WPolyR, huS_eq]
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
    have h1 := eq_sqrtUnit3_of_sq (by rw [neg_sq, hgY_ev] : (-YZ) ^ 2 = eval3 gY uZ)
      (by rw [map_neg, hY_mod]; decide)
    simp only [YS, eval3_neg, eval3_sqrtPS _ hgY hu_lt, ← h1, neg_neg]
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
  set D2S : PowerSeries Z3 := YS + 6 * uS ^ 2 - 2 * uS - 1
  have hD2S_mod : PadicInt.toZMod (PowerSeries.constantCoeff D2S) = 1 := by
    simp only [D2S, huS_eq, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_X, map_zero, hYS_mod]; decide
  have hD2S_ne : PadicInt.toZMod (PowerSeries.constantCoeff D2S) ≠ 0 := by rw [hD2S_mod]; decide
  set invD2S : PowerSeries Z3 := invUnitPS hD2S_ne
  have hinvD2S_mod : PadicInt.toZMod (PowerSeries.constantCoeff invD2S) = 1 :=
    toZMod_constantCoeff_invUnitPS_of_eq_one hD2S_mod hD2S_ne
  set c2S : PowerSeries Z3 := -4 * (1 + vS) * invD2S
  set U1S : PowerSeries Z3 := c2S ^ 2 * inv2PS ^ 4 + uS - 3 * inv2PS
  set U0S : PowerSeries Z3 := -YS * inv2PS ^ 2 - c2S ^ 2 * uS * inv2PS ^ 4 -
    c2S ^ 2 * inv2PS ^ 5 - uS ^ 2 * inv2PS - uS * inv2PS + inv2PS ^ 2
  set V1S : PowerSeries Z3 := c2S * (uS + 1 + U1S)
  set V0S : PowerSeries Z3 := -vS - c2S * ((YS + 6 * uS ^ 2) * inv2PS ^ 2 - U0S)
  have hc2S_0 : PowerSeries.constantCoeff c2S = 0 := by
    simp only [c2S, map_mul, map_neg, map_add, map_one, map_ofNat, hvS_0]; ring
  have hc2S_mod : PadicInt.toZMod (PowerSeries.constantCoeff c2S) = 0 := by rw [hc2S_0, map_zero]
  have hU1S_mod : PadicInt.toZMod (PowerSeries.constantCoeff U1S) = 0 := by
    simp only [U1S, huS_eq, inv2PS, map_add, map_sub, map_mul, map_pow, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, hc2S_mod, toZMod_inv2Z3]; decide
  have hU0S_mod : PadicInt.toZMod (PowerSeries.constantCoeff U0S) = 2 := by
    simp only [U0S, huS_eq, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, hc2S_mod, hYS_mod,
      toZMod_inv2Z3]; decide
  have hV1S_mod : PadicInt.toZMod (PowerSeries.constantCoeff V1S) = 0 := by
    simp only [V1S, map_mul, hc2S_mod, zero_mul]
  have hV0S_mod : PadicInt.toZMod (PowerSeries.constantCoeff V0S) = 1 := by
    simp only [V0S, map_sub, map_neg, map_mul, hvS_mod, hc2S_mod, zero_mul, sub_zero]; decide
  have hspecPS := c2_spec uS YS vS inv2PS invD2S h2PS (mul_invUnitPS hD2S_ne) hYS_sq hvS_sq
  dsimp only at hspecPS
  -- Chart `U` log formula along `(U1S, U0S, V1S, V0S)`
  have hch := chartU_roots_log_eq U1S U0S V1S V0S hU1S_mod hU0S_mod hV1S_mod hV0S_mod
    hspecPS.2.2.2 hu_lt
  have hD2S_ev : eval3 D2S uZ = D2Z := by
    rw [eval3_eq_hom _ hu_lt]
    simp only [D2S, D2Z, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    rw [← eval3_eq_hom _ hu_lt, ← eval3_eq_hom _ hu_lt, hYS_ev, huS_ev]
  have hinvD2S_ev : eval3 invD2S uZ = invD2Z :=
    eval3_invUnitPS_eq hD2S_ne hu_lt hD2S_ev hD2_ne_Z
  have hc2S_ev : eval3 c2S uZ = c2Z := by
    rw [eval3_eq_hom _ hu_lt]
    simp only [c2S, c2Z, map_mul, map_neg, map_add, map_one, map_ofNat]
    rw [← eval3_eq_hom _ hu_lt, ← eval3_eq_hom _ hu_lt, hvS_ev, hinvD2S_ev]
  have hU1S_ev : eval3 U1S uZ = u1Z := by
    rw [eval3_eq_hom _ hu_lt]
    simp only [U1S, u1Z, inv2PS, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [← eval3_eq_hom _ hu_lt, ← eval3_eq_hom _ hu_lt, ← eval3_eq_hom _ hu_lt,
      hc2S_ev, eval3_C, huS_ev]
  have hU0S_ev : eval3 U0S uZ = u0Z := by
    rw [eval3_eq_hom _ hu_lt]
    simp only [U0S, u0Z, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg]
    rw [← eval3_eq_hom _ hu_lt, ← eval3_eq_hom _ hu_lt, ← eval3_eq_hom _ hu_lt,
      ← eval3_eq_hom _ hu_lt, hYS_ev, eval3_C, hc2S_ev, huS_ev]
  have hpq_eq : rootsToChartU (eval3 U1S uZ) (eval3 U0S uZ)
      (by rw [toZMod_eval3 _ hu_lt, hU1S_mod]) (by rw [toZMod_eval3 _ hu_lt, hU0S_mod]) =
      pP.toChartU := by
    apply ChartU.ext
    · change (-eval3 U1S uZ - sqrtUnit3 (eval3 U1S uZ ^ 2 - 4 * eval3 U0S uZ)) * inv2Z3 =
        (-ratToZ3 u1Q hu1_int - sqrtUnit3 (ratToZ3 u1Q hu1_int ^ 2 - 4 * ratToZ3 u0Q hu0_int)) * inv2Z3
      rw [hU1S_ev, hU0S_ev, hu1_r, hu0_r]
    · change (-eval3 U1S uZ + sqrtUnit3 (eval3 U1S uZ ^ 2 - 4 * eval3 U0S uZ)) * inv2Z3 =
        (-ratToZ3 u1Q hu1_int + sqrtUnit3 (ratToZ3 u1Q hu1_int ^ 2 - 4 * ratToZ3 u0Q hu0_int)) * inv2Z3
      rw [hU1S_ev, hU0S_ev, hu1_r, hu0_r]
  have hp0_eq : rootsToChartU (PowerSeries.constantCoeff U1S) (PowerSeries.constantCoeff U0S)
      hU1S_mod hU0S_mod = E0U := by
    apply rootsToChartU_eq_of_sum_prod
    · change (1 : Z3) + inv2Z3 = -(PowerSeries.constantCoeff U1S)
      simp only [U1S, huS_eq, inv2PS, map_add, map_sub, map_mul, map_pow, map_ofNat,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hc2S_0]
      linear_combination -two_mul_inv2Z3
    · change (1 : Z3) * inv2Z3 = PowerSeries.constantCoeff U0S
      simp only [U0S, huS_eq, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hc2S_0, hYS_0]
      linear_combination -inv2Z3 * two_mul_inv2Z3
  -- Abel transport via `abel_const_factor`
  set U1X : PowerSeries Z3 := -(uS + 1)
  set U0X : PowerSeries Z3 := (YS + 6 * uS ^ 2) * inv2PS ^ 2
  have hU1X_mod : PadicInt.toZMod (PowerSeries.constantCoeff U1X) = 2 := by
    simp only [U1X, huS_eq, map_neg, map_add, map_one, PowerSeries.constantCoeff_X, map_zero]; decide
  have hU0X_mod : PadicInt.toZMod (PowerSeries.constantCoeff U0X) = 2 := by
    simp only [U0X, huS_eq, inv2PS, map_add, map_mul, map_pow, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, hYS_mod, toZMod_inv2Z3]; decide
  have hcop_res_ne : PadicInt.toZMod (PowerSeries.constantCoeff
      (quadRes U1S U0S (U1X - U1S) (U0X - U0S))) ≠ 0 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, hU1S_mod, hU0S_mod,
      hU1X_mod, hU0X_mod]; decide
  have hcopPS := quad_coprime_of_res_unit U1X U0X U1S U0S (invUnitPS hcop_res_ne)
    (mul_invUnitPS hcop_res_ne)
  have hresX_ne : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes U1X U0X 0 vS)) ≠ 0 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, map_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_zero, zero_add, hvS_mod]; decide
  have hres2_ne : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes U1S U0S V1S V0S)) ≠ 0 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, hU1S_mod, hU0S_mod, hV1S_mod, hV0S_mod]; decide
  have hresX_nz : quadRes U1X U0X 0 vS ≠ 0 := fun h0 => hresX_ne (by rw [h0, map_zero, map_zero])
  have hres2_nz : quadRes U1S U0S (-V1S) (-V0S) ≠ 0 := fun h0 => by
    have h : quadRes U1S U0S (-V1S) (-V0S) = quadRes U1S U0S V1S V0S := by simp [quadRes]
    rw [h] at h0; exact hres2_ne (by rw [h0, map_zero, map_zero])
  have h16_nz : (16 : PowerSeries Z3) ≠ 0 := fun h0 => by
    have hm := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
    rw [map_ofNat, map_ofNat, map_zero, map_zero] at hm
    exact (by decide : (16 : ZMod 3) ≠ 0) hm
  have hP2_map : (Polynomial.X - Polynomial.C inv2Z3 : Polynomial Z3).map PowerSeries.C =
      Polynomial.X - Polynomial.C inv2PS := by
    simp [inv2PS]
  have hV2_map : (Polynomial.C (-1 : Z3) : Polynomial Z3).map PowerSeries.C =
      Polynomial.C (-1 : PowerSeries Z3) := by simp
  have hP2_ne : (Polynomial.X - Polynomial.C inv2Z3 : Polynomial Z3).map PowerSeries.C ≠ 0 := fun h0 => by
    have h1 := congrArg (fun P => P.coeff 1) h0
    rw [hP2_map] at h1; simp at h1
  have hQdeg : (Polynomial.C c2S * (Polynomial.X + Polynomial.C (inv2PS - uS - 1))).degree ≤ 1 := by
    calc (Polynomial.C c2S * (Polynomial.X + Polynomial.C (inv2PS - uS - 1))).degree
        ≤ (Polynomial.C c2S).degree + (Polynomial.X + Polynomial.C (inv2PS - uS - 1)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le
          ((Polynomial.degree_add_le _ _).trans (max_le (by simp) (Polynomial.degree_C_le.trans (by decide))))
      _ = 1 := zero_add _
  have habel := abel_const_factor
    (w₁ := U1X) (w₀ := U0X) (u₁ := U1S) (u₀ := U0S)
    (v₁ := 0) (v₀ := vS) (t₁ := -V1S) (t₀ := -V0S) (c := 16)
    (A := Polynomial.C vS + Polynomial.C c2S * PhiU uS YS inv2PS)
    (Q := Polynomial.C c2S * (Polynomial.X + Polynomial.C (inv2PS - uS - 1)))
    (P₂_Z := Polynomial.X - Polynomial.C inv2Z3) (V₂_Z := Polynomial.C (-1 : Z3))
    h16_nz hresX_nz hres2_nz hP2_ne hQdeg
    (by rw [hV2_map, hP2_map]; exact hspecPS.2.2.1)
    hcopPS
    ⟨Polynomial.C c2S, by simp [PhiU, U1X, U0X]; ring⟩
    ⟨Polynomial.C c2S, by
      have h := hspecPS.2.1
      simp only [map_neg]
      linear_combination h⟩
    (by rw [hP2_map]; exact hspecPS.1)
  have hres2_even : quadRes U1S U0S (-V1S) (-V0S) = quadRes U1S U0S V1S V0S := by simp [quadRes]
  have hom0_odd : omega0Num (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) (-V1S) (-V0S) =
      -omega0Num (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S := by
    simp [omega0Num]; ring
  have hom1_odd : omega1Num U1S U0S (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) (-V1S) (-V0S) =
      -omega1Num U1S U0S (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S := by
    simp [omega1Num]; ring
  have habel0 : omega0Num (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
      invUnitPS hres2_ne =
      omega0Num (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
      invUnitPS hresX_ne := by
    have h := habel.1
    rw [hres2_even, hom0_odd] at h
    have hi2 := mul_invUnitPS hres2_ne
    have hiX := mul_invUnitPS hresX_ne
    linear_combination -invUnitPS hres2_ne * invUnitPS hresX_ne * h +
      omega0Num (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS * invUnitPS hresX_ne * hi2 -
      omega0Num (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S * invUnitPS hres2_ne * hiX
  have habel1 : omega1Num U1S U0S (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
      invUnitPS hres2_ne =
      omega1Num U1X U0X (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS *
      invUnitPS hresX_ne := by
    have h := habel.2
    rw [hres2_even, hom1_odd] at h
    have hi2 := mul_invUnitPS hres2_ne
    have hiX := mul_invUnitPS hresX_ne
    linear_combination -invUnitPS hres2_ne * invUnitPS hresX_ne * h +
      omega1Num U1X U0X (PowerSeries.derivative U1X) (PowerSeries.derivative U0X) 0 vS * invUnitPS hresX_ne * hi2 -
      omega1Num U1S U0S (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S * invUnitPS hres2_ne * hiX
  have huZ0 : uZ = 0 := by
    apply X_omega_unique (0 : Z3) YS vS hYS_sq (by rw [hYS_mod]; decide) (by rw [hvS_mod]; decide)
      (by simp only [huS_eq, map_add, map_sub, map_mul, map_pow, map_ofNat,
            PowerSeries.constantCoeff_X, map_zero, hYS_mod]; decide) hu_lt
    have h1 := hch.1
    have h2 := hch.2
    rw [hpq_eq, hp0_eq, log0_E0U, sub_zero, mul_assoc, habel0, ← mul_assoc] at h1
    rw [hpq_eq, hp0_eq, log1_E0U, sub_zero, mul_assoc, habel1, ← mul_assoc] at h2
    rw [← h1, ← h2]
    exact hlogP
  exact Rat.cast_injective (α := Q3) (by
    have h := congrArg (fun x : Z3 => (x : Q3)) huZ0; simpa [uZ] using h)


end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
