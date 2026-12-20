import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.ThreeAdicDiskInf

/-!
# 3-Adic Chabauty-Coleman Finite Disks and Main Theorem for Curve C

This module proves uniqueness in the smooth disks (1, +-1) and (2, +-1) and in the Weierstrass
disk (0, 0) on C : y^2 = fCurve(z), and assembles C_rat_points_of_rank_le_one.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open PowerSeries

private lemma coe_fEvalR_Z3 (z : Z3) : ((fEvalR z : Z3) : Q3) = fEvalR (z : Q3) := by
  rw [coe_eq_ringHom_Z3]
  simp only [fEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, ← coe_eq_ringHom_Z3]

/-! ### Section 1: Smooth Finite Disks `(1, 1)` and `(2, 1)` on `C` -/

lemma C_disk_one (hrank : RankLeOneOnFZ) {z y : ℚ} (hon : OnCurveC z y)
    (hz_int : ‖(z : Q3)‖ ≤ 1) (hy_int : ‖(y : Q3)‖ ≤ 1)
    (hz_mod : PadicInt.toZMod (ratToZ3 z hz_int) = 1)
    (hy_mod : PadicInt.toZMod (ratToZ3 y hy_int) = 1) : z = 1 := by
  set zZ := ratToZ3 z hz_int
  set yZ := ratToZ3 y hy_int
  have hinv2_Q : ((1 / 2 : ℚ) : Q3) = (inv2Z3 : Q3) := by
    have h2 := two_mul_inv2Z3_Q3; push_cast; linear_combination -(1 / 2 : Q3) * h2
  have hdiff_mod : PadicInt.toZMod (zZ - inv2Z3) = 2 := by
    simp only [map_sub, hz_mod, toZMod_inv2Z3]; decide
  have hdiff_ne_Z : PadicInt.toZMod (zZ - inv2Z3) ≠ 0 := by rw [hdiff_mod]; decide
  have hdiff_Q_eq : ((z - 1 / 2 : ℚ) : Q3) = ((zZ - inv2Z3 : Z3) : Q3) := by
    simp only [Rat.cast_sub, PadicInt.coe_sub, ratToZ3_coe, hinv2_Q, zZ]
  have hdiff_ne_Q : z - 1 / 2 ≠ 0 := fun h0 => by
    have hZ : zZ - inv2Z3 = 0 := PadicInt.coe_inj.mp (by
      rw [← hdiff_Q_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hdiff_ne_Z (by rw [hZ, map_zero])
  set invDZ := invUnitZ3 hdiff_ne_Z
  have hinvDZ_mod : PadicInt.toZMod invDZ = 2 := toZMod_invUnitZ3_of_eq_two hdiff_mod hdiff_ne_Z
  have hinvD_Q : (((z - 1 / 2 : ℚ)⁻¹ : ℚ) : Q3) = (invDZ : Q3) := by
    have hmul : ((z - 1 / 2 : ℚ) : Q3) * (invDZ : Q3) = 1 := by
      rw [hdiff_Q_eq, ← PadicInt.coe_mul, mul_invUnitZ3 hdiff_ne_Z, PadicInt.coe_one]
    have hq : ((z - 1 / 2 : ℚ) : Q3) * (((z - 1 / 2 : ℚ)⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hdiff_ne_Q, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  set u1Q : ℚ := -(z + 1 / 2)
  set u0Q : ℚ := z * (1 / 2)
  set v1Q : ℚ := (y - 1) * (z - 1 / 2)⁻¹
  set v0Q : ℚ := 1 - v1Q * (1 / 2)
  set u1Z : Z3 := -(zZ + inv2Z3)
  set u0Z : Z3 := zZ * inv2Z3
  set v1Z : Z3 := (yZ - 1) * invDZ
  set v0Z : Z3 := 1 - v1Z * inv2Z3
  have hu1_eq : (u1Q : Q3) = (u1Z : Q3) := by
    simp only [u1Q, u1Z, Rat.cast_neg, Rat.cast_add, PadicInt.coe_neg, PadicInt.coe_add,
      ratToZ3_coe, hinv2_Q, zZ]
  have hu0_eq : (u0Q : Q3) = (u0Z : Q3) := by
    simp only [u0Q, u0Z, Rat.cast_mul, PadicInt.coe_mul, ratToZ3_coe, hinv2_Q, zZ]
  have hv1_eq : (v1Q : Q3) = (v1Z : Q3) := by
    simp only [v1Q, v1Z, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, PadicInt.coe_mul,
      PadicInt.coe_sub, PadicInt.coe_one, ratToZ3_coe, hinvD_Q, yZ]
  have hv0_eq : (v0Q : Q3) = (v0Z : Q3) := by
    simp only [v0Q, v0Z, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, PadicInt.coe_sub,
      PadicInt.coe_one, PadicInt.coe_mul, hv1_eq, hinv2_Q]
  have hu1_int : ‖(u1Q : Q3)‖ ≤ 1 := by rw [hu1_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu0_int : ‖(u0Q : Q3)‖ ≤ 1 := by rw [hu0_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hv1_int : ‖(v1Q : Q3)‖ ≤ 1 := by rw [hv1_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hv0_int : ‖(v0Q : Q3)‖ ≤ 1 := by rw [hv0_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu1_r : ratToZ3 u1Q hu1_int = u1Z := PadicInt.coe_inj.mp hu1_eq
  have hu0_r : ratToZ3 u0Q hu0_int = u0Z := PadicInt.coe_inj.mp hu0_eq
  have hv1_r : ratToZ3 v1Q hv1_int = v1Z := PadicInt.coe_inj.mp hv1_eq
  have hv0_r : ratToZ3 v0Q hv0_int = v0Z := PadicInt.coe_inj.mp hv0_eq
  have hU_fac : (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) =
      Polynomial.X ^ 2 + Polynomial.C u1Q * Polynomial.X + Polynomial.C u0Q := by
    simp only [u1Q, u0Q, map_neg, map_add, map_mul]; ring
  have hV_z : (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q).eval z = y := by
    simp only [v0Q, v1Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h := mul_inv_cancel₀ hdiff_ne_Q
    linear_combination (y - 1) * h
  have hV_half : (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q).eval (1 / 2 : ℚ) = 1 := by
    simp only [v0Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hdvd : (Polynomial.X ^ 2 + Polynomial.C u1Q * Polynomial.X + Polynomial.C u0Q) ∣
      fCurve - (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q) ^ 2 := by
    rw [← hU_fac]
    exact poly_dvd_of_two_roots_unit _ z (1 / 2 : ℚ) (z - 1 / 2)⁻¹ (mul_inv_cancel₀ hdiff_ne_Q)
      (by rw [Polynomial.eval_sub, eval_fCurve, Polynomial.eval_pow, hV_z, ← hon, sub_self])
      (by rw [Polynomial.eval_sub, eval_fCurve, Polynomial.eval_pow, hV_half]; simp [fEval]; norm_num)
  let pP : ChartUQ :=
    { u₁ := u1Q, u₀ := u0Q, v₁ := v1Q, v₀ := v0Q
      hu₁_int := hu1_int, hu₀_int := hu0_int, hv₁_int := hv1_int, hv₀_int := hv0_int
      hu₁_mod := by rw [hu1_r]; simp only [u1Z, map_neg, map_add, hz_mod, toZMod_inv2Z3]; decide
      hu₀_mod := by rw [hu0_r]; simp only [u0Z, map_mul, hz_mod, toZMod_inv2Z3]; decide
      hv₁_mod := by rw [hv1_r]; simp only [v1Z, map_mul, map_sub, map_one, hy_mod, hinvDZ_mod]; decide
      hv₀_mod := by
        rw [hv0_r]
        have hv1m : PadicInt.toZMod v1Z = 0 := by
          simp only [v1Z, map_mul, map_sub, map_one, hy_mod, hinvDZ_mod]; decide
        simp only [v0Z, map_sub, map_one, map_mul, hv1m, toZMod_inv2Z3]; decide
      hdvd := hdvd }
  have hpP_ideal : pP.toIdeal = pointIdeal z y * pointIdeal (1 / 2 : ℚ) 1 := by
    rw [ChartUQ.toIdeal, pointIdeal_eq_mumfordIdeal, pointIdeal_eq_mumfordIdeal]
    have hcop : Polynomial.C (-(z - 1 / 2)⁻¹) * (Polynomial.X - Polynomial.C z) +
        Polynomial.C ((z - 1 / 2)⁻¹) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) +
        0 * (Polynomial.C y + Polynomial.C 1) = 1 := by
      rw [zero_mul, add_zero]
      have h1 : Polynomial.C (-(z - 1 / 2)⁻¹) * (Polynomial.X - Polynomial.C z) +
          Polynomial.C ((z - 1 / 2)⁻¹) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) =
          Polynomial.C ((z - 1 / 2)⁻¹ * (z - 1 / 2)) := by
        simp only [map_neg, map_mul, map_sub]; ring
      rw [h1, inv_mul_cancel₀ hdiff_ne_Q, map_one]
    have hmul := mumfordIdeal_mul_of_coprime
      (U₁ := Polynomial.X - Polynomial.C z) (V₁ := Polynomial.C y)
      (U₂ := Polynomial.X - Polynomial.C (1 / 2 : ℚ)) (V₂ := Polynomial.C 1)
      (A := pP.V)
      (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C]; change (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q).eval z - y = 0
          rw [hV_z, sub_self])
      (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C]; change (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q).eval (1 / 2) - 1 = 0
          rw [hV_half, sub_self])
      (by rw [hU_fac]; exact pP.hdvd) hcop
    rw [hmul, hU_fac]; rfl
  have hrel : IdealEquiv ((pointIdeal z y * pointIdeal 1 (-1)) * E0UQ.toIdeal) pP.toIdeal := by
    rw [← E0_z_ideal_eq_E0UQ]
    unfold E0_z_ideal
    have hrew : ((pointIdeal z y * pointIdeal (1 : ℚ) (-1)) *
        (pointIdeal (1 : ℚ) 1 * pointIdeal (1 / 2 : ℚ) 1) : Ideal (CoordRing fCurve)) =
        (pointIdeal (1 : ℚ) 1 * pointIdeal (1 : ℚ) (-1)) *
        (pointIdeal z y * pointIdeal (1 / 2 : ℚ) 1) := by ring
    rw [hrew, ← hpP_ideal, pointIdeal_mul_conj (by simp [OnCurveC, fEval]) one_ne_zero]
    exact idealEquiv_principal_mul_left (ofPoly_ne_zero (Polynomial.X_sub_C_ne_zero 1)) _
  have hlogP : logOmega pP.toChartU = 0 := by
    have h := logOmega_eq_of_idealEquiv_mul hrank
      (ideal_mul_ne_bot (pointIdeal_ne_bot z y) (pointIdeal_ne_bot 1 (-1))) hrel
    rw [E0UQ_toChartU, logOmega_E0U] at h
    exact h.symm
  have hpP_U : pP.toChartU = ⟨zZ, inv2Z3, hz_mod, toZMod_inv2Z3⟩ := by
    apply rootsToChartU_eq_of_sum_prod
    · rw [hu1_r]; simp only [u1Z]; ring
    · rw [hu0_r]
  have hq : ‖zZ - 1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hz_mod, map_one, sub_self]
  have hint0 : intEval3 (PowerSeries.C aChab * w0Branch1 + w1Branch1) (zZ - 1) = 0 := by
    rw [intEval3_add _ _ hq, intEval3_C_mul _ _ hq]
    have h0 : log0 pP.toChartU = intEval3 w0Branch1 (zZ - 1) := by
      rw [hpP_U]; unfold log0; simp [intEval3_at_zero]
    have h1 : log1 pP.toChartU = intEval3 w1Branch1 (zZ - 1) := by
      rw [hpP_U]; unfold log1; simp [intEval3_at_zero]
    rw [← h0, ← h1]
    exact hlogP
  have hunit : IsUnit (PowerSeries.constantCoeff (PowerSeries.C aChab * w0Branch1 + w1Branch1)) := by
    apply isUnit_of_toZMod_ne_zero
    have h0 : PowerSeries.constantCoeff w0Branch1 = inv2Z3 := by
      simp [w0Branch1, constantCoeff_invY1Series]
    have h1 : PowerSeries.constantCoeff w1Branch1 = inv2Z3 := by
      simp [w1Branch1, constantCoeff_invY1Series]
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, h0, h1, toZMod_aChab, toZMod_inv2Z3]
    decide
  have hsub0 : zZ - 1 = 0 := intEval3_eq_zero_imp hq hunit hint0
  have hzQ1 : (z : Q3) = 1 := by
    have h := congrArg (fun x : Z3 => (x : Q3)) (sub_eq_zero.mp hsub0)
    simpa [zZ] using h
  exact Rat.cast_injective (α := Q3) (by simpa using hzQ1)

lemma C_disk_half (hrank : RankLeOneOnFZ) {z y : ℚ} (hon : OnCurveC z y)
    (hz_int : ‖(z : Q3)‖ ≤ 1) (hy_int : ‖(y : Q3)‖ ≤ 1)
    (hz_mod : PadicInt.toZMod (ratToZ3 z hz_int) = 2)
    (hy_mod : PadicInt.toZMod (ratToZ3 y hy_int) = 1) : z = 1 / 2 := by
  set zZ := ratToZ3 z hz_int
  set yZ := ratToZ3 y hy_int
  have hdiff_mod : PadicInt.toZMod (zZ - 1) = 1 := by
    simp only [map_sub, hz_mod, map_one]; decide
  have hdiff_ne_Z : PadicInt.toZMod (zZ - 1) ≠ 0 := by rw [hdiff_mod]; decide
  have hdiff_Q_eq : ((z - 1 : ℚ) : Q3) = ((zZ - 1 : Z3) : Q3) := by
    simp only [Rat.cast_sub, Rat.cast_one, PadicInt.coe_sub, PadicInt.coe_one, ratToZ3_coe, zZ]
  have hdiff_ne_Q : z - 1 ≠ 0 := fun h0 => by
    have hZ : zZ - 1 = 0 := PadicInt.coe_inj.mp (by
      rw [← hdiff_Q_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hdiff_ne_Z (by rw [hZ, map_zero])
  set invDZ := invUnitZ3 hdiff_ne_Z
  have hinvDZ_mod : PadicInt.toZMod invDZ = 1 := toZMod_invUnitZ3_of_eq_one hdiff_mod hdiff_ne_Z
  have hinvD_Q : (((z - 1 : ℚ)⁻¹ : ℚ) : Q3) = (invDZ : Q3) := by
    have hmul : ((z - 1 : ℚ) : Q3) * (invDZ : Q3) = 1 := by
      rw [hdiff_Q_eq, ← PadicInt.coe_mul, mul_invUnitZ3 hdiff_ne_Z, PadicInt.coe_one]
    have hq : ((z - 1 : ℚ) : Q3) * (((z - 1 : ℚ)⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hdiff_ne_Q, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  let u1Q : ℚ := -(1 + z)
  let u0Q : ℚ := z
  let v1Q : ℚ := (y - 1) * (z - 1)⁻¹
  let v0Q : ℚ := 1 - v1Q
  let u1Z : Z3 := -(1 + zZ)
  let u0Z : Z3 := zZ
  let v1Z : Z3 := (yZ - 1) * invDZ
  let v0Z : Z3 := 1 - v1Z
  have hu1_eq : (u1Q : Q3) = (u1Z : Q3) := by
    simp only [u1Q, u1Z, Rat.cast_neg, Rat.cast_add, Rat.cast_one, PadicInt.coe_neg,
      PadicInt.coe_add, PadicInt.coe_one, ratToZ3_coe, zZ]
  have hu0_eq : (u0Q : Q3) = (u0Z : Q3) := rfl
  have hv1_eq : (v1Q : Q3) = (v1Z : Q3) := by
    simp only [v1Q, v1Z, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, PadicInt.coe_mul,
      PadicInt.coe_sub, PadicInt.coe_one, ratToZ3_coe, hinvD_Q, yZ]
  have hv0_eq : (v0Q : Q3) = (v0Z : Q3) := by
    simp only [v0Q, v0Z, Rat.cast_sub, Rat.cast_one, PadicInt.coe_sub, PadicInt.coe_one, hv1_eq]
  have hu1_int : ‖(u1Q : Q3)‖ ≤ 1 := by rw [hu1_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu0_int : ‖(u0Q : Q3)‖ ≤ 1 := hz_int
  have hv1_int : ‖(v1Q : Q3)‖ ≤ 1 := by rw [hv1_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hv0_int : ‖(v0Q : Q3)‖ ≤ 1 := by rw [hv0_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu1_r : ratToZ3 u1Q hu1_int = u1Z := PadicInt.coe_inj.mp hu1_eq
  have hu0_r : ratToZ3 u0Q hu0_int = u0Z := rfl
  have hv1_r : ratToZ3 v1Q hv1_int = v1Z := PadicInt.coe_inj.mp hv1_eq
  have hv0_r : ratToZ3 v0Q hv0_int = v0Z := PadicInt.coe_inj.mp hv0_eq
  have hU_fac : (Polynomial.X - Polynomial.C (1 : ℚ)) * (Polynomial.X - Polynomial.C z) =
      Polynomial.X ^ 2 + Polynomial.C u1Q * Polynomial.X + Polynomial.C u0Q := by
    simp only [u1Q, u0Q, map_neg, map_add, map_one]; ring
  have hV_one : (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q).eval (1 : ℚ) = 1 := by
    simp only [v0Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hV_z : (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q).eval z = y := by
    simp only [v0Q, v1Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h := mul_inv_cancel₀ hdiff_ne_Q
    linear_combination (y - 1) * h
  have hdvd : (Polynomial.X ^ 2 + Polynomial.C u1Q * Polynomial.X + Polynomial.C u0Q) ∣
      fCurve - (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q) ^ 2 := by
    rw [← hU_fac]
    exact poly_dvd_of_two_roots_unit _ 1 z (-(z - 1)⁻¹) (by
      have h := mul_inv_cancel₀ hdiff_ne_Q; linear_combination h)
      (by rw [Polynomial.eval_sub, eval_fCurve, Polynomial.eval_pow, hV_one]; simp [fEval])
      (by rw [Polynomial.eval_sub, eval_fCurve, Polynomial.eval_pow, hV_z, ← hon, sub_self])
  have hzZ_mod : PadicInt.toZMod zZ = 2 := hz_mod
  let pP : ChartUQ :=
    { u₁ := u1Q, u₀ := u0Q, v₁ := v1Q, v₀ := v0Q
      hu₁_int := hu1_int, hu₀_int := hu0_int, hv₁_int := hv1_int, hv₀_int := hv0_int
      hu₁_mod := by rw [hu1_r]; simp only [u1Z, map_neg, map_add, map_one, hzZ_mod]; decide
      hu₀_mod := by rw [hu0_r]; exact hzZ_mod
      hv₁_mod := by rw [hv1_r]; simp only [v1Z, map_mul, map_sub, map_one, hy_mod, hinvDZ_mod]; decide
      hv₀_mod := by
        rw [hv0_r]
        have hv1m : PadicInt.toZMod v1Z = 0 := by
          simp only [v1Z, map_mul, map_sub, map_one, hy_mod, hinvDZ_mod]; decide
        simp only [v0Z, map_sub, map_one, hv1m]; decide
      hdvd := hdvd }
  have hpP_ideal : pP.toIdeal = pointIdeal (1 : ℚ) 1 * pointIdeal z y := by
    rw [ChartUQ.toIdeal, pointIdeal_eq_mumfordIdeal, pointIdeal_eq_mumfordIdeal]
    have hcop : Polynomial.C ((z - 1)⁻¹) * (Polynomial.X - Polynomial.C (1 : ℚ)) +
        Polynomial.C (-(z - 1)⁻¹) * (Polynomial.X - Polynomial.C z) +
        0 * (Polynomial.C 1 + Polynomial.C y) = 1 := by
      rw [zero_mul, add_zero]
      have h1 : Polynomial.C ((z - 1)⁻¹) * (Polynomial.X - Polynomial.C (1 : ℚ)) +
          Polynomial.C (-(z - 1)⁻¹) * (Polynomial.X - Polynomial.C z) =
          Polynomial.C ((z - 1)⁻¹ * (z - 1)) := by
        simp only [map_neg, map_mul, map_sub]; ring
      rw [h1, inv_mul_cancel₀ hdiff_ne_Q, map_one]
    have hmul := mumfordIdeal_mul_of_coprime
      (U₁ := Polynomial.X - Polynomial.C 1) (V₁ := Polynomial.C 1)
      (U₂ := Polynomial.X - Polynomial.C z) (V₂ := Polynomial.C y)
      (A := pP.V)
      (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C]; change (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q).eval 1 - 1 = 0
          rw [hV_one, sub_self])
      (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C]; change (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q).eval z - y = 0
          rw [hV_z, sub_self])
      (by rw [hU_fac]; exact pP.hdvd) hcop
    rw [hmul, hU_fac]; rfl
  have hrel : IdealEquiv ((pointIdeal z y * pointIdeal (1 / 2 : ℚ) (-1)) * E0UQ.toIdeal) pP.toIdeal := by
    rw [← E0_z_ideal_eq_E0UQ]
    unfold E0_z_ideal
    have hrew : ((pointIdeal z y * pointIdeal (1 / 2 : ℚ) (-1)) *
        (pointIdeal (1 : ℚ) 1 * pointIdeal (1 / 2 : ℚ) 1) : Ideal (CoordRing fCurve)) =
        (pointIdeal (1 / 2 : ℚ) 1 * pointIdeal (1 / 2 : ℚ) (-1)) *
        (pointIdeal (1 : ℚ) 1 * pointIdeal z y) := by ring
    rw [hrew, ← hpP_ideal,
      pointIdeal_mul_conj (by simp [OnCurveC, fEval]; norm_num) one_ne_zero]
    exact idealEquiv_principal_mul_left (ofPoly_ne_zero (Polynomial.X_sub_C_ne_zero (1 / 2 : ℚ))) _
  have hlogP : logOmega pP.toChartU = 0 := by
    have h := logOmega_eq_of_idealEquiv_mul hrank
      (ideal_mul_ne_bot (pointIdeal_ne_bot z y) (pointIdeal_ne_bot (1 / 2 : ℚ) (-1))) hrel
    rw [E0UQ_toChartU, logOmega_E0U] at h
    exact h.symm
  have hpP_U : pP.toChartU = ⟨1, zZ, by simp, hzZ_mod⟩ := by
    apply rootsToChartU_eq_of_sum_prod
    · rw [hu1_r]; simp only [u1Z]; ring
    · rw [hu0_r, one_mul]
  have hq : ‖zZ - inv2Z3‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hzZ_mod, toZMod_inv2Z3, sub_self]
  have hint0 : intEval3 (PowerSeries.C aChab * w0Branch2 + w1Branch2) (zZ - inv2Z3) = 0 := by
    rw [intEval3_add _ _ hq, intEval3_C_mul _ _ hq]
    have h0 : log0 pP.toChartU = intEval3 w0Branch2 (zZ - inv2Z3) := by
      rw [hpP_U]; unfold log0; simp [intEval3_at_zero]
    have h1 : log1 pP.toChartU = intEval3 w1Branch2 (zZ - inv2Z3) := by
      rw [hpP_U]; unfold log1; simp [intEval3_at_zero]
    rw [← h0, ← h1]
    exact hlogP
  have hunit : IsUnit (PowerSeries.constantCoeff (PowerSeries.C aChab * w0Branch2 + w1Branch2)) := by
    apply isUnit_of_toZMod_ne_zero
    have h0 : PowerSeries.constantCoeff w0Branch2 = inv2Z3 := by
      simp [w0Branch2, constantCoeff_invY2Series]
    have h1 : PowerSeries.constantCoeff w1Branch2 = inv2Z3 ^ 2 := by
      simp [w1Branch2, constantCoeff_invY2Series]; ring
    simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_C, h0, h1,
      toZMod_aChab, toZMod_inv2Z3]
    decide
  have hsub0 : zZ - inv2Z3 = 0 := intEval3_eq_zero_imp hq hunit hint0
  have hinv2_Q : ((1 / 2 : ℚ) : Q3) = (inv2Z3 : Q3) := by
    have h2 := two_mul_inv2Z3_Q3; push_cast; linear_combination -(1 / 2 : Q3) * h2
  have hzQh : (z : Q3) = ((1 / 2 : ℚ) : Q3) := by
    have h := congrArg (fun x : Z3 => (x : Q3)) (sub_eq_zero.mp hsub0)
    rw [hinv2_Q]
    simpa [zZ] using h
  exact Rat.cast_injective (α := Q3) hzQh

/-! ### Section 2: Weierstrass Disk `(0, 0)` on `C` (Asiryan Eq. (23)) -/

def fDerivR {R : Type*} [CommRing R] (z : R) : R :=
  1 + 32 * z - 144 * z ^ 2 + 192 * z ^ 3 - 80 * z ^ 4

private def cTW1 {R : Type*} [CommRing R] (z0 y0 inv2 invD : R) : R :=
  inv2 ^ 2 * invD ^ 2 * (8 * y0 * z0 - 6 * y0 - 24 * z0 ^ 4 + 76 * z0 ^ 3 - 70 * z0 ^ 2 +
    17 * z0 + 3)

private def cTW0 {R : Type*} [CommRing R] (z0 y0 inv2 invD : R) : R :=
  inv2 ^ 3 * invD ^ 2 * (-12 * y0 * z0 + 10 * y0 + 16 * z0 ^ 4 - 84 * z0 ^ 3 + 108 * z0 ^ 2 -
    41 * z0 - 1)

private def cTV1 {R : Type*} [CommRing R] (z0 y0 inv2 invD : R) : R :=
  inv2 * invD ^ 3 * (4 * y0 * z0 ^ 3 + 40 * y0 * z0 ^ 2 - 67 * y0 * z0 + 27 * y0 -
    64 * z0 ^ 6 + 192 * z0 ^ 5 - 128 * z0 ^ 4 - 68 * z0 ^ 3 + 76 * z0 ^ 2 + 15 * z0 - 19)

private def cTV0 {R : Type*} [CommRing R] (z0 y0 inv2 invD : R) : R :=
  inv2 ^ 2 * invD ^ 3 * (-36 * y0 * z0 ^ 3 + 8 * y0 * z0 ^ 2 + 59 * y0 * z0 - 35 * y0 +
    96 * z0 ^ 6 - 304 * z0 ^ 5 + 120 * z0 ^ 4 + 416 * z0 ^ 3 - 484 * z0 ^ 2 + 149 * z0 + 3)

private lemma cT_spec {R : Type*} [CommRing R] (z0 y0 inv2 invD : R)
    (h2 : 2 * inv2 = 1) (hD : (z0 - 1) * (2 * z0 - 1) * invD = 1) (hy : y0 ^ 2 = fEvalR z0) :
    let cT := 2 * (y0 + 4 * z0 - 3) * invD
    let w1 := cTW1 z0 y0 inv2 invD
    let w0 := cTW0 z0 y0 inv2 invD
    let v1 := cTV1 z0 y0 inv2 invD
    let v0 := cTV0 z0 y0 inv2 invD
    let E0 := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2)
    let Q := Polynomial.C (-4) * Polynomial.X + Polynomial.C 3 + Polynomial.C cT * E0
    let W := Polynomial.X ^ 2 + Polynomial.C w1 * Polynomial.X + Polynomial.C w0
    let V := Polynomial.C v1 * Polynomial.X + Polynomial.C v0
    Q ^ 2 - fCurvePoly R =
      Polynomial.C 16 * (Polynomial.X - Polynomial.C z0) * E0 * W ∧
    Q = Polynomial.C cT * W - V ∧
    W ∣ fCurvePoly R - V ^ 2 := by
  intro cT w1 w0 v1 v0 E0 Q W V
  set D : R := (z0 - 1) * (2 * z0 - 1)
  have h2D : (2 * D) * (inv2 * invD) = 1 := by
    calc (2 * D) * (inv2 * invD) = (2 * inv2) * (D * invD) := by ring
      _ = 1 := by rw [h2, hD, mul_one]
  have hcT_clr : (2 * D) * cT = 4 * (y0 + 4 * z0 - 3) := by
    simp only [cT]; linear_combination 4 * (y0 + 4 * z0 - 3) * hD
  have hw1_clr : (2 * D) ^ 2 * w1 =
      8 * y0 * z0 - 6 * y0 - 24 * z0 ^ 4 + 76 * z0 ^ 3 - 70 * z0 ^ 2 + 17 * z0 + 3 := by
    simp only [w1, cTW1]
    have hsq : (2 * D) ^ 2 * (inv2 ^ 2 * invD ^ 2) = 1 := by
      calc _ = ((2 * D) * (inv2 * invD)) ^ 2 := by ring
        _ = 1 := by rw [h2D, one_pow]
    linear_combination (8 * y0 * z0 - 6 * y0 - 24 * z0 ^ 4 + 76 * z0 ^ 3 - 70 * z0 ^ 2 +
      17 * z0 + 3) * hsq
  have hw0_clr : 2 * (2 * D) ^ 2 * w0 =
      -12 * y0 * z0 + 10 * y0 + 16 * z0 ^ 4 - 84 * z0 ^ 3 + 108 * z0 ^ 2 - 41 * z0 - 1 := by
    simp only [w0, cTW0]
    have hsq : 2 * (2 * D) ^ 2 * (inv2 ^ 3 * invD ^ 2) = 1 := by
      calc _ = (2 * inv2) * ((2 * D) * (inv2 * invD)) ^ 2 := by ring
        _ = 1 := by rw [h2, h2D, one_pow, mul_one]
    linear_combination (-12 * y0 * z0 + 10 * y0 + 16 * z0 ^ 4 - 84 * z0 ^ 3 + 108 * z0 ^ 2 -
      41 * z0 - 1) * hsq
  have hv1_clr : (2 * D) ^ 3 * v1 = 4 * (4 * y0 * z0 ^ 3 + 40 * y0 * z0 ^ 2 - 67 * y0 * z0 +
      27 * y0 - 64 * z0 ^ 6 + 192 * z0 ^ 5 - 128 * z0 ^ 4 - 68 * z0 ^ 3 + 76 * z0 ^ 2 +
      15 * z0 - 19) := by
    simp only [v1, cTV1]
    have h3 : (2 * D) ^ 3 * (inv2 * invD ^ 3) = 4 := by
      calc _ = 4 * ((2 * inv2) * (D * invD) ^ 3) := by ring
        _ = 4 := by rw [h2, hD, one_pow, mul_one, mul_one]
    linear_combination (4 * y0 * z0 ^ 3 + 40 * y0 * z0 ^ 2 - 67 * y0 * z0 + 27 * y0 -
      64 * z0 ^ 6 + 192 * z0 ^ 5 - 128 * z0 ^ 4 - 68 * z0 ^ 3 + 76 * z0 ^ 2 + 15 * z0 - 19) * h3
  have hv0_clr : (2 * D) ^ 3 * v0 = 2 * (-36 * y0 * z0 ^ 3 + 8 * y0 * z0 ^ 2 + 59 * y0 * z0 -
      35 * y0 + 96 * z0 ^ 6 - 304 * z0 ^ 5 + 120 * z0 ^ 4 + 416 * z0 ^ 3 - 484 * z0 ^ 2 +
      149 * z0 + 3) := by
    simp only [v0, cTV0]
    have h3 : (2 * D) ^ 3 * (inv2 ^ 2 * invD ^ 3) = 2 := by
      calc _ = 2 * ((2 * inv2) ^ 2 * (D * invD) ^ 3) := by ring
        _ = 2 := by rw [h2, hD, one_pow, one_pow, mul_one, mul_one]
    linear_combination (-36 * y0 * z0 ^ 3 + 8 * y0 * z0 ^ 2 + 59 * y0 * z0 - 35 * y0 +
      96 * z0 ^ 6 - 304 * z0 ^ 5 + 120 * z0 ^ 4 + 416 * z0 ^ 3 - 484 * z0 ^ 2 + 149 * z0 + 3) * h3
  have hW_clr : Polynomial.C (2 * (2 * D) ^ 2) * W =
      Polynomial.C (2 * (2 * D) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (8 * y0 * z0 - 6 * y0 - 24 * z0 ^ 4 + 76 * z0 ^ 3 - 70 * z0 ^ 2 +
        17 * z0 + 3)) * Polynomial.X +
      Polynomial.C (-12 * y0 * z0 + 10 * y0 + 16 * z0 ^ 4 - 84 * z0 ^ 3 + 108 * z0 ^ 2 -
        41 * z0 - 1) := by
    have h1 : 2 * (2 * D) ^ 2 * w1 = 2 * (8 * y0 * z0 - 6 * y0 - 24 * z0 ^ 4 + 76 * z0 ^ 3 -
        70 * z0 ^ 2 + 17 * z0 + 3) := by linear_combination 2 * hw1_clr
    calc Polynomial.C (2 * (2 * D) ^ 2) * W
        = Polynomial.C (2 * (2 * D) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (2 * (2 * D) ^ 2 * w1) * Polynomial.X +
          Polynomial.C (2 * (2 * D) ^ 2 * w0) := by
            simp only [W, map_mul]; ring
      _ = _ := by rw [h1, hw0_clr]
  have hE0_clr : Polynomial.C (2 : R) * E0 =
      Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 := by
    simp only [E0]
    have hC2 : Polynomial.C (2 : R) * Polynomial.C inv2 = 1 := by rw [← map_mul, h2, map_one]
    simp only [map_ofNat] at hC2 ⊢
    linear_combination -(Polynomial.X - 1) * hC2
  have hQ_clr : Polynomial.C (2 * (2 * D)) * Q =
      Polynomial.C (4 * D) * (Polynomial.C (-4) * Polynomial.X + Polynomial.C 3) +
      Polynomial.C (4 * (y0 + 4 * z0 - 3)) *
        (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) := by
    have h1 : Polynomial.C (2 * (2 * D)) * Q =
        Polynomial.C (4 * D) * (Polynomial.C (-4) * Polynomial.X + Polynomial.C 3) +
        Polynomial.C ((2 * D) * cT) * (Polynomial.C (2 : R) * E0) := by
      simp only [Q, mul_add, map_mul, map_ofNat]; ring
    rw [h1, hcT_clr, hE0_clr]
  have hfac : Q ^ 2 - fCurvePoly R = Polynomial.C 16 * (Polynomial.X - Polynomial.C z0) * E0 * W := by
    have hmul : Polynomial.C ((2 * (2 * D)) ^ 2) * (Q ^ 2 - fCurvePoly R) =
        Polynomial.C ((2 * (2 * D)) ^ 2) *
          (Polynomial.C 16 * (Polynomial.X - Polynomial.C z0) * E0 * W) := by
      have hL : Polynomial.C ((2 * (2 * D)) ^ 2) * (Q ^ 2 - fCurvePoly R) =
          (Polynomial.C (2 * (2 * D)) * Q) ^ 2 - Polynomial.C (16 * D ^ 2) * fCurvePoly R := by
        simp only [mul_sub, map_pow, map_mul, map_ofNat]; ring
      have hR : Polynomial.C ((2 * (2 * D)) ^ 2) *
            (Polynomial.C 16 * (Polynomial.X - Polynomial.C z0) * E0 * W) =
          Polynomial.C 16 * (Polynomial.X - Polynomial.C z0) *
            (Polynomial.C (2 : R) * E0) * (Polynomial.C (2 * (2 * D) ^ 2) * W) := by
        have h4 : (2 * (2 * D)) ^ 2 = 2 * (2 * (2 * D) ^ 2) := by ring
        rw [h4, map_mul]; ring
      rw [hL, hR, hQ_clr, hE0_clr, hW_clr]
      unfold fCurvePoly
      have hyP : (Polynomial.C y0 : Polynomial R) ^ 2 = Polynomial.C (fEvalR z0) := by
        rw [← map_pow, hy]
      simp only [D, fEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat] at hyP ⊢
      linear_combination 16 * (2 * Polynomial.X ^ 2 - 3 * Polynomial.X + 1) ^ 2 * hyP
    have hunit : Polynomial.C (2 * (2 * D)) * Polynomial.C (inv2 * (inv2 * invD)) = 1 := by
      rw [← map_mul, show 2 * (2 * D) * (inv2 * (inv2 * invD)) =
        (2 * inv2) * ((2 * D) * (inv2 * invD)) by ring, h2, h2D, mul_one, map_one]
    rw [map_pow] at hmul
    exact cancel_unit_pow 2 hunit hmul
  have hQV : Q = Polynomial.C cT * W - V := by
    have hmul : Polynomial.C (2 * (2 * D) ^ 3) * Q =
        Polynomial.C (2 * (2 * D) ^ 3) * (Polynomial.C cT * W - V) := by
      have hL : Polynomial.C (2 * (2 * D) ^ 3) * Q =
          Polynomial.C ((2 * D) ^ 2) * (Polynomial.C (2 * (2 * D)) * Q) := by
        simp only [map_mul, map_pow, map_ofNat]; ring
      have hR : Polynomial.C (2 * (2 * D) ^ 3) * (Polynomial.C cT * W - V) =
          Polynomial.C ((2 * D) * cT) * (Polynomial.C (2 * (2 * D) ^ 2) * W) -
          Polynomial.C (2 : R) * (Polynomial.C ((2 * D) ^ 3 * v1) * Polynomial.X +
            Polynomial.C ((2 * D) ^ 3 * v0)) := by
        simp only [V, mul_sub, mul_add, map_mul, map_pow, map_ofNat]; ring
      rw [hL, hR, hQ_clr, hcT_clr, hW_clr, hv1_clr, hv0_clr]
      have hyP : (Polynomial.C y0 : Polynomial R) ^ 2 = Polynomial.C (fEvalR z0) := by
        rw [← map_pow, hy]
      simp only [D, fEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat] at hyP ⊢
      linear_combination (-64 * Polynomial.C z0 * Polynomial.X + 48 * Polynomial.X +
        48 * Polynomial.C z0 - 40) * hyP
    have hunit : Polynomial.C (2 * (2 * D) ^ 3) * Polynomial.C (inv2 * (inv2 * invD) ^ 3) = 1 := by
      rw [← map_mul, show 2 * (2 * D) ^ 3 * (inv2 * (inv2 * invD) ^ 3) =
        (2 * inv2) * ((2 * D) * (inv2 * invD)) ^ 3 by ring, h2, h2D, one_pow, mul_one, map_one]
    exact cancel_unit_pow 1 hunit (by simpa using hmul)
  have hdvd : W ∣ fCurvePoly R - V ^ 2 := by
    refine ⟨Polynomial.C (cT ^ 2) * W - Polynomial.C (2 * cT) * V -
      Polynomial.C 16 * (Polynomial.X - Polynomial.C z0) * E0, ?_⟩
    have hQ2 : Q ^ 2 = Polynomial.C (cT ^ 2) * W ^ 2 - Polynomial.C (2 * cT) * W * V + V ^ 2 := by
      rw [hQV]; simp only [map_pow, map_mul, map_ofNat]; ring
    linear_combination -hfac + hQ2
  exact ⟨hfac, hQV, hdvd⟩

private lemma quad_abel_T {R : Type*} [CommRing R]
    {w1 w0 dw1 dw0 v1 v0 z0 ct : R}
    (h1 : 8 * (dw0 - (z0 + w1) * dw1) + ct * v1 = 0)
    (h2 : -8 * (z0 * dw0 + w0 * dw1) + ct * v0 = 0) :
    -8 * (z0 ^ 2 + w1 * z0 + w0) * omega0Num dw1 dw0 v1 v0 = ct * quadRes w1 w0 v1 v0 ∧
    -8 * (z0 ^ 2 + w1 * z0 + w0) * omega1Num w1 w0 dw1 dw0 v1 v0 = z0 * ct * quadRes w1 w0 v1 v0 := by
  constructor
  · simp only [omega0Num, quadRes]
    linear_combination (-v1 * w0 - v0 * z0) * h1 + (-v0 + v1 * (w1 + z0)) * h2
  · simp only [omega1Num, quadRes]
    linear_combination (-z0 * v1 * w0 + v0 * (z0 * w1 + w0)) * h1 + (-z0 * v0 - w0 * v1) * h2

private noncomputable def cT_chartW (zZ yZ : Z3) (hz_mod : PadicInt.toZMod zZ = 0)
    (hy_mod : PadicInt.toZMod yZ = 0) (hyzZ : yZ ^ 2 = fEvalR zZ) : ChartW :=
  have hDZ_mod : PadicInt.toZMod ((zZ - 1) * (2 * zZ - 1)) = 1 := by
    simp only [map_mul, map_sub, map_one, map_ofNat, hz_mod]; decide
  have hDZ_ne : PadicInt.toZMod ((zZ - 1) * (2 * zZ - 1)) ≠ 0 := by rw [hDZ_mod]; decide
  let invDZ := invUnitZ3 hDZ_ne
  have hi : PadicInt.toZMod invDZ = 1 := toZMod_invUnitZ3_of_eq_one hDZ_mod hDZ_ne
  { w₁ := cTW1 zZ yZ inv2Z3 invDZ
    w₀ := cTW0 zZ yZ inv2Z3 invDZ
    v₁ := cTV1 zZ yZ inv2Z3 invDZ
    v₀ := cTV0 zZ yZ inv2Z3 invDZ
    hw₁ := by
      simp only [cTW1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        hz_mod, hy_mod, toZMod_inv2Z3, hi]; decide
    hw₀ := by
      simp only [cTW0, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
        hz_mod, hy_mod, toZMod_inv2Z3, hi]; decide
    hv₁ := by
      simp only [cTV1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        hz_mod, hy_mod, toZMod_inv2Z3, hi]; decide
    hv₀ := by
      simp only [cTV0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        hz_mod, hy_mod, toZMod_inv2Z3, hi]; decide
    hdvd := (cT_spec zZ yZ inv2Z3 invDZ two_mul_inv2Z3 (mul_invUnitZ3 hDZ_ne) hyzZ).2.2 }

private lemma cT_point_lift {z0 y0 : ℚ} (hon : OnCurveC z0 y0)
    (hz_int : ‖(z0 : Q3)‖ ≤ 1) (hy_int : ‖(y0 : Q3)‖ ≤ 1)
    (hz_mod : PadicInt.toZMod (ratToZ3 z0 hz_int) = 0)
    (hy_mod : PadicInt.toZMod (ratToZ3 y0 hy_int) = 0)
    (hyzZ : (ratToZ3 y0 hy_int) ^ 2 = fEvalR (ratToZ3 z0 hz_int)) :
    ∃ p : ChartUQ,
      p.toChartU = step2_W_U (cT_chartW (ratToZ3 z0 hz_int) (ratToZ3 y0 hy_int) hz_mod hy_mod hyzZ) ∧
      IdealEquiv
        (pointIdeal z0 y0 *
          (mumfordIdeal E0UQ.U (Polynomial.C (-4 : ℚ) * Polynomial.X + Polynomial.C 3) *
           mumfordIdeal E0UQ.U (-E0UQ.V)))
        p.toIdeal := by
  set zZ := ratToZ3 z0 hz_int
  set yZ := ratToZ3 y0 hy_int
  have hDZ_ne : PadicInt.toZMod ((zZ - 1) * (2 * zZ - 1)) ≠ 0 := by
    simp only [map_mul, map_sub, map_one, map_ofNat, hz_mod]; decide
  set invDZ := invUnitZ3 hDZ_ne
  set wZ : ChartW := cT_chartW zZ yZ hz_mod hy_mod hyzZ
  have hinv2_Q : ((1 / 2 : ℚ) : Q3) = (inv2Z3 : Q3) := by
    have h2 := two_mul_inv2Z3_Q3; push_cast; linear_combination -(1 / 2 : Q3) * h2
  have hDQ_eq : (((z0 - 1) * (2 * z0 - 1) : ℚ) : Q3) = (((zZ - 1) * (2 * zZ - 1) : Z3) : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat, map_mul, map_sub,
      map_one, map_ofNat, ← coe_eq_ringHom_Z3, ratToZ3_coe, zZ]
  have hDQ_ne : (z0 - 1) * (2 * z0 - 1) ≠ 0 := fun h0 => by
    have hZ : (zZ - 1) * (2 * zZ - 1) = 0 := PadicInt.coe_inj.mp (by
      rw [← hDQ_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hDZ_ne (by rw [hZ, map_zero])
  have hinvD_Q : ((((z0 - 1) * (2 * z0 - 1))⁻¹ : ℚ) : Q3) = (invDZ : Q3) := by
    have hmul : (((z0 - 1) * (2 * z0 - 1) : ℚ) : Q3) * (invDZ : Q3) = 1 := by
      rw [hDQ_eq, ← PadicInt.coe_mul, mul_invUnitZ3 hDZ_ne, PadicInt.coe_one]
    have hq : (((z0 - 1) * (2 * z0 - 1) : ℚ) : Q3) *
        ((((z0 - 1) * (2 * z0 - 1))⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hDQ_ne, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  set w1Q := cTW1 z0 y0 (1 / 2 : ℚ) ((z0 - 1) * (2 * z0 - 1))⁻¹
  set w0Q := cTW0 z0 y0 (1 / 2 : ℚ) ((z0 - 1) * (2 * z0 - 1))⁻¹
  set v1Q := cTV1 z0 y0 (1 / 2 : ℚ) ((z0 - 1) * (2 * z0 - 1))⁻¹
  set v0Q := cTV0 z0 y0 (1 / 2 : ℚ) ((z0 - 1) * (2 * z0 - 1))⁻¹
  have hw1_eq : (w1Q : Q3) = (wZ.w₁ : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [w1Q, wZ, cT_chartW, cTW1, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      ← coe_eq_ringHom_Z3, ratToZ3_coe, hinv2_Q, hinvD_Q, zZ, yZ, invDZ]
  have hw0_eq : (w0Q : Q3) = (wZ.w₀ : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [w0Q, wZ, cT_chartW, cTW0, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg,
      map_one, map_ofNat, ← coe_eq_ringHom_Z3, ratToZ3_coe, hinv2_Q, hinvD_Q, zZ, yZ, invDZ]
  have hv1_eq : (v1Q : Q3) = (wZ.v₁ : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [v1Q, wZ, cT_chartW, cTV1, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      ← coe_eq_ringHom_Z3, ratToZ3_coe, hinv2_Q, hinvD_Q, zZ, yZ, invDZ]
  have hv0_eq : (v0Q : Q3) = (wZ.v₀ : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [v0Q, wZ, cT_chartW, cTV0, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      ← coe_eq_ringHom_Z3, ratToZ3_coe, hinv2_Q, hinvD_Q, zZ, yZ, invDZ]
  have hyQ : y0 ^ 2 = fEvalR z0 := by simpa [OnCurveC, fEval, fEvalR] using hon
  have hspec := cT_spec z0 y0 (1 / 2 : ℚ) ((z0 - 1) * (2 * z0 - 1))⁻¹
    (by norm_num) (mul_inv_cancel₀ hDQ_ne) hyQ
  dsimp only at hspec
  obtain ⟨p, hpU, hpId⟩ := step2_ChartW_to_ChartUQ wZ hw1_eq hw0_eq hv1_eq hv0_eq
    (by rw [fCurve_eq_fCurvePoly]; exact hspec.2.2)
  refine ⟨p, hpU, ?_⟩
  set cTQ : ℚ := 2 * (y0 + 4 * z0 - 3) * ((z0 - 1) * (2 * z0 - 1))⁻¹
  set QT : Polynomial ℚ := Polynomial.C (-4 : ℚ) * Polynomial.X + Polynomial.C 3 +
    Polynomial.C cTQ * E0UQ.U
  set WQ : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C w1Q * Polynomial.X + Polynomial.C w0Q
  set VWQ : Polynomial ℚ := Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q
  have hE0P_eq : ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) : Polynomial ℚ) =
      E0UQ.U := by
    rw [E0UQ_U_eq]
    have h32 : Polynomial.C (-3 / 2 : ℚ) = -(1 + Polynomial.C (1 / 2 : ℚ)) := by
      rw [show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl, ← map_add, ← map_neg]; norm_num
    rw [h32]; ring
  have hfacQ : QT ^ 2 - fCurve =
      Polynomial.C 16 * ((Polynomial.X - Polynomial.C z0) * E0UQ.U) * WQ := by
    have h := hspec.1
    rw [← fCurve_eq_fCurvePoly, hE0P_eq] at h
    linear_combination h
  have hQT_z : (Polynomial.X - Polynomial.C z0) ∣ QT - Polynomial.C y0 := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C]
    simp only [QT, ← hE0P_eq, cTQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    have h1 : (z0 - 1) * (z0 - 1 / 2) = ((z0 - 1) * (2 * z0 - 1)) / 2 := by ring
    have h2 : ((z0 - 1) * (2 * z0 - 1)) * ((z0 - 1) * (2 * z0 - 1))⁻¹ = 1 := mul_inv_cancel₀ hDQ_ne
    rw [h1]
    linear_combination (y0 + 4 * z0 - 3) * h2
  have hQT_E0 : E0UQ.U ∣ QT - (Polynomial.C (-4 : ℚ) * Polynomial.X + Polynomial.C 3) :=
    ⟨Polynomial.C cTQ, by simp only [QT]; ring⟩
  have hcop : ∃ S₁ S₂ : Polynomial ℚ,
      S₁ * (Polynomial.X - Polynomial.C z0) + S₂ * E0UQ.U = 1 := by
    have hEz : E0UQ.U.eval z0 ≠ 0 := by
      rw [← hE0P_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_C]
      intro h0
      exact hDQ_ne (by
        have h1 : (z0 - 1) * (2 * z0 - 1) = 2 * ((z0 - 1) * (z0 - 1 / 2)) := by ring
        rw [h1, h0, mul_zero])
    obtain ⟨K, hK⟩ := (Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot.def]) :
      (Polynomial.X - Polynomial.C z0) ∣ E0UQ.U - Polynomial.C (E0UQ.U.eval z0))
    refine ⟨-Polynomial.C (E0UQ.U.eval z0)⁻¹ * K, Polynomial.C (E0UQ.U.eval z0)⁻¹, ?_⟩
    have hinv : Polynomial.C (E0UQ.U.eval z0)⁻¹ * Polynomial.C (E0UQ.U.eval z0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hEz, map_one]
    linear_combination Polynomial.C (E0UQ.U.eval z0)⁻¹ * hK + hinv
  obtain ⟨S₁, S₂, hcop'⟩ := hcop
  have hmul : pointIdeal z0 y0 * mumfordIdeal E0UQ.U (Polynomial.C (-4 : ℚ) * Polynomial.X + Polynomial.C 3) =
      mumfordIdeal ((Polynomial.X - Polynomial.C z0) * E0UQ.U) QT := by
    rw [pointIdeal_eq_mumfordIdeal]
    exact mumfordIdeal_mul_of_coprime (S₁ := S₁) (S₂ := S₂) (S₃ := 0) hQT_z hQT_E0
      ⟨-Polynomial.C 16 * WQ, by linear_combination -hfacQ⟩
      (by rw [zero_mul, add_zero]; exact hcop')
  have hWQ_ne : WQ ≠ 0 := fun h0 => by
    have := congrArg (fun P => P.coeff 2) h0; simp [WQ] at this
  have hstep1 : IdealEquiv
      (pointIdeal z0 y0 * mumfordIdeal E0UQ.U (Polynomial.C (-4 : ℚ) * Polynomial.X + Polynomial.C 3))
      (mumfordIdeal WQ VWQ) := by
    rw [hmul]
    exact mumfordIdeal_reduce (c := 16) (by norm_num) hWQ_ne hfacQ
      ⟨-Polynomial.C cTQ, by
        have h := hspec.2.1; rw [hE0P_eq] at h; linear_combination -h⟩
  rw [← mul_assoc]
  exact ta_idealEquiv_trans (ta_idealEquiv_mul hstep1 (ta_idealEquiv_refl _)) hpId

/-- Uniqueness in the Weierstrass disk `(0, 0)` on `C`: `y = 0`. -/
theorem C_disk_T (hrank : RankLeOneOnFZ) {z y : ℚ} (hon : OnCurveC z y)
    (hz_int : ‖(z : Q3)‖ ≤ 1) (hy_int : ‖(y : Q3)‖ ≤ 1)
    (hz_mod : PadicInt.toZMod (ratToZ3 z hz_int) = 0)
    (hy_mod : PadicInt.toZMod (ratToZ3 y hy_int) = 0) : y = 0 := by
  set zZ := ratToZ3 z hz_int
  set yZ := ratToZ3 y hy_int
  have hz_lt : ‖zZ‖ < 1 := norm_lt_one_iff_toZMod_eq_zero.mpr hz_mod
  have hy_lt : ‖yZ‖ < 1 := norm_lt_one_iff_toZMod_eq_zero.mpr hy_mod
  have hyzZ : yZ ^ 2 = fEvalR zZ := by
    apply PadicInt.coe_inj.mp
    rw [PadicInt.coe_pow, coe_fEvalR_Z3]
    simp only [ratToZ3_coe, zZ, yZ]
    have h := congrArg (fun r : ℚ => (r : Q3)) hon
    simpa [fEval, fEvalR] using h
  obtain ⟨pP, hpP_U, hpP_id⟩ := cT_point_lift hon hz_int hy_int hz_mod hy_mod hyzZ
  have h0_int : ‖((0 : ℚ) : Q3)‖ ≤ 1 := by simp
  have h0Z : ratToZ3 (0 : ℚ) h0_int = 0 := PadicInt.coe_inj.mp (by simp)
  have h0_mod : PadicInt.toZMod (ratToZ3 (0 : ℚ) h0_int) = 0 := by rw [h0Z, map_zero]
  have h0_sq : (ratToZ3 (0 : ℚ) h0_int) ^ 2 = fEvalR (ratToZ3 (0 : ℚ) h0_int) := by
    rw [h0Z]; simp [fEvalR]
  obtain ⟨pT, hpT_U, hpT_id⟩ := cT_point_lift
    (by simp [OnCurveC, fEval] : OnCurveC 0 0) h0_int h0_int h0_mod h0_mod h0_sq
  set M : Ideal (CoordRing fCurve) :=
    mumfordIdeal E0UQ.U (Polynomial.C (-4 : ℚ) * Polynomial.X + Polynomial.C 3) *
      mumfordIdeal E0UQ.U (-E0UQ.V)
  have hM_equiv : IdealEquiv M (pointIdeal (0 : ℚ) 0 * pT.toIdeal) := by
    have hmul := ta_idealEquiv_mul (ta_idealEquiv_refl (pointIdeal (0 : ℚ) 0)) hpT_id
    have hrew : pointIdeal (0 : ℚ) 0 * (pointIdeal (0 : ℚ) 0 * M) =
        Ideal.span {CoordRing.ofPoly Polynomial.X} * M := by
      rw [← mul_assoc, ← sq, pointIdeal_zero_sq]
    rw [hrew] at hmul
    exact ta_idealEquiv_trans
      (ta_idealEquiv_symm (idealEquiv_principal_mul_left (ofPoly_ne_zero Polynomial.X_ne_zero) M)) hmul
  have hrel : IdealEquiv ((pointIdeal z y * pointIdeal (0 : ℚ) 0) * pT.toIdeal) pP.toIdeal := by
    have h1 := ta_idealEquiv_mul (ta_idealEquiv_refl (pointIdeal z y)) hM_equiv
    have hrew : pointIdeal z y * (pointIdeal (0 : ℚ) 0 * pT.toIdeal) =
        (pointIdeal z y * pointIdeal (0 : ℚ) 0) * pT.toIdeal := by ring
    rw [hrew] at h1
    exact ta_idealEquiv_trans (ta_idealEquiv_symm h1) hpP_id
  have hlog_eq : logOmega pP.toChartU - logOmega pT.toChartU = 0 := by
    have h := logOmega_eq_of_idealEquiv_mul hrank
      (ideal_mul_ne_bot (pointIdeal_ne_bot z y) (pointIdeal_ne_bot 0 0)) hrel
    rw [h, sub_self]
  -- Parameterize the `(0, 0)` disk by `y` via `ZS := formalInvSeries 1 16 (-48) 48 (-16)`
  have h1_ne : PadicInt.toZMod (1 : Z3) ≠ 0 := by rw [map_one]; decide
  set ZS : PowerSeries Z3 := formalInvSeries 1 16 (-48) 48 (-16) h1_ne
  have hZS0 : PowerSeries.constantCoeff ZS = 0 :=
    constantCoeff_formalInvSeries 1 16 (-48) 48 (-16) h1_ne
  have hZS_low : PowerSeries.coeff 1 ZS = 0 ∧
      PowerSeries.coeff 2 ZS = invUnitZ3 h1_ne ∧
      PowerSeries.coeff 3 ZS = 0 :=
    coeff_formalInvSeries_low 1 16 (-48) 48 (-16) h1_ne
  have hinv1 : invUnitZ3 h1_ne = 1 := by
    have h := mul_invUnitZ3 h1_ne; rwa [one_mul] at h
  have hZS_eq : fEvalR ZS = PowerSeries.X ^ 2 := by
    have h := formalInvSeries_eq 1 16 (-48) 48 (-16) h1_ne
    have hC1 : PowerSeries.C (1 : Z3) = 1 := map_one _
    have hC16 : PowerSeries.C (16 : Z3) = 16 := map_ofNat _ 16
    have hCm48 : PowerSeries.C (-48 : Z3) = -48 := by rw [map_neg, map_ofNat]
    have hC48 : PowerSeries.C (48 : Z3) = 48 := map_ofNat _ 48
    have hCm16 : PowerSeries.C (-16 : Z3) = -16 := by rw [map_neg, map_ofNat]
    rw [hC1, hC16, hCm48, hC48, hCm16] at h
    unfold fEvalR; linear_combination h
  have hZS_deriv : fDerivR ZS * PowerSeries.derivative ZS = 2 * PowerSeries.X := by
    have h := deriv_formalInvSeries 1 16 (-48) 48 (-16) h1_ne
    dsimp only at h
    have hC1 : PowerSeries.C (1 : Z3) = 1 := map_one _
    have hC16 : PowerSeries.C (16 : Z3) = 16 := map_ofNat _ 16
    have hCm48 : PowerSeries.C (-48 : Z3) = -48 := by rw [map_neg, map_ofNat]
    have hC48 : PowerSeries.C (48 : Z3) = 48 := map_ofNat _ 48
    have hCm16 : PowerSeries.C (-16 : Z3) = -16 := by rw [map_neg, map_ofNat]
    rw [hC1, hC16, hCm48, hC48, hCm16] at h
    unfold fDerivR; linear_combination h
  have hZS_eval : eval3 ZS yZ = zZ :=
    eval3_formalInvSeries_eq 1 16 (-48) 48 (-16) h1_ne hy_lt hz_lt (by
      unfold fEvalR at hyzZ; linear_combination -hyzZ)
  set inv2PS : PowerSeries Z3 := PowerSeries.C inv2Z3
  have h2PS : (2 : PowerSeries Z3) * inv2PS = 1 := by
    rw [show (2 : PowerSeries Z3) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul, two_mul_inv2Z3, map_one]
  have hDPS_mod : PadicInt.toZMod (PowerSeries.constantCoeff ((ZS - 1) * (2 * ZS - 1))) = 1 := by
    simp only [map_mul, map_sub, map_one, map_ofNat, hZS0, map_zero]; decide
  have hDPS_ne : PadicInt.toZMod (PowerSeries.constantCoeff ((ZS - 1) * (2 * ZS - 1))) ≠ 0 := by
    rw [hDPS_mod]; decide
  set invDPS : PowerSeries Z3 := invUnitPS hDPS_ne
  have hinvDPS_mod : PadicInt.toZMod (PowerSeries.constantCoeff invDPS) = 1 :=
    toZMod_constantCoeff_invUnitPS_of_eq_one hDPS_mod hDPS_ne
  set W1S := cTW1 ZS PowerSeries.X inv2PS invDPS
  set W0S := cTW0 ZS PowerSeries.X inv2PS invDPS
  set V1S := cTV1 ZS PowerSeries.X inv2PS invDPS
  set V0S := cTV0 ZS PowerSeries.X inv2PS invDPS
  have hW1S_mod : PadicInt.toZMod (PowerSeries.constantCoeff W1S) = 0 := by
    simp only [W1S, cTW1, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hZS0, map_zero,
      toZMod_inv2Z3, hinvDPS_mod]; decide
  have hW0S_mod : PadicInt.toZMod (PowerSeries.constantCoeff W0S) = 1 := by
    simp only [W0S, cTW0, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hZS0, map_zero,
      toZMod_inv2Z3, hinvDPS_mod]; decide
  have hV1S_mod : PadicInt.toZMod (PowerSeries.constantCoeff V1S) = 1 := by
    simp only [V1S, cTV1, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hZS0, map_zero,
      toZMod_inv2Z3, hinvDPS_mod]; decide
  have hV0S_mod : PadicInt.toZMod (PowerSeries.constantCoeff V0S) = 0 := by
    simp only [V0S, cTV0, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hZS0, map_zero,
      toZMod_inv2Z3, hinvDPS_mod]; decide
  have hspecPS := cT_spec ZS PowerSeries.X inv2PS invDPS h2PS (mul_invUnitPS hDPS_ne) hZS_eq.symm
  dsimp only at hspecPS
  let w_at : ∀ r : Z3, ‖r‖ < 1 → ChartW := fun r hr =>
    { w₁ := eval3 W1S r, w₀ := eval3 W0S r, v₁ := eval3 V1S r, v₀ := eval3 V0S r
      hw₁ := by rw [toZMod_eval3 _ hr, hW1S_mod]
      hw₀ := by rw [toZMod_eval3 _ hr, hW0S_mod]
      hv₁ := by rw [toZMod_eval3 _ hr, hV1S_mod]
      hv₀ := by rw [toZMod_eval3 _ hr, hV0S_mod]
      hdvd := by
        have h := Polynomial.map_dvd (eval3Hom hr) hspecPS.2.2
        rw [Polynomial.map_sub, Polynomial.map_pow, fCurvePoly_map] at h
        simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, ← eval3_eq_hom _ hr] using h }
  have hstep2 := step2_W_U_log_eq W1S W0S V1S V0S hW1S_mod hW0S_mod hV1S_mod hV0S_mod
    hspecPS.2.2 w_at (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hy_lt
  have hw_at_y : step2_W_U (w_at yZ hy_lt) = pP.toChartU := by
    rw [hpP_U]; congr 1
    have hDZ_ne : PadicInt.toZMod ((zZ - 1) * (2 * zZ - 1)) ≠ 0 := by
      simp only [map_mul, map_sub, map_one, map_ofNat, hz_mod]; decide
    have hinv_ev : eval3 invDPS yZ = invUnitZ3 hDZ_ne := by
      have he : eval3 ((ZS - 1) * (2 * ZS - 1)) yZ = (zZ - 1) * (2 * zZ - 1) := by
        rw [eval3_eq_hom _ hy_lt]
        simp only [map_mul, map_sub, map_one, map_ofNat]
        rw [← eval3_eq_hom _ hy_lt, hZS_eval]
      exact eval3_invUnitPS_eq hDPS_ne hy_lt he hDZ_ne
    have hC : eval3Hom hy_lt inv2PS = inv2Z3 := eval3_C inv2Z3 yZ
    have hX : eval3Hom hy_lt PowerSeries.X = yZ := eval3_X yZ
    have hZS_h : eval3Hom hy_lt ZS = zZ := (eval3_eq_hom _ hy_lt).symm.trans hZS_eval
    have hD_h : eval3Hom hy_lt invDPS = invUnitZ3 hDZ_ne :=
      (eval3_eq_hom _ hy_lt).symm.trans hinv_ev
    have hw1_e : (w_at yZ hy_lt).w₁ = (cT_chartW zZ yZ hz_mod hy_mod hyzZ).w₁ := by
      change eval3 W1S yZ = _
      rw [eval3_eq_hom _ hy_lt]
      simp only [W1S, cT_chartW, cTW1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        hC, hX, hZS_h, hD_h]
    have hw0_e : (w_at yZ hy_lt).w₀ = (cT_chartW zZ yZ hz_mod hy_mod hyzZ).w₀ := by
      change eval3 W0S yZ = _
      rw [eval3_eq_hom _ hy_lt]
      simp only [W0S, cT_chartW, cTW0, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, hC, hX, hZS_h, hD_h]
    have hv1_e : (w_at yZ hy_lt).v₁ = (cT_chartW zZ yZ hz_mod hy_mod hyzZ).v₁ := by
      change eval3 V1S yZ = _
      rw [eval3_eq_hom _ hy_lt]
      simp only [V1S, cT_chartW, cTV1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        hC, hX, hZS_h, hD_h]
    have hv0_e : (w_at yZ hy_lt).v₀ = (cT_chartW zZ yZ hz_mod hy_mod hyzZ).v₀ := by
      change eval3 V0S yZ = _
      rw [eval3_eq_hom _ hy_lt]
      simp only [V0S, cT_chartW, cTV0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        hC, hX, hZS_h, hD_h]
    cases h1 : w_at yZ hy_lt
    cases h2 : cT_chartW zZ yZ hz_mod hy_mod hyzZ
    rw [h1, h2] at hw1_e hw0_e hv1_e hv0_e
    simp only at hw1_e hw0_e hv1_e hv0_e
    subst hw1_e hw0_e hv1_e hv0_e; rfl
  have hw_at_0 : step2_W_U (w_at 0 (by simp)) = pT.toChartU := by
    rw [hpT_U]; congr 1
    have h0lt : ‖(0 : Z3)‖ < 1 := by simp
    have hDZ0_ne : PadicInt.toZMod (((ratToZ3 (0 : ℚ) h0_int) - 1) *
        (2 * (ratToZ3 (0 : ℚ) h0_int) - 1)) ≠ 0 := by
      rw [h0Z]; simp only [map_mul, map_sub, map_zero, map_one, map_ofNat]; decide
    have hinv_ev : eval3 invDPS 0 = invUnitZ3 hDZ0_ne := by
      have he : eval3 ((ZS - 1) * (2 * ZS - 1)) 0 =
          ((ratToZ3 (0 : ℚ) h0_int) - 1) * (2 * (ratToZ3 (0 : ℚ) h0_int) - 1) := by
        rw [eval3_at_zero, h0Z]; simp [hZS0]
      exact eval3_invUnitPS_eq hDPS_ne h0lt he hDZ0_ne
    have hC : eval3Hom h0lt inv2PS = inv2Z3 := eval3_C inv2Z3 0
    have hX : eval3Hom h0lt PowerSeries.X = ratToZ3 (0 : ℚ) h0_int := by rw [h0Z]; exact eval3_X 0
    have hZS_h : eval3Hom h0lt ZS = ratToZ3 (0 : ℚ) h0_int := by
      rw [← eval3_eq_hom _ h0lt, eval3_at_zero, hZS0, h0Z]
    have hD_h : eval3Hom h0lt invDPS = invUnitZ3 hDZ0_ne :=
      (eval3_eq_hom _ h0lt).symm.trans hinv_ev
    have hw1_e : (w_at 0 h0lt).w₁ = (cT_chartW (ratToZ3 0 h0_int) (ratToZ3 0 h0_int) h0_mod h0_mod h0_sq).w₁ := by
      change eval3 W1S 0 = _
      rw [eval3_eq_hom _ h0lt]
      simp only [W1S, cT_chartW, cTW1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        hC, hX, hZS_h, hD_h]
    have hw0_e : (w_at 0 h0lt).w₀ = (cT_chartW (ratToZ3 0 h0_int) (ratToZ3 0 h0_int) h0_mod h0_mod h0_sq).w₀ := by
      change eval3 W0S 0 = _
      rw [eval3_eq_hom _ h0lt]
      simp only [W0S, cT_chartW, cTW0, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, hC, hX, hZS_h, hD_h]
    have hv1_e : (w_at 0 h0lt).v₁ = (cT_chartW (ratToZ3 0 h0_int) (ratToZ3 0 h0_int) h0_mod h0_mod h0_sq).v₁ := by
      change eval3 V1S 0 = _
      rw [eval3_eq_hom _ h0lt]
      simp only [V1S, cT_chartW, cTV1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        hC, hX, hZS_h, hD_h]
    have hv0_e : (w_at 0 h0lt).v₀ = (cT_chartW (ratToZ3 0 h0_int) (ratToZ3 0 h0_int) h0_mod h0_mod h0_sq).v₀ := by
      change eval3 V0S 0 = _
      rw [eval3_eq_hom _ h0lt]
      simp only [V0S, cT_chartW, cTV0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        hC, hX, hZS_h, hD_h]
    cases h1 : w_at 0 h0lt
    cases h2 : cT_chartW (ratToZ3 0 h0_int) (ratToZ3 0 h0_int) h0_mod h0_mod h0_sq
    rw [h1, h2] at hw1_e hw0_e hv1_e hv0_e
    simp only at hw1_e hw0_e hv1_e hv0_e
    subst hw1_e hw0_e hv1_e hv0_e; rfl
  dsimp only at hstep2
  rw [hw_at_y, hw_at_0] at hstep2
  -- Prove the 2-line cleared Abel identity for `(W1S, W0S, V1S, V0S)`
  set cTS := 2 * (PowerSeries.X + 4 * ZS - 3) * invDPS
  set E0S : Polynomial (PowerSeries Z3) := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2PS)
  set QS : Polynomial (PowerSeries Z3) :=
    Polynomial.C (-4) * Polynomial.X + Polynomial.C 3 + Polynomial.C cTS * E0S
  set WS : Polynomial (PowerSeries Z3) :=
    Polynomial.X ^ 2 + Polynomial.C W1S * Polynomial.X + Polynomial.C W0S
  set VS : Polynomial (PowerSeries Z3) := Polynomial.C V1S * Polynomial.X + Polynomial.C V0S
  have hE0_const : polyDerivPS E0S = 0 := by
    have hmap : E0S = ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2Z3) : Polynomial Z3).map
        PowerSeries.C := by
      simp [E0S, inv2PS, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_C]
    rw [hmap, polyDerivPS_const_poly]
  have hE0_ne : E0S ≠ 0 := fun h0 => by
    have he := congrArg (Polynomial.eval 0) h0
    simp only [E0S, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_zero, zero_sub, neg_mul, neg_neg, one_mul] at he
    rw [he, mul_zero] at h2PS; exact zero_ne_one h2PS
  have hQS_d : polyDerivPS QS = Polynomial.C (PowerSeries.derivative cTS) * E0S := by
    have hL : Polynomial.C (-4 : PowerSeries Z3) * Polynomial.X + Polynomial.C 3 =
        (Polynomial.C (-4 : Z3) * Polynomial.X + Polynomial.C 3 : Polynomial Z3).map PowerSeries.C := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      simp only [map_neg, map_ofNat]
    simp only [QS, polyDerivPS_add, hL, polyDerivPS_const_poly, zero_add, polyDerivPS_mul,
      polyDerivPS_C, hE0_const, mul_zero, add_zero]
  have hdiff_fac : 2 * Polynomial.C (PowerSeries.derivative cTS) * QS =
      Polynomial.C 16 * (-Polynomial.C (PowerSeries.derivative ZS) * WS +
        (Polynomial.X - Polynomial.C ZS) *
          (Polynomial.C (PowerSeries.derivative W1S) * Polynomial.X +
           Polynomial.C (PowerSeries.derivative W0S))) := by
    have hd := congrArg polyDerivPS hspecPS.1
    have hdX : polyDerivPS (Polynomial.X - Polynomial.C ZS) = -Polynomial.C (PowerSeries.derivative ZS) := by
      rw [polyDerivPS_sub, polyDerivPS_C,
        show (Polynomial.X : Polynomial (PowerSeries Z3)) = (Polynomial.X : Polynomial Z3).map PowerSeries.C by simp,
        polyDerivPS_const_poly, zero_sub]
    have hd16 : polyDerivPS (Polynomial.C (16 : PowerSeries Z3)) = 0 := by
      rw [polyDerivPS_C, show (16 : PowerSeries Z3) = PowerSeries.C 16 from (map_ofNat PowerSeries.C 16).symm,
        PowerSeries.derivative_C, map_zero]
    rw [polyDerivPS_sub, polyDerivPS_sq, polyDerivPS_fCurvePoly, sub_zero, hQS_d,
      polyDerivPS_mul, polyDerivPS_mul, polyDerivPS_mul, hd16, hdX, hE0_const,
      polyDerivPS_monic_quad W1S W0S] at hd
    apply mul_right_cancel₀ hE0_ne
    linear_combination hd
  have hcT_fd : PowerSeries.derivative cTS * fDerivR ZS = -16 * (ZS ^ 2 + W1S * ZS + W0S) := by
    have he := congrArg (Polynomial.eval ZS) hdiff_fac
    have hQS_eval : QS.eval ZS = PowerSeries.X := by
      simp only [QS, E0S, cTS, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
      have hD := mul_invUnitPS hDPS_ne
      have hE : (ZS - 1) * (ZS - inv2PS) = inv2PS * ((ZS - 1) * (2 * ZS - 1)) := by
        linear_combination -(ZS - 1) * ZS * h2PS
      rw [hE]
      linear_combination (PowerSeries.X + 4 * ZS - 3) * (2 * inv2PS * hD + h2PS)
    simp only [WS, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
      hQS_eval, sub_self, zero_mul, add_zero] at he
    have hmul : (2 * PowerSeries.X) * (PowerSeries.derivative cTS * fDerivR ZS) =
        (2 * PowerSeries.X) * (-16 * (ZS ^ 2 + W1S * ZS + W0S)) := by
      calc (2 * PowerSeries.X) * (PowerSeries.derivative cTS * fDerivR ZS)
          = (2 * PowerSeries.derivative cTS * PowerSeries.X) * fDerivR ZS := by ring
        _ = -16 * (fDerivR ZS * PowerSeries.derivative ZS) * (ZS ^ 2 + W1S * ZS + W0S) := by
            linear_combination fDerivR ZS * he
        _ = (2 * PowerSeries.X) * (-16 * (ZS ^ 2 + W1S * ZS + W0S)) := by rw [hZS_deriv]; ring
    have h2X_ne : (2 * PowerSeries.X : PowerSeries Z3) ≠ 0 := fun h0 => by
      have h1 := congrArg (PowerSeries.coeff 1) h0
      rw [show (2 : PowerSeries Z3) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X] at h1
      simp only [↓reduceIte, mul_one, map_zero] at h1
      have hm := congrArg PadicInt.toZMod h1
      rw [map_ofNat, map_zero] at hm
      exact (by decide : (2 : ZMod 3) ≠ 0) hm
    exact mul_left_cancel₀ h2X_ne hmul
  have hRHS_T : (Polynomial.X - Polynomial.C ZS) *
      (Polynomial.C (PowerSeries.derivative W1S) * Polynomial.X +
       Polynomial.C (PowerSeries.derivative W0S)) =
      Polynomial.C (PowerSeries.derivative W1S) * Polynomial.X ^ 2 +
      Polynomial.C (PowerSeries.derivative W0S - ZS * PowerSeries.derivative W1S) * Polynomial.X +
      Polynomial.C (-ZS * PowerSeries.derivative W0S) := by
    simp only [map_sub, map_mul, map_neg]; ring
  have hdiff_WV : 2 * Polynomial.C (PowerSeries.derivative cTS) * (Polynomial.C cTS * WS - VS) =
      Polynomial.C 16 * (-Polynomial.C (PowerSeries.derivative ZS) * WS +
        (Polynomial.C (PowerSeries.derivative W1S) * Polynomial.X ^ 2 +
         Polynomial.C (PowerSeries.derivative W0S - ZS * PowerSeries.derivative W1S) * Polynomial.X +
         Polynomial.C (-ZS * PowerSeries.derivative W0S))) := by
    rw [← hspecPS.2.1, ← hRHS_T]; exact hdiff_fac
  have he12 : 8 * (PowerSeries.derivative W0S - (ZS + W1S) * PowerSeries.derivative W1S) +
        PowerSeries.derivative cTS * V1S = 0 ∧
      -8 * (ZS * PowerSeries.derivative W0S + W0S * PowerSeries.derivative W1S) +
        PowerSeries.derivative cTS * V0S = 0 := by
    have hc2 := congrArg (fun P => P.coeff 2) hdiff_WV
    have hc1 := congrArg (fun P => P.coeff 1) hdiff_WV
    have hc0 := congrArg (fun P => P.coeff 0) hdiff_WV
    have h2C : (2 : Polynomial (PowerSeries Z3)) * Polynomial.C (PowerSeries.derivative cTS) =
        Polynomial.C (2 * PowerSeries.derivative cTS) := by
      rw [Polynomial.C_mul, map_ofNat]
    have hnegC : -Polynomial.C (PowerSeries.derivative ZS) =
        Polynomial.C (-PowerSeries.derivative ZS) := (map_neg _ _).symm
    rw [h2C, hnegC] at hc2 hc1 hc0
    simp only [WS, VS, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    have h2_ne : (2 : PowerSeries Z3) ≠ 0 := fun h0 => by
      have hm := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
      rw [map_ofNat, map_ofNat, map_zero, map_zero] at hm
      exact (by decide : (2 : ZMod 3) ≠ 0) hm
    constructor
    · apply mul_left_cancel₀ h2_ne; rw [mul_zero]; linear_combination -(hc1 - W1S * hc2)
    · apply mul_left_cancel₀ h2_ne; rw [mul_zero]; linear_combination -(hc0 - W0S * hc2)
  have hqabel := quad_abel_T he12.1 he12.2
  have hR0_ne : -8 * (ZS ^ 2 + W1S * ZS + W0S) ≠ 0 := fun h0 => by
    have hm := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
    simp only [map_mul, map_neg, map_add, map_pow, map_ofNat, map_zero, hZS0, hW1S_mod, hW0S_mod] at hm
    exact (by decide : -(8 : ZMod 3) * (0 ^ 2 + 0 * 0 + 1) ≠ 0) hm
  have hres_ne : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes W1S W0S V1S V0S)) ≠ 0 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, hW1S_mod, hW0S_mod, hV1S_mod, hV0S_mod]
    decide
  have hfd_ne : PadicInt.toZMod (PowerSeries.constantCoeff (fDerivR ZS)) ≠ 0 := by
    simp only [fDerivR, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hZS0, map_zero]
    decide
  have hom0 : omega0Num (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
      fDerivR ZS = 2 * quadRes W1S W0S V1S V0S := by
    have hmul : (-8 * (ZS ^ 2 + W1S * ZS + W0S)) *
        (omega0Num (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
          fDerivR ZS - 2 * quadRes W1S W0S V1S V0S) = 0 := by
      linear_combination fDerivR ZS * hqabel.1 + quadRes W1S W0S V1S V0S * hcT_fd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hR0_ne)
  have hom1 : omega1Num W1S W0S (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
      fDerivR ZS = 2 * ZS * quadRes W1S W0S V1S V0S := by
    have hmul : (-8 * (ZS ^ 2 + W1S * ZS + W0S)) *
        (omega1Num W1S W0S (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
          fDerivR ZS - 2 * ZS * quadRes W1S W0S V1S V0S) = 0 := by
      linear_combination fDerivR ZS * hqabel.2 + ZS * quadRes W1S W0S V1S V0S * hcT_fd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hR0_ne)
  have hf0 : PowerSeries.C inv2Z3 *
      omega0Num (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
      invUnitPS hres_ne = invUnitPS hfd_ne := by
    have h1 := mul_invUnitPS hres_ne
    have h2 := mul_invUnitPS hfd_ne
    have hmul := congrArg (fun G => inv2PS * invUnitPS hres_ne * invUnitPS hfd_ne * G) hom0
    change inv2PS * omega0Num (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
      invUnitPS hres_ne = invUnitPS hfd_ne
    linear_combination hmul -
      inv2PS * omega0Num (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
        invUnitPS hres_ne * h2 +
      2 * inv2PS * invUnitPS hfd_ne * h1 + invUnitPS hfd_ne * h2PS
  have hf1 : PowerSeries.C inv2Z3 *
      omega1Num W1S W0S (PowerSeries.derivative W1S) (PowerSeries.derivative W0S) V1S V0S *
      invUnitPS hres_ne = ZS * invUnitPS hfd_ne := by
    have h1 := mul_invUnitPS hres_ne
    have h2 := mul_invUnitPS hfd_ne
    have hmul := congrArg (fun G => inv2PS * invUnitPS hres_ne * invUnitPS hfd_ne * G) hom1
    change inv2PS * omega1Num W1S W0S (PowerSeries.derivative W1S) (PowerSeries.derivative W0S)
      V1S V0S * invUnitPS hres_ne = ZS * invUnitPS hfd_ne
    linear_combination hmul -
      inv2PS * omega1Num W1S W0S (PowerSeries.derivative W1S) (PowerSeries.derivative W0S)
        V1S V0S * invUnitPS hres_ne * h2 +
      2 * inv2PS * ZS * invUnitPS hfd_ne * h1 + ZS * invUnitPS hfd_ne * h2PS
  set FT : PowerSeries Z3 := (PowerSeries.C aChab + ZS) * invUnitPS hfd_ne
  have hint0 : intEval3 FT yZ = 0 := by
    have hcomb : FT = PowerSeries.C aChab * invUnitPS hfd_ne + ZS * invUnitPS hfd_ne := by
      simp only [FT]; ring
    rw [hcomb, intEval3_add _ _ hy_lt, intEval3_C_mul _ _ hy_lt, ← hf1, ← hf0,
      ← hstep2.1, ← hstep2.2]
    unfold logOmega at hlog_eq
    linear_combination hlog_eq
  -- Compute coefficients 0, 1, 2, 3 of `FT` and apply `T_disk_eq_zero_imp`
  have hfd_c : PowerSeries.coeff 0 (fDerivR ZS) = 1 ∧
      PowerSeries.coeff 1 (fDerivR ZS) = 0 ∧
      PowerSeries.coeff 2 (fDerivR ZS) = 32 ∧
      PowerSeries.coeff 3 (fDerivR ZS) = 0 := by
    have hZS2_0 : PowerSeries.coeff 0 (ZS ^ 2) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hZS0, zero_pow (by decide)]
    have hZS2_1 : PowerSeries.coeff 1 (ZS ^ 2) = 0 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZS0]; simp
    have hZS2_2 : PowerSeries.coeff 2 (ZS ^ 2) = 0 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hZS0, hZS_low.1]
    have hZS2_3 : PowerSeries.coeff 3 (ZS ^ 2) = 0 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hZS0, hZS_low.1]
    have hZSk : ∀ k ≥ 2, ∀ m ≤ 3, PowerSeries.coeff m (ZS ^ k) = 0 := fun k hk m hm => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      have hp1 : p.1 ≤ 3 := by omega
      interval_cases p.1 <;> simp [hZS2_0, hZS2_1, hZS2_2, hZS2_3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [fDerivR, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZS0]
    · simp [fDerivR, hZS_low.1, hZSk 2 (by omega) 1 (by omega), hZSk 3 (by omega) 1 (by omega),
        hZSk 4 (by omega) 1 (by omega)]
    · simp [fDerivR, hZS_low.2.1, hinv1, hZSk 2 (by omega) 2 (by omega),
        hZSk 3 (by omega) 2 (by omega), hZSk 4 (by omega) 2 (by omega)]
    · simp [fDerivR, hZS_low.2.2, hZSk 2 (by omega) 3 (by omega), hZSk 3 (by omega) 3 (by omega),
        hZSk 4 (by omega) 3 (by omega)]
  have hinvfd_c : PowerSeries.coeff 0 (invUnitPS hfd_ne) = 1 ∧
      PowerSeries.coeff 1 (invUnitPS hfd_ne) = 0 ∧
      PowerSeries.coeff 2 (invUnitPS hfd_ne) = -32 ∧
      PowerSeries.coeff 3 (invUnitPS hfd_ne) = 0 := by
    have hmul := mul_invUnitPS hfd_ne
    have h0 : PowerSeries.coeff 0 (invUnitPS hfd_ne) = 1 := by
      have h := congrArg PowerSeries.constantCoeff hmul
      simp only [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hfd_c.1, one_mul] at h
      exact h
    have h1 : PowerSeries.coeff 1 (invUnitPS hfd_ne) = 0 := by
      have h := congrArg (PowerSeries.coeff 1) hmul
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, PowerSeries.coeff_one] at h
      simp only [hfd_c.1, hfd_c.2.1, h0, one_mul, zero_mul, add_zero, zero_add,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      exact h
    have h2 : PowerSeries.coeff 2 (invUnitPS hfd_ne) = -32 := by
      have h := congrArg (PowerSeries.coeff 2) hmul
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        PowerSeries.coeff_one] at h
      have h11 : (1 + 1 : ℕ) = 2 := rfl
      simp only [h11, hfd_c.1, hfd_c.2.1, hfd_c.2.2.1, h0, h1, one_mul, mul_one,
        zero_mul, add_zero, zero_add, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      linear_combination h
    have h3 : PowerSeries.coeff 3 (invUnitPS hfd_ne) = 0 := by
      have h := congrArg (PowerSeries.coeff 3) hmul
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_one] at h
      have h11 : (1 + 1 : ℕ) = 2 := rfl
      have h21 : (2 + 1 : ℕ) = 3 := rfl
      simp only [h11, h21, hfd_c.1, hfd_c.2.1, hfd_c.2.2.1, hfd_c.2.2.2,
        h0, h1, h2, one_mul, mul_zero, zero_mul, add_zero, zero_add,
        show (3 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      exact h
    exact ⟨h0, h1, h2, h3⟩
  have hFT_0 : PowerSeries.coeff 0 FT = aChab := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [FT, map_mul, map_add, PowerSeries.constantCoeff_C, hZS0, add_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hinvfd_c.1, mul_one]
  have hFT_1 : PowerSeries.coeff 1 FT = 0 := by
    simp only [FT, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZS0, hZS_low.1]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hinvfd_c.1, hinvfd_c.2.1]
    simp
  have hFT_2 : PowerSeries.coeff 2 FT = 1 - 32 * aChab := by
    simp only [FT, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_add, PowerSeries.coeff_C,
      show (1 + 1 : ℕ) = 2 from rfl,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZS0, hZS_low.1, hZS_low.2.1, hinv1]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hinvfd_c.1, hinvfd_c.2.1,
      hinvfd_c.2.2.1]
    simp; ring
  have hFT_3 : PowerSeries.coeff 3 FT = 0 := by
    simp only [FT, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_add, PowerSeries.coeff_C,
      show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZS0, hZS_low.1, hZS_low.2.1, hZS_low.2.2,
      hinv1]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hinvfd_c.1, hinvfd_c.2.1,
      hinvfd_c.2.2.1, hinvfd_c.2.2.2]
    simp
  have hyZ0 : yZ = 0 :=
    T_disk_eq_zero_imp toZModPow2_aChab hFT_0 hFT_1 hFT_2 hFT_3 hy_lt hint0
  have hyQ0 : (y : Q3) = 0 := by
    have h := congrArg (fun x : Z3 => (x : Q3)) hyZ0
    simpa [yZ] using h
  exact Rat.cast_injective (α := Q3) (by simpa using hyQ0)

/-! ### Section 3: Main Theorem for Curve `C` -/

/-- Complete 3-adic Chabauty-Coleman determination of `C(ℚ)` under `RankLeOneOnFZ`. -/
theorem C_rat_points_of_rank_le_one (hrank : RankLeOneOnFZ) :
    ∀ z y : ℚ, OnCurveC z y → y = 0 ∨ y = 1 ∨ y = -1 := by
  intro z y hon
  have hz_int : ‖(z : Q3)‖ ≤ 1 := C_inf_disk hrank hon
  set zZ := ratToZ3 z hz_int
  have hf_norm : ‖(fEval z : Q3)‖ ≤ 1 := by
    have heq : ((fEval z : ℚ) : Q3) = ((fEvalR zZ : Z3) : Q3) := by
      rw [coe_fEvalR_Z3]
      simp only [fEval, fEvalR, ratToZ3_coe, zZ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_neg, Rat.cast_ofNat]
    rw [heq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hy_int : ‖(y : Q3)‖ ≤ 1 := by
    have hsq : ‖(y : Q3)‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, ← Rat.cast_pow, hon]; exact hf_norm
    nlinarith [norm_nonneg (y : Q3)]
  set yZ := ratToZ3 y hy_int
  have hmod : PadicInt.toZMod yZ ^ 2 = fEvalR (PadicInt.toZMod zZ) := by
    have hZ : yZ ^ 2 = fEvalR zZ := by
      apply PadicInt.coe_inj.mp
      rw [PadicInt.coe_pow, coe_fEvalR_Z3]
      simp only [ratToZ3_coe, zZ, yZ]
      have h := congrArg (fun r : ℚ => (r : Q3)) hon
      simpa [fEval, fEvalR] using h
    have hm := congrArg PadicInt.toZMod hZ
    simpa only [fEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using hm
  have hcases_all : ∀ a b : ZMod 3, b ^ 2 = fEvalR a →
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨
      (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by decide
  have hcases := hcases_all (PadicInt.toZMod zZ) (PadicInt.toZMod yZ) hmod
  rcases hcases with ⟨hz0, hy0⟩ | ⟨hz1, hy1⟩ | ⟨hz1, hy2⟩ | ⟨hz2, hy1⟩ | ⟨hz2, hy2⟩
  · exact Or.inl (C_disk_T hrank hon hz_int hy_int hz0 hy0)
  · have hz1Q : z = 1 := C_disk_one hrank hon hz_int hy_int hz1 hy1
    have hy2 : y ^ 2 = 1 := by rw [hon, hz1Q]; simp [fEval]
    rcases sq_eq_one_iff.mp hy2 with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · have hon_neg : OnCurveC z (-y) := by simpa [OnCurveC, neg_sq] using hon
    have hny_int : ‖((-y : ℚ) : Q3)‖ ≤ 1 := by simpa using hy_int
    have hny_mod : PadicInt.toZMod (ratToZ3 (-y) hny_int) = 1 := by
      have hne : ratToZ3 (-y) hny_int = -yZ := PadicInt.coe_inj.mp (by simp [yZ])
      rw [hne, map_neg, hy2]; decide
    have hz1Q : z = 1 := C_disk_one hrank hon_neg hz_int hny_int hz1 hny_mod
    have hy2 : y ^ 2 = 1 := by rw [hon, hz1Q]; simp [fEval]
    rcases sq_eq_one_iff.mp hy2 with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · have hz2Q : z = 1 / 2 := C_disk_half hrank hon hz_int hy_int hz2 hy1
    have hy2 : y ^ 2 = 1 := by rw [hon, hz2Q]; simp [fEval]; norm_num
    rcases sq_eq_one_iff.mp hy2 with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · have hon_neg : OnCurveC z (-y) := by simpa [OnCurveC, neg_sq] using hon
    have hny_int : ‖((-y : ℚ) : Q3)‖ ≤ 1 := by simpa using hy_int
    have hny_mod : PadicInt.toZMod (ratToZ3 (-y) hny_int) = 1 := by
      have hne : ratToZ3 (-y) hny_int = -yZ := PadicInt.coe_inj.mp (by simp [yZ])
      rw [hne, map_neg, hy2]; decide
    have hz2Q : z = 1 / 2 := C_disk_half hrank hon_neg hz_int hny_int hz2 hny_mod
    have hy2 : y ^ 2 = 1 := by rw [hon, hz2Q]; simp [fEval]; norm_num
    rcases sq_eq_one_iff.mp hy2 with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
