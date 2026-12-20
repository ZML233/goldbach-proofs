import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.CurveDedekindBase
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.CurveCassels
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Concrete Dedekind Domain, Mumford, Cassels, and Rank Transfer API

This module re-exports the Dedekind-domain, Mumford reduction/uniqueness, and Cassels kernel
machinery from CurveDedekindBase and CurveCassels, and proves rank transfer

ankLeOneOnFZ_of_rank_Fu from CoordRing FCurve to CoordRing fCurve.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial
open scoped nonZeroDivisors

/-! ## Section 5: Rank Transfer from `CoordRing FCurve` to `CoordRing fCurve` -/

/-- The polynomial generator `z = ofPoly X` in `CoordRing fCurve`. -/
noncomputable abbrev zX : CoordRing fCurve := CoordRing.ofPoly Polynomial.X

/-- The polynomial generator `u = ofPoly X` in `CoordRing FCurve`. -/
noncomputable abbrev uX : CoordRing FCurve := CoordRing.ofPoly Polynomial.X

lemma zX_ne_zero : zX ≠ 0 := by
  intro h0
  exact X_ne_zero (CoordRing.ofPoly_injective (by simpa using h0))

lemma uX_ne_zero : uX ≠ 0 := by
  intro h0
  exact X_ne_zero (CoordRing.ofPoly_injective (by simpa using h0))

/-- Polynomial evaluation `ℚ[z] →+* Localization.Away uX` sending `z ↦ u⁻¹`. -/
noncomputable def polyZToLocU : Polynomial ℚ →+* Localization.Away uX :=
  Polynomial.eval₂RingHom
    (((algebraMap (CoordRing FCurve) (Localization.Away uX)).comp CoordRing.ofPoly).comp
      Polynomial.C)
    (IsLocalization.Away.invSelf uX)

/-- Polynomial evaluation `ℚ[u] →+* Localization.Away zX` sending `u ↦ z⁻¹`. -/
noncomputable def polyUToLocZ : Polynomial ℚ →+* Localization.Away zX :=
  Polynomial.eval₂RingHom
    (((algebraMap (CoordRing fCurve) (Localization.Away zX)).comp CoordRing.ofPoly).comp
      Polynomial.C)
    (IsLocalization.Away.invSelf zX)

lemma polyZToLocU_fCurve :
    polyZToLocU fCurve =
      (algebraMap (CoordRing FCurve) (Localization.Away uX) CoordRing.genW *
        (IsLocalization.Away.invSelf uX) ^ 3) ^ 2 := by
  set ι := algebraMap (CoordRing FCurve) (Localization.Away uX)
  set invU : Localization.Away uX := IsLocalization.Away.invSelf uX
  have hmul_inv : ι uX * invU = 1 := IsLocalization.Away.mul_invSelf uX
  have hunit : IsUnit (ι uX) := IsLocalization.Away.algebraMap_isUnit uX
  have hpow6 : (ι uX) ^ 6 * polyZToLocU fCurve =
      (ι uX) ^ 6 * (ι CoordRing.genW * invU ^ 3) ^ 2 := by
    have hLHS : (ι uX) ^ 6 * polyZToLocU fCurve = ι (CoordRing.ofPoly FCurve) := by
      have hF : FCurve =
          Polynomial.X ^ 5
            + Polynomial.C (16 : ℚ) * Polynomial.X ^ 4
            + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 3
            + Polynomial.C (48 : ℚ) * Polynomial.X ^ 2
            + Polynomial.C (-16 : ℚ) * Polynomial.X := by
        simp only [FCurve, qU]; ring
      have hF_map : ι (CoordRing.ofPoly FCurve) =
          ι uX ^ 5
            + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * ι uX ^ 4
            + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * ι uX ^ 3
            + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * ι uX ^ 2
            + ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * ι uX := by
        have h1 : CoordRing.ofPoly (F := FCurve) FCurve =
            uX ^ 5
              + CoordRing.ofPoly (Polynomial.C (16 : ℚ)) * uX ^ 4
              + CoordRing.ofPoly (Polynomial.C (-48 : ℚ)) * uX ^ 3
              + CoordRing.ofPoly (Polynomial.C (48 : ℚ)) * uX ^ 2
              + CoordRing.ofPoly (Polynomial.C (-16 : ℚ)) * uX := by
          rw [congrArg (CoordRing.ofPoly (F := FCurve)) hF]
          simp only [map_add, map_mul, map_pow]
        rw [h1]
        simp only [map_add, map_mul, map_pow]
      have hf_ev : polyZToLocU fCurve =
          ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * invU ^ 5
            + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * invU ^ 4
            + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * invU ^ 3
            + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * invU ^ 2
            + invU := by
        dsimp only [polyZToLocU, fCurve]
        simp only [coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
          RingHom.comp_apply]
        rfl
      rw [hF_map, hf_ev]
      have h1 : ι uX * invU = 1 := hmul_inv
      have h2 : (ι uX) ^ 2 * invU ^ 2 = 1 := by rw [← mul_pow, h1, one_pow]
      have h3 : (ι uX) ^ 3 * invU ^ 3 = 1 := by rw [← mul_pow, h1, one_pow]
      have h4 : (ι uX) ^ 4 * invU ^ 4 = 1 := by rw [← mul_pow, h1, one_pow]
      have h5 : (ι uX) ^ 5 * invU ^ 5 = 1 := by rw [← mul_pow, h1, one_pow]
      calc (ι uX) ^ 6 *
            (ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * invU ^ 5
              + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * invU ^ 4
              + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * invU ^ 3
              + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * invU ^ 2
              + invU)
          = ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * ι uX * ((ι uX) ^ 5 * invU ^ 5)
            + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * (ι uX) ^ 2 * ((ι uX) ^ 4 * invU ^ 4)
            + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * (ι uX) ^ 3 * ((ι uX) ^ 3 * invU ^ 3)
            + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * (ι uX) ^ 4 * ((ι uX) ^ 2 * invU ^ 2)
            + (ι uX) ^ 5 * (ι uX * invU) := by ring
        _ = ι uX ^ 5
            + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * ι uX ^ 4
            + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * ι uX ^ 3
            + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * ι uX ^ 2
            + ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * ι uX := by
            rw [h1, h2, h3, h4, h5]; ring
    have hRHS : (ι uX) ^ 6 * (ι CoordRing.genW * invU ^ 3) ^ 2 = ι (CoordRing.ofPoly FCurve) := by
      have h6 : (ι uX) ^ 6 * invU ^ 6 = 1 := by rw [← mul_pow, hmul_inv, one_pow]
      calc (ι uX) ^ 6 * (ι CoordRing.genW * invU ^ 3) ^ 2
          = ι (CoordRing.genW ^ 2) * ((ι uX) ^ 6 * invU ^ 6) := by rw [map_pow]; ring
        _ = ι (CoordRing.ofPoly FCurve) := by rw [CoordRing.genW_sq, h6, mul_one]
    rw [hLHS, hRHS]
  rcases (hunit.pow 6).exists_left_inv with ⟨k, hk⟩
  calc polyZToLocU fCurve = 1 * polyZToLocU fCurve := (one_mul _).symm
    _ = k * ((ι uX) ^ 6 * polyZToLocU fCurve) := by rw [← mul_assoc, hk]
    _ = k * ((ι uX) ^ 6 * (ι CoordRing.genW * invU ^ 3) ^ 2) := by rw [hpow6]
    _ = (k * (ι uX) ^ 6) * (ι CoordRing.genW * invU ^ 3) ^ 2 := by rw [mul_assoc]
    _ = (ι CoordRing.genW * invU ^ 3) ^ 2 := by rw [hk, one_mul]

lemma polyUToLocZ_FCurve :
    polyUToLocZ FCurve =
      (algebraMap (CoordRing fCurve) (Localization.Away zX) CoordRing.genW *
        (IsLocalization.Away.invSelf zX) ^ 3) ^ 2 := by
  set ι := algebraMap (CoordRing fCurve) (Localization.Away zX)
  set invZ : Localization.Away zX := IsLocalization.Away.invSelf zX
  have hmul_inv : ι zX * invZ = 1 := IsLocalization.Away.mul_invSelf zX
  have hunit : IsUnit (ι zX) := IsLocalization.Away.algebraMap_isUnit zX
  have hpow6 : (ι zX) ^ 6 * polyUToLocZ FCurve =
      (ι zX) ^ 6 * (ι CoordRing.genW * invZ ^ 3) ^ 2 := by
    have hLHS : (ι zX) ^ 6 * polyUToLocZ FCurve = ι (CoordRing.ofPoly fCurve) := by
      have hf_map : ι (CoordRing.ofPoly fCurve) =
          ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * ι zX ^ 5
            + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * ι zX ^ 4
            + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * ι zX ^ 3
            + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * ι zX ^ 2
            + ι zX := by
        have h1 : CoordRing.ofPoly (F := fCurve) fCurve =
            CoordRing.ofPoly (Polynomial.C (-16 : ℚ)) * zX ^ 5
              + CoordRing.ofPoly (Polynomial.C (48 : ℚ)) * zX ^ 4
              + CoordRing.ofPoly (Polynomial.C (-48 : ℚ)) * zX ^ 3
              + CoordRing.ofPoly (Polynomial.C (16 : ℚ)) * zX ^ 2
              + zX := by
          have hf_eq : fCurve =
              Polynomial.C (-16 : ℚ) * Polynomial.X ^ 5
                + Polynomial.C (48 : ℚ) * Polynomial.X ^ 4
                + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 3
                + Polynomial.C (16 : ℚ) * Polynomial.X ^ 2
                + Polynomial.X := rfl
          rw [congrArg (CoordRing.ofPoly (F := fCurve)) hf_eq]
          simp only [map_add, map_mul, map_pow]
        rw [h1]
        simp only [map_add, map_mul, map_pow]
      have hF_ev : polyUToLocZ FCurve =
          invZ ^ 5
            + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * invZ ^ 4
            + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * invZ ^ 3
            + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * invZ ^ 2
            + ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * invZ := by
        have hF : FCurve =
            Polynomial.X ^ 5
              + Polynomial.C (16 : ℚ) * Polynomial.X ^ 4
              + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 3
              + Polynomial.C (48 : ℚ) * Polynomial.X ^ 2
              + Polynomial.C (-16 : ℚ) * Polynomial.X := by
          simp only [FCurve, qU]; ring
        rw [hF]
        dsimp only [polyUToLocZ]
        simp only [coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
          RingHom.comp_apply]
        rfl
      rw [hf_map, hF_ev]
      have h1 : ι zX * invZ = 1 := hmul_inv
      have h2 : (ι zX) ^ 2 * invZ ^ 2 = 1 := by rw [← mul_pow, h1, one_pow]
      have h3 : (ι zX) ^ 3 * invZ ^ 3 = 1 := by rw [← mul_pow, h1, one_pow]
      have h4 : (ι zX) ^ 4 * invZ ^ 4 = 1 := by rw [← mul_pow, h1, one_pow]
      have h5 : (ι zX) ^ 5 * invZ ^ 5 = 1 := by rw [← mul_pow, h1, one_pow]
      calc (ι zX) ^ 6 *
            (invZ ^ 5
              + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * invZ ^ 4
              + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * invZ ^ 3
              + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * invZ ^ 2
              + ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * invZ)
          = ι zX * ((ι zX) ^ 5 * invZ ^ 5)
            + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * (ι zX) ^ 2 * ((ι zX) ^ 4 * invZ ^ 4)
            + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * (ι zX) ^ 3 * ((ι zX) ^ 3 * invZ ^ 3)
            + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * (ι zX) ^ 4 * ((ι zX) ^ 2 * invZ ^ 2)
            + ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * (ι zX) ^ 5 * (ι zX * invZ) := by ring
        _ = ι (CoordRing.ofPoly (Polynomial.C (-16 : ℚ))) * ι zX ^ 5
            + ι (CoordRing.ofPoly (Polynomial.C (48 : ℚ))) * ι zX ^ 4
            + ι (CoordRing.ofPoly (Polynomial.C (-48 : ℚ))) * ι zX ^ 3
            + ι (CoordRing.ofPoly (Polynomial.C (16 : ℚ))) * ι zX ^ 2
            + ι zX := by
            rw [h1, h2, h3, h4, h5]; ring
    have hRHS : (ι zX) ^ 6 * (ι CoordRing.genW * invZ ^ 3) ^ 2 = ι (CoordRing.ofPoly fCurve) := by
      have h6 : (ι zX) ^ 6 * invZ ^ 6 = 1 := by rw [← mul_pow, hmul_inv, one_pow]
      calc (ι zX) ^ 6 * (ι CoordRing.genW * invZ ^ 3) ^ 2
          = ι (CoordRing.genW ^ 2) * ((ι zX) ^ 6 * invZ ^ 6) := by rw [map_pow]; ring
        _ = ι (CoordRing.ofPoly fCurve) := by rw [CoordRing.genW_sq, h6, mul_one]
    rw [hLHS, hRHS]
  rcases (hunit.pow 6).exists_left_inv with ⟨k, hk⟩
  calc polyUToLocZ FCurve = 1 * polyUToLocZ FCurve := (one_mul _).symm
    _ = k * ((ι zX) ^ 6 * polyUToLocZ FCurve) := by rw [← mul_assoc, hk]
    _ = k * ((ι zX) ^ 6 * (ι CoordRing.genW * invZ ^ 3) ^ 2) := by rw [hpow6]
    _ = (k * (ι zX) ^ 6) * (ι CoordRing.genW * invZ ^ 3) ^ 2 := by rw [mul_assoc]
    _ = (ι CoordRing.genW * invZ ^ 3) ^ 2 := by rw [hk, one_mul]

/-- Ring homomorphism `CoordRing fCurve →+* Localization.Away uX` sending `z ↦ u⁻¹`, `y ↦ w u⁻³`. -/
noncomputable def ringZToLocU : CoordRing fCurve →+* Localization.Away uX where
  toFun x :=
    polyZToLocU x.re +
      polyZToLocU x.im *
        (algebraMap (CoordRing FCurve) (Localization.Away uX) CoordRing.genW *
          (IsLocalization.Away.invSelf uX) ^ 3)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [CoordRing.add_re, CoordRing.add_im, map_add]; ring
  map_mul' x y := by
    simp only [CoordRing.mul_re, CoordRing.mul_im, map_add, map_mul, polyZToLocU_fCurve]
    ring

/-- Ring homomorphism `CoordRing FCurve →+* Localization.Away zX` sending `u ↦ z⁻¹`, `w ↦ y z⁻³`. -/
noncomputable def ringUToLocZ : CoordRing FCurve →+* Localization.Away zX where
  toFun x :=
    polyUToLocZ x.re +
      polyUToLocZ x.im *
        (algebraMap (CoordRing fCurve) (Localization.Away zX) CoordRing.genW *
          (IsLocalization.Away.invSelf zX) ^ 3)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [CoordRing.add_re, CoordRing.add_im, map_add]; ring
  map_mul' x y := by
    simp only [CoordRing.mul_re, CoordRing.mul_im, map_add, map_mul, polyUToLocZ_FCurve]
    ring

lemma ringZToLocU_apply (x : CoordRing fCurve) :
    ringZToLocU x =
      polyZToLocU x.re +
        polyZToLocU x.im *
          (algebraMap (CoordRing FCurve) (Localization.Away uX) CoordRing.genW *
            (IsLocalization.Away.invSelf uX) ^ 3) := rfl

lemma ringUToLocZ_apply (x : CoordRing FCurve) :
    ringUToLocZ x =
      polyUToLocZ x.re +
        polyUToLocZ x.im *
          (algebraMap (CoordRing fCurve) (Localization.Away zX) CoordRing.genW *
            (IsLocalization.Away.invSelf zX) ^ 3) := rfl

lemma isUnit_ringZToLocU_zX : IsUnit (ringZToLocU zX) := by
  have h : ringZToLocU zX = IsLocalization.Away.invSelf uX := by
    simp [ringZToLocU_apply, polyZToLocU]
  rw [h]
  exact isUnit_iff_exists_inv.mpr ⟨algebraMap (CoordRing FCurve) (Localization.Away uX) uX,
    by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf uX⟩

lemma isUnit_ringUToLocZ_uX : IsUnit (ringUToLocZ uX) := by
  have h : ringUToLocZ uX = IsLocalization.Away.invSelf zX := by
    simp [ringUToLocZ_apply, polyUToLocZ]
  rw [h]
  exact isUnit_iff_exists_inv.mpr ⟨algebraMap (CoordRing fCurve) (Localization.Away zX) zX,
    by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf zX⟩

/-- Explicit ring isomorphism `Localization.Away zX ≃+* Localization.Away uX`. -/
noncomputable def locAwayFZEquivFU : Localization.Away zX ≃+* Localization.Away uX := by
  let Φ : Localization.Away zX →+* Localization.Away uX :=
    IsLocalization.Away.lift zX isUnit_ringZToLocU_zX
  let Ψ : Localization.Away uX →+* Localization.Away zX :=
    IsLocalization.Away.lift uX isUnit_ringUToLocZ_uX
  have hΦ_alg : ∀ x : CoordRing fCurve,
      Φ (algebraMap (CoordRing fCurve) (Localization.Away zX) x) = ringZToLocU x := fun x =>
    IsLocalization.Away.lift_eq zX isUnit_ringZToLocU_zX x
  have hΨ_alg : ∀ x : CoordRing FCurve,
      Ψ (algebraMap (CoordRing FCurve) (Localization.Away uX) x) = ringUToLocZ x := fun x =>
    IsLocalization.Away.lift_eq uX isUnit_ringUToLocZ_uX x
  have hmulU : IsLocalization.Away.invSelf uX *
      algebraMap (CoordRing FCurve) (Localization.Away uX) uX = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf uX
  have hmulZ : IsLocalization.Away.invSelf zX *
      algebraMap (CoordRing fCurve) (Localization.Away zX) zX = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf zX
  have hΨ_invU : Ψ (IsLocalization.Away.invSelf uX) =
      algebraMap (CoordRing fCurve) (Localization.Away zX) zX := by
    have hmul : Ψ (IsLocalization.Away.invSelf uX) *
        IsLocalization.Away.invSelf zX = 1 := by
      have h1 : Ψ (IsLocalization.Away.invSelf uX *
          algebraMap (CoordRing FCurve) (Localization.Away uX) uX) = 1 := by
        rw [hmulU, map_one]
      rw [map_mul, hΨ_alg] at h1
      simpa [ringUToLocZ_apply, polyUToLocZ] using h1
    calc Ψ (IsLocalization.Away.invSelf uX)
        = Ψ (IsLocalization.Away.invSelf uX) *
            (IsLocalization.Away.invSelf zX *
              algebraMap (CoordRing fCurve) (Localization.Away zX) zX) := by
            rw [hmulZ, mul_one]
      _ = (Ψ (IsLocalization.Away.invSelf uX) * IsLocalization.Away.invSelf zX) *
            algebraMap (CoordRing fCurve) (Localization.Away zX) zX := by ring
      _ = algebraMap (CoordRing fCurve) (Localization.Away zX) zX := by rw [hmul, one_mul]
  have hΦ_invZ : Φ (IsLocalization.Away.invSelf zX) =
      algebraMap (CoordRing FCurve) (Localization.Away uX) uX := by
    have hmul : Φ (IsLocalization.Away.invSelf zX) *
        IsLocalization.Away.invSelf uX = 1 := by
      have h1 : Φ (IsLocalization.Away.invSelf zX *
          algebraMap (CoordRing fCurve) (Localization.Away zX) zX) = 1 := by
        rw [hmulZ, map_one]
      rw [map_mul, hΦ_alg] at h1
      simpa [ringZToLocU_apply, polyZToLocU] using h1
    calc Φ (IsLocalization.Away.invSelf zX)
        = Φ (IsLocalization.Away.invSelf zX) *
            (IsLocalization.Away.invSelf uX *
              algebraMap (CoordRing FCurve) (Localization.Away uX) uX) := by
            rw [hmulU, mul_one]
      _ = (Φ (IsLocalization.Away.invSelf zX) * IsLocalization.Away.invSelf uX) *
            algebraMap (CoordRing FCurve) (Localization.Away uX) uX := by ring
      _ = algebraMap (CoordRing FCurve) (Localization.Away uX) uX := by rw [hmul, one_mul]
  have hΨ_polyZ : ∀ p : Polynomial ℚ,
      Ψ (polyZToLocU p) = algebraMap (CoordRing fCurve) (Localization.Away zX) (CoordRing.ofPoly p) := by
    intro p
    have hcomp : Ψ.comp polyZToLocU =
        (algebraMap (CoordRing fCurve) (Localization.Away zX)).comp CoordRing.ofPoly := by
      apply Polynomial.ringHom_ext
      · intro q
        simp only [RingHom.comp_apply, polyZToLocU, coe_eval₂RingHom, eval₂_C]
        rw [hΨ_alg]
        simp [ringUToLocZ_apply, polyUToLocZ]
      · simp only [RingHom.comp_apply, polyZToLocU, coe_eval₂RingHom, eval₂_X]
        exact hΨ_invU
    exact congrArg (fun f : Polynomial ℚ →+* Localization.Away zX => f p) hcomp
  have hΦ_polyU : ∀ p : Polynomial ℚ,
      Φ (polyUToLocZ p) = algebraMap (CoordRing FCurve) (Localization.Away uX) (CoordRing.ofPoly p) := by
    intro p
    have hcomp : Φ.comp polyUToLocZ =
        (algebraMap (CoordRing FCurve) (Localization.Away uX)).comp CoordRing.ofPoly := by
      apply Polynomial.ringHom_ext
      · intro q
        simp only [RingHom.comp_apply, polyUToLocZ, coe_eval₂RingHom, eval₂_C]
        rw [hΦ_alg]
        simp [ringZToLocU_apply, polyZToLocU]
      · simp only [RingHom.comp_apply, polyUToLocZ, coe_eval₂RingHom, eval₂_X]
        exact hΦ_invZ
    exact congrArg (fun f : Polynomial ℚ →+* Localization.Away uX => f p) hcomp
  have hleft : Ψ.comp Φ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers zX)
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, hΦ_alg, ringZToLocU_apply, map_add, map_mul,
      map_pow, hΨ_polyZ, hΨ_alg, hΨ_invU]
    have hgw : ringUToLocZ CoordRing.genW =
        algebraMap (CoordRing fCurve) (Localization.Away zX) CoordRing.genW *
          (IsLocalization.Away.invSelf zX) ^ 3 := by
      simp [ringUToLocZ_apply, CoordRing.genW]
    rw [hgw]
    have hcancel : (IsLocalization.Away.invSelf zX) ^ 3 *
        (algebraMap (CoordRing fCurve) (Localization.Away zX) zX) ^ 3 = 1 := by
      rw [← mul_pow, hmulZ, one_pow]
    have hx_split : x = CoordRing.ofPoly x.re + CoordRing.ofPoly x.im * CoordRing.genW := by
      apply CoordRing.ext <;> simp [CoordRing.genW]
    calc algebraMap (CoordRing fCurve) (Localization.Away zX) (CoordRing.ofPoly x.re) +
          algebraMap (CoordRing fCurve) (Localization.Away zX) (CoordRing.ofPoly x.im) *
            (algebraMap (CoordRing fCurve) (Localization.Away zX) CoordRing.genW *
              (IsLocalization.Away.invSelf zX) ^ 3 *
              algebraMap (CoordRing fCurve) (Localization.Away zX) zX ^ 3)
        = algebraMap (CoordRing fCurve) (Localization.Away zX) (CoordRing.ofPoly x.re) +
          algebraMap (CoordRing fCurve) (Localization.Away zX) (CoordRing.ofPoly x.im) *
            (algebraMap (CoordRing fCurve) (Localization.Away zX) CoordRing.genW *
              ((IsLocalization.Away.invSelf zX) ^ 3 *
                algebraMap (CoordRing fCurve) (Localization.Away zX) zX ^ 3)) := by ring
      _ = algebraMap (CoordRing fCurve) (Localization.Away zX)
            (CoordRing.ofPoly x.re + CoordRing.ofPoly x.im * CoordRing.genW) := by
          rw [hcancel, mul_one, ← map_mul, ← map_add]
      _ = algebraMap (CoordRing fCurve) (Localization.Away zX) x := by rw [← hx_split]
  have hright : Φ.comp Ψ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers uX)
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, hΨ_alg, ringUToLocZ_apply, map_add, map_mul,
      map_pow, hΦ_polyU, hΦ_alg, hΦ_invZ]
    have hgw : ringZToLocU CoordRing.genW =
        algebraMap (CoordRing FCurve) (Localization.Away uX) CoordRing.genW *
          (IsLocalization.Away.invSelf uX) ^ 3 := by
      simp [ringZToLocU_apply, CoordRing.genW]
    rw [hgw]
    have hcancel : (IsLocalization.Away.invSelf uX) ^ 3 *
        (algebraMap (CoordRing FCurve) (Localization.Away uX) uX) ^ 3 = 1 := by
      rw [← mul_pow, hmulU, one_pow]
    have hx_split : x = CoordRing.ofPoly x.re + CoordRing.ofPoly x.im * CoordRing.genW := by
      apply CoordRing.ext <;> simp [CoordRing.genW]
    calc algebraMap (CoordRing FCurve) (Localization.Away uX) (CoordRing.ofPoly x.re) +
          algebraMap (CoordRing FCurve) (Localization.Away uX) (CoordRing.ofPoly x.im) *
            (algebraMap (CoordRing FCurve) (Localization.Away uX) CoordRing.genW *
              (IsLocalization.Away.invSelf uX) ^ 3 *
              algebraMap (CoordRing FCurve) (Localization.Away uX) uX ^ 3)
        = algebraMap (CoordRing FCurve) (Localization.Away uX) (CoordRing.ofPoly x.re) +
          algebraMap (CoordRing FCurve) (Localization.Away uX) (CoordRing.ofPoly x.im) *
            (algebraMap (CoordRing FCurve) (Localization.Away uX) CoordRing.genW *
              ((IsLocalization.Away.invSelf uX) ^ 3 *
                algebraMap (CoordRing FCurve) (Localization.Away uX) uX ^ 3)) := by ring
      _ = algebraMap (CoordRing FCurve) (Localization.Away uX)
            (CoordRing.ofPoly x.re + CoordRing.ofPoly x.im * CoordRing.genW) := by
          rw [hcancel, mul_one, ← map_mul, ← map_add]
      _ = algebraMap (CoordRing FCurve) (Localization.Away uX) x := by rw [← hx_split]
  exact
    { toFun := Φ
      invFun := Ψ
      left_inv := fun s => RingHom.congr_fun hleft s
      right_inv := fun s => RingHom.congr_fun hright s
      map_mul' := Φ.map_mul'
      map_add' := Φ.map_add' }

/-- The ramified prime ideal `P_z = ⟨z, y⟩` above `z = 0` in `CoordRing fCurve`. -/
noncomputable def P_z_ideal : Ideal (CoordRing fCurve) :=
  pairIdeal (F := fCurve) Polynomial.X 0

lemma P_z_dvd_fCurve : Polynomial.X ∣ fCurve - (0 : Polynomial ℚ) ^ 2 := by
  rw [zero_pow two_ne_zero, sub_zero, X_dvd_iff_eval_zero, eval_fCurve]
  unfold fEval; norm_num

lemma P_z_ideal_sq : P_z_ideal ^ 2 = Ideal.span {zX} := by
  rw [sq, P_z_ideal]
  have h0 : -(0 : Polynomial ℚ) = 0 := neg_zero
  conv_lhs => rhs; rw [← h0]
  exact pairIdeal_mul_conj squarefree_fCurve P_z_dvd_fCurve

lemma P_z_ideal_isMaximal : P_z_ideal.IsMaximal := by
  let ev0 : CoordRing fCurve →+* ℚ :=
    { toFun := fun x => x.re.eval 0
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y => by simp
      map_mul' := fun x y => by
        simp only [CoordRing.mul_re, eval_add, eval_mul, eval_fCurve]
        have hf0 : fEval 0 = 0 := by unfold fEval; norm_num
        rw [hf0]; ring }
  have hsurj : Function.Surjective ev0 := fun q => ⟨CoordRing.ofPoly (Polynomial.C q), by simp [ev0]⟩
  have hker : RingHom.ker ev0 = P_z_ideal := by
    ext x
    rw [RingHom.mem_ker, P_z_ideal, mem_pairIdeal_iff P_z_dvd_fCurve]
    simp only [ev0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_zero, add_zero,
      X_dvd_iff_eval_zero]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective ev0 hsurj

lemma eq_P_z_pow_of_dvd_P_z_pow :
    ∀ k : ℕ, ∀ D : Ideal (CoordRing fCurve), D ∣ P_z_ideal ^ k → ∃ j : ℕ, D = P_z_ideal ^ j := by
  intro k
  induction k with
  | zero =>
    intro D hD
    rw [pow_zero, Ideal.one_eq_top] at hD
    have hDtop : D = ⊤ := eq_top_iff.mpr (Ideal.le_of_dvd hD)
    exact ⟨0, by rw [pow_zero, Ideal.one_eq_top, hDtop]⟩
  | succ k ih =>
    intro D hD
    by_cases hDtop : D = ⊤
    · exact ⟨0, by rw [pow_zero, Ideal.one_eq_top, hDtop]⟩
    · obtain ⟨Q, hQmax, hDQ⟩ := Ideal.exists_le_maximal D hDtop
      have hPQ : P_z_ideal ≤ Q := by
        have hpow_le : P_z_ideal ^ (k + 1) ≤ Q := le_trans (Ideal.le_of_dvd hD) hDQ
        exact hQmax.isPrime.le_of_pow_le hpow_le
      have hQeq : P_z_ideal = Q := P_z_ideal_isMaximal.eq_of_le hQmax.ne_top hPQ
      have hDP : D ≤ P_z_ideal := hQeq ▸ hDQ
      obtain ⟨D', hD'⟩ := Ideal.dvd_iff_le.mpr hDP
      have hPz_ne : P_z_ideal ≠ ⊥ := pairIdeal_ne_bot X_ne_zero
      have hD'_dvd : D' ∣ P_z_ideal ^ k := by
        rcases hD with ⟨E, hE⟩
        refine ⟨E, ?_⟩
        apply mul_left_cancel₀ hPz_ne
        calc P_z_ideal * P_z_ideal ^ k = P_z_ideal ^ (k + 1) := by rw [pow_succ']
          _ = D * E := hE
          _ = P_z_ideal * (D' * E) := by rw [hD', mul_assoc]
      obtain ⟨j, hj⟩ := ih D' hD'_dvd
      exact ⟨j + 1, by rw [hD', hj, pow_succ']⟩

lemma exists_zX_pow_mul_le_of_map_le {K₁ K₂ : Ideal (CoordRing fCurve)}
    (hle : Ideal.map (algebraMap (CoordRing fCurve) (Localization.Away zX)) K₁ ≤
      Ideal.map (algebraMap (CoordRing fCurve) (Localization.Away zX)) K₂) :
    ∃ N : ℕ, Ideal.span {zX ^ N} * K₁ ≤ K₂ := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian K₁
  have hmem_each : ∀ a : CoordRing fCurve, a ∈ s → ∃ k : ℕ, zX ^ k * a ∈ K₂ := by
    intro a ha
    have haK₁ : a ∈ K₁ := by rw [← hs]; exact Ideal.subset_span ha
    have hmap : algebraMap (CoordRing fCurve) (Localization.Away zX) a ∈
        Ideal.map (algebraMap (CoordRing fCurve) (Localization.Away zX)) K₂ :=
      hle (Ideal.mem_map_of_mem _ haK₁)
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers zX)
      (Localization.Away zX)] at hmap
    rcases hmap with ⟨m, ⟨k, rfl⟩, hmem⟩
    exact ⟨k, hmem⟩
  let f : CoordRing fCurve → ℕ := fun a =>
    if h : a ∈ s then Classical.choose (hmem_each a h) else 0
  let N : ℕ := s.sup f
  refine ⟨N, ?_⟩
  rw [← hs, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨x, hx, a, ha, rfl⟩
  dsimp only
  rw [Set.mem_singleton_iff.mp hx]
  have ha' : a ∈ s := ha
  have hka : zX ^ f a * a ∈ K₂ := by
    have hfeq : f a = Classical.choose (hmem_each a ha') := by
      simp [f, ha']
    rw [hfeq]
    exact Classical.choose_spec (hmem_each a ha')
  have hleN : f a ≤ N := Finset.le_sup (f := f) ha'
  have hsplit : zX ^ N * a = zX ^ (N - f a) * (zX ^ f a * a) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hleN]
  rw [hsplit]
  exact Ideal.mul_mem_left K₂ _ hka

lemma idealEquiv_sq_of_map_locAway_eq {K₁ K₂ : Ideal (CoordRing fCurve)}
    (hK₁ : K₁ ≠ ⊥) (hK₂ : K₂ ≠ ⊥)
    (heq : Ideal.map (algebraMap (CoordRing fCurve) (Localization.Away zX)) K₁ =
      Ideal.map (algebraMap (CoordRing fCurve) (Localization.Away zX)) K₂) :
    IdealEquiv (K₁ ^ 2) (K₂ ^ 2) := by
  obtain ⟨N, hN⟩ := exists_zX_pow_mul_le_of_map_le (le_of_eq heq)
  obtain ⟨M, hM⟩ := exists_zX_pow_mul_le_of_map_le (le_of_eq heq.symm)
  obtain ⟨D, hD⟩ := Ideal.dvd_iff_le.mpr hN
  obtain ⟨E, hE⟩ := Ideal.dvd_iff_le.mpr hM
  have hmul_ne : K₁ * K₂ ≠ ⊥ := mul_ne_zero hK₁ hK₂
  have hDE : D * E = P_z_ideal ^ (2 * (N + M)) := by
    apply mul_left_cancel₀ hmul_ne
    calc (K₁ * K₂) * (D * E)
        = (K₂ * D) * (K₁ * E) := by ring
      _ = (Ideal.span {zX ^ N} * K₁) * (Ideal.span {zX ^ M} * K₂) := by rw [← hD, ← hE]
      _ = (K₁ * K₂) * (Ideal.span {zX ^ N} * Ideal.span {zX ^ M}) := by ring
      _ = (K₁ * K₂) * Ideal.span {zX ^ (N + M)} := by
          rw [Ideal.span_singleton_mul_span_singleton, ← pow_add]
      _ = (K₁ * K₂) * (Ideal.span {zX}) ^ (N + M) := by rw [Ideal.span_singleton_pow]
      _ = (K₁ * K₂) * P_z_ideal ^ (2 * (N + M)) := by rw [← P_z_ideal_sq, pow_mul]
  obtain ⟨j, hj⟩ := eq_P_z_pow_of_dvd_P_z_pow (2 * (N + M)) D ⟨E, hDE.symm⟩
  refine ⟨zX ^ (2 * N), zX ^ j, pow_ne_zero _ zX_ne_zero, pow_ne_zero _ zX_ne_zero, ?_⟩
  calc Ideal.span {zX ^ (2 * N)} * K₁ ^ 2
      = (Ideal.span {zX ^ N} * K₁) ^ 2 := by
          rw [mul_pow, Ideal.span_singleton_pow, ← pow_mul, mul_comm N 2]
    _ = (K₂ * P_z_ideal ^ j) ^ 2 := by rw [hD, hj]
    _ = (P_z_ideal ^ 2) ^ j * K₂ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, mul_comm]
    _ = Ideal.span {zX ^ j} * K₂ ^ 2 := by rw [P_z_ideal_sq, Ideal.span_singleton_pow]

lemma A_z_ideal_ne_bot : A_z_ideal ≠ ⊥ := by
  change pairIdeal (F := fCurve) (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) (Polynomial.C (1 : ℚ)) ≠ ⊥
  exact pairIdeal_ne_bot (monic_X_sub_C (1 / 2 : ℚ)).ne_zero

lemma comap_locAway_ne_bot_u {K : Ideal (Localization.Away uX)} (hK : K ≠ ⊥) :
    Ideal.comap (algebraMap (CoordRing FCurve) (Localization.Away uX)) K ≠ ⊥ := by
  have hne : ∃ s ∈ K, s ≠ 0 := by
    by_contra h
    push Not at h
    apply hK
    rw [eq_bot_iff]
    intro s hs
    rw [Ideal.mem_bot]
    exact h s hs
  obtain ⟨s, hsK, hs0⟩ := hne
  obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj uX s
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    have hu : IsUnit (algebraMap (CoordRing FCurve) (Localization.Away uX) uX ^ k) :=
      IsLocalization.Away.algebraMap_pow_isUnit uX k
    rcases hu.exists_right_inv with ⟨inv, hinv⟩
    apply hs0
    calc s = s * 1 := (mul_one s).symm
      _ = s * (algebraMap (CoordRing FCurve) (Localization.Away uX) uX ^ k * inv) := by rw [hinv]
      _ = (s * algebraMap (CoordRing FCurve) (Localization.Away uX) uX ^ k) * inv := by rw [mul_assoc]
      _ = 0 := by rw [hx, zero_mul]
  have hx_mem : x ∈ Ideal.comap (algebraMap (CoordRing FCurve) (Localization.Away uX)) K := by
    rw [Ideal.mem_comap, ← hx]
    exact Ideal.mul_mem_right _ K hsK
  intro hbot
  rw [hbot, Ideal.mem_bot] at hx_mem
  exact hx0 hx_mem

lemma classGroup_zpow_rel_to_idealEquiv {F : Polynomial ℚ} [IsDedekindDomain (CoordRing F)]
    {I J : Ideal (CoordRing F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0)
    (hrel : ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ ^ m *
      ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩ ^ n = 1) :
    ∃ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) ∧
      (IdealEquiv (I ^ a) (J ^ b) ∨ IdealEquiv (I ^ a * J ^ b) ⊤) := by
  set x := ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  set y := ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩
  have h1 : ∀ a b : ℕ, x ^ a * y ^ b = 1 → IdealEquiv (I ^ a * J ^ b) ⊤ := by
    intro a b hab
    have hne : I ^ a * J ^ b ≠ ⊥ := mul_ne_zero (pow_ne_zero a hI) (pow_ne_zero b hJ)
    have htop : (⊤ : Ideal (CoordRing F)) ≠ ⊥ := top_ne_bot
    rw [idealEquiv_iff_classGroup_eq hne htop]
    have hmk : ClassGroup.mk0 ⟨I ^ a * J ^ b, mem_nonZeroDivisors_of_ne_zero hne⟩ = x ^ a * y ^ b := by
      rw [← map_pow, ← map_pow, ← map_mul]
      rfl
    have hmk1 : ClassGroup.mk0 ⟨(⊤ : Ideal (CoordRing F)), mem_nonZeroDivisors_of_ne_zero htop⟩ = 1 := by
      have h1' : (⟨(⊤ : Ideal (CoordRing F)), mem_nonZeroDivisors_of_ne_zero htop⟩ :
          (Ideal (CoordRing F))⁰) = 1 := Subtype.ext Ideal.one_eq_top.symm
      rw [h1', map_one]
    rw [hmk, hmk1, hab]
  have h2 : ∀ a b : ℕ, x ^ a = y ^ b → IdealEquiv (I ^ a) (J ^ b) := by
    intro a b hab
    have hIa : I ^ a ≠ ⊥ := pow_ne_zero a hI
    have hJb : J ^ b ≠ ⊥ := pow_ne_zero b hJ
    rw [idealEquiv_iff_classGroup_eq hIa hJb]
    have hmka : ClassGroup.mk0 ⟨I ^ a, mem_nonZeroDivisors_of_ne_zero hIa⟩ = x ^ a := by
      rw [← map_pow]; rfl
    have hmkb : ClassGroup.mk0 ⟨J ^ b, mem_nonZeroDivisors_of_ne_zero hJb⟩ = y ^ b := by
      rw [← map_pow]; rfl
    rw [hmka, hmkb, hab]
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      refine ⟨a, b, ?_, Or.inr (h1 a b (by simpa using hrel))⟩
      rcases hmn with hm | hn
      · exact Or.inl (fun h => hm (by simp [h]))
      · exact Or.inr (fun h => hn (by simp [h]))
    | negSucc b =>
      refine ⟨a, b + 1, Or.inr (by omega), Or.inl (h2 a (b + 1) ?_)⟩
      have h' : x ^ a * (y ^ (b + 1))⁻¹ = 1 := by simpa [zpow_negSucc] using hrel
      exact mul_inv_eq_one.mp h'
  | negSucc a =>
    cases n with
    | ofNat b =>
      refine ⟨a + 1, b, Or.inl (by omega), Or.inl (h2 (a + 1) b ?_)⟩
      have h' : (x ^ (a + 1))⁻¹ * y ^ b = 1 := by simpa [zpow_negSucc] using hrel
      exact inv_mul_eq_one.mp h'
    | negSucc b =>
      refine ⟨a + 1, b + 1, Or.inl (by omega), Or.inr (h1 (a + 1) (b + 1) ?_)⟩
      have h' : (x ^ (a + 1))⁻¹ * (y ^ (b + 1))⁻¹ = 1 := by simpa [zpow_negSucc] using hrel
      have h'' : (x ^ (a + 1) * y ^ (b + 1))⁻¹ = 1 := by rw [mul_inv_rev, mul_comm]; exact h'
      exact inv_eq_one.mp h''

/-- Rank transfer: if any two elements of `ClassGroup (CoordRing FCurve)` are `ℤ`-dependent
    and `A_z_ideal` has infinite order in `ClassGroup (CoordRing fCurve)`, then `RankLeOneOnFZ`. -/
theorem rankLeOneOnFZ_of_rank_Fu
    (hdep : ∀ x y : ClassGroup (CoordRing FCurve),
      ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n = 1)
    (hA_inf : ∀ k : ℕ, 0 < k → ¬ IdealEquiv (A_z_ideal ^ k) ⊤) :
    RankLeOneOnFZ := by
  set ι_z := algebraMap (CoordRing fCurve) (Localization.Away zX)
  set ι_u := algebraMap (CoordRing FCurve) (Localization.Away uX)
  have hι_z_inj : Function.Injective ι_z := by
    refine IsLocalization.injective (M := Submonoid.powers zX) (Localization.Away zX) ?_
    intro x hx; rcases hx with ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k zX_ne_zero)
  have hι_u_inj : Function.Injective ι_u := by
    refine IsLocalization.injective (M := Submonoid.powers uX) (Localization.Away uX) ?_
    intro x hx; rcases hx with ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k uX_ne_zero)
  have hmap_comap_u : ∀ J : Ideal (Localization.Away uX), Ideal.map ι_u (Ideal.comap ι_u J) = J :=
    fun J => IsLocalization.map_under (Submonoid.powers uX) (Localization.Away uX) J
  intro I hI
  let map_zu := locAwayFZEquivFU.toRingHom.comp ι_z
  have hmap_ne : ∀ K : Ideal (CoordRing fCurve), K ≠ ⊥ → Ideal.map map_zu K ≠ ⊥ := by
    intro K hK hbot
    apply hK
    rw [eq_bot_iff]
    intro x hx
    have hmx : map_zu x ∈ Ideal.map map_zu K := Ideal.mem_map_of_mem _ hx
    rw [hbot, Ideal.mem_bot] at hmx
    have hzx : ι_z x = 0 := by
      have h1 : locAwayFZEquivFU (ι_z x) = 0 := hmx
      calc ι_z x = locAwayFZEquivFU.symm (locAwayFZEquivFU (ι_z x)) :=
            (locAwayFZEquivFU.symm_apply_apply _).symm
        _ = 0 := by rw [h1, map_zero]
    rw [Ideal.mem_bot]
    exact hι_z_inj (by rw [hzx, map_zero])
  let I_u : Ideal (CoordRing FCurve) := Ideal.comap ι_u (Ideal.map map_zu I)
  let A_u : Ideal (CoordRing FCurve) := Ideal.comap ι_u (Ideal.map map_zu A_z_ideal)
  have hIu_ne : I_u ≠ ⊥ := comap_locAway_ne_bot_u (hmap_ne I hI)
  have hAu_ne : A_u ≠ ⊥ := comap_locAway_ne_bot_u (hmap_ne A_z_ideal A_z_ideal_ne_bot)
  obtain ⟨m, n, hmn, hrel⟩ := hdep
    (ClassGroup.mk0 ⟨I_u, mem_nonZeroDivisors_of_ne_zero hIu_ne⟩)
    (ClassGroup.mk0 ⟨A_u, mem_nonZeroDivisors_of_ne_zero hAu_ne⟩)
  obtain ⟨a, b, hab_ne, hbranch⟩ := classGroup_zpow_rel_to_idealEquiv hIu_ne hAu_ne hmn hrel
  have comap_pow : ∀ (K : Ideal (CoordRing fCurve)) (k : ℕ),
      Ideal.map ι_u (Ideal.comap ι_u (Ideal.map map_zu K) ^ k) = Ideal.map map_zu (K ^ k) := by
    intro K k
    rw [Ideal.map_pow, hmap_comap_u, Ideal.map_pow]
  have comap_mul_pow : ∀ (K₁ K₂ : Ideal (CoordRing fCurve)) (k₁ k₂ : ℕ),
      Ideal.map ι_u (Ideal.comap ι_u (Ideal.map map_zu K₁) ^ k₁ *
        Ideal.comap ι_u (Ideal.map map_zu K₂) ^ k₂) =
      Ideal.map map_zu (K₁ ^ k₁ * K₂ ^ k₂) := by
    intro K₁ K₂ k₁ k₂
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, hmap_comap_u, hmap_comap_u,
      Ideal.map_mul, Ideal.map_pow, Ideal.map_pow]
  have equiv_of_map_u_eq :
      ∀ {K₁ K₂ : Ideal (CoordRing fCurve)}, K₁ ≠ ⊥ → K₂ ≠ ⊥ →
        (∃ r₁ r₂ : CoordRing FCurve, r₁ ≠ 0 ∧ r₂ ≠ 0 ∧
          Ideal.span {ι_u r₁} * Ideal.map map_zu K₁ =
            Ideal.span {ι_u r₂} * Ideal.map map_zu K₂) →
        IdealEquiv (K₁ ^ 2) (K₂ ^ 2) := by
    intro K₁ K₂ hK₁ hK₂ ⟨r₁, r₂, hr₁, hr₂, heq_u⟩
    have hmap_z := congrArg (Ideal.map locAwayFZEquivFU.symm.toRingHom) heq_u
    simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_map] at hmap_z
    have hcomp1 : locAwayFZEquivFU.symm.toRingHom.comp map_zu = ι_z := by
      ext x; simp [map_zu]
    rw [hcomp1] at hmap_z
    set s₁ : Localization.Away zX := locAwayFZEquivFU.symm (ι_u r₁)
    set s₂ : Localization.Away zX := locAwayFZEquivFU.symm (ι_u r₂)
    have hmap_z' : Ideal.span {s₁} * Ideal.map ι_z K₁ = Ideal.span {s₂} * Ideal.map ι_z K₂ := hmap_z
    have hs₁_ne : s₁ ≠ 0 := by
      intro h0
      have h1 : ι_u r₁ = 0 := by
        calc ι_u r₁ = locAwayFZEquivFU s₁ := (locAwayFZEquivFU.apply_symm_apply _).symm
          _ = 0 := by rw [h0, map_zero]
      exact hr₁ (hι_u_inj (by rw [h1, map_zero]))
    have hs₂_ne : s₂ ≠ 0 := by
      intro h0
      have h1 : ι_u r₂ = 0 := by
        calc ι_u r₂ = locAwayFZEquivFU s₂ := (locAwayFZEquivFU.apply_symm_apply _).symm
          _ = 0 := by rw [h0, map_zero]
      exact hr₂ (hι_u_inj (by rw [h1, map_zero]))
    obtain ⟨k₁, t₁, ht₁⟩ := IsLocalization.Away.surj zX s₁
    obtain ⟨k₂, t₂, ht₂⟩ := IsLocalization.Away.surj zX s₂
    have ht₁_ne : t₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ht₁
      rcases (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away zX) zX k₁).exists_right_inv with ⟨inv, hinv⟩
      apply hs₁_ne
      calc s₁ = s₁ * 1 := (mul_one s₁).symm
        _ = s₁ * (ι_z zX ^ k₁ * inv) := by rw [hinv]
        _ = (s₁ * ι_z zX ^ k₁) * inv := by rw [mul_assoc]
        _ = 0 := by rw [ht₁, zero_mul]
    have ht₂_ne : t₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ht₂
      rcases (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away zX) zX k₂).exists_right_inv with ⟨inv, hinv⟩
      apply hs₂_ne
      calc s₂ = s₂ * 1 := (mul_one s₂).symm
        _ = s₂ * (ι_z zX ^ k₂ * inv) := by rw [hinv]
        _ = (s₂ * ι_z zX ^ k₂) * inv := by rw [mul_assoc]
        _ = 0 := by rw [ht₂, zero_mul]
    have hspan_s₁ : Ideal.span {s₁} = Ideal.span {ι_z t₁} := by
      have hu : IsUnit (ι_z zX ^ k₁) :=
        IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away zX) zX k₁
      rcases hu.exists_right_inv with ⟨inv, hinv⟩
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        refine ⟨inv, ?_⟩
        calc s₁ = s₁ * 1 := (mul_one s₁).symm
          _ = s₁ * (ι_z zX ^ k₁ * inv) := by rw [hinv]
          _ = (s₁ * ι_z zX ^ k₁) * inv := by rw [mul_assoc]
          _ = ι_z t₁ * inv := by rw [ht₁]
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨ι_z zX ^ k₁, ht₁.symm⟩
    have hspan_s₂ : Ideal.span {s₂} = Ideal.span {ι_z t₂} := by
      have hu : IsUnit (ι_z zX ^ k₂) :=
        IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away zX) zX k₂
      rcases hu.exists_right_inv with ⟨inv, hinv⟩
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        refine ⟨inv, ?_⟩
        calc s₂ = s₂ * 1 := (mul_one s₂).symm
          _ = s₂ * (ι_z zX ^ k₂ * inv) := by rw [hinv]
          _ = (s₂ * ι_z zX ^ k₂) * inv := by rw [mul_assoc]
          _ = ι_z t₂ * inv := by rw [ht₂]
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨ι_z zX ^ k₂, ht₂.symm⟩
    rw [hspan_s₁, hspan_s₂] at hmap_z'
    have heq_map : Ideal.map ι_z (Ideal.span {t₁} * K₁) = Ideal.map ι_z (Ideal.span {t₂} * K₂) := by
      simpa [Ideal.map_mul, Ideal.map_span, Set.image_singleton] using hmap_z'
    have hsq_eq : IdealEquiv ((Ideal.span {t₁} * K₁) ^ 2) ((Ideal.span {t₂} * K₂) ^ 2) :=
      idealEquiv_sq_of_map_locAway_eq
        (mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp ht₁_ne) hK₁)
        (mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp ht₂_ne) hK₂)
        heq_map
    have h1 : IdealEquiv (K₁ ^ 2) ((Ideal.span {t₁} * K₁) ^ 2) := by
      rw [mul_pow, Ideal.span_singleton_pow]
      exact (IdealEquiv.span_mul_left (pow_ne_zero 2 ht₁_ne) (K₁ ^ 2)).symm
    have h2 : IdealEquiv ((Ideal.span {t₂} * K₂) ^ 2) (K₂ ^ 2) := by
      rw [mul_pow, Ideal.span_singleton_pow]
      exact IdealEquiv.span_mul_left (pow_ne_zero 2 ht₂_ne) (K₂ ^ 2)
    exact (h1.trans hsq_eq).trans h2
  rcases hbranch with ⟨r₁, r₂, hr₁, hr₂, heq⟩ | ⟨r₁, r₂, hr₁, hr₂, heq⟩
  · have hmap : Ideal.span {ι_u r₁} * Ideal.map map_zu (I ^ a) =
        Ideal.span {ι_u r₂} * Ideal.map map_zu (A_z_ideal ^ b) := by
      have hm := congrArg (Ideal.map ι_u) heq
      rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Ideal.map_span, Set.image_singleton,
        Set.image_singleton, comap_pow I a, comap_pow A_z_ideal b] at hm
      exact hm
    have hsq : IdealEquiv ((I ^ a) ^ 2) ((A_z_ideal ^ b) ^ 2) :=
      equiv_of_map_u_eq (pow_ne_zero a hI) (pow_ne_zero b A_z_ideal_ne_bot) ⟨r₁, r₂, hr₁, hr₂, hmap⟩
    rw [← pow_mul, ← pow_mul] at hsq
    have ha_pos : 0 < a * 2 := by
      by_contra ha0
      have ha_eq : a = 0 := by omega
      have hb_pos : 0 < b * 2 := by
        rcases hab_ne with h | h <;> omega
      rw [ha_eq, zero_mul, pow_zero, Ideal.one_eq_top] at hsq
      exact hA_inf (b * 2) hb_pos hsq.symm
    exact ⟨a * 2, b * 2, ha_pos, Or.inl hsq⟩
  · have hmap : Ideal.span {ι_u r₁} * Ideal.map map_zu (I ^ a * A_z_ideal ^ b) =
        Ideal.span {ι_u r₂} * Ideal.map map_zu (⊤ : Ideal (CoordRing fCurve)) := by
      rw [Ideal.mul_top] at heq
      have hm := congrArg (Ideal.map ι_u) heq
      rw [Ideal.map_mul, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        comap_mul_pow I A_z_ideal a b] at hm
      rw [Ideal.map_top, Ideal.mul_top]
      exact hm
    have hsq : IdealEquiv ((I ^ a * A_z_ideal ^ b) ^ 2) ((⊤ : Ideal (CoordRing fCurve)) ^ 2) :=
      equiv_of_map_u_eq
        (mul_ne_zero (pow_ne_zero a hI) (pow_ne_zero b A_z_ideal_ne_bot))
        top_ne_bot
        ⟨r₁, r₂, hr₁, hr₂, hmap⟩
    rw [mul_pow, ← pow_mul, ← pow_mul, sq, Ideal.mul_top] at hsq
    have ha_pos : 0 < a * 2 := by
      by_contra ha0
      have ha_eq : a = 0 := by omega
      have hb_pos : 0 < b * 2 := by
        rcases hab_ne with h | h <;> omega
      rw [ha_eq, zero_mul, pow_zero, Ideal.one_eq_top, Ideal.top_mul] at hsq
      exact hA_inf (b * 2) hb_pos hsq
    exact ⟨a * 2, b * 2, ha_pos, Or.inr hsq⟩

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
