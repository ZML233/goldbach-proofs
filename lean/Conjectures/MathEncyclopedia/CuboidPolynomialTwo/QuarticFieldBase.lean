import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Base Construction of the Quartic Field K for Sharipov's Second Cuboid Polynomial

Constructs K = AdjoinRoot hQuartic, proves irreducibility via Eisenstein shift,
establishes 𝓞 K = ℤ[θ], discr K = -688, signature (r₁, r₂) = (2, 1),
and IsPrincipalIdealRing (𝓞 K) with prime elements pi2O and pi43O.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial NumberField

/-! ## Section 1: Irreducibility of `hQuartic`, Number Field `K`, and Root `alpha` -/

/-- Shifted minimal polynomial `g(y) = h(y + 1) = y^4 + 6 y^3 + 12 y^2 + 10 y + 2`. -/
noncomputable def gPi2Int : Polynomial ℤ :=
  Polynomial.X ^ 4
    + Polynomial.C (6 : ℤ) * Polynomial.X ^ 3
    + Polynomial.C (12 : ℤ) * Polynomial.X ^ 2
    + Polynomial.C (10 : ℤ) * Polynomial.X
    + Polynomial.C (2 : ℤ)

/-- Rational version of `gPi2Int`. -/
noncomputable def gPi2 : Polynomial ℚ :=
  gPi2Int.map (algebraMap ℤ ℚ)

lemma hQuarticInt_comp_X_add_one :
    hQuarticInt.comp (Polynomial.X + 1) = gPi2Int := by
  simp only [hQuarticInt, gPi2Int, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp,
    one_comp]
  simp only [map_ofNat]
  ring

lemma gPi2Int_comp_X_sub_one :
    gPi2Int.comp (Polynomial.X - 1) = hQuarticInt := by
  rw [← hQuarticInt_comp_X_add_one, comp_assoc]
  have h1 : (Polynomial.X + (1 : Polynomial ℤ)).comp (Polynomial.X - 1) = Polynomial.X := by
    simp only [add_comp, X_comp, one_comp]
    ring
  rw [h1, comp_X]

lemma gPi2Int_monic : gPi2Int.Monic := by
  have h1 : gPi2Int =
      Polynomial.X ^ 4
        + (Polynomial.C (6 : ℤ) * Polynomial.X ^ 3
          + Polynomial.C (12 : ℤ) * Polynomial.X ^ 2
          + Polynomial.C (10 : ℤ) * Polynomial.X
          + Polynomial.C (2 : ℤ)) := by
    simp only [gPi2Int]
    ring
  rw [h1]
  refine Monic.add_of_left (monic_X_pow 4) ?_
  compute_degree!

lemma gPi2Int_natDegree : gPi2Int.natDegree = 4 := by
  unfold gPi2Int
  compute_degree!

lemma hQuarticInt_monic : hQuarticInt.Monic := by
  have h1 : hQuarticInt =
      Polynomial.X ^ 4 + (Polynomial.C (2 : ℤ) * Polynomial.X ^ 3 - 1) := by
    simp only [hQuarticInt]
    ring
  rw [h1]
  refine Monic.add_of_left (monic_X_pow 4) ?_
  compute_degree!

lemma hQuarticInt_natDegree : hQuarticInt.natDegree = 4 := by
  unfold hQuarticInt
  compute_degree!

lemma hQuartic_eq_map : hQuartic = hQuarticInt.map (algebraMap ℤ ℚ) := by
  simp only [hQuartic, hQuarticInt, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, Polynomial.map_one]
  norm_num

lemma hQuartic_monic : hQuartic.Monic := by
  rw [hQuartic_eq_map]
  exact hQuarticInt_monic.map _

lemma hQuartic_natDegree : hQuartic.natDegree = 4 := by
  rw [hQuartic_eq_map, hQuarticInt_monic.natDegree_map]
  exact hQuarticInt_natDegree

lemma gPi2_monic : gPi2.Monic := gPi2Int_monic.map _

lemma gPi2_natDegree : gPi2.natDegree = 4 := by
  rw [gPi2, gPi2Int_monic.natDegree_map, gPi2Int_natDegree]

lemma gPi2Int_coeff_zero : gPi2Int.coeff 0 = 2 := by
  simp [gPi2Int]

lemma gPi2Int_coeff_one : gPi2Int.coeff 1 = 10 := by
  simp [gPi2Int, coeff_X]

lemma gPi2Int_coeff_two : gPi2Int.coeff 2 = 12 := by
  simp [gPi2Int, coeff_X]

lemma gPi2Int_coeff_three : gPi2Int.coeff 3 = 6 := by
  simp [gPi2Int, coeff_X]

lemma gPi2Int_isEisensteinAt_two :
    gPi2Int.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  have hprime2 : Prime (2 : ℤ) := Int.prime_two
  have hne : Ideal.span {(2 : ℤ)} ≠ ⊤ :=
    ((Ideal.span_singleton_prime hprime2.ne_zero).mpr hprime2).ne_top
  refine gPi2Int_monic.isEisensteinAt_of_mem_of_notMem hne ?_ ?_
  · intro i hi
    rw [gPi2Int_natDegree] at hi
    rw [Ideal.mem_span_singleton]
    interval_cases i
    · rw [gPi2Int_coeff_zero]
    · rw [gPi2Int_coeff_one]; norm_num
    · rw [gPi2Int_coeff_two]; norm_num
    · rw [gPi2Int_coeff_three]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, gPi2Int_coeff_zero]
    norm_num

theorem irreducible_gPi2Int : Irreducible gPi2Int := by
  have hprime2 : Prime (2 : ℤ) := Int.prime_two
  have hIprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hprime2.ne_zero).mpr hprime2
  exact gPi2Int_isEisensteinAt_two.irreducible hIprime gPi2Int_monic.isPrimitive
    (by rw [gPi2Int_natDegree]; omega)

theorem irreducible_gPi2 : Irreducible gPi2 := by
  rw [gPi2]
  exact (gPi2Int_monic.irreducible_iff_irreducible_map_fraction_map).mp irreducible_gPi2Int

theorem irreducible_hQuarticInt : Irreducible hQuarticInt := by
  have hcomp : Irreducible (gPi2Int.comp (Polynomial.X - 1)) := by
    let e : Polynomial ℤ ≃+* Polynomial ℤ :=
      { toFun := fun p => p.comp (Polynomial.X - 1)
        invFun := fun p => p.comp (Polynomial.X + 1)
        left_inv := fun p => by
          simp only [comp_assoc]
          have h1 : (Polynomial.X - (1 : Polynomial ℤ)).comp (Polynomial.X + 1) = Polynomial.X := by
            simp only [sub_comp, X_comp, one_comp]; ring
          rw [h1, comp_X]
        right_inv := fun p => by
          simp only [comp_assoc]
          have h1 : (Polynomial.X + (1 : Polynomial ℤ)).comp (Polynomial.X - 1) = Polynomial.X := by
            simp only [add_comp, X_comp, one_comp]; ring
          rw [h1, comp_X]
        map_mul' := fun _ _ => by rw [mul_comp]
        map_add' := fun _ _ => by rw [add_comp] }
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr irreducible_gPi2Int
  rwa [gPi2Int_comp_X_sub_one] at hcomp

theorem irreducible_hQuartic : Irreducible hQuartic := by
  rw [hQuartic_eq_map]
  exact (hQuarticInt_monic.irreducible_iff_irreducible_map_fraction_map).mp irreducible_hQuarticInt

instance fact_irreducible_hQuartic : Fact (Irreducible hQuartic) :=
  ⟨irreducible_hQuartic⟩

/-- The quartic number field `K = ℚ[x] / (x^4 + 2 x^3 - 1)`. -/
abbrev K := AdjoinRoot hQuartic

/-- Primitive element `θ` of `K` satisfying `θ^4 + 2 θ^3 - 1 = 0`. -/
noncomputable def theta : K := AdjoinRoot.root hQuartic

/-- Root `α = 2 θ^3` of `qU(u) = u^4 + 16 u^3 - 48 u^2 + 48 u - 16`. -/
noncomputable def alpha : K := 2 * theta ^ 3

/-- Ramified prime element `π₂ = θ - 1` above `2`. -/
noncomputable def pi2 : K := theta - 1

/-- Ramified prime element `π₄₃ = 2 θ + 3` above `43`. -/
noncomputable def pi43 : K := 2 * theta + 3

theorem finrank_K : Module.finrank ℚ K = 4 := by
  have hne : hQuartic ≠ 0 := hQuartic_monic.ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim, hQuartic_natDegree]

theorem hQuartic_aeval_theta : Polynomial.aeval theta hQuartic = 0 := by
  change Polynomial.eval₂ (AdjoinRoot.of hQuartic) (AdjoinRoot.root hQuartic) hQuartic = 0
  exact AdjoinRoot.eval₂_root hQuartic

theorem theta_pow_four : theta ^ 4 = -2 * theta ^ 3 + 1 := by
  have h := hQuartic_aeval_theta
  simp only [hQuartic, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one,
    eq_ratCast, Rat.cast_ofNat] at h
  linear_combination h

theorem qU_eval_alpha : Polynomial.aeval alpha qU = 0 := by
  simp only [qU, alpha, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast,
    Rat.cast_neg, Rat.cast_ofNat]
  have h : theta ^ 4 + 2 * theta ^ 3 - 1 = 0 := by
    linear_combination theta_pow_four
  linear_combination
    (16 * theta ^ 8 - 32 * theta ^ 7 + 64 * theta ^ 6 + 16 * theta ^ 4 - 64 * theta ^ 3 + 16) * h

/-! ## Section 2: Maximal Order `𝓞 K = ℤ[θ]`, Discriminant `-688`, Signature, and PID -/

lemma hQuarticInt_aeval_theta : Polynomial.aeval theta hQuarticInt = 0 := by
  have h1 : Polynomial.aeval theta hQuartic =
      Polynomial.aeval theta (hQuarticInt.map (algebraMap ℤ ℚ)) :=
    congrArg (Polynomial.aeval theta) hQuartic_eq_map
  rw [aeval_map_algebraMap] at h1
  rw [← h1]
  exact hQuartic_aeval_theta

lemma gPi2Int_aeval_pi2 : Polynomial.aeval pi2 gPi2Int = 0 := by
  rw [← hQuarticInt_comp_X_add_one, aeval_comp]
  have h1 : Polynomial.aeval pi2 (Polynomial.X + (1 : Polynomial ℤ)) = theta := by
    simp only [pi2, map_add, aeval_X, map_one]
    ring
  rw [h1]
  exact hQuarticInt_aeval_theta

lemma isIntegral_theta : IsIntegral ℤ theta :=
  ⟨hQuarticInt, hQuarticInt_monic, hQuarticInt_aeval_theta⟩

lemma isIntegral_pi2 : IsIntegral ℤ pi2 :=
  isIntegral_theta.sub isIntegral_one

lemma isIntegral_pi43 : IsIntegral ℤ pi43 := by
  have h2 : IsIntegral ℤ (2 : K) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (x := (2 : ℤ)) : IsIntegral ℤ (algebraMap ℤ K 2))
  have h3 : IsIntegral ℤ (3 : K) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (x := (3 : ℤ)) : IsIntegral ℤ (algebraMap ℤ K 3))
  exact (h2.mul isIntegral_theta).add h3

/-- `θ` as an element of the ring of integers `𝓞 K`. -/
noncomputable def thetaO : 𝓞 K := ⟨theta, isIntegral_theta⟩

/-- `π₂ = θ - 1` as an element of `𝓞 K`. -/
noncomputable def pi2O : 𝓞 K := ⟨pi2, isIntegral_pi2⟩

/-- `π₄₃ = 2 θ + 3` as an element of `𝓞 K`. -/
noncomputable def pi43O : 𝓞 K := ⟨pi43, isIntegral_pi43⟩

lemma coe_thetaO : (thetaO : K) = theta := rfl
lemma coe_pi2O : (pi2O : K) = pi2 := rfl
lemma coe_pi43O : (pi43O : K) = pi43 := rfl

lemma pi2O_eq : pi2O = thetaO - 1 := by
  apply NumberField.RingOfIntegers.ext
  simp [coe_pi2O, coe_thetaO, pi2]

lemma pi43O_eq : pi43O = 2 * thetaO + 3 := by
  apply NumberField.RingOfIntegers.ext
  simp [coe_pi43O, coe_thetaO, pi43, map_add, map_mul, map_ofNat]

lemma thetaO_pow_four : thetaO ^ 4 = -2 * thetaO ^ 3 + 1 := by
  apply NumberField.RingOfIntegers.ext
  push_cast
  exact theta_pow_four

/-- Standard power basis `{1, θ, θ^2, θ^3}` of `K` over `ℚ` indexed by `Fin 4`. -/
noncomputable def basisTheta : Module.Basis (Fin 4) ℚ K :=
  (AdjoinRoot.powerBasis hQuartic_monic.ne_zero).basis.reindex (finCongr hQuartic_natDegree)

lemma basisTheta_apply (i : Fin 4) : basisTheta i = theta ^ (i : ℕ) := by
  simp only [basisTheta, Module.Basis.reindex_apply, PowerBasis.coe_basis,
    AdjoinRoot.powerBasis_gen, theta]
  rfl

lemma basisTheta_repr_pow (i : Fin 4) :
    basisTheta.repr (theta ^ (i : ℕ)) = Finsupp.single i 1 := by
  rw [← basisTheta_apply, basisTheta.repr_self]

lemma basisTheta_repr_linear (a0 a1 a2 a3 : ℚ) (i : Fin 4) :
    basisTheta.repr
      (algebraMap ℚ K a0 + algebraMap ℚ K a1 * theta
        + algebraMap ℚ K a2 * theta ^ 2 + algebraMap ℚ K a3 * theta ^ 3) i =
      ![a0, a1, a2, a3] i := by
  have h0 : algebraMap ℚ K a0 = a0 • basisTheta 0 := by
    simp [basisTheta_apply, Algebra.smul_def]
  have h1 : algebraMap ℚ K a1 * theta = a1 • basisTheta 1 := by
    simp [basisTheta_apply, Algebra.smul_def]
  have h2 : algebraMap ℚ K a2 * theta ^ 2 = a2 • basisTheta 2 := by
    simp [basisTheta_apply, Algebra.smul_def]
  have h3 : algebraMap ℚ K a3 * theta ^ 3 = a3 • basisTheta 3 := by
    simp [basisTheta_apply, Algebra.smul_def]
  rw [h0, h1, h2, h3, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    basisTheta.repr_self, basisTheta.repr_self, basisTheta.repr_self, basisTheta.repr_self]
  fin_cases i <;> simp

lemma theta_pow_five : theta ^ 5 = 4 * theta ^ 3 + theta - 2 := by
  have h := theta_pow_four
  linear_combination (theta - 2) * h

lemma theta_pow_six : theta ^ 6 = -8 * theta ^ 3 + theta ^ 2 - 2 * theta + 4 := by
  have h := theta_pow_four
  linear_combination (theta ^ 2 - 2 * theta + 4) * h

private lemma leftMulMatrix_theta_apply (i j : Fin 4) :
    Algebra.leftMulMatrix basisTheta theta i j =
      (!![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, -2] : Matrix (Fin 4) (Fin 4) ℚ) i j := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, basisTheta_apply]
  fin_cases j
  · have h : theta * theta ^ (0 : ℕ) =
        algebraMap ℚ K 0 + algebraMap ℚ K 1 * theta
          + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K 0 * theta ^ 3 := by
      simp
    dsimp only
    rw [h, basisTheta_repr_linear]
    fin_cases i <;> simp
  · have h : theta * theta ^ (1 : ℕ) =
        algebraMap ℚ K 0 + algebraMap ℚ K 0 * theta
          + algebraMap ℚ K 1 * theta ^ 2 + algebraMap ℚ K 0 * theta ^ 3 := by
      simp [sq]
    dsimp only
    rw [h, basisTheta_repr_linear]
    fin_cases i <;> simp
  · have h : theta * theta ^ (2 : ℕ) =
        algebraMap ℚ K 0 + algebraMap ℚ K 0 * theta
          + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K 1 * theta ^ 3 := by
      simp; ring
    dsimp only
    rw [h, basisTheta_repr_linear]
    fin_cases i <;> simp
  · have h : theta * theta ^ (3 : ℕ) =
        algebraMap ℚ K 1 + algebraMap ℚ K 0 * theta
          + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K (-2) * theta ^ 3 := by
      simp only [map_one, map_zero, zero_mul, map_neg, map_ofNat]
      linear_combination theta_pow_four
    dsimp only
    rw [h, basisTheta_repr_linear]
    fin_cases i <;> simp

lemma norm_add_mul_theta (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K a + algebraMap ℚ K b * theta) =
      a ^ 4 - 2 * a ^ 3 * b - b ^ 4 := by
  rw [Algebra.norm_eq_matrix_det basisTheta]
  have hmat :
      Algebra.leftMulMatrix basisTheta (algebraMap ℚ K a + algebraMap ℚ K b * theta) =
        !![a, 0, 0, b; b, a, 0, 0; 0, b, a, 0; 0, 0, b, a - 2 * b] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, basisTheta_apply]
    fin_cases j
    · have h : (algebraMap ℚ K a + algebraMap ℚ K b * theta) * theta ^ (0 : ℕ) =
          algebraMap ℚ K a + algebraMap ℚ K b * theta
            + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K 0 * theta ^ 3 := by
        simp
      dsimp only
      rw [h, basisTheta_repr_linear]
      fin_cases i <;> simp
    · have h : (algebraMap ℚ K a + algebraMap ℚ K b * theta) * theta ^ (1 : ℕ) =
          algebraMap ℚ K 0 + algebraMap ℚ K a * theta
            + algebraMap ℚ K b * theta ^ 2 + algebraMap ℚ K 0 * theta ^ 3 := by
        simp; ring
      dsimp only
      rw [h, basisTheta_repr_linear]
      fin_cases i <;> simp
    · have h : (algebraMap ℚ K a + algebraMap ℚ K b * theta) * theta ^ (2 : ℕ) =
          algebraMap ℚ K 0 + algebraMap ℚ K 0 * theta
            + algebraMap ℚ K a * theta ^ 2 + algebraMap ℚ K b * theta ^ 3 := by
        simp; ring
      dsimp only
      rw [h, basisTheta_repr_linear]
      fin_cases i <;> simp
    · have h : (algebraMap ℚ K a + algebraMap ℚ K b * theta) * theta ^ (3 : ℕ) =
          algebraMap ℚ K b + algebraMap ℚ K 0 * theta
            + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K (a - 2 * b) * theta ^ 3 := by
        simp only [map_zero, zero_mul, map_sub, map_mul, map_ofNat]
        linear_combination algebraMap ℚ K b * theta_pow_four
      dsimp only
      rw [h, basisTheta_repr_linear]
      fin_cases i <;> simp
  rw [hmat, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  norm_num
  ring

lemma norm_pi2 : Algebra.norm ℚ pi2 = 2 := by
  have h : pi2 = algebraMap ℚ K (-1) + algebraMap ℚ K 1 * theta := by
    simp only [pi2, map_neg, map_one, one_mul]; ring
  rw [h, norm_add_mul_theta]
  norm_num

lemma norm_pi43 : Algebra.norm ℚ pi43 = -43 := by
  have h : pi43 = algebraMap ℚ K 3 + algebraMap ℚ K 2 * theta := by
    simp only [pi43, map_ofNat]; ring
  rw [h, norm_add_mul_theta]
  norm_num

lemma norm_pi2O : Algebra.norm ℤ pi2O = 2 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, coe_pi2O, norm_pi2]
  norm_num

lemma norm_pi43O : Algebra.norm ℤ pi43O = -43 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, coe_pi43O, norm_pi43]
  norm_num

private lemma trace_one : Algebra.trace ℚ K 1 = 4 := by
  rw [Algebra.trace_eq_matrix_trace basisTheta]
  simp [Matrix.trace]

private lemma trace_theta : Algebra.trace ℚ K theta = -2 := by
  rw [Algebra.trace_eq_matrix_trace basisTheta]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, leftMulMatrix_theta_apply]
  norm_num

private lemma trace_theta_sq : Algebra.trace ℚ K (theta ^ 2) = 4 := by
  rw [Algebra.trace_eq_matrix_trace basisTheta]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Algebra.leftMulMatrix_eq_repr_mul,
    basisTheta_apply]
  have h0 : theta ^ 2 * theta ^ (0 : ℕ) =
      algebraMap ℚ K 0 + algebraMap ℚ K 0 * theta
        + algebraMap ℚ K 1 * theta ^ 2 + algebraMap ℚ K 0 * theta ^ 3 := by simp
  have h1 : theta ^ 2 * theta ^ (1 : ℕ) =
      algebraMap ℚ K 0 + algebraMap ℚ K 0 * theta
        + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K 1 * theta ^ 3 := by simp; ring
  have h2 : theta ^ 2 * theta ^ (2 : ℕ) =
      algebraMap ℚ K 1 + algebraMap ℚ K 0 * theta
        + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K (-2) * theta ^ 3 := by
    simp only [map_one, map_zero, zero_mul, map_neg, map_ofNat]
    linear_combination theta_pow_four
  have h3 : theta ^ 2 * theta ^ (3 : ℕ) =
      algebraMap ℚ K (-2) + algebraMap ℚ K 1 * theta
        + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K 4 * theta ^ 3 := by
    simp only [map_one, map_zero, zero_mul, map_neg, map_ofNat]
    linear_combination theta_pow_five
  change basisTheta.repr (theta ^ 2 * theta ^ (0 : ℕ)) 0
      + basisTheta.repr (theta ^ 2 * theta ^ (1 : ℕ)) 1
      + basisTheta.repr (theta ^ 2 * theta ^ (2 : ℕ)) 2
      + basisTheta.repr (theta ^ 2 * theta ^ (3 : ℕ)) 3 = 4
  rw [h0, h1, h2, h3]
  simp only [basisTheta_repr_linear]
  norm_num

private lemma trace_theta_cube : Algebra.trace ℚ K (theta ^ 3) = -8 := by
  rw [Algebra.trace_eq_matrix_trace basisTheta]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Algebra.leftMulMatrix_eq_repr_mul,
    basisTheta_apply]
  have h0 : theta ^ 3 * theta ^ (0 : ℕ) =
      algebraMap ℚ K 0 + algebraMap ℚ K 0 * theta
        + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K 1 * theta ^ 3 := by simp
  have h1 : theta ^ 3 * theta ^ (1 : ℕ) =
      algebraMap ℚ K 1 + algebraMap ℚ K 0 * theta
        + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K (-2) * theta ^ 3 := by
    simp only [map_one, map_zero, zero_mul, map_neg, map_ofNat]
    linear_combination theta_pow_four
  have h2 : theta ^ 3 * theta ^ (2 : ℕ) =
      algebraMap ℚ K (-2) + algebraMap ℚ K 1 * theta
        + algebraMap ℚ K 0 * theta ^ 2 + algebraMap ℚ K 4 * theta ^ 3 := by
    simp only [map_one, map_zero, zero_mul, map_neg, map_ofNat]
    linear_combination theta_pow_five
  have h3 : theta ^ 3 * theta ^ (3 : ℕ) =
      algebraMap ℚ K 4 + algebraMap ℚ K (-2) * theta
        + algebraMap ℚ K 1 * theta ^ 2 + algebraMap ℚ K (-8) * theta ^ 3 := by
    simp only [map_one, map_neg, map_ofNat]
    linear_combination theta_pow_six
  change basisTheta.repr (theta ^ 3 * theta ^ (0 : ℕ)) 0
      + basisTheta.repr (theta ^ 3 * theta ^ (1 : ℕ)) 1
      + basisTheta.repr (theta ^ 3 * theta ^ (2 : ℕ)) 2
      + basisTheta.repr (theta ^ 3 * theta ^ (3 : ℕ)) 3 = -8
  rw [h0, h1, h2, h3]
  simp only [basisTheta_repr_linear]
  norm_num

private lemma trace_theta_pow4 : Algebra.trace ℚ K (theta ^ 4) = 20 := by
  rw [theta_pow_four, map_add, show (-2 : K) * theta ^ 3 = (-2 : ℚ) • theta ^ 3 by
    rw [Algebra.smul_def]; simp, map_smul, trace_theta_cube, trace_one]
  norm_num

private lemma trace_theta_pow5 : Algebra.trace ℚ K (theta ^ 5) = -42 := by
  rw [theta_pow_five, map_sub, map_add,
    show (4 : K) * theta ^ 3 = (4 : ℚ) • theta ^ 3 by rw [Algebra.smul_def]; simp,
    show (2 : K) = (2 : ℚ) • (1 : K) by rw [Algebra.smul_def]; simp,
    map_smul, map_smul, trace_theta_cube, trace_theta, trace_one]
  norm_num

private lemma trace_theta_pow6 : Algebra.trace ℚ K (theta ^ 6) = 88 := by
  rw [theta_pow_six, map_add, map_sub, map_add,
    show (-8 : K) * theta ^ 3 = (-8 : ℚ) • theta ^ 3 by rw [Algebra.smul_def]; simp,
    show (2 : K) * theta = (2 : ℚ) • theta by rw [Algebra.smul_def]; simp,
    show (4 : K) = (4 : ℚ) • (1 : K) by rw [Algebra.smul_def]; simp,
    map_smul, map_smul, map_smul, trace_theta_cube, trace_theta_sq, trace_theta, trace_one]
  norm_num

lemma discr_basisTheta : Algebra.discr ℚ basisTheta = -688 := by
  rw [Algebra.discr_def]
  have hmat : Algebra.traceMatrix ℚ basisTheta =
      !![(4 : ℚ), -2, 4, -8; -2, 4, -8, 20; 4, -8, 20, -42; -8, 20, -42, 88] := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basisTheta_apply, basisTheta_apply,
      ← pow_add]
    fin_cases i <;> fin_cases j <;>
      simp [trace_one, trace_theta, trace_theta_sq, trace_theta_cube,
        trace_theta_pow4, trace_theta_pow5, trace_theta_pow6]
  rw [hmat, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  norm_num

lemma gPi2_aeval_pi2 : Polynomial.aeval pi2 gPi2 = 0 := by
  rw [gPi2, aeval_map_algebraMap]
  exact gPi2Int_aeval_pi2

/-- Algebra equivalence `AdjoinRoot gPi2 ≃ₐ[ℚ] K` sending `root gPi2` to `pi2 = θ - 1`. -/
noncomputable def adjoinRootGPi2Equiv : AdjoinRoot gPi2 ≃ₐ[ℚ] K := by
  have hh_eval : Polynomial.aeval (AdjoinRoot.root gPi2 + 1) hQuartic = 0 := by
    rw [hQuartic_eq_map, ← gPi2Int_comp_X_sub_one, Polynomial.map_comp, aeval_comp]
    have h1 : Polynomial.aeval (AdjoinRoot.root gPi2 + 1)
        ((Polynomial.X - (1 : Polynomial ℤ)).map (algebraMap ℤ ℚ)) = AdjoinRoot.root gPi2 := by
      simp only [Polynomial.map_sub, map_X, Polynomial.map_one, map_sub, aeval_X, map_one]
      ring
    rw [h1]
    change Polynomial.eval₂ (AdjoinRoot.of gPi2) (AdjoinRoot.root gPi2) gPi2 = 0
    exact AdjoinRoot.eval₂_root gPi2
  let f : AdjoinRoot gPi2 →ₐ[ℚ] K :=
    AdjoinRoot.liftAlgHom gPi2 (Algebra.ofId ℚ K) pi2 gPi2_aeval_pi2
  let g : K →ₐ[ℚ] AdjoinRoot gPi2 :=
    AdjoinRoot.liftAlgHom hQuartic (Algebra.ofId ℚ (AdjoinRoot gPi2))
      (AdjoinRoot.root gPi2 + 1) hh_eval
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change f (g (AdjoinRoot.root hQuartic)) = AdjoinRoot.root hQuartic
    have hg_r : g (AdjoinRoot.root hQuartic) = AdjoinRoot.root gPi2 + 1 :=
      AdjoinRoot.liftAlgHom_root hQuartic _ _ _
    have hf_r : f (AdjoinRoot.root gPi2) = pi2 :=
      AdjoinRoot.liftAlgHom_root gPi2 _ _ _
    rw [hg_r, map_add, map_one, hf_r, pi2, theta]
    ring
  · apply AdjoinRoot.algHom_ext
    change g (f (AdjoinRoot.root gPi2)) = AdjoinRoot.root gPi2
    have hf_r : f (AdjoinRoot.root gPi2) = pi2 :=
      AdjoinRoot.liftAlgHom_root gPi2 _ _ _
    have hg_r : g (AdjoinRoot.root hQuartic) = AdjoinRoot.root gPi2 + 1 :=
      AdjoinRoot.liftAlgHom_root hQuartic _ _ _
    rw [hf_r, pi2, theta, map_sub, map_one, hg_r]
    ring

/-- Power basis of `K` over `ℚ` generated by `pi2 = θ - 1`. -/
noncomputable def pbPi2 : PowerBasis ℚ K :=
  (AdjoinRoot.powerBasis gPi2_monic.ne_zero).map adjoinRootGPi2Equiv

lemma pbPi2_gen : pbPi2.gen = pi2 := by
  change adjoinRootGPi2Equiv (AdjoinRoot.root gPi2) = pi2
  unfold adjoinRootGPi2Equiv
  exact AdjoinRoot.liftAlgHom_root gPi2 (Algebra.ofId ℚ K) pi2 gPi2_aeval_pi2

lemma minpoly_int_pi2 : minpoly ℤ pi2 = gPi2Int := by
  have h1 : minpoly ℤ pi2 = gPi2Int := by
    have hirr : Irreducible gPi2 := irreducible_gPi2
    have hq : minpoly ℚ pi2 = gPi2 := by
      refine (minpoly.eq_of_irreducible_of_monic hirr ?_ gPi2_monic).symm
      rw [gPi2, aeval_map_algebraMap]
      exact gPi2Int_aeval_pi2
    have hmap : (minpoly ℤ pi2).map (algebraMap ℤ ℚ) = gPi2Int.map (algebraMap ℤ ℚ) := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_pi2, hq, gPi2]
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int hmap
  exact h1

private lemma int_dvd_four_of_sq_dvd_688 {d : ℤ} (h : d ^ 2 ∣ (-688 : ℤ)) : d ∣ 4 := by
  have hnat : d.natAbs ^ 2 ∣ 688 := by
    have h1 : (d.natAbs ^ 2 : ℤ) ∣ (-688 : ℤ) := by
      simpa [sq, Int.natAbs_mul_natAbs_eq] using h
    have h2 : (d.natAbs ^ 2 : ℤ) ∣ (688 : ℤ) := by
      exact dvd_neg.mp h1
    exact Int.ofNat_dvd.mp h2
  have hle : d.natAbs ≤ 26 := by
    have hle688 : d.natAbs ^ 2 ≤ 688 := Nat.le_of_dvd (by norm_num) hnat
    nlinarith
  have hdvd4 : d.natAbs ∣ 4 := by
    interval_cases hna : d.natAbs
    all_goals omega
  exact Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr hdvd4)

lemma adjoin_theta_eq_adjoin_pi2 :
    Algebra.adjoin ℤ ({theta} : Set K) = Algebra.adjoin ℤ ({pi2} : Set K) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x rfl
    have h : theta = pi2 + 1 := by simp [pi2]
    rw [h]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _)
  · rw [Algebra.adjoin_le_iff]
    rintro x rfl
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _)

lemma isIntegral_mem_adjoin_theta {z : K} (hz : IsIntegral ℤ z) :
    z ∈ Algebra.adjoin ℤ ({theta} : Set K) := by
  let bOK := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 4 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, finrank_K]
  let e : Fin 4 ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 K) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let bOK4 : Module.Basis (Fin 4) ℤ (𝓞 K) := bOK.reindex e.symm
  let bOK4Q : Module.Basis (Fin 4) ℚ K := (NumberField.integralBasis K).reindex e.symm
  let P : Matrix (Fin 4) (Fin 4) ℤ := fun i j => bOK4.repr (thetaO ^ (i : ℕ)) j
  have hmul : Matrix.mulVec ((P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)) (bOK4Q : Fin 4 → K) =
      (basisTheta : Fin 4 → K) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, P, basisTheta_apply]
    have hsum : ∑ j : Fin 4, bOK4.repr (thetaO ^ (i : ℕ)) j • bOK4 j = thetaO ^ (i : ℕ) :=
      bOK4.sum_repr (thetaO ^ (i : ℕ))
    have hsumK := congrArg (algebraMap (𝓞 K) K) hsum
    simp only [map_sum, map_zsmul, map_pow, coe_thetaO] at hsumK
    rw [← hsumK]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [bOK4Q, bOK4, Module.Basis.reindex_apply, NumberField.integralBasis_apply,
      zsmul_eq_mul]
    rfl
  have hdiscrQ : ((P.det : ℤ) : ℚ) ^ 2 * (NumberField.discr K : ℚ) = -688 := by
    have h1 := Algebra.discr_of_matrix_mulVec (bOK4Q : Fin 4 → K) (P.map (algebraMap ℤ ℚ))
    have hdiscr_bOK4Q : Algebra.discr ℚ (bOK4Q : Fin 4 → K) = (NumberField.discr K : ℚ) := by
      rw [NumberField.coe_discr]
      have hcoe : (bOK4Q : Fin 4 → K) = (NumberField.integralBasis K) ∘ e.symm.symm := by
        ext i; simp [bOK4Q]
      rw [hcoe]
      exact Algebra.discr_reindex ℚ (NumberField.integralBasis K) e.symm
    have hdet : (P.map (algebraMap ℤ ℚ)).det = (P.det : ℚ) := by
      simpa using (RingHom.map_det (algebraMap ℤ ℚ) P).symm
    rw [hmul, discr_basisTheta, hdiscr_bOK4Q, hdet] at h1
    exact h1.symm
  have hdiscrZ : P.det ^ 2 * NumberField.discr K = -688 := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_pow]
    simpa using hdiscrQ
  have hdvd4 : P.det ∣ 4 := int_dvd_four_of_sq_dvd_688 ⟨NumberField.discr K, hdiscrZ.symm⟩
  have hdet_mem : ∀ w : 𝓞 K, P.det • (w : K) ∈ Algebra.adjoin ℤ ({theta} : Set K) := by
    intro w
    have hbasis_mem : ∀ k : Fin 4, P.det • (bOK4 k : K) ∈ Algebra.adjoin ℤ ({theta} : Set K) := by
      intro k
      have h1 : P.det • bOK4 k = ∑ i : Fin 4, P.adjugate k i • (thetaO ^ (i : ℕ)) := by
        calc
          P.det • bOK4 k
              = ∑ j : Fin 4, (P.det • (1 : Matrix (Fin 4) (Fin 4) ℤ)) k j • bOK4 j := by
                simp [Matrix.one_apply]
          _ = ∑ j : Fin 4, (P.adjugate * P) k j • bOK4 j := by
                rw [Matrix.adjugate_mul]
          _ = ∑ j : Fin 4, (∑ i : Fin 4, P.adjugate k i * P i j) • bOK4 j := by
                simp [Matrix.mul_apply]
          _ = ∑ i : Fin 4, P.adjugate k i • (∑ j : Fin 4, P i j • bOK4 j) := by
                simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
                exact Finset.sum_comm
          _ = ∑ i : Fin 4, P.adjugate k i • (thetaO ^ (i : ℕ)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                congr 1
                exact bOK4.sum_repr (thetaO ^ (i : ℕ))
      have h2 := congrArg (algebraMap (𝓞 K) K) h1
      simp only [map_zsmul, map_sum, map_pow, coe_thetaO] at h2
      rw [h2]
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.zsmul_mem _ ?_ _
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _
    have hw : w = ∑ k : Fin 4, bOK4.repr w k • bOK4 k := (bOK4.sum_repr w).symm
    have hwK : (w : K) = ∑ k : Fin 4, bOK4.repr w k • (bOK4 k : K) := by
      have h := congrArg (algebraMap (𝓞 K) K) hw
      simpa only [map_sum, map_zsmul] using h
    rw [hwK, Finset.smul_sum]
    refine Subalgebra.sum_mem _ fun k _ => ?_
    rw [smul_comm]
    exact Subalgebra.zsmul_mem _ (hbasis_mem k) _
  obtain ⟨c, hc⟩ := hdvd4
  have h4z : ((2 : ℤ) ^ 2) • z ∈ Algebra.adjoin ℤ ({pbPi2.gen} : Set K) := by
    rw [pbPi2_gen, ← adjoin_theta_eq_adjoin_pi2]
    have h4eq : ((2 : ℤ) ^ 2) • z = c • (P.det • ((⟨z, hz⟩ : 𝓞 K) : K)) := by
      rw [smul_smul, mul_comm c P.det, ← hc]
      norm_num
    rw [h4eq]
    exact Subalgebra.zsmul_mem _ (hdet_mem ⟨z, hz⟩) c
  rw [adjoin_theta_eq_adjoin_pi2, ← pbPi2_gen]
  have hBint : IsIntegral ℤ pbPi2.gen := by
    rw [pbPi2_gen]; exact isIntegral_pi2
  have hei : (minpoly ℤ pbPi2.gen).IsEisensteinAt (Submodule.span ℤ {(2 : ℤ)}) := by
    rw [pbPi2_gen, minpoly_int_pi2]
    exact gPi2Int_isEisensteinAt_two
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    Int.prime_two hBint hz h4z hei

theorem adjoin_thetaO_eq_top : Algebra.adjoin ℤ ({thetaO} : Set (𝓞 K)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz := isIntegral_mem_adjoin_theta z.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz ⊢
  obtain ⟨p, hp⟩ := hz
  refine ⟨p, ?_⟩
  apply NumberField.RingOfIntegers.ext
  change (algebraMap (𝓞 K) K) (Polynomial.aeval thetaO p) = (z : K)
  rw [← Polynomial.aeval_algebraMap_apply]
  exact hp

/-- Integral power basis `{1, θ, θ^2, θ^3}` of `𝓞 K` over `ℤ`. -/
noncomputable def basisThetaO : Module.Basis (Fin 4) ℤ (𝓞 K) := by
  refine Module.Basis.mk (v := fun i : Fin 4 => thetaO ^ (i : ℕ)) ?_ ?_
  · rw [linearIndependent_iff']
    intro s g hg i hi
    have hK := congrArg (algebraMap (𝓞 K) K) hg
    simp only [map_sum, map_zsmul, map_pow, map_zero, coe_thetaO] at hK
    have hK' : ∑ j ∈ s, (g j : ℚ) • basisTheta j = 0 := by
      rw [← hK]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [basisTheta_apply, zsmul_eq_mul, Algebra.smul_def, eq_ratCast, Rat.cast_intCast]
    have hq := (linearIndependent_iff'.mp basisTheta.linearIndependent) s (fun j => (g j : ℚ)) hK' i hi
    exact Int.cast_injective (α := ℚ) (by simpa using hq)
  · intro x _
    have hx : x ∈ Algebra.adjoin ℤ ({thetaO} : Set (𝓞 K)) := by
      rw [adjoin_thetaO_eq_top]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    set q := p %ₘ hQuarticInt
    have hdeg : q.degree < hQuarticInt.degree :=
      Polynomial.degree_modByMonic_lt p hQuarticInt_monic
    have haeval : Polynomial.aeval thetaO p = Polynomial.aeval thetaO q := by
      have hdiv := Polynomial.modByMonic_add_div p hQuarticInt
      have h0 : Polynomial.aeval thetaO hQuarticInt = 0 := by
        apply NumberField.RingOfIntegers.ext
        change (algebraMap (𝓞 K) K) (Polynomial.aeval thetaO hQuarticInt) = 0
        rw [← Polynomial.aeval_algebraMap_apply]
        exact hQuarticInt_aeval_theta
      have h := congrArg (Polynomial.aeval thetaO) hdiv
      simp only [map_add, map_mul, h0, zero_mul, add_zero] at h
      exact h.symm
    change Polynomial.aeval thetaO p ∈ Submodule.span ℤ (Set.range fun i : Fin 4 => thetaO ^ (i : ℕ))
    rw [haeval]
    have hq_eq : Polynomial.aeval thetaO q =
        ∑ i : Fin 4, q.coeff (i : ℕ) • thetaO ^ (i : ℕ) := by
      rw [Polynomial.aeval_eq_sum_range' (n := 4)]
      · rw [Finset.sum_range]
      · by_cases hq0 : q = 0
        · simp [hq0]
        · rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hQuarticInt_monic.ne_zero,
            hQuarticInt_natDegree] at hdeg
          exact WithBot.coe_lt_coe.mp hdeg
    rw [hq_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma basisThetaO_apply (i : Fin 4) : basisThetaO i = thetaO ^ (i : ℕ) := by
  simp [basisThetaO]

theorem discr_K : NumberField.discr K = -688 := by
  have h1 : (NumberField.discr K : ℚ) = Algebra.discr ℚ basisTheta := by
    rw [← NumberField.discr_eq_discr K basisThetaO]
    have hloc := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (M := nonZeroDivisors ℤ)
      (S := 𝓞 K) (Sₘ := K) basisThetaO
    change algebraMap ℤ ℚ (Algebra.discr ℤ basisThetaO) = Algebra.discr ℚ basisTheta
    rw [← hloc]
    congr 1
    ext i
    simp [Module.Basis.localizationLocalization_apply, basisThetaO_apply, basisTheta_apply, coe_thetaO]
  rw [discr_basisTheta] at h1
  exact Int.cast_injective (α := ℚ) (by simpa using h1)

theorem nrComplexPlaces_K : NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
  have hsign := NumberField.sign_discr K
  rw [discr_K] at hsign
  have hodd : Odd (NumberField.InfinitePlace.nrComplexPlaces K) := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    rw [heven.neg_one_pow] at hsign
    have hne : Int.sign (-688 : ℤ) ≠ 1 := by decide
    exact hne hsign
  have hrank := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [finrank_K] at hrank
  obtain ⟨k, hk⟩ := hodd
  omega

theorem nrRealPlaces_K : NumberField.InfinitePlace.nrRealPlaces K = 2 := by
  have hrank := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [finrank_K, nrComplexPlaces_K] at hrank
  omega

lemma pi2O_pow_four_eq :
    pi2O ^ 4 = 2 * (-3 * pi2O ^ 3 - 6 * pi2O ^ 2 - 5 * pi2O - 1) := by
  apply NumberField.RingOfIntegers.ext
  have h := gPi2Int_aeval_pi2
  simp only [gPi2Int, map_add, map_mul, map_pow, aeval_X, map_ofNat] at h
  simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat, map_one, coe_pi2O]
  linear_combination h

lemma absNorm_span_pi2O : Ideal.absNorm (Ideal.span ({pi2O} : Set (𝓞 K))) = 2 := by
  rw [Ideal.absNorm_span_singleton, norm_pi2O]
  rfl

lemma absNorm_span_pi43O : Ideal.absNorm (Ideal.span ({pi43O} : Set (𝓞 K))) = 43 := by
  rw [Ideal.absNorm_span_singleton, norm_pi43O]
  rfl

theorem prime_pi2O : Prime pi2O :=
  Ideal.prime_of_irreducible_absNorm_span
    (by rw [absNorm_span_pi2O]; exact (Nat.prime_iff.mp Nat.prime_two).irreducible)

theorem prime_pi43O : Prime pi43O :=
  Ideal.prime_of_irreducible_absNorm_span
    (by rw [absNorm_span_pi43O]; exact (Nat.prime_iff.mp (by decide)).irreducible)

private lemma minkowski_bound_lt_four :
    (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        Real.sqrt |(NumberField.discr K : ℝ)|) < 4 := by
  rw [nrComplexPlaces_K, finrank_K, discr_K]
  set s : ℝ := Real.sqrt |((-688 : ℤ) : ℝ)|
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt : s < 32 := by
    dsimp only [s]
    push_cast
    rw [abs_of_neg (by norm_num : (-688 : ℝ) < 0), neg_neg]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hdiv : (4 / Real.pi : ℝ) < 4 / 3 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  have hdiv_pos : (0 : ℝ) < 4 / Real.pi :=
    div_pos (by norm_num) Real.pi_pos
  have hfact : ((Nat.factorial 4 : ℝ) / ((4 : ℕ) : ℝ) ^ (4 : ℕ)) = 3 / 32 := by
    norm_num [Nat.factorial]
  rw [pow_one, hfact]
  change (4 / Real.pi) * ((3 / 32) * s) < 4
  have h1 : (3 / 32 : ℝ) * s < 3 := by linarith
  have h2 : (0 : ℝ) ≤ (3 / 32 : ℝ) * s := by positivity
  nlinarith

private lemma zmod3_no_hQuartic_root : ∀ x : ZMod 3, x ^ 4 + 2 * x ^ 3 - 1 ≠ 0 := by
  decide

theorem isPrincipalIdealRing_OK : IsPrincipalIdealRing (𝓞 K) := by
  refine NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime ?_
  intro I hIprime hInorm
  have hlt4 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) < 4 :=
    lt_of_le_of_lt hInorm (by simpa using minkowski_bound_lt_four)
  have hlt4_nat : Ideal.absNorm (I : Ideal (𝓞 K)) < 4 := by
    exact_mod_cast hlt4
  have hne0 : Ideal.absNorm (I : Ideal (𝓞 K)) ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  have hne1 : Ideal.absNorm (I : Ideal (𝓞 K)) ≠ 1 := by
    intro h1
    exact hIprime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hcases : Ideal.absNorm (I : Ideal (𝓞 K)) = 2 ∨ Ideal.absNorm (I : Ideal (𝓞 K)) = 3 := by
    omega
  rcases hcases with h2 | h3
  · have h2mem : (2 : 𝓞 K) ∈ (I : Ideal (𝓞 K)) := by
      have hm := Ideal.absNorm_mem (I : Ideal (𝓞 K))
      rw [h2] at hm
      exact hm
    have hpowmem : pi2O ^ 4 ∈ (I : Ideal (𝓞 K)) := by
      rw [pi2O_pow_four_eq]
      exact Ideal.mul_mem_right _ _ h2mem
    have hpi2mem : pi2O ∈ (I : Ideal (𝓞 K)) := hIprime.mem_of_pow_mem 4 hpowmem
    have hle : Ideal.span ({pi2O} : Set (𝓞 K)) ≤ (I : Ideal (𝓞 K)) :=
      (Ideal.span_singleton_le_iff_mem _).mpr hpi2mem
    have hmax : (Ideal.span ({pi2O} : Set (𝓞 K))).IsMaximal := by
      have hp : (Ideal.span ({pi2O} : Set (𝓞 K))).IsPrime :=
        (Ideal.span_singleton_prime prime_pi2O.ne_zero).mpr prime_pi2O
      exact hp.isMaximal (by simp [prime_pi2O.ne_zero])
    have heq : Ideal.span ({pi2O} : Set (𝓞 K)) = (I : Ideal (𝓞 K)) :=
      hmax.eq_of_le hIprime.ne_top hle
    rw [← heq]
    exact ⟨⟨pi2O, rfl⟩⟩
  · exfalso
    have h3mem : (3 : 𝓞 K) ∈ (I : Ideal (𝓞 K)) := by
      have hm := Ideal.absNorm_mem (I : Ideal (𝓞 K))
      rw [h3] at hm
      exact hm
    have hne_bot : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
    have hcard : Nat.card (𝓞 K ⧸ (I : Ideal (𝓞 K))) = 3 := by
      change Submodule.cardQuot (I : Ideal (𝓞 K)) = 3
      rw [← Ideal.absNorm_of_ne_bot hne_bot]
      exact h3
    have : (I : Ideal (𝓞 K)).IsMaximal := hIprime.isMaximal hne_bot
    let q := Ideal.Quotient.mk (I : Ideal (𝓞 K))
    have hq3 : (3 : 𝓞 K ⧸ (I : Ideal (𝓞 K))) = 0 := by
      have h3q : (3 : 𝓞 K ⧸ (I : Ideal (𝓞 K))) = q 3 := (map_ofNat q 3).symm
      rw [h3q]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h3mem
    have hchar : CharP (𝓞 K ⧸ (I : Ideal (𝓞 K))) 3 := by
      have hring : ringChar (𝓞 K ⧸ (I : Ideal (𝓞 K))) = 3 := by
        have hdvd : ringChar (𝓞 K ⧸ (I : Ideal (𝓞 K))) ∣ 3 :=
          ringChar.dvd (by simpa using hq3)
        have hne1c : ringChar (𝓞 K ⧸ (I : Ideal (𝓞 K))) ≠ 1 := by
          intro h1
          have := ringChar.spec (𝓞 K ⧸ (I : Ideal (𝓞 K))) 1
          rw [h1] at this
          simp only [Nat.cast_one, dvd_refl, iff_true] at this
          exact one_ne_zero this
        have h3prime : Nat.Prime 3 := by decide
        exact (h3prime.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1c
      exact hring ▸ ringChar.charP _
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let φ : ZMod 3 →+* 𝓞 K ⧸ (I : Ideal (𝓞 K)) := ZMod.castHom (dvd_refl 3) _
    have hinj : Function.Injective φ := RingHom.injective φ
    have hsurj : Function.Surjective φ := by
      have hfin : Finite (𝓞 K ⧸ (I : Ideal (𝓞 K))) :=
        Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
      let : Fintype (𝓞 K ⧸ (I : Ideal (𝓞 K))) := Fintype.ofFinite _
      have hcard' : Fintype.card (ZMod 3) = Fintype.card (𝓞 K ⧸ (I : Ideal (𝓞 K))) := by
        rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]
      exact ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard'⟩).2
    obtain ⟨a, ha⟩ := hsurj (q thetaO)
    have hroot : q (thetaO ^ 4 + 2 * thetaO ^ 3 - 1) = 0 := by
      have h0 : thetaO ^ 4 + 2 * thetaO ^ 3 - 1 = 0 := by
        linear_combination thetaO_pow_four
      rw [h0, map_zero]
    have hroot_a : φ (a ^ 4 + 2 * a ^ 3 - 1) = 0 := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, ha]
      simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one] using hroot
    have ha0 : a ^ 4 + 2 * a ^ 3 - 1 = 0 := hinj (by rw [hroot_a, map_zero])
    exact zmod3_no_hQuartic_root a ha0

instance instIsPrincipalIdealRingOK : IsPrincipalIdealRing (𝓞 K) :=
  isPrincipalIdealRing_OK

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
