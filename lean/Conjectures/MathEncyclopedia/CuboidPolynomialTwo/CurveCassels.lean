import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.CurveDedekindBase
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Cassels Kernel Theorem for CoordRing FCurve

This helper module proves the irreducibility of qU, the impossibility of -X being a square
modulo FCurve, and Cassels's linear-system kernel theorem exists_sq_of_poly_square_mod_FCurve
(and its ClassGroup form cassels_kernel_eq_two_mul).
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial
open scoped nonZeroDivisors

/-! ## Section 4: Irreducibility of `qU` and Cassels's Kernel Theorem -/

/-- Eisenstein integer quartic `y^4 + 12 y^3 + 18 y^2 + 10 y + 2 = qU(2 y + 2) / 16`. -/
noncomputable def qUEisInt : Polynomial ℤ :=
  Polynomial.X ^ 4
    + Polynomial.C (12 : ℤ) * Polynomial.X ^ 3
    + Polynomial.C (18 : ℤ) * Polynomial.X ^ 2
    + Polynomial.C (10 : ℤ) * Polynomial.X
    + Polynomial.C (2 : ℤ)

lemma qUEisInt_monic : qUEisInt.Monic := by
  have h1 : qUEisInt =
      Polynomial.X ^ 4
        + (Polynomial.C (12 : ℤ) * Polynomial.X ^ 3
          + Polynomial.C (18 : ℤ) * Polynomial.X ^ 2
          + Polynomial.C (10 : ℤ) * Polynomial.X
          + Polynomial.C (2 : ℤ)) := by
    simp only [qUEisInt]; ring
  rw [h1]
  refine Monic.add_of_left (monic_X_pow 4) ?_
  compute_degree!

lemma qUEisInt_natDegree : qUEisInt.natDegree = 4 := by
  unfold qUEisInt
  compute_degree!

lemma qUEisInt_isEisensteinAt_two :
    qUEisInt.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  have hprime2 : Prime (2 : ℤ) := Int.prime_two
  have hne : Ideal.span {(2 : ℤ)} ≠ ⊤ :=
    ((Ideal.span_singleton_prime hprime2.ne_zero).mpr hprime2).ne_top
  refine qUEisInt_monic.isEisensteinAt_of_mem_of_notMem hne ?_ ?_
  · intro i hi
    rw [qUEisInt_natDegree] at hi
    rw [Ideal.mem_span_singleton]
    interval_cases i
    · simp [qUEisInt]
    · simp [qUEisInt, coeff_X]
    · simp [qUEisInt, coeff_X]
    · simp [qUEisInt, coeff_X]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [qUEisInt]

theorem irreducible_qU : Irreducible qU := by
  have hprime2 : Prime (2 : ℤ) := Int.prime_two
  have hIprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hprime2.ne_zero).mpr hprime2
  have hirrInt : Irreducible qUEisInt :=
    qUEisInt_isEisensteinAt_two.irreducible hIprime qUEisInt_monic.isPrimitive
      (by rw [qUEisInt_natDegree]; omega)
  have hirrQ : Irreducible (qUEisInt.map (algebraMap ℤ ℚ)) :=
    (qUEisInt_monic.irreducible_iff_irreducible_map_fraction_map).mp hirrInt
  let e : Polynomial ℚ ≃+* Polynomial ℚ :=
    { toFun := fun p => p.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1)
      invFun := fun p => p.comp (Polynomial.C (2 : ℚ) * Polynomial.X + Polynomial.C (2 : ℚ))
      left_inv := fun p => by
        simp only [comp_assoc]
        have h1 : (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1).comp
            (Polynomial.C (2 : ℚ) * Polynomial.X + Polynomial.C (2 : ℚ)) = Polynomial.X := by
          simp only [sub_comp, mul_comp, C_comp, X_comp, one_comp]
          have h2 : Polynomial.C (1 / 2 : ℚ) * Polynomial.C (2 : ℚ) = 1 := by
            rw [← map_mul]; norm_num
          calc Polynomial.C (1 / 2 : ℚ) * (Polynomial.C (2 : ℚ) * Polynomial.X + Polynomial.C (2 : ℚ)) - 1
              = (Polynomial.C (1 / 2 : ℚ) * Polynomial.C (2 : ℚ)) * Polynomial.X
                + Polynomial.C (1 / 2 : ℚ) * Polynomial.C (2 : ℚ) - 1 := by ring
            _ = Polynomial.X := by rw [h2]; ring
        rw [h1, comp_X]
      right_inv := fun p => by
        simp only [comp_assoc]
        have h1 : (Polynomial.C (2 : ℚ) * Polynomial.X + Polynomial.C (2 : ℚ)).comp
            (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) = Polynomial.X := by
          simp only [add_comp, mul_comp, C_comp, X_comp]
          have h2 : Polynomial.C (2 : ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
            rw [← map_mul]; norm_num
          calc Polynomial.C (2 : ℚ) * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) + Polynomial.C (2 : ℚ)
              = (Polynomial.C (2 : ℚ) * Polynomial.C (1 / 2 : ℚ)) * Polynomial.X := by ring
            _ = Polynomial.X := by rw [h2, one_mul]
        rw [h1, comp_X]
      map_mul' := fun _ _ => mul_comp _ _ _
      map_add' := fun _ _ => add_comp }
  have hirr_comp : Irreducible (e (qUEisInt.map (algebraMap ℤ ℚ))) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).mpr hirrQ
  have hqU_eq : qU = Polynomial.C (16 : ℚ) * e (qUEisInt.map (algebraMap ℤ ℚ)) := by
    change qU = Polynomial.C (16 : ℚ) *
      (qUEisInt.map (algebraMap ℤ ℚ)).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1)
    dsimp only [qUEisInt, qU]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, eq_intCast,
      Int.cast_ofNat, add_comp, mul_comp, pow_comp, X_comp, Polynomial.map_ofNat]
    have hc12 : (12 : Polynomial ℚ).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) =
        Polynomial.C (12 : ℚ) := by
      rw [← map_ofNat Polynomial.C 12, C_comp]
    have hc18 : (18 : Polynomial ℚ).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) =
        Polynomial.C (18 : ℚ) := by
      rw [← map_ofNat Polynomial.C 18, C_comp]
    have hc10 : (10 : Polynomial ℚ).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) =
        Polynomial.C (10 : ℚ) := by
      rw [← map_ofNat Polynomial.C 10, C_comp]
    have hc2 : (2 : Polynomial ℚ).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) =
        Polynomial.C (2 : ℚ) := by
      rw [← map_ofNat Polynomial.C 2, C_comp]
    rw [hc12, hc18, hc10, hc2]
    have h1 : Polynomial.C (16 : ℚ) *
        ((Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) ^ 4 +
          Polynomial.C (12 : ℚ) * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) ^ 3 +
          Polynomial.C (18 : ℚ) * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) ^ 2 +
          Polynomial.C (10 : ℚ) * (Polynomial.C (1 / 2 : ℚ) * Polynomial.X - 1) +
          Polynomial.C (2 : ℚ)) =
        Polynomial.C (16 * (1 / 2) ^ 4 : ℚ) * Polynomial.X ^ 4
          + Polynomial.C (16 * (-4 * (1 / 2) ^ 3 + 12 * (1 / 2) ^ 3) : ℚ) * Polynomial.X ^ 3
          + Polynomial.C (16 * (6 * (1 / 2) ^ 2 - 36 * (1 / 2) ^ 2 + 18 * (1 / 2) ^ 2) : ℚ) * Polynomial.X ^ 2
          + Polynomial.C (16 * (-4 * (1 / 2) + 36 * (1 / 2) - 36 * (1 / 2) + 10 * (1 / 2)) : ℚ) * Polynomial.X
          + Polynomial.C (16 * (1 - 12 + 18 - 10 + 2) : ℚ) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
      ring
    rw [h1]
    norm_num
  have hunit16 : IsUnit (Polynomial.C (16 : ℚ)) := isUnit_C.mpr (by norm_num)
  rw [hqU_eq]
  exact Associated.irreducible ⟨hunit16.unit, mul_comm _ _⟩ hirr_comp

lemma isCoprime_qU_of_natDegree_le_two {U : Polynomial ℚ} (hUne : U ≠ 0)
    (hUdeg : U.natDegree ≤ 2) : IsCoprime U qU := by
  set g := EuclideanDomain.gcd U qU with hg_def
  have hgU : g ∣ U := EuclideanDomain.gcd_dvd_left U qU
  have hgq : g ∣ qU := EuclideanDomain.gcd_dvd_right U qU
  have hg_unit : IsUnit g := by
    rcases hgq with ⟨k, hk⟩
    rcases irreducible_qU.isUnit_or_isUnit hk with hu | hk_unit
    · exact hu
    · exfalso
      rcases hk_unit.exists_right_inv with ⟨kinv, hkinv⟩
      have hq_dvd_g : qU ∣ g := ⟨kinv, by rw [hk, mul_assoc, hkinv, mul_one]⟩
      have hq_dvd_U : qU ∣ U := dvd_trans hq_dvd_g hgU
      have hle : qU.natDegree ≤ U.natDegree := Polynomial.natDegree_le_of_dvd hq_dvd_U hUne
      rw [qU_natDegree] at hle
      omega
  rcases hg_unit.exists_left_inv with ⟨inv, hinv⟩
  refine ⟨inv * EuclideanDomain.gcdA U qU, inv * EuclideanDomain.gcdB U qU, ?_⟩
  have hbez : g = U * EuclideanDomain.gcdA U qU + qU * EuclideanDomain.gcdB U qU := by
    rw [hg_def]
    exact EuclideanDomain.gcd_eq_gcd_ab U qU
  calc inv * EuclideanDomain.gcdA U qU * U + inv * EuclideanDomain.gcdB U qU * qU
      = inv * (U * EuclideanDomain.gcdA U qU + qU * EuclideanDomain.gcdB U qU) := by ring
    _ = inv * g := by rw [← hbez]
    _ = 1 := hinv

/-- Companion matrix of `qU = X^4 + 16 X^3 - 48 X^2 + 48 X - 16`. -/
def qUCompanion : Matrix (Fin 4) (Fin 4) ℚ :=
  ![![0, 0, 0, 16],
    ![1, 0, 0, -48],
    ![0, 1, 0, 48],
    ![0, 0, 1, -16]]

lemma aeval_qUCompanion_qU : Polynomial.aeval qUCompanion qU = 0 := by
  let M2 : Matrix (Fin 4) (Fin 4) ℚ :=
    ![![0, 0, 16, -256],
      ![0, 0, -48, 784],
      ![1, 0, 48, -816],
      ![0, 1, -16, 304]]
  let M3 : Matrix (Fin 4) (Fin 4) ℚ :=
    ![![0, 16, -256, 4864],
      ![0, -48, 784, -14848],
      ![0, 48, -816, 15376],
      ![1, -16, 304, -5680]]
  let M4 : Matrix (Fin 4) (Fin 4) ℚ :=
    ![![16, -256, 4864, -90880],
      ![-48, 784, -14848, 277504],
      ![48, -816, 15376, -287488],
      ![-16, 304, -5680, 106256]]
  have h2 : qUCompanion ^ 2 = M2 := by
    rw [sq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [qUCompanion, M2] <;> norm_num
  have h3 : qUCompanion ^ 3 = M3 := by
    rw [pow_succ, h2]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [qUCompanion, M2, M3] <;> norm_num
  have h4 : qUCompanion ^ 4 = M4 := by
    rw [pow_succ, h3]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [qUCompanion, M3, M4] <;> norm_num
  unfold qU
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, h4, h3, h2,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [qUCompanion, M2, M3, M4] <;> norm_num

lemma det_neg_qUCompanion : Matrix.det (-qUCompanion) = -16 := by
  let N : Matrix (Fin 4) (Fin 4) ℚ :=
    ![![0, 0, 0, -16],
      ![-1, 0, 0, 48],
      ![0, -1, 0, -48],
      ![0, 0, -1, 16]]
  have hneg : -qUCompanion = N := by
    ext i j
    rw [Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> simp [qUCompanion, N]
  have hsub : Matrix.submatrix N Fin.succ (Fin.succAbove 3) = (-1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    ext i j
    change N (Fin.succ i) (Fin.succAbove 3 j) = (-1 : Matrix (Fin 3) (Fin 3) ℚ) i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hneg, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h0 : N 0 0 = 0 := rfl
  have h1 : N 0 1 = 0 := rfl
  have h2 : N 0 2 = 0 := rfl
  have h3 : N 0 3 = -16 := rfl
  rw [h0, h1, h2, h3, hsub, Matrix.det_neg, Matrix.det_one]
  norm_num

theorem not_poly_sq_neg_X_mod_FCurve :
    ¬ ∃ r : Polynomial ℚ, FCurve ∣ r ^ 2 + Polynomial.X := by
  rintro ⟨r, hr⟩
  have hqU_dvd : qU ∣ r ^ 2 + Polynomial.X := dvd_trans (dvd_mul_left qU Polynomial.X) hr
  rcases hqU_dvd with ⟨q, hq⟩
  have hev : Polynomial.aeval qUCompanion (r ^ 2 + Polynomial.X) = 0 := by
    rw [hq, map_mul, aeval_qUCompanion_qU, zero_mul]
  simp only [map_add, map_pow, aeval_X] at hev
  have hsq : Polynomial.aeval qUCompanion r ^ 2 = -qUCompanion := eq_neg_of_add_eq_zero_left hev
  have hdet : (Matrix.det (Polynomial.aeval qUCompanion r)) ^ 2 = -16 := by
    rw [← Matrix.det_pow, hsq, det_neg_qUCompanion]
  have hnn : (0 : ℚ) ≤ (Matrix.det (Polynomial.aeval qUCompanion r)) ^ 2 := sq_nonneg _
  linarith

lemma eq_of_le_of_mul_conj_eq {I₁ I₂ : Ideal (CoordRing FCurve)}
    (hI₂ : I₂ ≠ ⊥) (hle : I₁ ≤ I₂)
    (hmul : I₁ * I₁.map CoordRing.conj = I₂ * I₂.map CoordRing.conj) : I₁ = I₂ := by
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hle
  have hconjK : I₁.map CoordRing.conj = I₂.map CoordRing.conj * K.map CoordRing.conj := by
    rw [hK, Ideal.map_mul]
  have hI₂conj : I₂.map CoordRing.conj ≠ ⊥ := by
    intro h0
    apply hI₂
    rw [eq_bot_iff]
    intro x hx
    have hmem : CoordRing.conj x ∈ I₂.map CoordRing.conj := Ideal.mem_map_of_mem _ hx
    rw [h0, Ideal.mem_bot] at hmem
    have hx0 : x = 0 := by
      calc x = CoordRing.conj (CoordRing.conj x) := (CoordRing.conj_conj x).symm
        _ = CoordRing.conj 0 := by rw [hmem]
        _ = 0 := map_zero _
    rw [hx0]; exact Ideal.zero_mem _
  have hprod_ne : I₂ * I₂.map CoordRing.conj ≠ ⊥ := mul_ne_zero hI₂ hI₂conj
  have heq : (I₂ * I₂.map CoordRing.conj) * (K * K.map CoordRing.conj) =
      (I₂ * I₂.map CoordRing.conj) * 1 := by
    calc (I₂ * I₂.map CoordRing.conj) * (K * K.map CoordRing.conj)
        = (I₂ * K) * (I₂.map CoordRing.conj * K.map CoordRing.conj) := by ring
      _ = I₁ * I₁.map CoordRing.conj := by rw [← hK, ← hconjK]
      _ = (I₂ * I₂.map CoordRing.conj) * 1 := by rw [hmul, mul_one]
  have hK1 : K * K.map CoordRing.conj = 1 := mul_left_cancel₀ hprod_ne heq
  have hKtop : K = ⊤ := by
    rw [eq_top_iff, ← Ideal.one_eq_top, ← hK1]
    exact Ideal.mul_le_left
  rw [hK, hKtop, Ideal.mul_top]

lemma exists_sq_of_double_root (m : Mumford FCurve) (c : ℚ)
    (hU : m.U = (Polynomial.X - Polynomial.C c) ^ 2) :
    ∃ m' : Mumford FCurve, IdealEquiv m.toIdeal (m'.toIdeal ^ 2) := by
  set v : ℚ := m.V.eval c
  have hlin_dvd_V : Polynomial.X - Polynomial.C c ∣ m.V - Polynomial.C v := by
    rw [Polynomial.dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]
  have hlin_dvd_F : Polynomial.X - Polynomial.C c ∣ FCurve - (Polynomial.C v) ^ 2 := by
    have h1 : Polynomial.X - Polynomial.C c ∣ FCurve - m.V ^ 2 :=
      dvd_trans (by rw [hU]; exact dvd_pow_self _ two_ne_zero) m.dvd
    have h2 : FCurve - (Polynomial.C v) ^ 2 =
        (FCurve - m.V ^ 2) + (m.V - Polynomial.C v) * (m.V + Polynomial.C v) := by ring
    rw [h2]
    exact dvd_add h1 (dvd_mul_of_dvd_left hlin_dvd_V _)
  let m' : Mumford FCurve :=
    { U := Polynomial.X - Polynomial.C c
      V := Polynomial.C v
      monic := monic_X_sub_C c
      degU := by rw [natDegree_X_sub_C]; omega
      degV := Or.inr (by rw [natDegree_C, natDegree_X_sub_C]; omega)
      dvd := hlin_dvd_F }
  have hle : m'.toIdeal ^ 2 ≤ m.toIdeal := by
    rw [sq, Mumford.toIdeal_eq_pairIdeal, pairIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a * b ∈ m.toIdeal
    rw [Mumford.toIdeal_eq_pairIdeal, mem_pairIdeal_iff m.dvd, hU]
    rcases Set.mem_insert_iff.mp ha with rfl | ha2 <;>
    rcases Set.mem_insert_iff.mp hb with rfl | hb2
    · have hre : (CoordRing.ofPoly (F := FCurve) m'.U * CoordRing.ofPoly m'.U).re +
          (CoordRing.ofPoly (F := FCurve) m'.U * CoordRing.ofPoly m'.U).im * m.V =
          (Polynomial.X - Polynomial.C c) ^ 2 := by
        simp [m', sq]
      rw [hre]
    · rw [Set.mem_singleton_iff.mp hb2]
      have hre : (CoordRing.ofPoly (F := FCurve) m'.U *
          (CoordRing.genW - CoordRing.ofPoly m'.V)).re +
          (CoordRing.ofPoly (F := FCurve) m'.U *
            (CoordRing.genW - CoordRing.ofPoly m'.V)).im * m.V =
          (Polynomial.X - Polynomial.C c) * (m.V - Polynomial.C v) := by
        simp only [CoordRing.mul_re, CoordRing.mul_im, CoordRing.sub_re, CoordRing.sub_im,
          CoordRing.ofPoly_re, CoordRing.ofPoly_im, CoordRing.genW, m']
        ring
      rw [hre, sq]
      exact mul_dvd_mul_left _ hlin_dvd_V
    · rw [Set.mem_singleton_iff.mp ha2]
      have hre : ((CoordRing.genW - CoordRing.ofPoly m'.V) *
          CoordRing.ofPoly (F := FCurve) m'.U).re +
          ((CoordRing.genW - CoordRing.ofPoly m'.V) *
            CoordRing.ofPoly (F := FCurve) m'.U).im * m.V =
          (Polynomial.X - Polynomial.C c) * (m.V - Polynomial.C v) := by
        simp only [CoordRing.mul_re, CoordRing.mul_im, CoordRing.sub_re, CoordRing.sub_im,
          CoordRing.ofPoly_re, CoordRing.ofPoly_im, CoordRing.genW, m']
        ring
      rw [hre, sq]
      exact mul_dvd_mul_left _ hlin_dvd_V
    · rw [Set.mem_singleton_iff.mp ha2, Set.mem_singleton_iff.mp hb2]
      have hre : ((CoordRing.genW (F := FCurve) - CoordRing.ofPoly m'.V) *
          (CoordRing.genW - CoordRing.ofPoly m'.V)).re +
          ((CoordRing.genW (F := FCurve) - CoordRing.ofPoly m'.V) *
            (CoordRing.genW - CoordRing.ofPoly m'.V)).im * m.V =
          (FCurve - m.V ^ 2) + (m.V - Polynomial.C v) ^ 2 := by
        simp only [CoordRing.mul_re, CoordRing.mul_im, CoordRing.sub_re, CoordRing.sub_im,
          CoordRing.ofPoly_re, CoordRing.ofPoly_im, CoordRing.genW, m']
        ring
      rw [hre]
      exact dvd_add (hU ▸ m.dvd) (pow_dvd_pow_of_dvd hlin_dvd_V 2)
  have hconj : (m'.toIdeal ^ 2) * (m'.toIdeal ^ 2).map CoordRing.conj =
      m.toIdeal * m.toIdeal.map CoordRing.conj := by
    rw [Ideal.map_pow, Mumford.toIdeal_eq_pairIdeal, Mumford.toIdeal_eq_pairIdeal,
      pairIdeal_map_conj, pairIdeal_map_conj, pairIdeal_mul_conj squarefree_FCurve m.dvd, hU]
    calc pairIdeal m'.U m'.V ^ 2 * pairIdeal m'.U (-m'.V) ^ 2
        = (pairIdeal m'.U m'.V * pairIdeal m'.U (-m'.V)) ^ 2 := (mul_pow _ _ 2).symm
      _ = Ideal.span {CoordRing.ofPoly m'.U} ^ 2 := by
          rw [pairIdeal_mul_conj squarefree_FCurve m'.dvd]
      _ = Ideal.span {CoordRing.ofPoly ((Polynomial.X - Polynomial.C c) ^ 2)} := by
          rw [sq, Ideal.span_singleton_mul_span_singleton, ← map_mul, ← sq]
  have heq : m'.toIdeal ^ 2 = m.toIdeal :=
    eq_of_le_of_mul_conj_eq m.toIdeal_ne_bot hle hconj
  exact ⟨m', IdealEquiv.of_eq heq.symm⟩

lemma exists_sq_of_cassels_eq (m : Mumford FCurve) {ε : ℚ} (hε : ε ≠ 0)
    {a₁ U₁ : Polynomial ℚ} (hU₁_deg : U₁.natDegree ≤ 2)
    (hnorm : a₁ ^ 2 - FCurve = Polynomial.C ε * m.U * U₁ ^ 2)
    (hU_dvd : m.U ∣ a₁ + m.V) :
    ∃ m' : Mumford FCurve, IdealEquiv m.toIdeal (m'.toIdeal ^ 2) := by
  have hU₁_ne : U₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hnorm
    have hF : FCurve = a₁ ^ 2 := (sub_eq_zero.mp hnorm).symm
    have hd : FCurve.natDegree = 2 * a₁.natDegree := by rw [hF, natDegree_pow]
    rw [FCurve_natDegree] at hd
    omega
  set c : ℚ := U₁.leadingCoeff⁻¹ with hc_def
  have hc_ne : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hU₁_ne)
  set U₂ : Polynomial ℚ := Polynomial.C c * U₁ with hU₂_def
  have hU₂_monic : U₂.Monic := by
    rw [hU₂_def, Monic, leadingCoeff_mul, leadingCoeff_C, hc_def,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hU₁_ne)]
  have hU₂_deg : U₂.natDegree ≤ 2 := by
    rw [hU₂_def, natDegree_C_mul hc_ne]
    exact hU₁_deg
  set κ : ℚ := ε * U₁.leadingCoeff ^ 2 with hκ_def
  have hκ_ne : κ ≠ 0 := mul_ne_zero hε (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hU₁_ne))
  have hnorm2 : a₁ ^ 2 - FCurve = Polynomial.C κ * m.U * U₂ ^ 2 := by
    have h1 : Polynomial.C κ * Polynomial.C c ^ 2 = Polynomial.C ε := by
      rw [← map_pow, ← map_mul]
      congr 1
      rw [hκ_def, hc_def]
      field_simp [leadingCoeff_ne_zero.mpr hU₁_ne]
    rw [hnorm, hU₂_def, mul_pow]
    calc Polynomial.C ε * m.U * U₁ ^ 2
        = (Polynomial.C κ * Polynomial.C c ^ 2) * m.U * U₁ ^ 2 := by rw [h1]
      _ = Polynomial.C κ * m.U * (Polynomial.C c ^ 2 * U₁ ^ 2) := by ring
  have hU₂_dvd_a1 : U₂ ∣ FCurve - a₁ ^ 2 := by
    refine ⟨-(Polynomial.C κ * m.U * U₂), ?_⟩
    have hneg : FCurve - a₁ ^ 2 = -(a₁ ^ 2 - FCurve) := by ring
    rw [hneg, hnorm2]; ring
  let V₂ : Polynomial ℚ := Polynomial.modByMonic a₁ U₂
  have hV₂_sub : U₂ ∣ a₁ - V₂ := by
    have hdm := Polynomial.modByMonic_add_div a₁ U₂
    refine ⟨Polynomial.divByMonic a₁ U₂, ?_⟩
    dsimp only [V₂]
    calc a₁ - Polynomial.modByMonic a₁ U₂
        = Polynomial.modByMonic a₁ U₂ + U₂ * Polynomial.divByMonic a₁ U₂ -
            Polynomial.modByMonic a₁ U₂ := by rw [hdm]
      _ = U₂ * Polynomial.divByMonic a₁ U₂ := by ring
  have hU₂_dvd_V2 : U₂ ∣ FCurve - V₂ ^ 2 := by
    have heq : FCurve - V₂ ^ 2 = (FCurve - a₁ ^ 2) + (a₁ - V₂) * (a₁ + V₂) := by ring
    rw [heq]
    exact dvd_add hU₂_dvd_a1 (dvd_mul_of_dvd_left hV₂_sub _)
  have hdegV₂ : V₂ = 0 ∨ V₂.natDegree < U₂.natDegree := by
    by_cases h0 : V₂ = 0
    · exact Or.inl h0
    · right
      have hlt : V₂.degree < U₂.degree := Polynomial.degree_modByMonic_lt a₁ hU₂_monic
      exact (Polynomial.natDegree_lt_natDegree_iff h0).mpr hlt
  let m' : Mumford FCurve :=
    { U := U₂
      V := V₂
      monic := hU₂_monic
      degU := hU₂_deg
      degV := hdegV₂
      dvd := hU₂_dvd_V2 }
  have hm'_eq : m'.toIdeal = pairIdeal U₂ a₁ :=
    (pairIdeal_eq_of_dvd_sub hU₂_dvd_a1 hV₂_sub).symm
  have hcop_U2_a1 : IsCoprime U₂ a₁ := by
    set g := EuclideanDomain.gcd U₂ a₁ with hg_def
    have hgU₂ : g ∣ U₂ := EuclideanDomain.gcd_dvd_left U₂ a₁
    have hga₁ : g ∣ a₁ := EuclideanDomain.gcd_dvd_right U₂ a₁
    have hg_sq_F : g * g ∣ FCurve := by
      have hF : FCurve = a₁ ^ 2 - Polynomial.C κ * m.U * U₂ ^ 2 := by
        rw [← hnorm2]; ring
      rw [hF, sq, sq]
      exact dvd_sub (mul_dvd_mul hga₁ hga₁)
        (dvd_mul_of_dvd_right (mul_dvd_mul hgU₂ hgU₂) _)
    have hg_unit : IsUnit g := squarefree_FCurve g hg_sq_F
    rcases hg_unit.exists_left_inv with ⟨inv, hinv⟩
    refine ⟨inv * EuclideanDomain.gcdA U₂ a₁, inv * EuclideanDomain.gcdB U₂ a₁, ?_⟩
    have hbez : g = U₂ * EuclideanDomain.gcdA U₂ a₁ + a₁ * EuclideanDomain.gcdB U₂ a₁ := by
      rw [hg_def]
      exact EuclideanDomain.gcd_eq_gcd_ab U₂ a₁
    calc inv * EuclideanDomain.gcdA U₂ a₁ * U₂ + inv * EuclideanDomain.gcdB U₂ a₁ * a₁
        = inv * (U₂ * EuclideanDomain.gcdA U₂ a₁ + a₁ * EuclideanDomain.gcdB U₂ a₁) := by ring
      _ = inv * g := by rw [← hbez]
      _ = 1 := hinv
  have hcop_sq : IsCoprime (U₂ ^ 2) ((Polynomial.C (2 : ℚ) * a₁) ^ 2) := by
    have hcop2 : IsCoprime U₂ (Polynomial.C (2 : ℚ) * a₁) := by
      rcases hcop_U2_a1 with ⟨α, β, hαβ⟩
      refine ⟨α, Polynomial.C (1 / 2 : ℚ) * β, ?_⟩
      have h2 : Polynomial.C (1 / 2 : ℚ) * Polynomial.C (2 : ℚ) = 1 := by
        rw [← map_mul]; norm_num
      calc α * U₂ + Polynomial.C (1 / 2 : ℚ) * β * (Polynomial.C (2 : ℚ) * a₁)
          = α * U₂ + (Polynomial.C (1 / 2 : ℚ) * Polynomial.C (2 : ℚ)) * (β * a₁) := by ring
        _ = α * U₂ + β * a₁ := by rw [h2, one_mul]
        _ = 1 := hαβ
    exact (hcop2.pow_left).pow_right
  set z : CoordRing FCurve := CoordRing.genW + CoordRing.ofPoly a₁
  have hz_ne : z ≠ 0 := by
    intro h0
    have him := congrArg CoordRing.im h0
    simp [z, CoordRing.genW] at him
  have hz_mem_m : z ∈ m.toIdeal := by
    rw [Mumford.toIdeal_eq_pairIdeal, mem_pairIdeal_iff m.dvd]
    simpa [z, CoordRing.genW] using hU_dvd
  have hz_mem_neg : z ∈ pairIdeal (F := FCurve) U₂ (-a₁) := by
    have hzeq : z = CoordRing.genW - CoordRing.ofPoly (-a₁) := by
      apply CoordRing.ext <;> simp [z, CoordRing.genW]
    rw [hzeq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hU₂_sq_mem : CoordRing.ofPoly (F := FCurve) (U₂ ^ 2) ∈ pairIdeal (F := FCurve) U₂ (-a₁) ^ 2 := by
    rw [sq, sq, map_mul]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert _ _))
  have hz_sq_mem : z ^ 2 ∈ pairIdeal (F := FCurve) U₂ (-a₁) ^ 2 := by
    rw [sq, sq]
    exact Ideal.mul_mem_mul hz_mem_neg hz_mem_neg
  let J : Ideal (CoordRing FCurve) := m.toIdeal * pairIdeal (F := FCurve) U₂ (-a₁) ^ 2
  have h1_mem_J : CoordRing.ofPoly (F := FCurve) (U₂ ^ 2) * z ∈ J := by
    rw [mul_comm]
    exact Ideal.mul_mem_mul hz_mem_m hU₂_sq_mem
  have h2_mem_J : CoordRing.ofPoly (F := FCurve) ((Polynomial.C (2 : ℚ) * a₁) ^ 2) * z ∈ J := by
    have hz_id :
        CoordRing.ofPoly (F := FCurve) ((Polynomial.C (2 : ℚ) * a₁) ^ 2) * z =
          z * z ^ 2
          + CoordRing.ofPoly (Polynomial.C κ * m.U) * (CoordRing.ofPoly (U₂ ^ 2) * z)
          + CoordRing.ofPoly (Polynomial.C (2 : ℚ) * a₁ * Polynomial.C κ) *
              (CoordRing.ofPoly m.U * CoordRing.ofPoly (U₂ ^ 2)) := by
      have hz_mul_conj : z * CoordRing.conj z =
          CoordRing.ofPoly (Polynomial.C κ * m.U * U₂ ^ 2) := by
        rw [CoordRing.mul_conj]
        congr 1
        simp only [CoordRing.normPoly, z, CoordRing.add_re, CoordRing.add_im, CoordRing.genW,
          CoordRing.ofPoly_re, CoordRing.ofPoly_im, zero_add, add_zero, one_pow, one_mul]
        exact hnorm2
      have hz_add_conj : z + CoordRing.conj z =
          CoordRing.ofPoly (Polynomial.C (2 : ℚ) * a₁) := by
        apply CoordRing.ext
        · simp only [CoordRing.add_re, CoordRing.conj_re, z, CoordRing.genW, CoordRing.ofPoly_re,
            zero_add, map_ofNat]
          ring
        · simp only [CoordRing.add_im, CoordRing.conj_im, z, CoordRing.genW, CoordRing.ofPoly_im]
          ring
      calc CoordRing.ofPoly (F := FCurve) ((Polynomial.C (2 : ℚ) * a₁) ^ 2) * z
          = (z + CoordRing.conj z) ^ 2 * z := by rw [map_pow, hz_add_conj]
        _ = z * z ^ 2 + (z * CoordRing.conj z) * z + (z + CoordRing.conj z) * (z * CoordRing.conj z) := by
            ring
        _ = z * z ^ 2
            + CoordRing.ofPoly (Polynomial.C κ * m.U * U₂ ^ 2) * z
            + CoordRing.ofPoly (Polynomial.C (2 : ℚ) * a₁) *
                CoordRing.ofPoly (Polynomial.C κ * m.U * U₂ ^ 2) := by
            rw [hz_mul_conj, hz_add_conj]
        _ = z * z ^ 2
            + CoordRing.ofPoly (Polynomial.C κ * m.U) * (CoordRing.ofPoly (U₂ ^ 2) * z)
            + CoordRing.ofPoly (Polynomial.C (2 : ℚ) * a₁ * Polynomial.C κ) *
                (CoordRing.ofPoly m.U * CoordRing.ofPoly (U₂ ^ 2)) := by
            simp only [map_mul]
            ring
    rw [hz_id]
    have ht1 : z * z ^ 2 ∈ J := Ideal.mul_mem_mul hz_mem_m hz_sq_mem
    have ht2 : CoordRing.ofPoly (F := FCurve) (Polynomial.C κ * m.U) *
        (CoordRing.ofPoly (U₂ ^ 2) * z) ∈ J :=
      Ideal.mul_mem_left J _ h1_mem_J
    have ht3 : CoordRing.ofPoly (F := FCurve) (Polynomial.C (2 : ℚ) * a₁ * Polynomial.C κ) *
        (CoordRing.ofPoly m.U * CoordRing.ofPoly (U₂ ^ 2)) ∈ J :=
      Ideal.mul_mem_left J _ (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) hU₂_sq_mem)
    exact Ideal.add_mem J (Ideal.add_mem J ht1 ht2) ht3
  have hz_mem_J : z ∈ J := by
    rcases hcop_sq with ⟨α, β, hαβ⟩
    have h1 : z = CoordRing.ofPoly α * (CoordRing.ofPoly (U₂ ^ 2) * z) +
        CoordRing.ofPoly β * (CoordRing.ofPoly ((Polynomial.C (2 : ℚ) * a₁) ^ 2) * z) := by
      calc z = (1 : CoordRing FCurve) * z := (one_mul z).symm
        _ = CoordRing.ofPoly (α * U₂ ^ 2 + β * (Polynomial.C (2 : ℚ) * a₁) ^ 2) * z := by
            rw [hαβ, map_one]
        _ = CoordRing.ofPoly α * (CoordRing.ofPoly (U₂ ^ 2) * z) +
            CoordRing.ofPoly β * (CoordRing.ofPoly ((Polynomial.C (2 : ℚ) * a₁) ^ 2) * z) := by
            rw [map_add, map_mul, map_mul]; ring
    rw [h1]
    exact Ideal.add_mem J (Ideal.mul_mem_left J _ h1_mem_J) (Ideal.mul_mem_left J _ h2_mem_J)
  have hle_J : Ideal.span {z} ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr hz_mem_J
  have hJ_ne : J ≠ ⊥ := mul_ne_zero m.toIdeal_ne_bot (pow_ne_zero 2 (pairIdeal_ne_bot hU₂_monic.ne_zero))
  have hconj_eq : Ideal.span {z} * (Ideal.span {z}).map CoordRing.conj =
      J * J.map CoordRing.conj := by
    have h1 : Ideal.span {z} * (Ideal.span {z}).map CoordRing.conj =
        Ideal.span {CoordRing.ofPoly (F := FCurve) (m.U * U₂ ^ 2)} := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
        CoordRing.mul_conj]
      have hn : CoordRing.normPoly z = Polynomial.C κ * (m.U * U₂ ^ 2) := by
        simp only [CoordRing.normPoly, z, CoordRing.add_re, CoordRing.add_im, CoordRing.genW,
          CoordRing.ofPoly_re, CoordRing.ofPoly_im, zero_add, add_zero, one_pow, one_mul]
        rw [hnorm2]; ring
      rw [hn, map_mul]
      have hunitκ : IsUnit (CoordRing.ofPoly (F := FCurve) (Polynomial.C κ)) :=
        (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hκ_ne)).map CoordRing.ofPoly
      refine Ideal.span_singleton_eq_span_singleton.mpr ⟨hunitκ.unit⁻¹, ?_⟩
      calc CoordRing.ofPoly (F := FCurve) (Polynomial.C κ) *
              CoordRing.ofPoly (m.U * U₂ ^ 2) * ↑hunitκ.unit⁻¹
          = (CoordRing.ofPoly (F := FCurve) (Polynomial.C κ) * ↑hunitκ.unit⁻¹) *
              CoordRing.ofPoly (m.U * U₂ ^ 2) := by ring
        _ = 1 * CoordRing.ofPoly (m.U * U₂ ^ 2) := by rw [hunitκ.mul_val_inv]
        _ = CoordRing.ofPoly (m.U * U₂ ^ 2) := one_mul _
    have h2 : J * J.map CoordRing.conj =
        Ideal.span {CoordRing.ofPoly (F := FCurve) (m.U * U₂ ^ 2)} := by
      dsimp only [J]
      rw [Ideal.map_mul, Ideal.map_pow, Mumford.toIdeal_eq_pairIdeal, pairIdeal_map_conj,
        pairIdeal_map_conj, neg_neg]
      have hdiv_neg : U₂ ∣ FCurve - (-a₁) ^ 2 := by simpa using hU₂_dvd_a1
      calc pairIdeal m.U m.V * pairIdeal U₂ (-a₁) ^ 2 *
            (pairIdeal m.U (-m.V) * pairIdeal U₂ a₁ ^ 2)
          = (pairIdeal m.U m.V * pairIdeal m.U (-m.V)) *
            (pairIdeal U₂ (-a₁) * pairIdeal U₂ a₁) ^ 2 := by ring
        _ = Ideal.span {CoordRing.ofPoly m.U} * Ideal.span {CoordRing.ofPoly U₂} ^ 2 := by
            rw [pairIdeal_mul_conj squarefree_FCurve m.dvd]
            have hneg_a : -(-a₁) = a₁ := neg_neg a₁
            conv_lhs => rhs; arg 1; rhs; rw [← hneg_a]
            rw [pairIdeal_mul_conj squarefree_FCurve hdiv_neg]
        _ = Ideal.span {CoordRing.ofPoly (m.U * U₂ ^ 2)} := by
            rw [sq, Ideal.span_singleton_mul_span_singleton,
              Ideal.span_singleton_mul_span_singleton, ← map_mul, ← map_mul, ← sq]
    rw [h1, h2]
  have hspan_eq : Ideal.span {z} = J := eq_of_le_of_mul_conj_eq hJ_ne hle_J hconj_eq
  refine ⟨m', CoordRing.ofPoly (U₂ ^ 2), z, ?_, hz_ne, ?_⟩
  · intro h0
    exact pow_ne_zero 2 hU₂_monic.ne_zero (CoordRing.ofPoly_injective (by rw [h0, map_zero]))
  · rw [hspan_eq, hm'_eq]
    dsimp only [J]
    have hdiv_neg : U₂ ∣ FCurve - (-a₁) ^ 2 := by simpa using hU₂_dvd_a1
    calc Ideal.span {CoordRing.ofPoly (U₂ ^ 2)} * m.toIdeal
        = m.toIdeal * (Ideal.span {CoordRing.ofPoly U₂}) ^ 2 := by
            rw [sq, sq, map_mul, Ideal.span_singleton_mul_span_singleton, mul_comm]
      _ = m.toIdeal * (pairIdeal U₂ (-a₁) * pairIdeal U₂ a₁) ^ 2 := by
            have hneg_a : -(-a₁) = a₁ := neg_neg a₁
            conv_rhs => rhs; arg 1; rhs; rw [← hneg_a]
            rw [pairIdeal_mul_conj squarefree_FCurve hdiv_neg]
      _ = m.toIdeal * pairIdeal U₂ (-a₁) ^ 2 * pairIdeal U₂ a₁ ^ 2 := by ring

lemma exists_ne_zero_ker_fin {k : ℕ} (L : (Fin (k + 1) → ℚ) →ₗ[ℚ] (Fin k → ℚ)) :
    ∃ v : Fin (k + 1) → ℚ, v ≠ 0 ∧ L v = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact h v hv0 (LinearMap.mem_ker.mp hv)
  have hle : Module.finrank ℚ (Fin (k + 1) → ℚ) ≤ Module.finrank ℚ (Fin k → ℚ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Fintype.card_fin] at hle
  omega

lemma X_dvd_iff_eval_zero {p : Polynomial ℚ} : Polynomial.X ∣ p ↔ p.eval 0 = 0 := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]

lemma coeff_mul_add_natDegree_le {p q : Polynomial ℚ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : m < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : n < x.2 := by
        have hne' : x.1 ≠ m ∨ x.2 ≠ n := by
          by_contra h
          push Not at h
          exact hne (Prod.ext h.1 h.2)
        omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro h
    exfalso
    exact h (Finset.mem_antidiagonal.mpr rfl)

lemma modByMonic_eq_zero_of_coeff_zero {p M : Polynomial ℚ} (hM : M.Monic)
    (hcoeff : ∀ i : Fin M.natDegree, (Polynomial.modByMonic p M).coeff i.1 = 0) :
    M ∣ p := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hM]
  ext n
  rw [coeff_zero]
  by_cases hlt : n < M.natDegree
  · exact hcoeff ⟨n, hlt⟩
  · by_cases h0 : Polynomial.modByMonic p M = 0
    · rw [h0, coeff_zero]
    · have hdeg : (Polynomial.modByMonic p M).natDegree < M.natDegree :=
        (Polynomial.natDegree_lt_natDegree_iff h0).mpr (Polynomial.degree_modByMonic_lt p hM)
      exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma poly_deg_two_of_coeffs (v0 v1 v2 : ℚ) :
    (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2).natDegree ≤ 2 := by
  compute_degree!

lemma poly_deg_three_of_coeffs (v0 v1 v2 v3 : ℚ) :
    (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2 +
      Polynomial.C v3 * Polynomial.X ^ 3).natDegree ≤ 3 := by
  compute_degree!

lemma coeff_poly3_zero (v0 v1 v2 : ℚ) :
    (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2).coeff 0 = v0 := by
  simp [coeff_X]

lemma coeff_poly3_one (v0 v1 v2 : ℚ) :
    (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2).coeff 1 = v1 := by
  simp

lemma coeff_poly3_two (v0 v1 v2 : ℚ) :
    (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2).coeff 2 = v2 := by
  simp

lemma coeff_poly4_zero (v0 v1 v2 v3 : ℚ) :
    (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2 +
      Polynomial.C v3 * Polynomial.X ^ 3).coeff 0 = v0 := by
  simp [coeff_X]

lemma coeff_poly4_one (v0 v1 v2 v3 : ℚ) :
    (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2 +
      Polynomial.C v3 * Polynomial.X ^ 3).coeff 1 = v1 := by
  simp

lemma coeff_poly4_two (v0 v1 v2 v3 : ℚ) :
    (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2 +
      Polynomial.C v3 * Polynomial.X ^ 3).coeff 2 = v2 := by
  simp

lemma coeff_poly4_three (v0 v1 v2 v3 : ℚ) :
    (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2 +
      Polynomial.C v3 * Polynomial.X ^ 3).coeff 3 = v3 := by
  simp

lemma monic_deg_one_eq_X_sub_C {U : Polynomial ℚ} (hUm : U.Monic) (hdeg : U.natDegree = 1) :
    U = Polynomial.X - Polynomial.C (-U.coeff 0) := by
  ext n
  rcases lt_or_ge n 2 with hlt | hge
  · interval_cases n
    · simp
    · have hlc : U.coeff 1 = 1 := by
        rw [← hdeg]
        exact hUm.coeff_natDegree
      simp [hlc]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have hdeg2 : (Polynomial.X - Polynomial.C (-U.coeff 0)).natDegree < n := by
      rw [natDegree_X_sub_C]; omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg2]

lemma squarefree_or_double_root_of_deg_two {U : Polynomial ℚ} (hUm : U.Monic)
    (hdeg : U.natDegree = 2) :
    Squarefree U ∨ ∃ c : ℚ, U = (Polynomial.X - Polynomial.C c) ^ 2 := by
  by_cases hsq : Squarefree U
  · exact Or.inl hsq
  · right
    unfold Squarefree at hsq
    push Not at hsq
    obtain ⟨d, hd_sq, hd_nu⟩ := hsq
    have hd_ne : d ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_dvd_iff] at hd_sq
      exact hUm.ne_zero hd_sq
    have hd_deg_pos : 0 < d.natDegree := by
      by_contra h0
      have hd0 : d.natDegree = 0 := by omega
      apply hd_nu
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
      intro hc0
      apply hd_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc0, map_zero]
    have h2deg : 2 * d.natDegree ≤ 2 := by
      have hle := Polynomial.natDegree_le_of_dvd hd_sq hUm.ne_zero
      rw [natDegree_mul hd_ne hd_ne, hdeg] at hle
      omega
    have hd_deg1 : d.natDegree = 1 := by omega
    let lc := d.leadingCoeff
    have hlc_ne : lc ≠ 0 := leadingCoeff_ne_zero.mpr hd_ne
    let d₁ := Polynomial.C lc⁻¹ * d
    have hd₁_monic : d₁.Monic := by
      dsimp only [d₁, lc]
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
    have hd₁_deg : d₁.natDegree = 1 := by
      dsimp only [d₁]
      rw [natDegree_C_mul (inv_ne_zero hlc_ne), hd_deg1]
    have hd₁_eq : d₁ = Polynomial.X - Polynomial.C (-d₁.coeff 0) :=
      monic_deg_one_eq_X_sub_C hd₁_monic hd₁_deg
    refine ⟨-d₁.coeff 0, ?_⟩
    have hdvd : (Polynomial.X - Polynomial.C (-d₁.coeff 0)) ^ 2 ∣ U := by
      rw [← hd₁_eq, sq]
      dsimp only [d₁]
      have hsq_eq : Polynomial.C lc⁻¹ * d * (Polynomial.C lc⁻¹ * d) =
          Polynomial.C (lc⁻¹ * lc⁻¹) * (d * d) := by
        rw [map_mul]; ring
      rw [hsq_eq]
      exact (dvd_C_mul_iff (mul_ne_zero (inv_ne_zero hlc_ne) (inv_ne_zero hlc_ne)) _ _).mpr hd_sq
    rcases hdvd with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hUm.ne_zero hq
    have hq_deg : q.natDegree = 0 := by
      have hm := natDegree_mul (pow_ne_zero 2 (monic_X_sub_C (-d₁.coeff 0)).ne_zero) hq_ne
      rw [← hq, hdeg, natDegree_pow, natDegree_X_sub_C] at hm
      omega
    have hq_monic : q.Monic := by
      have h1 : (Polynomial.X - Polynomial.C (-d₁.coeff 0)) ^ 2 |>.Monic :=
        (monic_X_sub_C _).pow 2
      have hlc : U.leadingCoeff = ((Polynomial.X - Polynomial.C (-d₁.coeff 0)) ^ 2).leadingCoeff *
          q.leadingCoeff := by
        rw [hq, leadingCoeff_mul]
      rw [hUm.leadingCoeff, h1.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq1, mul_one]

/-- Cassels's kernel theorem: if the signed Mumford polynomial is a square modulo `FCurve`,
    then the Mumford ideal is equivalent to the square of another Mumford ideal. -/
theorem exists_sq_of_poly_square_mod_FCurve (m : Mumford FCurve)
    (hr : ∃ r : Polynomial ℚ, FCurve ∣ r ^ 2 - (if m.U.natDegree = 1 then -m.U else m.U)) :
    ∃ m' : Mumford FCurve, IdealEquiv m.toIdeal (m'.toIdeal ^ 2) := by
  have hdegle := m.degU
  interval_cases hdeg : m.U.natDegree
  · -- Degree 0: `m.U = 1`, trivial.
    have hU1 : m.U = 1 := Polynomial.eq_one_of_monic_natDegree_zero m.monic hdeg
    have hV0 : m.V = 0 := by
      rcases m.degV with h | h
      · exact h
      · omega
    refine ⟨zero_mumford, ?_⟩
    have hm_top : m.toIdeal = ⊤ := by
      rw [Ideal.eq_top_iff_one, Mumford.toIdeal_eq_pairIdeal, hU1]
      exact Ideal.subset_span (Set.mem_insert _ _)
    rw [hm_top, zero_mumford_toIdeal, sq, Ideal.mul_top]
    exact IdealEquiv.refl _
  · -- Degree 1: `m.U = X - C c`.
    simp only [↓reduceIte, sub_neg_eq_add] at hr
    obtain ⟨r, hr⟩ := hr
    set c : ℚ := -m.U.coeff 0
    have hU_eq : m.U = Polynomial.X - Polynomial.C c := monic_deg_one_eq_X_sub_C m.monic hdeg
    by_cases hc0 : c = 0
    · exfalso
      rw [hc0, map_zero, sub_zero] at hU_eq
      rw [hU_eq] at hr
      exact not_poly_sq_neg_X_mod_FCurve ⟨r, hr⟩
    · -- `c ≠ 0`: 6 linear equations in 7 unknowns `(a0, a1, a2, b, u0, u1, u2)`.
      let aOf : (Fin 7 → ℚ) →ₗ[ℚ] Polynomial ℚ :=
        { toFun := fun v =>
            Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
              Polynomial.C (v 2) * Polynomial.X ^ 2
          map_add' := fun v w => by simp only [Pi.add_apply, map_add]; ring
          map_smul' := fun s v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
              map_mul]
            ring }
      let uOf : (Fin 7 → ℚ) →ₗ[ℚ] Polynomial ℚ :=
        { toFun := fun v =>
            Polynomial.C (v 4) + Polynomial.C (v 5) * Polynomial.X +
              Polynomial.C (v 6) * Polynomial.X ^ 2
          map_add' := fun v w => by simp only [Pi.add_apply, map_add]; ring
          map_smul' := fun s v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
              map_mul]
            ring }
      let L : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) :=
        { toFun := fun v i =>
            if hi : i.1 < 5 then
              (Polynomial.modByMonic (aOf v - r * uOf v) FCurve).coeff i.1
            else
              (aOf v).eval c + v 3 * m.V.eval c
          map_add' := fun v w => by
            ext i
            dsimp only [Pi.add_apply]
            split_ifs with hi
            · have heq : aOf (v + w) - r * uOf (v + w) =
                  (aOf v - r * uOf v) + (aOf w - r * uOf w) := by
                rw [map_add, map_add]; ring
              rw [heq, Polynomial.add_modByMonic, coeff_add]
            · rw [map_add, eval_add]; ring
          map_smul' := fun s v => by
            ext i
            dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs with hi
            · have heq : aOf (s • v) - r * uOf (s • v) = s • (aOf v - r * uOf v) := by
                rw [map_smul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
                  Polynomial.smul_eq_C_mul]
                ring
              rw [heq, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul, coeff_C_mul]
            · rw [map_smul, Polynomial.smul_eq_C_mul, eval_mul, eval_C]; ring }
      obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_ker_fin L
      set a := aOf v
      set b := v 3
      set U' := uOf v
      have hF_dvd_mod : FCurve ∣ a - r * U' := by
        refine modByMonic_eq_zero_of_coeff_zero FCurve_monic ?_
        intro i
        have hi5 : i.1 < 5 := by rw [← FCurve_natDegree]; exact i.2
        have h0 := congrFun hv_ker ⟨i.1, by omega⟩
        simpa [L, hi5, a, U'] using h0
      have heval_c : a.eval c + b * m.V.eval c = 0 := by
        have h0 := congrFun hv_ker ⟨5, by omega⟩
        simpa [L, a, b] using h0
      have hU_dvd_ab : m.U ∣ a + Polynomial.C b * m.V := by
        rw [hU_eq, Polynomial.dvd_iff_isRoot, IsRoot, eval_add, eval_mul, eval_C]
        exact heval_c
      have hU_dvd_norm : m.U ∣ a ^ 2 - (Polynomial.C b) ^ 2 * FCurve := by
        have h1 : a ^ 2 - (Polynomial.C b) ^ 2 * FCurve =
            (a + Polynomial.C b * m.V) * (a - Polynomial.C b * m.V) +
              (Polynomial.C b) ^ 2 * (m.V ^ 2 - FCurve) := by ring
        rw [h1]
        have hm' : m.U ∣ m.V ^ 2 - FCurve := by
          have : m.V ^ 2 - FCurve = -(FCurve - m.V ^ 2) := by ring
          rw [this]; exact dvd_neg.mpr m.dvd
        exact dvd_add (dvd_mul_of_dvd_left hU_dvd_ab _) (dvd_mul_of_dvd_right hm' _)
      have hU_dvd_neg : -m.U ∣ a ^ 2 - (Polynomial.C b) ^ 2 * FCurve := neg_dvd.mpr hU_dvd_norm
      obtain ⟨W, hW⟩ := hU_dvd_neg
      have hF_dvd_prod : FCurve ∣ m.U * (W - U' ^ 2) := by
        have h1 : (-m.U) * (W - U' ^ 2) =
            (a - r * U') * (a + r * U') + (r ^ 2 + m.U) * U' ^ 2 -
              (Polynomial.C b) ^ 2 * FCurve := by
          rw [mul_sub, ← hW]; ring
        have h2 : FCurve ∣ (-m.U) * (W - U' ^ 2) := by
          rw [h1]
          exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hF_dvd_mod _) (dvd_mul_of_dvd_left hr _))
            (dvd_mul_left FCurve _)
        have h3 : m.U * (W - U' ^ 2) = -((-m.U) * (W - U' ^ 2)) := by ring
        rw [h3]; exact dvd_neg.mpr h2
      have hcop_UF : IsCoprime m.U FCurve := by
        change IsCoprime m.U (Polynomial.X * qU)
        refine IsCoprime.mul_right ?_ (isCoprime_qU_of_natDegree_le_two m.monic.ne_zero m.degU)
        refine ⟨Polynomial.C (-c⁻¹), Polynomial.C c⁻¹, ?_⟩
        rw [hU_eq]
        have h1 : Polynomial.C (-c⁻¹) * Polynomial.C c = -1 := by
          rw [← map_mul, neg_mul, inv_mul_cancel₀ hc0, map_neg, map_one]
        have h2 : Polynomial.C (-c⁻¹) + Polynomial.C c⁻¹ = 0 := by
          rw [← map_add, neg_add_cancel, map_zero]
        calc Polynomial.C (-c⁻¹) * (Polynomial.X - Polynomial.C c) + Polynomial.C c⁻¹ * Polynomial.X
            = (Polynomial.C (-c⁻¹) + Polynomial.C c⁻¹) * Polynomial.X -
                Polynomial.C (-c⁻¹) * Polynomial.C c := by ring
          _ = 1 := by rw [h1, h2]; ring
      have hF_dvd_diff : FCurve ∣ W - U' ^ 2 := hcop_UF.symm.dvd_of_dvd_mul_left hF_dvd_prod
      have hW_deg : W.natDegree ≤ 4 := by
        by_cases hW0 : W = 0
        · rw [hW0]; simp
        · have hdeg_lhs : (a ^ 2 - (Polynomial.C b) ^ 2 * FCurve).natDegree ≤ 5 := by
            have ha_deg : a.natDegree ≤ 2 := poly_deg_two_of_coeffs (v 0) (v 1) (v 2)
            have h1 : (a ^ 2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
            have h2 : ((Polynomial.C b) ^ 2 * FCurve).natDegree ≤ 5 := by
              by_cases hb0 : b = 0
              · rw [hb0, map_zero, zero_pow two_ne_zero, zero_mul]; simp
              · rw [← map_pow, natDegree_C_mul (pow_ne_zero 2 hb0), FCurve_natDegree]
            exact le_trans (natDegree_sub_le _ _) (max_le (by omega) h2)
          have hdeg_rhs : ((-m.U) * W).natDegree = 1 + W.natDegree := by
            rw [natDegree_mul (neg_ne_zero.mpr m.monic.ne_zero) hW0, natDegree_neg, hdeg]
          rw [hW, hdeg_rhs] at hdeg_lhs
          omega
      have hU'_deg : U'.natDegree ≤ 2 := poly_deg_two_of_coeffs (v 4) (v 5) (v 6)
      have hW_eq : W = U' ^ 2 := by
        by_contra hne
        have hsub_ne : W - U' ^ 2 ≠ 0 := sub_ne_zero.mpr hne
        have hle5 : 5 ≤ (W - U' ^ 2).natDegree := by
          rw [← FCurve_natDegree]
          exact Polynomial.natDegree_le_of_dvd hF_dvd_diff hsub_ne
        have hle4 : (W - U' ^ 2).natDegree ≤ 4 := by
          have h1 : (U' ^ 2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
          exact le_trans (natDegree_sub_le _ _) (max_le hW_deg h1)
        omega
      have hnorm_eq : a ^ 2 - (Polynomial.C b) ^ 2 * FCurve = -m.U * U' ^ 2 := by
        rw [hW, hW_eq]
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [hb0, map_zero, zero_pow two_ne_zero, zero_mul, sub_zero] at hnorm_eq
        have hU'0 : U' = 0 := by
          by_contra hU'ne
          have ha_ne : a ≠ 0 := by
            intro ha0
            rw [ha0, zero_pow two_ne_zero] at hnorm_eq
            exact mul_ne_zero (neg_ne_zero.mpr m.monic.ne_zero) (pow_ne_zero 2 hU'ne) hnorm_eq.symm
          have h1 : (a ^ 2).natDegree = 2 * a.natDegree := natDegree_pow _ _
          have h2 : (-m.U * U' ^ 2).natDegree = 1 + 2 * U'.natDegree := by
            rw [natDegree_mul (neg_ne_zero.mpr m.monic.ne_zero) (pow_ne_zero 2 hU'ne),
              natDegree_neg, hdeg, natDegree_pow]
          rw [hnorm_eq] at h1
          omega
        have ha0 : a = 0 := by
          rw [hU'0, zero_pow two_ne_zero, mul_zero] at hnorm_eq
          exact eq_zero_of_pow_eq_zero hnorm_eq
        apply hv_ne
        ext i
        fin_cases i
        · simpa [a, aOf, coeff_poly3_zero] using congrArg (fun p : Polynomial ℚ => p.coeff 0) ha0
        · simpa [a, aOf, coeff_poly3_one] using congrArg (fun p : Polynomial ℚ => p.coeff 1) ha0
        · simpa [a, aOf, coeff_poly3_two] using congrArg (fun p : Polynomial ℚ => p.coeff 2) ha0
        · exact hb0
        · simpa [U', uOf, coeff_poly3_zero] using congrArg (fun p : Polynomial ℚ => p.coeff 0) hU'0
        · simpa [U', uOf, coeff_poly3_one] using congrArg (fun p : Polynomial ℚ => p.coeff 1) hU'0
        · simpa [U', uOf, coeff_poly3_two] using congrArg (fun p : Polynomial ℚ => p.coeff 2) hU'0
      let a₁ : Polynomial ℚ := Polynomial.C b⁻¹ * a
      let U₁ : Polynomial ℚ := Polynomial.C b⁻¹ * U'
      have hU₁_deg : U₁.natDegree ≤ 2 := by
        dsimp only [U₁]
        rw [natDegree_C_mul (inv_ne_zero hb_ne)]
        exact hU'_deg
      have hnorm₁ : a₁ ^ 2 - FCurve = Polynomial.C (-1 : ℚ) * m.U * U₁ ^ 2 := by
        dsimp only [a₁, U₁]
        have hinv : Polynomial.C b⁻¹ ^ 2 * Polynomial.C b ^ 2 = 1 := by
          rw [← mul_pow, ← map_mul, inv_mul_cancel₀ hb_ne, map_one, one_pow]
        calc (Polynomial.C b⁻¹ * a) ^ 2 - FCurve
            = Polynomial.C b⁻¹ ^ 2 * (a ^ 2 - Polynomial.C b ^ 2 * FCurve) := by
                rw [mul_pow, mul_sub, ← mul_assoc, hinv, one_mul]
          _ = Polynomial.C b⁻¹ ^ 2 * (-m.U * U' ^ 2) := by rw [hnorm_eq]
          _ = Polynomial.C (-1 : ℚ) * m.U * (Polynomial.C b⁻¹ * U') ^ 2 := by
                rw [map_neg, map_one, mul_pow]; ring
      have hU_dvd₁ : m.U ∣ a₁ + m.V := by
        dsimp only [a₁]
        have h1 : Polynomial.C b⁻¹ * (a + Polynomial.C b * m.V) = Polynomial.C b⁻¹ * a + m.V := by
          have hinv : Polynomial.C b⁻¹ * Polynomial.C b = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hb_ne, map_one]
          rw [mul_add, ← mul_assoc, hinv, one_mul]
        rw [← h1]
        exact dvd_mul_of_dvd_right hU_dvd_ab _
      exact exists_sq_of_cassels_eq m (by norm_num) hU₁_deg hnorm₁ hU_dvd₁
  · -- Degree 2: either double root or squarefree (`U(0) ≠ 0` vs `U(0) = 0`).
    simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hr
    obtain ⟨r, hr⟩ := hr
    rcases squarefree_or_double_root_of_deg_two m.monic hdeg with hsqU | ⟨c, hU_sq⟩
    · -- `m.U` is squarefree of degree 2.
      let aOf : (Fin 8 → ℚ) →ₗ[ℚ] Polynomial ℚ :=
        { toFun := fun v =>
            Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
              Polynomial.C (v 2) * Polynomial.X ^ 2 + Polynomial.C (v 3) * Polynomial.X ^ 3
          map_add' := fun v w => by simp only [Pi.add_apply, map_add]; ring
          map_smul' := fun s v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
              map_mul]
            ring }
      let uOf : (Fin 8 → ℚ) →ₗ[ℚ] Polynomial ℚ :=
        { toFun := fun v =>
            Polynomial.C (v 5) + Polynomial.C (v 6) * Polynomial.X +
              Polynomial.C (v 7) * Polynomial.X ^ 2
          map_add' := fun v w => by simp only [Pi.add_apply, map_add]; ring
          map_smul' := fun s v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
              map_mul]
            ring }
      have finish_deg2 :
          ∀ v : Fin 8 → ℚ, v ≠ 0 →
            m.U ∣ aOf v + Polynomial.C (v 4) * m.V →
            (aOf v) ^ 2 - (Polynomial.C (v 4)) ^ 2 * FCurve = m.U * (uOf v) ^ 2 →
            ∃ m' : Mumford FCurve, IdealEquiv m.toIdeal (m'.toIdeal ^ 2) := by
        intro v hv_ne hU_dvd_ab hnorm_eq
        set a := aOf v
        set b := v 4
        set U' := uOf v
        have hU'_deg : U'.natDegree ≤ 2 := poly_deg_two_of_coeffs (v 5) (v 6) (v 7)
        have hb_ne : b ≠ 0 := by
          intro hb0
          rw [hb0, map_zero, zero_pow two_ne_zero, zero_mul, sub_zero] at hnorm_eq
          have hU'0 : U' = 0 := by
            by_contra hU'ne
            set g := EuclideanDomain.gcd a U' with hg_def
            have hg_ne : g ≠ 0 := by
              intro h0
              exact hU'ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right a U'))
            obtain ⟨a₀, ha₀⟩ := EuclideanDomain.gcd_dvd_left a U'
            obtain ⟨u₀, hu₀⟩ := EuclideanDomain.gcd_dvd_right a U'
            rw [← hg_def] at ha₀ hu₀
            have hcop : IsCoprime a₀ u₀ := by
              refine ⟨EuclideanDomain.gcdA a U', EuclideanDomain.gcdB a U', ?_⟩
              have hbez : g = a * EuclideanDomain.gcdA a U' + U' * EuclideanDomain.gcdB a U' := by
                rw [hg_def]; exact EuclideanDomain.gcd_eq_gcd_ab a U'
              have hmul : g * (EuclideanDomain.gcdA a U' * a₀ + EuclideanDomain.gcdB a U' * u₀) =
                  g * 1 := by
                calc g * (EuclideanDomain.gcdA a U' * a₀ + EuclideanDomain.gcdB a U' * u₀)
                    = (g * a₀) * EuclideanDomain.gcdA a U' + (g * u₀) * EuclideanDomain.gcdB a U' := by ring
                  _ = a * EuclideanDomain.gcdA a U' + U' * EuclideanDomain.gcdB a U' := by rw [← ha₀, ← hu₀]
                  _ = g * 1 := by rw [← hbez, mul_one]
              exact mul_left_cancel₀ hg_ne hmul
            have hred : a₀ ^ 2 = m.U * u₀ ^ 2 := by
              apply mul_left_cancel₀ (pow_ne_zero 2 hg_ne)
              calc g ^ 2 * a₀ ^ 2 = (g * a₀) ^ 2 := by ring
                _ = a ^ 2 := by rw [← ha₀]
                _ = m.U * U' ^ 2 := hnorm_eq
                _ = m.U * (g * u₀) ^ 2 := by rw [hu₀]
                _ = g ^ 2 * (m.U * u₀ ^ 2) := by ring
            have hu₀_dvd : u₀ ^ 2 ∣ a₀ ^ 2 := ⟨m.U, by rw [hred, mul_comm]⟩
            have hcop2 : IsCoprime (a₀ ^ 2) (u₀ ^ 2) := (hcop.pow_left).pow_right
            have hu₀_unit : IsUnit (u₀ ^ 2) := by
              rcases hcop2 with ⟨α, β, hαβ⟩
              have h1 : u₀ ^ 2 ∣ 1 := by
                rw [← hαβ]
                exact dvd_add (dvd_mul_of_dvd_right hu₀_dvd α) (dvd_mul_left _ β)
              exact isUnit_of_dvd_one h1
            rcases hu₀_unit.exists_left_inv with ⟨uinv, huinv⟩
            have ha₀_sq_dvd : a₀ * a₀ ∣ m.U := ⟨uinv, by
              calc m.U = m.U * 1 := (mul_one _).symm
                _ = m.U * (uinv * u₀ ^ 2) := by rw [huinv]
                _ = (m.U * u₀ ^ 2) * uinv := by ring
                _ = a₀ * a₀ * uinv := by rw [← hred, sq]⟩
            have ha₀_unit : IsUnit a₀ := hsqU a₀ ha₀_sq_dvd
            have ha₀_deg : a₀.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit ha₀_unit
            have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, mul_zero] at hu₀; exact hU'ne hu₀
            have hdeg_eq : 2 * a₀.natDegree = 2 + 2 * u₀.natDegree := by
              have h1 : (a₀ ^ 2).natDegree = 2 * a₀.natDegree := natDegree_pow _ _
              have h2 : (m.U * u₀ ^ 2).natDegree = 2 + 2 * u₀.natDegree := by
                rw [natDegree_mul m.monic.ne_zero (pow_ne_zero 2 hu₀_ne), hdeg, natDegree_pow]
              rw [← h1, hred, h2]
            omega
          have ha0 : a = 0 := by
            rw [hU'0, zero_pow two_ne_zero, mul_zero] at hnorm_eq
            exact eq_zero_of_pow_eq_zero hnorm_eq
          apply hv_ne
          ext i
          fin_cases i
          · simpa [a, aOf, coeff_poly4_zero] using congrArg (fun p : Polynomial ℚ => p.coeff 0) ha0
          · simpa [a, aOf, coeff_poly4_one] using congrArg (fun p : Polynomial ℚ => p.coeff 1) ha0
          · simpa [a, aOf, coeff_poly4_two] using congrArg (fun p : Polynomial ℚ => p.coeff 2) ha0
          · simpa [a, aOf, coeff_poly4_three] using congrArg (fun p : Polynomial ℚ => p.coeff 3) ha0
          · exact hb0
          · simpa [U', uOf, coeff_poly3_zero] using congrArg (fun p : Polynomial ℚ => p.coeff 0) hU'0
          · simpa [U', uOf, coeff_poly3_one] using congrArg (fun p : Polynomial ℚ => p.coeff 1) hU'0
          · simpa [U', uOf, coeff_poly3_two] using congrArg (fun p : Polynomial ℚ => p.coeff 2) hU'0
        let a₁ : Polynomial ℚ := Polynomial.C b⁻¹ * a
        let U₁ : Polynomial ℚ := Polynomial.C b⁻¹ * U'
        have hU₁_deg : U₁.natDegree ≤ 2 := by
          dsimp only [U₁]
          rw [natDegree_C_mul (inv_ne_zero hb_ne)]
          exact hU'_deg
        have hnorm₁ : a₁ ^ 2 - FCurve = Polynomial.C (1 : ℚ) * m.U * U₁ ^ 2 := by
          dsimp only [a₁, U₁]
          have hinv : Polynomial.C b⁻¹ ^ 2 * Polynomial.C b ^ 2 = 1 := by
            rw [← mul_pow, ← map_mul, inv_mul_cancel₀ hb_ne, map_one, one_pow]
          calc (Polynomial.C b⁻¹ * a) ^ 2 - FCurve
              = Polynomial.C b⁻¹ ^ 2 * (a ^ 2 - Polynomial.C b ^ 2 * FCurve) := by
                  rw [mul_pow, mul_sub, ← mul_assoc, hinv, one_mul]
            _ = Polynomial.C b⁻¹ ^ 2 * (m.U * U' ^ 2) := by rw [hnorm_eq]
            _ = Polynomial.C (1 : ℚ) * m.U * (Polynomial.C b⁻¹ * U') ^ 2 := by
                  rw [map_one, mul_pow]; ring
        have hU_dvd₁ : m.U ∣ a₁ + m.V := by
          dsimp only [a₁]
          have h1 : Polynomial.C b⁻¹ * (a + Polynomial.C b * m.V) = Polynomial.C b⁻¹ * a + m.V := by
            have hinv : Polynomial.C b⁻¹ * Polynomial.C b = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hb_ne, map_one]
            rw [mul_add, ← mul_assoc, hinv, one_mul]
          rw [← h1]
          exact dvd_mul_of_dvd_right hU_dvd_ab _
        exact exists_sq_of_cassels_eq m one_ne_zero hU₁_deg hnorm₁ hU_dvd₁
      by_cases hU0 : m.U.eval 0 = 0
      · -- Subcase 2b: `m.U.eval 0 = 0`, so `m.U = X * (X - C c)` with `c ≠ 0`.
        have hX_dvd_U : Polynomial.X ∣ m.U := X_dvd_iff_eval_zero.mpr hU0
        obtain ⟨Q, hQ⟩ := hX_dvd_U
        have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact m.monic.ne_zero hQ
        have hQ_monic : Q.Monic := by
          have hlc : m.U.leadingCoeff = Polynomial.X.leadingCoeff * Q.leadingCoeff := by
            rw [hQ, leadingCoeff_mul]
          rw [m.monic.leadingCoeff, monic_X.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hQ_deg : Q.natDegree = 1 := by
          have hd := natDegree_mul X_ne_zero hQ_ne
          rw [← hQ, hdeg, natDegree_X] at hd
          omega
        set c : ℚ := -Q.coeff 0
        have hQ_eq : Q = Polynomial.X - Polynomial.C c := monic_deg_one_eq_X_sub_C hQ_monic hQ_deg
        have hU_fac : m.U = Polynomial.X * (Polynomial.X - Polynomial.C c) := by rw [hQ, hQ_eq]
        have hc_ne : c ≠ 0 := by
          intro hc0
          rw [hc0, map_zero, sub_zero] at hU_fac
          have huX : IsUnit (Polynomial.X : Polynomial ℚ) := hsqU Polynomial.X (by rw [hU_fac])
          have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit huX
          simp at hdeg0
        have hr0 : r.eval 0 = 0 := by
          rcases hr with ⟨q, hq⟩
          have hev := congrArg (Polynomial.eval 0) hq
          simp only [eval_sub, eval_pow, eval_mul, eval_FCurve, hU0, sub_zero] at hev
          have hF0 : FEval 0 = 0 := by unfold FEval; norm_num
          rw [hF0, zero_mul] at hev
          exact eq_zero_of_pow_eq_zero hev
        have hV0 : m.V.eval 0 = 0 := by
          rcases m.dvd with ⟨q, hq⟩
          have hev := congrArg (Polynomial.eval 0) hq
          simp only [eval_sub, eval_pow, eval_mul, eval_FCurve, hU0, zero_mul] at hev
          have hF0 : FEval 0 = 0 := by unfold FEval; norm_num
          rw [hF0, zero_sub, neg_eq_zero] at hev
          exact eq_zero_of_pow_eq_zero hev
        -- 7 linear equations in 8 unknowns: `a ≡ r U' (mod F)`, `a(c) + b V(c) = 0`, `a₃ = u₂`.
        let L : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) :=
          { toFun := fun v i =>
              if hi : i.1 < 5 then
                (Polynomial.modByMonic (aOf v - r * uOf v) FCurve).coeff i.1
              else if i.1 = 5 then
                (aOf v).eval c + v 4 * m.V.eval c
              else
                v 3 - v 7
            map_add' := fun v w => by
              ext i
              dsimp only [Pi.add_apply]
              split_ifs with hi h5
              · have heq : aOf (v + w) - r * uOf (v + w) =
                    (aOf v - r * uOf v) + (aOf w - r * uOf w) := by
                  rw [map_add, map_add]; ring
                rw [heq, Polynomial.add_modByMonic, coeff_add]
              · rw [map_add, eval_add]; ring
              · ring
            map_smul' := fun s v => by
              ext i
              dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              split_ifs with hi h5
              · have heq : aOf (s • v) - r * uOf (s • v) = s • (aOf v - r * uOf v) := by
                  rw [map_smul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
                    Polynomial.smul_eq_C_mul]
                  ring
                rw [heq, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul, coeff_C_mul]
              · rw [map_smul, Polynomial.smul_eq_C_mul, eval_mul, eval_C]; ring
              · ring }
        obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_ker_fin L
        set a := aOf v
        set b := v 4
        set U' := uOf v
        have hF_dvd_mod : FCurve ∣ a - r * U' := by
          refine modByMonic_eq_zero_of_coeff_zero FCurve_monic ?_
          intro i
          have hi5 : i.1 < 5 := by rw [← FCurve_natDegree]; exact i.2
          have h0 := congrFun hv_ker ⟨i.1, by omega⟩
          simpa [L, hi5, a, U'] using h0
        have ha0 : a.eval 0 = 0 := by
          rcases hF_dvd_mod with ⟨q, hq⟩
          have hev := congrArg (Polynomial.eval 0) hq
          simp only [eval_sub, eval_mul, eval_FCurve, hr0, zero_mul, sub_zero] at hev
          have hF0 : FEval 0 = 0 := by unfold FEval; norm_num
          rw [hF0, zero_mul] at hev
          exact hev
        have heval_c : a.eval c + b * m.V.eval c = 0 := by
          have h0 := congrFun hv_ker ⟨5, by omega⟩
          simpa [L, a, b] using h0
        have hv37 : v 3 = v 7 := by
          have h0 := congrFun hv_ker ⟨6, by omega⟩
          have hsub : v 3 - v 7 = 0 := by simpa [L] using h0
          linarith
        have hU_dvd_ab : m.U ∣ a + Polynomial.C b * m.V := by
          have hX_dvd : Polynomial.X ∣ a + Polynomial.C b * m.V := by
            rw [X_dvd_iff_eval_zero, eval_add, eval_mul, eval_C, ha0, hV0]
            ring
          have hc_dvd : Polynomial.X - Polynomial.C c ∣ a + Polynomial.C b * m.V := by
            rw [Polynomial.dvd_iff_isRoot, IsRoot, eval_add, eval_mul, eval_C]
            exact heval_c
          have hcop_Xc : IsCoprime Polynomial.X (Polynomial.X - Polynomial.C c) := by
            refine ⟨Polynomial.C c⁻¹, Polynomial.C (-c⁻¹), ?_⟩
            have h1 : Polynomial.C (-c⁻¹) * Polynomial.C c = -1 := by
              rw [← map_mul, neg_mul, inv_mul_cancel₀ hc_ne, map_neg, map_one]
            have h2 : Polynomial.C c⁻¹ + Polynomial.C (-c⁻¹) = 0 := by
              rw [← map_add, add_neg_cancel, map_zero]
            calc Polynomial.C c⁻¹ * Polynomial.X + Polynomial.C (-c⁻¹) * (Polynomial.X - Polynomial.C c)
                = (Polynomial.C c⁻¹ + Polynomial.C (-c⁻¹)) * Polynomial.X -
                    Polynomial.C (-c⁻¹) * Polynomial.C c := by ring
              _ = 1 := by rw [h1, h2]; ring
          rw [hU_fac]
          exact hcop_Xc.mul_dvd hX_dvd hc_dvd
        have hU_dvd_norm : m.U ∣ a ^ 2 - (Polynomial.C b) ^ 2 * FCurve := by
          have h1 : a ^ 2 - (Polynomial.C b) ^ 2 * FCurve =
              (a + Polynomial.C b * m.V) * (a - Polynomial.C b * m.V) +
                (Polynomial.C b) ^ 2 * (m.V ^ 2 - FCurve) := by ring
          rw [h1]
          have hm' : m.U ∣ m.V ^ 2 - FCurve := by
            have : m.V ^ 2 - FCurve = -(FCurve - m.V ^ 2) := by ring
            rw [this]; exact dvd_neg.mpr m.dvd
          exact dvd_add (dvd_mul_of_dvd_left hU_dvd_ab _) (dvd_mul_of_dvd_right hm' _)
        obtain ⟨W, hW⟩ := hU_dvd_norm
        have hF_dvd_prod : FCurve ∣ m.U * (W - U' ^ 2) := by
          have h1 : m.U * (W - U' ^ 2) =
              (a - r * U') * (a + r * U') + (r ^ 2 - m.U) * U' ^ 2 -
                (Polynomial.C b) ^ 2 * FCurve := by
            rw [mul_sub, ← hW]; ring
          rw [h1]
          exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hF_dvd_mod _) (dvd_mul_of_dvd_left hr _))
            (dvd_mul_left FCurve _)
        have hqU_dvd_prod : qU ∣ (Polynomial.X - Polynomial.C c) * (W - U' ^ 2) := by
          have hF_eq : Polynomial.X * qU ∣ Polynomial.X * ((Polynomial.X - Polynomial.C c) * (W - U' ^ 2)) := by
            rw [← mul_assoc, ← hU_fac]
            exact hF_dvd_prod
          rcases hF_eq with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          apply mul_left_cancel₀ X_ne_zero
          calc Polynomial.X * ((Polynomial.X - Polynomial.C c) * (W - U' ^ 2))
              = Polynomial.X * qU * k := hk
            _ = Polynomial.X * (qU * k) := by ring
        have hcop_cq : IsCoprime (Polynomial.X - Polynomial.C c) qU :=
          isCoprime_qU_of_natDegree_le_two (monic_X_sub_C c).ne_zero (by rw [natDegree_X_sub_C]; omega)
        have hqU_dvd_diff : qU ∣ W - U' ^ 2 := hcop_cq.symm.dvd_of_dvd_mul_left hqU_dvd_prod
        have hcoeff6 : (m.U * (W - U' ^ 2)).coeff 6 = 0 := by
          have hdiff : m.U * (W - U' ^ 2) = a ^ 2 - (Polynomial.C b) ^ 2 * FCurve - m.U * U' ^ 2 := by
            rw [mul_sub, ← hW]
          rw [hdiff, coeff_sub, coeff_sub]
          have hF6 : ((Polynomial.C b) ^ 2 * FCurve).coeff 6 = 0 := by
            by_cases hb0 : b = 0
            · rw [hb0, map_zero, zero_pow two_ne_zero, zero_mul, coeff_zero]
            · apply coeff_eq_zero_of_natDegree_lt
              rw [← map_pow, natDegree_C_mul (pow_ne_zero 2 hb0), FCurve_natDegree]
              omega
          have ha6 : (a ^ 2).coeff 6 = (v 3) ^ 2 := by
            have ha_deg : a.natDegree ≤ 3 := poly_deg_three_of_coeffs (v 0) (v 1) (v 2) (v 3)
            rw [sq, show (6 : ℕ) = 3 + 3 from rfl, coeff_mul_add_natDegree_le ha_deg ha_deg]
            have ha3 : a.coeff 3 = v 3 := coeff_poly4_three (v 0) (v 1) (v 2) (v 3)
            rw [ha3, sq]
          have hU6 : (m.U * U' ^ 2).coeff 6 = (v 7) ^ 2 := by
            have hU'_deg : U'.natDegree ≤ 2 := poly_deg_two_of_coeffs (v 5) (v 6) (v 7)
            have hU'sq_deg : (U' ^ 2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
            have hU_le2 : m.U.natDegree ≤ 2 := by omega
            have h1 := coeff_mul_add_natDegree_le hU_le2 hU'sq_deg
            have h2 := coeff_mul_add_natDegree_le hU'_deg hU'_deg
            have hUm2 : m.U.coeff 2 = 1 := by rw [← hdeg]; exact m.monic.coeff_natDegree
            have hU'2 : U'.coeff 2 = v 7 := coeff_poly3_two (v 5) (v 6) (v 7)
            rw [show (6 : ℕ) = 2 + 4 from rfl, h1, hUm2, one_mul, sq,
              show (4 : ℕ) = 2 + 2 from rfl, h2, hU'2, sq]
          rw [hF6, ha6, hU6, hv37]
          ring
        have hdeg_diff_lt4 : (W - U' ^ 2).natDegree < 4 ∨ W - U' ^ 2 = 0 := by
          by_cases h0 : W - U' ^ 2 = 0
          · exact Or.inr h0
          · left
            have hdeg_le4 : (W - U' ^ 2).natDegree ≤ 4 := by
              have hU'_deg : U'.natDegree ≤ 2 := poly_deg_two_of_coeffs (v 5) (v 6) (v 7)
              have hW_deg : W.natDegree ≤ 4 := by
                by_cases hW0 : W = 0
                · rw [hW0]; simp
                · have hdeg_lhs : (a ^ 2 - (Polynomial.C b) ^ 2 * FCurve).natDegree ≤ 6 := by
                    have ha_deg : a.natDegree ≤ 3 := poly_deg_three_of_coeffs (v 0) (v 1) (v 2) (v 3)
                    have h1 : (a ^ 2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
                    have h2 : ((Polynomial.C b) ^ 2 * FCurve).natDegree ≤ 5 := by
                      by_cases hb0 : b = 0
                      · rw [hb0, map_zero, zero_pow two_ne_zero, zero_mul]; simp
                      · rw [← map_pow, natDegree_C_mul (pow_ne_zero 2 hb0), FCurve_natDegree]
                    exact le_trans (natDegree_sub_le _ _) (max_le h1 (by omega))
                  have hdeg_rhs : (m.U * W).natDegree = 2 + W.natDegree := by
                    rw [natDegree_mul m.monic.ne_zero hW0, hdeg]
                  rw [hW, hdeg_rhs] at hdeg_lhs
                  omega
              have h1 : (U' ^ 2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
              exact le_trans (natDegree_sub_le _ _) (max_le hW_deg h1)
            by_contra hnotlt
            have hdeg4 : (W - U' ^ 2).natDegree = 4 := by omega
            have hmul6 : (m.U * (W - U' ^ 2)).natDegree = 6 := by
              rw [natDegree_mul m.monic.ne_zero h0, hdeg, hdeg4]
            have hlc_ne : (m.U * (W - U' ^ 2)).coeff 6 ≠ 0 := by
              rw [← hmul6]
              exact leadingCoeff_ne_zero.mpr (mul_ne_zero m.monic.ne_zero h0)
            exact hlc_ne hcoeff6
        have hW_eq : W = U' ^ 2 := by
          rcases hdeg_diff_lt4 with hlt4 | h0
          · by_contra hne
            have hsub_ne : W - U' ^ 2 ≠ 0 := sub_ne_zero.mpr hne
            have hle4 : 4 ≤ (W - U' ^ 2).natDegree := by
              rw [← qU_natDegree]
              exact Polynomial.natDegree_le_of_dvd hqU_dvd_diff hsub_ne
            omega
          · exact sub_eq_zero.mp h0
        exact finish_deg2 v hv_ne hU_dvd_ab (by rw [hW, hW_eq])
      · -- Subcase 2a: `m.U.eval 0 ≠ 0`, so `IsCoprime m.U FCurve`.
        let L : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) :=
          { toFun := fun v i =>
              if hi : i.1 < 5 then
                (Polynomial.modByMonic (aOf v - r * uOf v) FCurve).coeff i.1
              else
                (Polynomial.modByMonic (aOf v + Polynomial.C (v 4) * m.V) m.U).coeff (i.1 - 5)
            map_add' := fun v w => by
              ext i
              dsimp only [Pi.add_apply]
              split_ifs with hi
              · have heq : aOf (v + w) - r * uOf (v + w) =
                    (aOf v - r * uOf v) + (aOf w - r * uOf w) := by
                  rw [map_add, map_add]; ring
                rw [heq, Polynomial.add_modByMonic, coeff_add]
              · have heq : aOf (v + w) + Polynomial.C (v 4 + w 4) * m.V =
                    (aOf v + Polynomial.C (v 4) * m.V) + (aOf w + Polynomial.C (w 4) * m.V) := by
                  rw [map_add, map_add]; ring
                rw [heq, Polynomial.add_modByMonic, coeff_add]
            map_smul' := fun s v => by
              ext i
              dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              split_ifs with hi
              · have heq : aOf (s • v) - r * uOf (s • v) = s • (aOf v - r * uOf v) := by
                  rw [map_smul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
                    Polynomial.smul_eq_C_mul]
                  ring
                rw [heq, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul, coeff_C_mul]
              · have heq : aOf (s • v) + Polynomial.C (s * v 4) * m.V =
                    s • (aOf v + Polynomial.C (v 4) * m.V) := by
                  rw [map_smul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_mul]
                  ring
                rw [heq, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul, coeff_C_mul] }
        obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_ker_fin L
        set a := aOf v
        set b := v 4
        set U' := uOf v
        have hF_dvd_mod : FCurve ∣ a - r * U' := by
          refine modByMonic_eq_zero_of_coeff_zero FCurve_monic ?_
          intro i
          have hi5 : i.1 < 5 := by rw [← FCurve_natDegree]; exact i.2
          have h0 := congrFun hv_ker ⟨i.1, by omega⟩
          simpa [L, hi5, a, U'] using h0
        have hU_dvd_ab : m.U ∣ a + Polynomial.C b * m.V := by
          refine modByMonic_eq_zero_of_coeff_zero m.monic ?_
          intro i
          have hi2 : i.1 < 2 := by rw [← hdeg]; exact i.2
          have h0 := congrFun hv_ker ⟨i.1 + 5, by omega⟩
          have hnot : ¬ (i.1 + 5 < 5) := by omega
          simpa [L, hnot, a, b] using h0
        have hU_dvd_norm : m.U ∣ a ^ 2 - (Polynomial.C b) ^ 2 * FCurve := by
          have h1 : a ^ 2 - (Polynomial.C b) ^ 2 * FCurve =
              (a + Polynomial.C b * m.V) * (a - Polynomial.C b * m.V) +
                (Polynomial.C b) ^ 2 * (m.V ^ 2 - FCurve) := by ring
          rw [h1]
          have hm' : m.U ∣ m.V ^ 2 - FCurve := by
            have : m.V ^ 2 - FCurve = -(FCurve - m.V ^ 2) := by ring
            rw [this]; exact dvd_neg.mpr m.dvd
          exact dvd_add (dvd_mul_of_dvd_left hU_dvd_ab _) (dvd_mul_of_dvd_right hm' _)
        obtain ⟨W, hW⟩ := hU_dvd_norm
        have hF_dvd_prod : FCurve ∣ m.U * (W - U' ^ 2) := by
          have h1 : m.U * (W - U' ^ 2) =
              (a - r * U') * (a + r * U') + (r ^ 2 - m.U) * U' ^ 2 -
                (Polynomial.C b) ^ 2 * FCurve := by
            rw [mul_sub, ← hW]; ring
          rw [h1]
          exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hF_dvd_mod _) (dvd_mul_of_dvd_left hr _))
            (dvd_mul_left FCurve _)
        have hcop_UF : IsCoprime m.U FCurve := by
          change IsCoprime m.U (Polynomial.X * qU)
          refine IsCoprime.mul_right ?_ (isCoprime_qU_of_natDegree_le_two m.monic.ne_zero m.degU)
          have hX_dvd_sub : Polynomial.X ∣ m.U - Polynomial.C (m.U.eval 0) := by
            rw [X_dvd_iff_eval_zero, eval_sub, eval_C, sub_self]
          rcases hX_dvd_sub with ⟨q, hq⟩
          refine ⟨Polynomial.C (m.U.eval 0)⁻¹, -Polynomial.C (m.U.eval 0)⁻¹ * q, ?_⟩
          have hU_split : m.U = Polynomial.X * q + Polynomial.C (m.U.eval 0) :=
            eq_add_of_sub_eq hq
          have hinv : Polynomial.C (m.U.eval 0)⁻¹ * Polynomial.C (m.U.eval 0) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hU0, map_one]
          calc Polynomial.C (m.U.eval 0)⁻¹ * m.U + -Polynomial.C (m.U.eval 0)⁻¹ * q * Polynomial.X
              = Polynomial.C (m.U.eval 0)⁻¹ * (Polynomial.X * q + Polynomial.C (m.U.eval 0))
                - Polynomial.C (m.U.eval 0)⁻¹ * q * Polynomial.X := by rw [← hU_split]; ring
            _ = Polynomial.C (m.U.eval 0)⁻¹ * Polynomial.C (m.U.eval 0) := by ring
            _ = 1 := hinv
        have hF_dvd_diff : FCurve ∣ W - U' ^ 2 := hcop_UF.symm.dvd_of_dvd_mul_left hF_dvd_prod
        have hW_deg : W.natDegree ≤ 4 := by
          by_cases hW0 : W = 0
          · rw [hW0]; simp
          · have hdeg_lhs : (a ^ 2 - (Polynomial.C b) ^ 2 * FCurve).natDegree ≤ 6 := by
              have ha_deg : a.natDegree ≤ 3 := poly_deg_three_of_coeffs (v 0) (v 1) (v 2) (v 3)
              have h1 : (a ^ 2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
              have h2 : ((Polynomial.C b) ^ 2 * FCurve).natDegree ≤ 5 := by
                by_cases hb0 : b = 0
                · rw [hb0, map_zero, zero_pow two_ne_zero, zero_mul]; simp
                · rw [← map_pow, natDegree_C_mul (pow_ne_zero 2 hb0), FCurve_natDegree]
              exact le_trans (natDegree_sub_le _ _) (max_le h1 (by omega))
            have hdeg_rhs : (m.U * W).natDegree = 2 + W.natDegree := by
              rw [natDegree_mul m.monic.ne_zero hW0, hdeg]
            rw [hW, hdeg_rhs] at hdeg_lhs
            omega
        have hU'_deg : U'.natDegree ≤ 2 := poly_deg_two_of_coeffs (v 5) (v 6) (v 7)
        have hW_eq : W = U' ^ 2 := by
          by_contra hne
          have hsub_ne : W - U' ^ 2 ≠ 0 := sub_ne_zero.mpr hne
          have hle5 : 5 ≤ (W - U' ^ 2).natDegree := by
            rw [← FCurve_natDegree]
            exact Polynomial.natDegree_le_of_dvd hF_dvd_diff hsub_ne
          have hle4 : (W - U' ^ 2).natDegree ≤ 4 := by
            have h1 : (U' ^ 2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
            exact le_trans (natDegree_sub_le _ _) (max_le hW_deg h1)
          omega
        exact finish_deg2 v hv_ne hU_dvd_ab (by rw [hW, hW_eq])
    · -- `m.U = (X - C c)^2`: direct double-root square!
      exact exists_sq_of_double_root m c hU_sq

/-- ClassGroup formulation of Cassels's kernel theorem. -/
theorem cassels_kernel_eq_two_mul (m : Mumford FCurve)
    (hr : ∃ r : Polynomial ℚ, FCurve ∣ r ^ 2 - (if m.U.natDegree = 1 then -m.U else m.U)) :
    ∃ y : ClassGroup (CoordRing FCurve),
      ClassGroup.mk0 ⟨m.toIdeal, mem_nonZeroDivisors_of_ne_zero m.toIdeal_ne_bot⟩ = y ^ 2 := by
  obtain ⟨m', hm'⟩ := exists_sq_of_poly_square_mod_FCurve m hr
  refine ⟨ClassGroup.mk0 ⟨m'.toIdeal, mem_nonZeroDivisors_of_ne_zero m'.toIdeal_ne_bot⟩, ?_⟩
  rw [← map_pow]
  exact (idealEquiv_iff_classGroup_eq m.toIdeal_ne_bot (pow_ne_zero 2 m'.toIdeal_ne_bot)).mp hm'

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
