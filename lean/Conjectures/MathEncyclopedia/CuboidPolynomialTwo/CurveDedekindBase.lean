import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Dedekind Domain Structure and Mumford Reduction for `CoordRing`

This helper module establishes:
1. Squarefreeness, `IsDomain`, `IsDedekindDomain`, and `ClassGroup` bridge for
   `CoordRing FCurve` and `CoordRing fCurve`.
2. Mumford reduction, uniqueness, and concrete divisor relations on `CoordRing FCurve`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial
open scoped nonZeroDivisors

/-! ## Section 1: Basic Polynomial Properties and Squarefreeness -/

lemma qU_monic : qU.Monic := by
  have h1 : qU =
      Polynomial.X ^ 4
        + (Polynomial.C (16 : ℚ) * Polynomial.X ^ 3
          + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 2
          + Polynomial.C (48 : ℚ) * Polynomial.X
          + Polynomial.C (-16 : ℚ)) := by
    simp only [qU]; ring
  rw [h1]
  refine Monic.add_of_left (monic_X_pow 4) ?_
  compute_degree!

lemma qU_natDegree : qU.natDegree = 4 := by
  unfold qU
  compute_degree!

lemma FCurve_monic : FCurve.Monic := by
  rw [FCurve]
  exact monic_X.mul qU_monic

lemma FCurve_natDegree : FCurve.natDegree = 5 := by
  rw [FCurve, natDegree_mul X_ne_zero qU_monic.ne_zero, natDegree_X, qU_natDegree]

lemma fCurve_natDegree : fCurve.natDegree = 5 := by
  unfold fCurve
  compute_degree!

lemma squarefree_of_bezout {P A B : Polynomial ℚ}
    (h : A * P + B * Polynomial.derivative P = 1) : Squarefree P := by
  intro d hd
  rcases hd with ⟨q, hq⟩
  have hdP : d ∣ P := ⟨d * q, by rw [hq]; ring⟩
  have hdP' : d ∣ Polynomial.derivative P := by
    rw [hq, derivative_mul, derivative_mul]
    refine ⟨Polynomial.derivative d * q + Polynomial.derivative d * q + d * Polynomial.derivative q, ?_⟩
    ring
  have hd1 : d ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right hdP A) (dvd_mul_of_dvd_right hdP' B)
  exact isUnit_of_dvd_one hd1

theorem squarefree_FCurve : Squarefree FCurve := by
  let A : Polynomial ℚ :=
    Polynomial.C (-1405 / 2752 : ℚ) * Polynomial.X ^ 3
      + Polynomial.C (-76141 / 11008 : ℚ) * Polynomial.X ^ 2
      + Polynomial.C (26243 / 2752 : ℚ) * Polynomial.X
      + Polynomial.C (-1743 / 688 : ℚ)
  let B : Polynomial ℚ :=
    Polynomial.C (281 / 2752 : ℚ) * Polynomial.X ^ 4
      + Polynomial.C (18825 / 11008 : ℚ) * Polynomial.X ^ 3
      + Polynomial.C (-9971 / 2752 : ℚ) * Polynomial.X ^ 2
      + Polynomial.C (1485 / 688 : ℚ) * Polynomial.X
      + Polynomial.C (-1 / 16 : ℚ)
  refine squarefree_of_bezout (A := A) (B := B) ?_
  have hF : FCurve =
      Polynomial.X ^ 5
        + Polynomial.C (16 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (48 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (-16 : ℚ) * Polynomial.X := by
    simp only [FCurve, qU]; ring
  have hdF : Polynomial.derivative FCurve =
      Polynomial.C (5 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C (64 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (-144 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (96 : ℚ) * Polynomial.X
        + Polynomial.C (-16 : ℚ) := by
    rw [hF]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
      zero_mul, zero_add, Nat.cast_ofNat]
    have hmul :
        Polynomial.C (5 : ℚ) * Polynomial.X ^ (5 - 1) +
        Polynomial.C (16 : ℚ) * (Polynomial.C (4 : ℚ) * Polynomial.X ^ (4 - 1)) +
        Polynomial.C (-48 : ℚ) * (Polynomial.C (3 : ℚ) * Polynomial.X ^ (3 - 1)) +
        Polynomial.C (48 : ℚ) * (Polynomial.C (2 : ℚ) * Polynomial.X ^ (2 - 1)) +
        Polynomial.C (-16 : ℚ) * 1 =
        Polynomial.C (5 : ℚ) * Polynomial.X ^ 4
          + Polynomial.C (16 * 4 : ℚ) * Polynomial.X ^ 3
          + Polynomial.C ((-48) * 3 : ℚ) * Polynomial.X ^ 2
          + Polynomial.C (48 * 2 : ℚ) * Polynomial.X
          + Polynomial.C (-16 : ℚ) := by
      simp only [map_mul]
      ring
    rw [hmul]
    norm_num
  rw [hdF, hF]
  dsimp only [A, B]
  calc
    (Polynomial.C (-1405 / 2752 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (-76141 / 11008 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (26243 / 2752 : ℚ) * Polynomial.X
        + Polynomial.C (-1743 / 688 : ℚ)) *
      (Polynomial.X ^ 5
        + Polynomial.C (16 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (48 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (-16 : ℚ) * Polynomial.X) +
      (Polynomial.C (281 / 2752 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C (18825 / 11008 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (-9971 / 2752 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (1485 / 688 : ℚ) * Polynomial.X
        + Polynomial.C (-1 / 16 : ℚ)) *
      (Polynomial.C (5 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C (64 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (-144 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (96 : ℚ) * Polynomial.X
        + Polynomial.C (-16 : ℚ))
      = Polynomial.C ((-1405 / 2752) * 1 + (281 / 2752) * 5 : ℚ) * Polynomial.X ^ 8
        + Polynomial.C ((-1405 / 2752) * 16 + (-76141 / 11008) * 1
            + (281 / 2752) * 64 + (18825 / 11008) * 5 : ℚ) * Polynomial.X ^ 7
        + Polynomial.C ((-1405 / 2752) * (-48) + (-76141 / 11008) * 16 + (26243 / 2752) * 1
            + (281 / 2752) * (-144) + (18825 / 11008) * 64 + (-9971 / 2752) * 5 : ℚ) * Polynomial.X ^ 6
        + Polynomial.C ((-1405 / 2752) * 48 + (-76141 / 11008) * (-48) + (26243 / 2752) * 16
            + (-1743 / 688) * 1 + (281 / 2752) * 96 + (18825 / 11008) * (-144)
            + (-9971 / 2752) * 64 + (1485 / 688) * 5 : ℚ) * Polynomial.X ^ 5
        + Polynomial.C ((-1405 / 2752) * (-16) + (-76141 / 11008) * 48 + (26243 / 2752) * (-48)
            + (-1743 / 688) * 16 + (281 / 2752) * (-16) + (18825 / 11008) * 96
            + (-9971 / 2752) * (-144) + (1485 / 688) * 64 + (-1 / 16) * 5 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C ((-76141 / 11008) * (-16) + (26243 / 2752) * 48 + (-1743 / 688) * (-48)
            + (18825 / 11008) * (-16) + (-9971 / 2752) * 96 + (1485 / 688) * (-144)
            + (-1 / 16) * 64 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C ((26243 / 2752) * (-16) + (-1743 / 688) * 48
            + (-9971 / 2752) * (-16) + (1485 / 688) * 96 + (-1 / 16) * (-144) : ℚ) * Polynomial.X ^ 2
        + Polynomial.C ((-1743 / 688) * (-16) + (1485 / 688) * (-16)
            + (-1 / 16) * 96 : ℚ) * Polynomial.X
        + Polynomial.C ((-1 / 16) * (-16) : ℚ) := by
          simp only [map_add, map_mul, map_one]
          ring
    _ = 1 := by norm_num

theorem squarefree_fCurve : Squarefree fCurve := by
  let A : Polynomial ℚ :=
    Polynomial.C (5920 / 43 : ℚ) * Polynomial.X ^ 3
      + Polynomial.C (-336 : ℚ) * Polynomial.X ^ 2
      + Polynomial.C (11172 / 43 : ℚ) * Polynomial.X
      + Polynomial.C (-2671 / 43 : ℚ)
  let B : Polynomial ℚ :=
    Polynomial.C (-1184 / 43 : ℚ) * Polynomial.X ^ 4
      + Polynomial.C (3600 / 43 : ℚ) * Polynomial.X ^ 3
      + Polynomial.C (-3684 / 43 : ℚ) * Polynomial.X ^ 2
      + Polynomial.C (1295 / 43 : ℚ) * Polynomial.X
      + Polynomial.C (1 : ℚ)
  refine squarefree_of_bezout (A := A) (B := B) ?_
  have hdf : Polynomial.derivative fCurve =
      Polynomial.C (-80 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C (192 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (-144 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (32 : ℚ) * Polynomial.X
        + Polynomial.C (1 : ℚ) := by
    unfold fCurve
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
      zero_mul, zero_add, Nat.cast_ofNat]
    have hmul :
        Polynomial.C (-16 : ℚ) * (Polynomial.C (5 : ℚ) * Polynomial.X ^ (5 - 1)) +
        Polynomial.C (48 : ℚ) * (Polynomial.C (4 : ℚ) * Polynomial.X ^ (4 - 1)) +
        Polynomial.C (-48 : ℚ) * (Polynomial.C (3 : ℚ) * Polynomial.X ^ (3 - 1)) +
        Polynomial.C (16 : ℚ) * (Polynomial.C (2 : ℚ) * Polynomial.X ^ (2 - 1)) + 1 =
        Polynomial.C ((-16) * 5 : ℚ) * Polynomial.X ^ 4
          + Polynomial.C (48 * 4 : ℚ) * Polynomial.X ^ 3
          + Polynomial.C ((-48) * 3 : ℚ) * Polynomial.X ^ 2
          + Polynomial.C (16 * 2 : ℚ) * Polynomial.X
          + Polynomial.C (1 : ℚ) := by
      simp only [map_mul, map_one]
      ring
    rw [hmul]
    norm_num
  rw [hdf]
  dsimp only [A, B, fCurve]
  calc
    (Polynomial.C (5920 / 43 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (-336 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (11172 / 43 : ℚ) * Polynomial.X
        + Polynomial.C (-2671 / 43 : ℚ)) *
      (Polynomial.C (-16 : ℚ) * Polynomial.X ^ 5
        + Polynomial.C (48 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (16 : ℚ) * Polynomial.X ^ 2
        + Polynomial.X) +
      (Polynomial.C (-1184 / 43 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C (3600 / 43 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (-3684 / 43 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (1295 / 43 : ℚ) * Polynomial.X
        + Polynomial.C (1 : ℚ)) *
      (Polynomial.C (-80 : ℚ) * Polynomial.X ^ 4
        + Polynomial.C (192 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C (-144 : ℚ) * Polynomial.X ^ 2
        + Polynomial.C (32 : ℚ) * Polynomial.X
        + Polynomial.C (1 : ℚ))
      = Polynomial.C ((5920 / 43) * (-16) + (-1184 / 43) * (-80) : ℚ) * Polynomial.X ^ 8
        + Polynomial.C ((5920 / 43) * 48 + (-336) * (-16)
            + (-1184 / 43) * 192 + (3600 / 43) * (-80) : ℚ) * Polynomial.X ^ 7
        + Polynomial.C ((5920 / 43) * (-48) + (-336) * 48 + (11172 / 43) * (-16)
            + (-1184 / 43) * (-144) + (3600 / 43) * 192 + (-3684 / 43) * (-80) : ℚ) * Polynomial.X ^ 6
        + Polynomial.C ((5920 / 43) * 16 + (-336) * (-48) + (11172 / 43) * 48
            + (-2671 / 43) * (-16) + (-1184 / 43) * 32 + (3600 / 43) * (-144)
            + (-3684 / 43) * 192 + (1295 / 43) * (-80) : ℚ) * Polynomial.X ^ 5
        + Polynomial.C ((5920 / 43) * 1 + (-336) * 16 + (11172 / 43) * (-48)
            + (-2671 / 43) * 48 + (-1184 / 43) * 1 + (3600 / 43) * 32
            + (-3684 / 43) * (-144) + (1295 / 43) * 192 + 1 * (-80) : ℚ) * Polynomial.X ^ 4
        + Polynomial.C ((-336) * 1 + (11172 / 43) * 16 + (-2671 / 43) * (-48)
            + (3600 / 43) * 1 + (-3684 / 43) * 32 + (1295 / 43) * (-144)
            + 1 * 192 : ℚ) * Polynomial.X ^ 3
        + Polynomial.C ((11172 / 43) * 1 + (-2671 / 43) * 16
            + (-3684 / 43) * 1 + (1295 / 43) * 32 + 1 * (-144) : ℚ) * Polynomial.X ^ 2
        + Polynomial.C ((-2671 / 43) * 1 + (1295 / 43) * 1 + 1 * 32 : ℚ) * Polynomial.X
        + Polynomial.C (1 * 1 : ℚ) := by
          simp only [map_add, map_mul, map_one]
          ring
    _ = 1 := by norm_num

/-! ## Section 2: Domain and Dedekind Domain Structure of `CoordRing F` -/

lemma CoordRing.ofPoly_injective {F : Polynomial ℚ} :
    Function.Injective (CoordRing.ofPoly (F := F)) := by
  intro p q h
  exact congrArg CoordRing.re h

@[simp] lemma CoordRing.ofPoly_re {F : Polynomial ℚ} (p : Polynomial ℚ) :
    (CoordRing.ofPoly (F := F) p).re = p := rfl

@[simp] lemma CoordRing.ofPoly_im {F : Polynomial ℚ} (p : Polynomial ℚ) :
    (CoordRing.ofPoly (F := F) p).im = 0 := rfl

@[simp] lemma CoordRing.conj_re {F : Polynomial ℚ} (x : CoordRing F) :
    (CoordRing.conj x).re = x.re := rfl

@[simp] lemma CoordRing.conj_im {F : Polynomial ℚ} (x : CoordRing F) :
    (CoordRing.conj x).im = -x.im := rfl

@[simp] lemma CoordRing.conj_conj {F : Polynomial ℚ} (x : CoordRing F) :
    CoordRing.conj (CoordRing.conj x) = x := by
  apply CoordRing.ext <;> simp

@[simp] lemma CoordRing.conj_ofPoly {F : Polynomial ℚ} (p : Polynomial ℚ) :
    CoordRing.conj (CoordRing.ofPoly (F := F) p) = CoordRing.ofPoly p := by
  apply CoordRing.ext <;> simp

@[simp] lemma CoordRing.conj_genW {F : Polynomial ℚ} :
    CoordRing.conj (CoordRing.genW (F := F)) = -CoordRing.genW := by
  apply CoordRing.ext <;> simp [CoordRing.genW]

/-- Hyperelliptic involution as a ring automorphism of `CoordRing F`. -/
noncomputable def CoordRing.conjEquiv {F : Polynomial ℚ} : CoordRing F ≃+* CoordRing F where
  toFun := CoordRing.conj
  invFun := CoordRing.conj
  left_inv := CoordRing.conj_conj
  right_inv := CoordRing.conj_conj
  map_mul' := CoordRing.conj.map_mul'
  map_add' := CoordRing.conj.map_add'

lemma CoordRing.normPoly_eq_zero_iff {F : Polynomial ℚ} (hF : Odd F.natDegree)
    (x : CoordRing F) : CoordRing.normPoly x = 0 ↔ x = 0 := by
  have hFne : F ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hF
    exact Nat.not_odd_zero hF
  constructor
  · intro h
    have hsq : x.re ^ 2 = x.im ^ 2 * F := sub_eq_zero.mp h
    have him : x.im = 0 := by
      by_contra him0
      have hre0 : x.re ≠ 0 := by
        intro hre0
        rw [hre0, zero_pow two_ne_zero] at hsq
        have hmul0 : x.im ^ 2 * F = 0 := hsq.symm
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact him0 (eq_zero_of_pow_eq_zero h1)
        · exact hFne h2
      have hd1 : (x.re ^ 2).natDegree = 2 * x.re.natDegree := by
        rw [natDegree_pow]
      have hd2 : (x.im ^ 2 * F).natDegree = 2 * x.im.natDegree + F.natDegree := by
        rw [natDegree_mul (pow_ne_zero 2 him0) hFne, natDegree_pow]
      have heq : 2 * x.re.natDegree = 2 * x.im.natDegree + F.natDegree := by
        rw [← hd1, ← hd2, hsq]
      rcases hF with ⟨k, hk⟩
      omega
    have hre : x.re = 0 := by
      rw [him, zero_pow two_ne_zero, zero_mul] at hsq
      exact eq_zero_of_pow_eq_zero hsq
    exact CoordRing.ext hre him
  · intro h
    rw [h]
    simp [CoordRing.normPoly]

theorem coordRing_isDomain {F : Polynomial ℚ} (hF : Odd F.natDegree) :
    IsDomain (CoordRing F) := by
  have : NoZeroDivisors (CoordRing F) := ⟨by
    intro x y hxy
    have hn : CoordRing.normPoly x * CoordRing.normPoly y = 0 := by
      rw [← CoordRing.normPoly_mul, hxy]
      simp [CoordRing.normPoly]
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((CoordRing.normPoly_eq_zero_iff hF x).mp hx)
    · exact Or.inr ((CoordRing.normPoly_eq_zero_iff hF y).mp hy)⟩
  exact NoZeroDivisors.to_isDomain _

instance : IsDomain (CoordRing FCurve) :=
  coordRing_isDomain (by rw [FCurve_natDegree]; exact ⟨2, rfl⟩)

instance : IsDomain (CoordRing fCurve) :=
  coordRing_isDomain (by rw [fCurve_natDegree]; exact ⟨2, rfl⟩)

/-- Explicit `Polynomial ℚ`-linear equivalence `CoordRing F ≃ₗ Polynomial ℚ × Polynomial ℚ`. -/
noncomputable def coordRingLinearEquiv (F : Polynomial ℚ) :
    CoordRing F ≃ₗ[Polynomial ℚ] Polynomial ℚ × Polynomial ℚ where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl
  map_add' _ _ := rfl
  map_smul' p x := by
    apply Prod.ext
    · change (CoordRing.ofPoly p * x).re = p * x.re
      simp
    · change (CoordRing.ofPoly p * x).im = p * x.im
      simp

lemma coordRing_isNoetherianRing (F : Polynomial ℚ) : IsNoetherianRing (CoordRing F) := by
  have h1 : IsNoetherian (Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ) := inferInstance
  have h2 : IsNoetherian (Polynomial ℚ) (CoordRing F) :=
    isNoetherian_of_linearEquiv (coordRingLinearEquiv F).symm
  exact isNoetherianRing_iff.mpr (isNoetherian_of_tower (Polynomial ℚ) h2)

lemma coordRing_isIntegral (F : Polynomial ℚ) :
    Algebra.IsIntegral (Polynomial ℚ) (CoordRing F) := by
  refine ⟨fun x => ?_⟩
  let P : Polynomial (Polynomial ℚ) :=
    Polynomial.X ^ 2 - Polynomial.C (2 * x.re) * Polynomial.X + Polynomial.C (CoordRing.normPoly x)
  refine ⟨P, ?_, ?_⟩
  · have hP : P = Polynomial.X ^ 2 + (-Polynomial.C (2 * x.re) * Polynomial.X +
        Polynomial.C (CoordRing.normPoly x)) := by
      dsimp only [P]; ring
    rw [hP]
    refine Monic.add_of_left (monic_X_pow 2) ?_
    compute_degree!
  · dsimp only [P]
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    change x ^ 2 - CoordRing.ofPoly (2 * x.re) * x + CoordRing.ofPoly (CoordRing.normPoly x) = 0
    rw [sq]
    apply CoordRing.ext
    · simp only [CoordRing.add_re, CoordRing.sub_re, CoordRing.mul_re, CoordRing.ofPoly_re,
        CoordRing.ofPoly_im, CoordRing.zero_re, CoordRing.normPoly]
      ring
    · simp only [CoordRing.add_im, CoordRing.sub_im, CoordRing.mul_im, CoordRing.ofPoly_re,
        CoordRing.ofPoly_im, CoordRing.zero_im]
      ring

lemma poly_dvd_of_homog_eq_zero {p d : Polynomial ℚ} (hd : d ≠ 0) {n : ℕ}
    {c : ℕ → Polynomial ℚ}
    (h : p ^ n + ∑ i ∈ Finset.range n, c i * p ^ i * d ^ (n - i) = 0) :
    d ∣ p := by
  set g := EuclideanDomain.gcd p d with hg_def
  have hg_ne : g ≠ 0 := by
    intro hg0
    exact hd (zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_right p d))
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p d
  obtain ⟨d₁, hd₁⟩ := EuclideanDomain.gcd_dvd_right p d
  rw [← hg_def] at hp₁ hd₁
  have hcop : IsCoprime p₁ d₁ := by
    refine ⟨EuclideanDomain.gcdA p d, EuclideanDomain.gcdB p d, ?_⟩
    have hbez : g = p * EuclideanDomain.gcdA p d + d * EuclideanDomain.gcdB p d := by
      rw [hg_def]
      exact EuclideanDomain.gcd_eq_gcd_ab p d
    have hmul : g * (EuclideanDomain.gcdA p d * p₁ + EuclideanDomain.gcdB p d * d₁) = g * 1 := by
      calc g * (EuclideanDomain.gcdA p d * p₁ + EuclideanDomain.gcdB p d * d₁)
          = (g * p₁) * EuclideanDomain.gcdA p d + (g * d₁) * EuclideanDomain.gcdB p d := by ring
        _ = p * EuclideanDomain.gcdA p d + d * EuclideanDomain.gcdB p d := by rw [← hp₁, ← hd₁]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  have hsum : g ^ n * (p₁ ^ n + ∑ i ∈ Finset.range n, c i * p₁ ^ i * d₁ ^ (n - i)) = 0 := by
    rw [mul_add, Finset.mul_sum]
    have h1 : g ^ n * p₁ ^ n = p ^ n := by rw [hp₁, mul_pow]
    have h2 : ∀ i ∈ Finset.range n,
        g ^ n * (c i * p₁ ^ i * d₁ ^ (n - i)) = c i * p ^ i * d ^ (n - i) := by
      intro i hi
      have hle : i ≤ n := le_of_lt (Finset.mem_range.mp hi)
      rw [hp₁, hd₁, mul_pow, mul_pow]
      have hgn : g ^ n = g ^ i * g ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hgn]
      ring
    rw [h1, Finset.sum_congr rfl h2]
    exact h
  have hrel : p₁ ^ n + ∑ i ∈ Finset.range n, c i * p₁ ^ i * d₁ ^ (n - i) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero n hg_ne)
  have hd₁_dvd_sum : d₁ ∣ ∑ i ∈ Finset.range n, c i * p₁ ^ i * d₁ ^ (n - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hpos : 1 ≤ n - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    have hpow : d₁ ∣ d₁ ^ (n - i) := dvd_pow_self d₁ (by omega)
    exact dvd_mul_of_dvd_right hpow (c i * p₁ ^ i)
  have hd₁_dvd_pow : d₁ ∣ p₁ ^ n := by
    rcases hd₁_dvd_sum with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    rw [hq] at hrel
    have h' := eq_neg_of_add_eq_zero_left hrel
    rw [h']; ring
  have hcop_pow : IsCoprime (p₁ ^ n) d₁ := hcop.pow_left
  have hd₁_unit : IsUnit d₁ := by
    rcases hcop_pow with ⟨u, v, huv⟩
    have hd1 : d₁ ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hd₁_dvd_pow u) (dvd_mul_left d₁ v)
    exact isUnit_of_dvd_one hd1
  rcases hd₁_unit.exists_left_inv with ⟨inv, hinv⟩
  refine ⟨inv * p₁, ?_⟩
  rw [hp₁, hd₁]
  calc g * p₁ = g * (1 * p₁) := by rw [one_mul]
    _ = g * (inv * d₁ * p₁) := by rw [hinv]
    _ = g * d₁ * (inv * p₁) := by ring

lemma poly_dvd_of_sq_dvd_sq_mul_squarefree {F d b : Polynomial ℚ} (hF : Squarefree F)
    (hd : d ≠ 0) (h : d ^ 2 ∣ b ^ 2 * F) : d ∣ b := by
  set g := EuclideanDomain.gcd b d with hg_def
  have hg_ne : g ≠ 0 := by
    intro hg0
    exact hd (zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_right b d))
  obtain ⟨b₁, hb₁⟩ := EuclideanDomain.gcd_dvd_left b d
  obtain ⟨d₁, hd₁⟩ := EuclideanDomain.gcd_dvd_right b d
  rw [← hg_def] at hb₁ hd₁
  have hcop : IsCoprime b₁ d₁ := by
    refine ⟨EuclideanDomain.gcdA b d, EuclideanDomain.gcdB b d, ?_⟩
    have hbez : g = b * EuclideanDomain.gcdA b d + d * EuclideanDomain.gcdB b d := by
      rw [hg_def]
      exact EuclideanDomain.gcd_eq_gcd_ab b d
    have hmul : g * (EuclideanDomain.gcdA b d * b₁ + EuclideanDomain.gcdB b d * d₁) = g * 1 := by
      calc g * (EuclideanDomain.gcdA b d * b₁ + EuclideanDomain.gcdB b d * d₁)
          = (g * b₁) * EuclideanDomain.gcdA b d + (g * d₁) * EuclideanDomain.gcdB b d := by ring
        _ = b * EuclideanDomain.gcdA b d + d * EuclideanDomain.gcdB b d := by rw [← hb₁, ← hd₁]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  rcases h with ⟨q, hq⟩
  have hdiv : d₁ ^ 2 ∣ b₁ ^ 2 * F := by
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hg_ne)
    calc g ^ 2 * (b₁ ^ 2 * F) = (g * b₁) ^ 2 * F := by ring
      _ = b ^ 2 * F := by rw [← hb₁]
      _ = d ^ 2 * q := hq
      _ = (g * d₁) ^ 2 * q := by rw [hd₁]
      _ = g ^ 2 * (d₁ ^ 2 * q) := by ring
  have hcop2 : IsCoprime (d₁ ^ 2) (b₁ ^ 2) := (hcop.symm.pow_left).pow_right
  have hd1sq : d₁ * d₁ ∣ F := by
    rw [← sq]
    exact hcop2.dvd_of_dvd_mul_left hdiv
  have hd₁_unit : IsUnit d₁ := hF d₁ hd1sq
  rcases hd₁_unit.exists_left_inv with ⟨inv, hinv⟩
  refine ⟨inv * b₁, ?_⟩
  rw [hb₁, hd₁]
  calc g * b₁ = g * (1 * b₁) := by rw [one_mul]
    _ = g * (inv * d₁ * b₁) := by rw [hinv]
    _ = g * d₁ * (inv * b₁) := by ring

lemma poly_dvd_of_isIntegral_frac {F : Polynomial ℚ} [IsDomain (CoordRing F)]
    {p d : Polynomial ℚ} (hd : d ≠ 0) {t : FractionRing (CoordRing F)}
    (ht_int : IsIntegral (Polynomial ℚ) t)
    (ht_eq : algebraMap (CoordRing F) (FractionRing (CoordRing F)) (CoordRing.ofPoly d) * t =
      algebraMap (CoordRing F) (FractionRing (CoordRing F)) (CoordRing.ofPoly p)) :
    d ∣ p := by
  rcases ht_int with ⟨P, hPmonic, hPev⟩
  set n := P.natDegree
  let ι : Polynomial ℚ →+* FractionRing (CoordRing F) :=
    (algebraMap (CoordRing F) (FractionRing (CoordRing F))).comp CoordRing.ofPoly
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective (CoordRing F) (FractionRing (CoordRing F))).comp
      CoordRing.ofPoly_injective
  have hι_d : ι d * t = ι p := ht_eq
  have hpow : ∀ i ≤ n, ι d ^ n * t ^ i = ι (p ^ i * d ^ (n - i)) := by
    intro i hi
    have hsplit : ι d ^ n = ι d ^ i * ι d ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    rw [hsplit, mul_assoc, mul_comm (ι d ^ (n - i)), ← mul_assoc, ← mul_pow, hι_d, map_mul,
      map_pow, map_pow]
  have heval : ι (p ^ n + ∑ i ∈ Finset.range n, P.coeff i * p ^ i * d ^ (n - i)) = 0 := by
    have hP0 : eval₂ (algebraMap (Polynomial ℚ) (FractionRing (CoordRing F))) t P = 0 := hPev
    have halg : algebraMap (Polynomial ℚ) (FractionRing (CoordRing F)) = ι := rfl
    rw [halg, eval₂_eq_sum_range, Finset.sum_range_succ, hPmonic.coeff_natDegree, map_one,
      one_mul] at hP0
    have hmul0 : ι d ^ n * (∑ i ∈ Finset.range n, ι (P.coeff i) * t ^ i + t ^ n) = 0 := by
      rw [hP0, mul_zero]
    rw [mul_add, Finset.mul_sum, add_comm] at hmul0
    have hterm_n : ι d ^ n * t ^ n = ι (p ^ n) := by
      have h1 := hpow n le_rfl
      simpa using h1
    have hterms : ∀ i ∈ Finset.range n,
        ι d ^ n * (ι (P.coeff i) * t ^ i) = ι (P.coeff i * p ^ i * d ^ (n - i)) := by
      intro i hi
      have hle : i ≤ n := le_of_lt (Finset.mem_range.mp hi)
      calc ι d ^ n * (ι (P.coeff i) * t ^ i)
          = ι (P.coeff i) * (ι d ^ n * t ^ i) := by ring
        _ = ι (P.coeff i) * ι (p ^ i * d ^ (n - i)) := by rw [hpow i hle]
        _ = ι (P.coeff i * p ^ i * d ^ (n - i)) := by rw [← map_mul, mul_assoc]
    rw [hterm_n, Finset.sum_congr rfl hterms] at hmul0
    rw [map_add, map_sum]
    exact hmul0
  have hpoly0 : p ^ n + ∑ i ∈ Finset.range n, P.coeff i * p ^ i * d ^ (n - i) = 0 :=
    hι_inj (by rw [heval, map_zero])
  exact poly_dvd_of_homog_eq_zero hd hpoly0

theorem coordRing_isDedekindDomain {F : Polynomial ℚ}
    (hFsq : Squarefree F) (hFdeg : Odd F.natDegree) :
    IsDedekindDomain (CoordRing F) := by
  have : IsDomain (CoordRing F) := coordRing_isDomain hFdeg
  have : IsNoetherianRing (CoordRing F) := coordRing_isNoetherianRing F
  have : Algebra.IsIntegral (Polynomial ℚ) (CoordRing F) := coordRing_isIntegral F
  have : Ring.DimensionLEOne (CoordRing F) :=
    Ring.DimensionLEOne.of_isIntegral (Polynomial ℚ) (CoordRing F)
  rw [isDedekindDomain_iff (A := CoordRing F) (FractionRing (CoordRing F))]
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro z hz
  have hz_poly : IsIntegral (Polynomial ℚ) z :=
    isIntegral_trans (R := Polynomial ℚ) (A := CoordRing F) _ hz
  obtain ⟨u, v, rfl⟩ := IsLocalization.exists_mk'_eq (CoordRing F)⁰ z
  set x : CoordRing F := u * CoordRing.conj v.1
  set d : Polynomial ℚ := CoordRing.normPoly v.1
  have hv_ne : v.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp v.2
  have hd_ne : d ≠ 0 := mt (CoordRing.normPoly_eq_zero_iff hFdeg v.1).mp hv_ne
  let ι : CoordRing F →+* FractionRing (CoordRing F) :=
    algebraMap (CoordRing F) (FractionRing (CoordRing F))
  have hι_inj : Function.Injective ι := IsFractionRing.injective (CoordRing F) _
  have hι_d_ne : ι (CoordRing.ofPoly d) ≠ 0 := by
    intro h0
    exact hd_ne (CoordRing.ofPoly_injective (hι_inj (by simpa using h0)))
  have hdz : ι (CoordRing.ofPoly d) * IsLocalization.mk' (FractionRing (CoordRing F)) u v =
      ι x := by
    have h1 : ι v.1 * IsLocalization.mk' (FractionRing (CoordRing F)) u v = ι u :=
      IsLocalization.mk'_spec' _ u v
    have h2 : CoordRing.ofPoly d = v.1 * CoordRing.conj v.1 := (CoordRing.mul_conj v.1).symm
    calc ι (CoordRing.ofPoly d) * IsLocalization.mk' (FractionRing (CoordRing F)) u v
        = ι (CoordRing.conj v.1) * (ι v.1 * IsLocalization.mk' (FractionRing (CoordRing F)) u v) := by
          rw [h2, map_mul]; ring
      _ = ι (CoordRing.conj v.1) * ι u := by rw [h1]
      _ = ι x := by rw [← map_mul, mul_comm]
  let conjFrac : FractionRing (CoordRing F) ≃+* FractionRing (CoordRing F) :=
    IsFractionRing.ringEquivOfRingEquiv (A := CoordRing F) (B := CoordRing F)
      (K := FractionRing (CoordRing F)) (L := FractionRing (CoordRing F)) CoordRing.conjEquiv
  have hconj_map : ∀ y : CoordRing F, conjFrac (ι y) = ι (CoordRing.conj y) := fun y =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := CoordRing F) (B := CoordRing F)
      (K := FractionRing (CoordRing F)) (L := FractionRing (CoordRing F)) CoordRing.conjEquiv y
  have hconj_poly : ∀ p : Polynomial ℚ,
      conjFrac (algebraMap (Polynomial ℚ) (FractionRing (CoordRing F)) p) =
        algebraMap (Polynomial ℚ) (FractionRing (CoordRing F)) p := by
    intro p
    change conjFrac (ι (CoordRing.ofPoly p)) = ι (CoordRing.ofPoly p)
    rw [hconj_map, CoordRing.conj_ofPoly]
  have hconj_int : IsIntegral (Polynomial ℚ)
      (conjFrac (IsLocalization.mk' (FractionRing (CoordRing F)) u v)) := by
    rcases hz_poly with ⟨P, hPmonic, hPev⟩
    refine ⟨P, hPmonic, ?_⟩
    have hmap : conjFrac.toRingHom (eval₂ (algebraMap (Polynomial ℚ) (FractionRing (CoordRing F)))
        (IsLocalization.mk' (FractionRing (CoordRing F)) u v) P) = 0 := by
      rw [hPev, map_zero]
    rw [Polynomial.hom_eval₂] at hmap
    have hcomp : conjFrac.toRingHom.comp (algebraMap (Polynomial ℚ) (FractionRing (CoordRing F))) =
        algebraMap (Polynomial ℚ) (FractionRing (CoordRing F)) :=
      RingHom.ext fun p => hconj_poly p
    rw [hcomp] at hmap
    exact hmap
  have hsum_int : IsIntegral (Polynomial ℚ)
      (IsLocalization.mk' (FractionRing (CoordRing F)) u v +
        conjFrac (IsLocalization.mk' (FractionRing (CoordRing F)) u v)) :=
    hz_poly.add hconj_int
  have hsum_eq : ι (CoordRing.ofPoly d) *
      (IsLocalization.mk' (FractionRing (CoordRing F)) u v +
        conjFrac (IsLocalization.mk' (FractionRing (CoordRing F)) u v)) =
      ι (CoordRing.ofPoly (2 * x.re)) := by
    have hcd : conjFrac (ι (CoordRing.ofPoly d)) = ι (CoordRing.ofPoly d) := hconj_poly d
    have hdz2 : ι (CoordRing.ofPoly d) *
        conjFrac (IsLocalization.mk' (FractionRing (CoordRing F)) u v) =
        ι (CoordRing.conj x) := by
      calc ι (CoordRing.ofPoly d) *
            conjFrac (IsLocalization.mk' (FractionRing (CoordRing F)) u v)
          = conjFrac (ι (CoordRing.ofPoly d)) *
            conjFrac (IsLocalization.mk' (FractionRing (CoordRing F)) u v) := by rw [hcd]
        _ = conjFrac (ι (CoordRing.ofPoly d) *
            IsLocalization.mk' (FractionRing (CoordRing F)) u v) := (map_mul _ _ _).symm
        _ = conjFrac (ι x) := by rw [hdz]
        _ = ι (CoordRing.conj x) := hconj_map x
    have hxadd : x + CoordRing.conj x = CoordRing.ofPoly (2 * x.re) := by
      apply CoordRing.ext
      · simp; ring
      · simp
    rw [mul_add, hdz, hdz2, ← map_add, hxadd]
  have hd_dvd_2re : d ∣ 2 * x.re :=
    poly_dvd_of_isIntegral_frac hd_ne hsum_int hsum_eq
  have hd_dvd_re : d ∣ x.re := by
    rcases hd_dvd_2re with ⟨q, hq⟩
    refine ⟨Polynomial.C (1 / 2 : ℚ) * q, ?_⟩
    have h2 : Polynomial.C (1 / 2 : ℚ) * (2 : Polynomial ℚ) = 1 := by
      have h2' : (2 : Polynomial ℚ) = Polynomial.C (2 : ℚ) := (map_ofNat Polynomial.C 2).symm
      rw [h2', ← map_mul]
      norm_num
    calc x.re = 1 * x.re := (one_mul _).symm
      _ = Polynomial.C (1 / 2 : ℚ) * (2 * x.re) := by rw [← mul_assoc, h2]
      _ = Polynomial.C (1 / 2 : ℚ) * (d * q) := by rw [hq]
      _ = d * (Polynomial.C (1 / 2 : ℚ) * q) := by ring
  obtain ⟨a₀, ha₀⟩ := hd_dvd_re
  set t₂ : FractionRing (CoordRing F) :=
    IsLocalization.mk' (FractionRing (CoordRing F)) u v - ι (CoordRing.ofPoly a₀)
  have ht₂_int : IsIntegral (Polynomial ℚ) t₂ :=
    hz_poly.sub isIntegral_algebraMap
  have ht₂_sq_int : IsIntegral (Polynomial ℚ) (t₂ ^ 2) := ht₂_int.pow 2
  have hdt₂ : ι (CoordRing.ofPoly d) * t₂ = ι ⟨0, x.im⟩ := by
    have hsub : x - CoordRing.ofPoly (d * a₀) = ⟨0, x.im⟩ := by
      apply CoordRing.ext
      · simp [ha₀]
      · simp
    calc ι (CoordRing.ofPoly d) * t₂
        = ι (CoordRing.ofPoly d) * IsLocalization.mk' (FractionRing (CoordRing F)) u v -
          ι (CoordRing.ofPoly d) * ι (CoordRing.ofPoly a₀) := mul_sub _ _ _
      _ = ι x - ι (CoordRing.ofPoly (d * a₀)) := by rw [hdz, ← map_mul, ← map_mul]
      _ = ι (x - CoordRing.ofPoly (d * a₀)) := (map_sub _ _ _).symm
      _ = ι ⟨0, x.im⟩ := by rw [hsub]
  have hdt₂_sq : ι (CoordRing.ofPoly (d ^ 2)) * t₂ ^ 2 =
      ι (CoordRing.ofPoly (x.im ^ 2 * F)) := by
    have hsq : (⟨0, x.im⟩ : CoordRing F) ^ 2 = CoordRing.ofPoly (x.im ^ 2 * F) := by
      rw [sq]
      apply CoordRing.ext
      · simp only [CoordRing.mul_re, CoordRing.ofPoly_re]; ring
      · simp only [CoordRing.mul_im, CoordRing.ofPoly_im]; ring
    calc ι (CoordRing.ofPoly (d ^ 2)) * t₂ ^ 2
        = (ι (CoordRing.ofPoly d) * t₂) ^ 2 := by rw [map_pow, map_pow, mul_pow]
      _ = ι ⟨0, x.im⟩ ^ 2 := by rw [hdt₂]
      _ = ι ((⟨0, x.im⟩ : CoordRing F) ^ 2) := (map_pow _ _ _).symm
      _ = ι (CoordRing.ofPoly (x.im ^ 2 * F)) := by rw [hsq]
  have hd_sq_dvd : d ^ 2 ∣ x.im ^ 2 * F :=
    poly_dvd_of_isIntegral_frac (pow_ne_zero 2 hd_ne) ht₂_sq_int hdt₂_sq
  have hd_dvd_im : d ∣ x.im := poly_dvd_of_sq_dvd_sq_mul_squarefree hFsq hd_ne hd_sq_dvd
  obtain ⟨b₀, hb₀⟩ := hd_dvd_im
  refine ⟨⟨a₀, b₀⟩, ?_⟩
  apply mul_left_cancel₀ hι_d_ne
  rw [hdz, ← map_mul]
  congr 1
  apply CoordRing.ext
  · simp [ha₀]
  · simp [hb₀]

instance : IsDedekindDomain (CoordRing FCurve) :=
  coordRing_isDedekindDomain squarefree_FCurve (by rw [FCurve_natDegree]; exact ⟨2, rfl⟩)

instance : IsDedekindDomain (CoordRing fCurve) :=
  coordRing_isDedekindDomain squarefree_fCurve (by rw [fCurve_natDegree]; exact ⟨2, rfl⟩)

theorem idealEquiv_iff_classGroup_eq {F : Polynomial ℚ} [IsDedekindDomain (CoordRing F)]
    {I J : Ideal (CoordRing F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    IdealEquiv I J ↔
      ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ =
        ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩ := by
  rw [ClassGroup.mk0_eq_mk0_iff]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, b, ha, hb, h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, b, ha, hb, h⟩

/-! ## Section 3: IdealEquiv Algebra, Mumford Reduction, and Uniqueness -/

lemma IdealEquiv.refl {F : Polynomial ℚ} (I : Ideal (CoordRing F)) : IdealEquiv I I :=
  ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩

lemma IdealEquiv.symm {F : Polynomial ℚ} {I J : Ideal (CoordRing F)} (h : IdealEquiv I J) :
    IdealEquiv J I := by
  rcases h with ⟨a, b, ha, hb, hab⟩
  exact ⟨b, a, hb, ha, hab.symm⟩

lemma IdealEquiv.of_eq {F : Polynomial ℚ} {I J : Ideal (CoordRing F)} (h : I = J) :
    IdealEquiv I J := h ▸ IdealEquiv.refl I

lemma IdealEquiv.trans {F : Polynomial ℚ} [IsDomain (CoordRing F)]
    {I J K : Ideal (CoordRing F)} (h1 : IdealEquiv I J) (h2 : IdealEquiv J K) :
    IdealEquiv I K := by
  rcases h1 with ⟨a₁, b₁, ha₁, hb₁, h1⟩
  rcases h2 with ⟨a₂, b₂, ha₂, hb₂, h2⟩
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero ha₁ ha₂, mul_ne_zero hb₁ hb₂, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
  calc Ideal.span {a₁} * Ideal.span {a₂} * I
      = Ideal.span {a₂} * (Ideal.span {a₁} * I) := by ring
    _ = Ideal.span {a₂} * (Ideal.span {b₁} * J) := by rw [h1]
    _ = Ideal.span {b₁} * (Ideal.span {a₂} * J) := by ring
    _ = Ideal.span {b₁} * (Ideal.span {b₂} * K) := by rw [h2]
    _ = Ideal.span {b₁} * Ideal.span {b₂} * K := by ring

lemma IdealEquiv.mul {F : Polynomial ℚ} [IsDomain (CoordRing F)]
    {I₁ I₂ J₁ J₂ : Ideal (CoordRing F)} (h1 : IdealEquiv I₁ J₁) (h2 : IdealEquiv I₂ J₂) :
    IdealEquiv (I₁ * I₂) (J₁ * J₂) := by
  rcases h1 with ⟨a₁, b₁, ha₁, hb₁, h1⟩
  rcases h2 with ⟨a₂, b₂, ha₂, hb₂, h2⟩
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero ha₁ ha₂, mul_ne_zero hb₁ hb₂, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
  calc Ideal.span {a₁} * Ideal.span {a₂} * (I₁ * I₂)
      = (Ideal.span {a₁} * I₁) * (Ideal.span {a₂} * I₂) := by ring
    _ = (Ideal.span {b₁} * J₁) * (Ideal.span {b₂} * J₂) := by rw [h1, h2]
    _ = Ideal.span {b₁} * Ideal.span {b₂} * (J₁ * J₂) := by ring

lemma IdealEquiv.pow {F : Polynomial ℚ} [IsDomain (CoordRing F)]
    {I J : Ideal (CoordRing F)} (h : IdealEquiv I J) (n : ℕ) :
    IdealEquiv (I ^ n) (J ^ n) := by
  induction n with
  | zero => simp [IdealEquiv.refl]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

lemma IdealEquiv.span_mul_left {F : Polynomial ℚ} {a : CoordRing F} (ha : a ≠ 0)
    (I : Ideal (CoordRing F)) : IdealEquiv (Ideal.span {a} * I) I :=
  ⟨1, a, one_ne_zero, ha, by rw [Ideal.span_singleton_one, Ideal.top_mul]⟩

lemma IdealEquiv.span_singleton_equiv_top {F : Polynomial ℚ} {a : CoordRing F} (ha : a ≠ 0) :
    IdealEquiv (Ideal.span {a}) ⊤ :=
  ⟨1, a, one_ne_zero, ha, by rw [Ideal.span_singleton_one, Ideal.top_mul, Ideal.mul_top]⟩

/-- Ideal `⟨U, w - V⟩` in `CoordRing F` for arbitrary polynomials `U, V`. -/
noncomputable def pairIdeal {F : Polynomial ℚ} (U V : Polynomial ℚ) : Ideal (CoordRing F) :=
  Ideal.span {CoordRing.ofPoly U, CoordRing.genW - CoordRing.ofPoly V}

lemma Mumford.toIdeal_eq_pairIdeal {F : Polynomial ℚ} (m : Mumford F) :
    m.toIdeal = pairIdeal m.U m.V := rfl

lemma mem_pairIdeal_iff {F U V : Polynomial ℚ} (hdiv : U ∣ F - V ^ 2) (x : CoordRing F) :
    x ∈ pairIdeal (F := F) U V ↔ U ∣ x.re + x.im * V := by
  constructor
  · intro hx
    let S : Ideal (CoordRing F) :=
      { carrier := {y : CoordRing F | U ∣ y.re + y.im * V}
        , add_mem' := fun {y z} hy hz => by
          change U ∣ (y.re + z.re) + (y.im + z.im) * V
          have h1 : (y.re + z.re) + (y.im + z.im) * V = (y.re + y.im * V) + (z.re + z.im * V) := by
            ring
          rw [h1]
          exact dvd_add hy hz
        zero_mem' := by change U ∣ 0 + 0 * V; simp
        smul_mem' := fun z {y} hy => by
          change U ∣ (z * y).re + (z * y).im * V
          have h1 : (z * y).re + (z * y).im * V =
              (z.re + z.im * V) * (y.re + y.im * V) + z.im * y.im * (F - V ^ 2) := by
            simp only [CoordRing.mul_re, CoordRing.mul_im]
            ring
          rw [h1]
          exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hdiv _) }
    have hle : pairIdeal (F := F) U V ≤ S := by
      rw [pairIdeal, Ideal.span_le]
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy2
      · change U ∣ U + 0 * V
        simp
      · rw [Set.mem_singleton_iff.mp hy2]
        change U ∣ (0 - V) + (1 - 0) * V
        simp
    exact hle hx
  · rintro ⟨q, hq⟩
    have hx : x = CoordRing.ofPoly q * CoordRing.ofPoly U +
        CoordRing.ofPoly x.im * (CoordRing.genW - CoordRing.ofPoly V) := by
      apply CoordRing.ext
      · simp only [CoordRing.add_re, CoordRing.mul_re, CoordRing.sub_re, CoordRing.ofPoly_re,
          CoordRing.ofPoly_im, CoordRing.genW]
        have hre : x.re = U * q - x.im * V := eq_sub_of_add_eq hq
        rw [hre]; ring
      · simp only [CoordRing.add_im, CoordRing.mul_im, CoordRing.sub_im, CoordRing.ofPoly_re,
          CoordRing.ofPoly_im, CoordRing.genW]
        ring
    rw [hx]
    have h1 : CoordRing.ofPoly U ∈ pairIdeal (F := F) U V :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h2 : CoordRing.genW - CoordRing.ofPoly V ∈ pairIdeal (F := F) U V :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

lemma pairIdeal_ne_bot {F U V : Polynomial ℚ} (hU : U ≠ 0) :
    pairIdeal (F := F) U V ≠ ⊥ := by
  intro hbot
  have hmem : CoordRing.ofPoly (F := F) U ∈ pairIdeal (F := F) U V :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [hbot, Ideal.mem_bot] at hmem
  exact hU (CoordRing.ofPoly_injective (by simpa using hmem))

lemma Mumford.toIdeal_ne_bot {F : Polynomial ℚ} (m : Mumford F) : m.toIdeal ≠ ⊥ :=
  pairIdeal_ne_bot m.monic.ne_zero

lemma pairIdeal_eq_of_dvd_sub {F U V₁ V₂ : Polynomial ℚ} (h1 : U ∣ F - V₁ ^ 2)
    (h12 : U ∣ V₁ - V₂) : pairIdeal (F := F) U V₁ = pairIdeal (F := F) U V₂ := by
  have h2 : U ∣ F - V₂ ^ 2 := by
    have heq : F - V₂ ^ 2 = (F - V₁ ^ 2) + (V₁ - V₂) * (V₁ + V₂) := by ring
    rw [heq]
    exact dvd_add h1 (dvd_mul_of_dvd_left h12 _)
  ext x
  rw [mem_pairIdeal_iff h1, mem_pairIdeal_iff h2]
  constructor
  · intro hx
    have heq : x.re + x.im * V₂ = (x.re + x.im * V₁) - x.im * (V₁ - V₂) := by ring
    rw [heq]
    exact dvd_sub hx (dvd_mul_of_dvd_right h12 _)
  · intro hx
    have heq : x.re + x.im * V₁ = (x.re + x.im * V₂) + x.im * (V₁ - V₂) := by ring
    rw [heq]
    exact dvd_add hx (dvd_mul_of_dvd_right h12 _)

lemma dvd_C_mul_iff {c : ℚ} (hc : c ≠ 0) (u v : Polynomial ℚ) :
    Polynomial.C c * u ∣ v ↔ u ∣ v := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨Polynomial.C c * q, by rw [hq]; ring⟩
  · rintro ⟨q, hq⟩
    refine ⟨Polynomial.C c⁻¹ * q, ?_⟩
    have h1 : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    calc v = u * q := hq
      _ = (Polynomial.C c * Polynomial.C c⁻¹) * (u * q) := by rw [h1, one_mul]
      _ = Polynomial.C c * u * (Polynomial.C c⁻¹ * q) := by ring

lemma pairIdeal_eq_of_C_mul {F U V : Polynomial ℚ} {c : ℚ} (hc : c ≠ 0)
    (hdiv : U ∣ F - V ^ 2) :
    pairIdeal (F := F) (Polynomial.C c * U) V = pairIdeal (F := F) U V := by
  have hdiv2 : Polynomial.C c * U ∣ F - V ^ 2 := (dvd_C_mul_iff hc U _).mpr hdiv
  ext x
  rw [mem_pairIdeal_iff hdiv2, mem_pairIdeal_iff hdiv]
  exact dvd_C_mul_iff hc U _

lemma pairIdeal_map_conj {F U V : Polynomial ℚ} :
    (pairIdeal (F := F) U V).map CoordRing.conj = pairIdeal (F := F) U (-V) := by
  rw [pairIdeal, pairIdeal, Ideal.map_span]
  have hset : CoordRing.conj '' {CoordRing.ofPoly (F := F) U, CoordRing.genW - CoordRing.ofPoly V} =
      {CoordRing.ofPoly U, -(CoordRing.genW - CoordRing.ofPoly (-V))} := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inl (CoordRing.conj_ofPoly U)
      · right
        apply CoordRing.ext <;> simp [CoordRing.genW]
    · rintro (rfl | rfl)
      · exact ⟨CoordRing.ofPoly U, Or.inl rfl, CoordRing.conj_ofPoly U⟩
      · refine ⟨CoordRing.genW - CoordRing.ofPoly V, Or.inr rfl, ?_⟩
        apply CoordRing.ext <;> simp [CoordRing.genW]
  rw [hset]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy2
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hy2]
      exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Ideal.span_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy2
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hy2]
      have hneg : -(CoordRing.genW (F := F) - CoordRing.ofPoly (-V)) ∈
          Ideal.span {CoordRing.ofPoly (F := F) U, -(CoordRing.genW - CoordRing.ofPoly (-V))} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      simpa using Submodule.neg_mem _ hneg

lemma pairIdeal_mul_conj {F U V : Polynomial ℚ} (hFsq : Squarefree F)
    (hdiv : U ∣ F - V ^ 2) :
    pairIdeal (F := F) U V * pairIdeal (F := F) U (-V) = Ideal.span {CoordRing.ofPoly U} := by
  rcases hdiv with ⟨W, hW⟩
  let J : Ideal (CoordRing F) :=
    Ideal.span {CoordRing.ofPoly U, CoordRing.genW - CoordRing.ofPoly V,
      CoordRing.genW + CoordRing.ofPoly V, CoordRing.ofPoly W}
  have hprod : pairIdeal (F := F) U V * pairIdeal (F := F) U (-V) =
      Ideal.span {CoordRing.ofPoly U} * J := by
    have hneg : CoordRing.genW (F := F) - CoordRing.ofPoly (-V) =
        CoordRing.genW + CoordRing.ofPoly V := by
      apply CoordRing.ext <;> simp [CoordRing.genW]
    have hmulW : (CoordRing.genW (F := F) - CoordRing.ofPoly V) *
        (CoordRing.genW + CoordRing.ofPoly V) =
        CoordRing.ofPoly U * CoordRing.ofPoly W := by
      rw [← map_mul, ← hW]
      apply CoordRing.ext
      · simp only [CoordRing.mul_re, CoordRing.sub_re, CoordRing.add_re,
          CoordRing.sub_im, CoordRing.add_im, CoordRing.ofPoly_re, CoordRing.ofPoly_im,
          CoordRing.genW]
        ring
      · simp only [CoordRing.mul_im, CoordRing.sub_re, CoordRing.add_re, CoordRing.sub_im,
          CoordRing.add_im, CoordRing.ofPoly_re, CoordRing.ofPoly_im, CoordRing.genW]
        ring
    apply le_antisymm
    · rw [pairIdeal, pairIdeal, hneg, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rcases Set.mem_insert_iff.mp ha with rfl | ha2 <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hb2
      · exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (Set.mem_insert _ _))
      · rw [Set.mem_singleton_iff.mp hb2]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      · rw [Set.mem_singleton_iff.mp ha2, mul_comm (CoordRing.genW - CoordRing.ofPoly V)]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · rw [Set.mem_singleton_iff.mp ha2, Set.mem_singleton_iff.mp hb2, hmulW]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    · rw [Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rw [Set.mem_singleton_iff.mp ha]
      have hU1 : CoordRing.ofPoly (F := F) U ∈ pairIdeal U V :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hU2 : CoordRing.ofPoly (F := F) U ∈ pairIdeal U (-V) :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hV1 : CoordRing.genW (F := F) - CoordRing.ofPoly V ∈ pairIdeal U V :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hV2 : CoordRing.genW (F := F) + CoordRing.ofPoly V ∈ pairIdeal U (-V) := by
        rw [← hneg]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases Set.mem_insert_iff.mp hb with rfl | hb2
      · exact Ideal.mul_mem_mul hU1 hU2
      · rcases Set.mem_insert_iff.mp hb2 with rfl | hb3
        · rw [mul_comm (CoordRing.ofPoly U)]
          exact Ideal.mul_mem_mul hV1 hU2
        · rcases Set.mem_insert_iff.mp hb3 with rfl | hb4
          · exact Ideal.mul_mem_mul hU1 hV2
          · rw [Set.mem_singleton_iff.mp hb4, ← hmulW]
            exact Ideal.mul_mem_mul hV1 hV2
  have hJtop : J = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hUJ : CoordRing.ofPoly (F := F) U ∈ J :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hWJ : CoordRing.ofPoly (F := F) W ∈ J :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hVJ : CoordRing.ofPoly (F := F) V ∈ J := by
      have h1 : CoordRing.genW (F := F) + CoordRing.ofPoly V ∈ J :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      have h2 : CoordRing.genW (F := F) - CoordRing.ofPoly V ∈ J :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have h2V : CoordRing.ofPoly (F := F) (Polynomial.C (2 : ℚ) * V) ∈ J := by
        have heq : CoordRing.ofPoly (F := F) (Polynomial.C (2 : ℚ) * V) =
            (CoordRing.genW + CoordRing.ofPoly V) - (CoordRing.genW - CoordRing.ofPoly V) := by
          apply CoordRing.ext
          · simp only [CoordRing.ofPoly_re, CoordRing.sub_re, CoordRing.add_re, CoordRing.genW,
              map_ofNat]
            ring
          · simp only [CoordRing.ofPoly_im, CoordRing.sub_im, CoordRing.add_im, CoordRing.genW]
            ring
        rw [heq]
        exact Ideal.sub_mem _ h1 h2
      have hVeq : CoordRing.ofPoly (F := F) V =
          CoordRing.ofPoly (Polynomial.C (1 / 2 : ℚ)) *
            CoordRing.ofPoly (Polynomial.C (2 : ℚ) * V) := by
        rw [← map_mul, ← mul_assoc, ← map_mul]
        norm_num
      rw [hVeq]
      exact Ideal.mul_mem_left _ _ h2V
    set g1 := EuclideanDomain.gcd V W with hg1_def
    set g := EuclideanDomain.gcd U g1 with hg_def
    have hgU : g ∣ U := EuclideanDomain.gcd_dvd_left U g1
    have hgg1 : g ∣ g1 := EuclideanDomain.gcd_dvd_right U g1
    have hgV : g ∣ V := dvd_trans hgg1 (EuclideanDomain.gcd_dvd_left V W)
    have hgW : g ∣ W := dvd_trans hgg1 (EuclideanDomain.gcd_dvd_right V W)
    have hgF : g * g ∣ F := by
      have hF : F = U * W + V ^ 2 := by
        rw [← hW]; ring
      rw [hF, sq]
      exact dvd_add (mul_dvd_mul hgU hgW) (mul_dvd_mul hgV hgV)
    have hg_unit : IsUnit g := hFsq g hgF
    rcases hg_unit.exists_left_inv with ⟨inv, hinv⟩
    have hbez1 : g1 = V * EuclideanDomain.gcdA V W + W * EuclideanDomain.gcdB V W :=
      EuclideanDomain.gcd_eq_gcd_ab V W
    have hbez : g = U * EuclideanDomain.gcdA U g1 + g1 * EuclideanDomain.gcdB U g1 :=
      EuclideanDomain.gcd_eq_gcd_ab U g1
    have h1 : (1 : CoordRing F) =
        CoordRing.ofPoly (inv * EuclideanDomain.gcdA U g1) * CoordRing.ofPoly U +
        CoordRing.ofPoly (inv * EuclideanDomain.gcdB U g1 * EuclideanDomain.gcdA V W) *
          CoordRing.ofPoly V +
        CoordRing.ofPoly (inv * EuclideanDomain.gcdB U g1 * EuclideanDomain.gcdB V W) *
          CoordRing.ofPoly W := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_one CoordRing.ofPoly]
      congr 1
      calc (1 : Polynomial ℚ) = inv * g := hinv.symm
        _ = inv * (U * EuclideanDomain.gcdA U g1 +
              (V * EuclideanDomain.gcdA V W + W * EuclideanDomain.gcdB V W) *
                EuclideanDomain.gcdB U g1) := by rw [hbez, hbez1]
        _ = inv * EuclideanDomain.gcdA U g1 * U +
              inv * EuclideanDomain.gcdB U g1 * EuclideanDomain.gcdA V W * V +
              inv * EuclideanDomain.gcdB U g1 * EuclideanDomain.gcdB V W * W := by ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hUJ)
      (Ideal.mul_mem_left _ _ hVJ)) (Ideal.mul_mem_left _ _ hWJ)
  rw [hprod, hJtop, Ideal.mul_top]

lemma exists_pairIdeal_of_ne_bot {F : Polynomial ℚ} (hFdeg : Odd F.natDegree)
    {I : Ideal (CoordRing F)} (hI : I ≠ ⊥) :
    ∃ (r U V : Polynomial ℚ), r ≠ 0 ∧ U.Monic ∧ U ∣ F - V ^ 2 ∧
      I = Ideal.span {CoordRing.ofPoly r} * pairIdeal (F := F) U V := by
  classical
  have hI_nonempty : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hI
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    exact h x hx
  obtain ⟨x₀, hx₀I, hx₀ne⟩ := hI_nonempty
  have hnorm_ne : CoordRing.normPoly x₀ ≠ 0 :=
    mt (CoordRing.normPoly_eq_zero_iff hFdeg x₀).mp hx₀ne
  have hnorm_mem : CoordRing.ofPoly (CoordRing.normPoly x₀) ∈ I := by
    rw [← CoordRing.mul_conj x₀]
    exact Ideal.mul_mem_right _ I hx₀I
  have him_ex : ∃ n : ℕ, ∃ b : Polynomial ℚ, b ≠ 0 ∧ b.natDegree = n ∧ ∃ a, (⟨a, b⟩ : CoordRing F) ∈ I := by
    refine ⟨(CoordRing.normPoly x₀).natDegree, CoordRing.normPoly x₀, hnorm_ne, rfl, 0, ?_⟩
    have hmul : CoordRing.genW * CoordRing.ofPoly (CoordRing.normPoly x₀) =
        (⟨0, CoordRing.normPoly x₀⟩ : CoordRing F) := by
      apply CoordRing.ext <;> simp [CoordRing.genW]
    rw [← hmul]
    exact Ideal.mul_mem_left I _ hnorm_mem
  let n_r := Nat.find him_ex
  have hn_r := Nat.find_spec him_ex
  obtain ⟨r, hr_ne, hr_deg, q, hqrI⟩ := hn_r
  have hr_min : ∀ y ∈ I, r ∣ y.im := by
    intro y hyI
    let t := y.im / r
    let rem := HMod.hMod y.im r
    have hdiv : y.im = r * t + rem := (EuclideanDomain.div_add_mod y.im r).symm
    have hrem_mem : (⟨y.re - t * q, rem⟩ : CoordRing F) ∈ I := by
      have heq : (⟨y.re - t * q, rem⟩ : CoordRing F) = y - CoordRing.ofPoly t * ⟨q, r⟩ := by
        apply CoordRing.ext
        · simp
        · simp [hdiv]; ring
      rw [heq]
      exact Ideal.sub_mem I hyI (Ideal.mul_mem_left I _ hqrI)
    have hrem0 : rem = 0 := by
      by_contra hrem_ne
      have hlt : rem.natDegree < r.natDegree :=
        Polynomial.natDegree_lt_natDegree hrem_ne (Polynomial.degree_mod_lt y.im hr_ne)
      have hspec : ∃ b : Polynomial ℚ, b ≠ 0 ∧ b.natDegree = rem.natDegree ∧
          ∃ a, (⟨a, b⟩ : CoordRing F) ∈ I :=
        ⟨rem, hrem_ne, rfl, y.re - t * q, hrem_mem⟩
      have hle : n_r ≤ rem.natDegree := Nat.find_min' him_ex hspec
      omega
    rw [hrem0, add_zero] at hdiv
    exact ⟨t, hdiv⟩
  have hre_ex : ∃ n : ℕ, ∃ a : Polynomial ℚ, a ≠ 0 ∧ a.natDegree = n ∧
      CoordRing.ofPoly (F := F) a ∈ I :=
    ⟨(CoordRing.normPoly x₀).natDegree, CoordRing.normPoly x₀, hnorm_ne, rfl, hnorm_mem⟩
  let n_p := Nat.find hre_ex
  have hn_p := Nat.find_spec hre_ex
  obtain ⟨p, hp_ne, hp_deg, hpI⟩ := hn_p
  have hp_min : ∀ a : Polynomial ℚ, CoordRing.ofPoly (F := F) a ∈ I → p ∣ a := by
    intro a haI
    let t := a / p
    let rem := HMod.hMod a p
    have hdiv : a = p * t + rem := (EuclideanDomain.div_add_mod a p).symm
    have hrem_mem : CoordRing.ofPoly (F := F) rem ∈ I := by
      have heq : CoordRing.ofPoly (F := F) rem =
          CoordRing.ofPoly a - CoordRing.ofPoly t * CoordRing.ofPoly p := by
        rw [← map_mul, ← map_sub]
        congr 1
        rw [hdiv]; ring
      rw [heq]
      exact Ideal.sub_mem I haI (Ideal.mul_mem_left I _ hpI)
    have hrem0 : rem = 0 := by
      by_contra hrem_ne
      have hlt : rem.natDegree < p.natDegree :=
        Polynomial.natDegree_lt_natDegree hrem_ne (Polynomial.degree_mod_lt a hp_ne)
      have hspec : ∃ a' : Polynomial ℚ, a' ≠ 0 ∧ a'.natDegree = rem.natDegree ∧
          CoordRing.ofPoly (F := F) a' ∈ I :=
        ⟨rem, hrem_ne, rfl, hrem_mem⟩
      have hle : n_p ≤ rem.natDegree := Nat.find_min' hre_ex hspec
      omega
    rw [hrem0, add_zero] at hdiv
    exact ⟨t, hdiv⟩
  have hr_dvd_p : r ∣ p := by
    have h1 : (⟨0, p⟩ : CoordRing F) ∈ I := by
      have heq : (⟨0, p⟩ : CoordRing F) = CoordRing.genW * CoordRing.ofPoly p := by
        apply CoordRing.ext <;> simp [CoordRing.genW]
      rw [heq]
      exact Ideal.mul_mem_left I _ hpI
    exact hr_min ⟨0, p⟩ h1
  have hr_dvd_q : r ∣ q := by
    have h1 : (⟨r * F, q⟩ : CoordRing F) ∈ I := by
      have heq : (⟨r * F, q⟩ : CoordRing F) = CoordRing.genW * ⟨q, r⟩ := by
        apply CoordRing.ext <;> simp [CoordRing.genW]
      rw [heq]
      exact Ideal.mul_mem_left I _ hqrI
    exact hr_min ⟨r * F, q⟩ h1
  obtain ⟨U₀, hU₀⟩ := hr_dvd_p
  obtain ⟨q₀, hq₀⟩ := hr_dvd_q
  have hU₀_ne : U₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hU₀
    exact hp_ne hU₀
  have hU₀_dvd : U₀ ∣ F - (-q₀) ^ 2 := by
    have hmem : CoordRing.ofPoly (F := F) (r * (F - q₀ ^ 2)) ∈ I := by
      have heq : CoordRing.ofPoly (F := F) (r * (F - q₀ ^ 2)) =
          (⟨-q₀, 1⟩ : CoordRing F) * ⟨q, r⟩ := by
        apply CoordRing.ext
        · simp only [CoordRing.ofPoly_re, CoordRing.mul_re, hq₀]; ring
        · simp only [CoordRing.ofPoly_im, CoordRing.mul_im, hq₀]; ring
      rw [heq]
      exact Ideal.mul_mem_left I _ hqrI
    rcases hp_min _ hmem with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ hr_ne
    calc r * (F - (-q₀) ^ 2) = r * (F - q₀ ^ 2) := by ring
      _ = p * k := hk
      _ = r * U₀ * k := by rw [hU₀]
      _ = r * (U₀ * k) := by ring
  let c : ℚ := U₀.leadingCoeff⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hU₀_ne)
  let U : Polynomial ℚ := Polynomial.C c * U₀
  have hU_monic : U.Monic := by
    dsimp only [U, c]
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hU₀_ne)]
  have hU_dvd : U ∣ F - (-q₀) ^ 2 := (dvd_C_mul_iff hc_ne U₀ _).mpr hU₀_dvd
  have hpair_eq : pairIdeal (F := F) U (-q₀) = pairIdeal (F := F) U₀ (-q₀) :=
    pairIdeal_eq_of_C_mul hc_ne hU₀_dvd
  refine ⟨r, U, -q₀, hr_ne, hU_monic, hU_dvd, ?_⟩
  rw [hpair_eq]
  apply le_antisymm
  · intro y hyI
    obtain ⟨b₀, hb₀⟩ := hr_min y hyI
    have hre_mem : CoordRing.ofPoly (F := F) (y.re - b₀ * q) ∈ I := by
      have heq : CoordRing.ofPoly (F := F) (y.re - b₀ * q) =
          y - CoordRing.ofPoly b₀ * ⟨q, r⟩ := by
        apply CoordRing.ext
        · simp
        · simp [hb₀]; ring
      rw [heq]
      exact Ideal.sub_mem I hyI (Ideal.mul_mem_left I _ hqrI)
    obtain ⟨t, ht⟩ := hp_min _ hre_mem
    have hy_eq : y = CoordRing.ofPoly r *
        (CoordRing.ofPoly t * CoordRing.ofPoly U₀ +
          CoordRing.ofPoly b₀ * (CoordRing.genW - CoordRing.ofPoly (-q₀))) := by
      apply CoordRing.ext
      · simp only [CoordRing.mul_re, CoordRing.add_re, CoordRing.sub_re, CoordRing.ofPoly_re,
          CoordRing.ofPoly_im, CoordRing.genW]
        have hre : y.re = p * t + b₀ * q := eq_add_of_sub_eq ht
        rw [hre, hU₀, hq₀]; ring
      · simp only [CoordRing.mul_im, CoordRing.add_im, CoordRing.sub_im, CoordRing.ofPoly_re,
          CoordRing.ofPoly_im, CoordRing.genW]
        rw [hb₀]; ring
    rw [hy_eq]
    refine Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) ?_
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [pairIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rw [Set.mem_singleton_iff.mp ha]
    rcases Set.mem_insert_iff.mp hb with rfl | hb2
    · rw [← map_mul, ← hU₀]
      exact hpI
    · rw [Set.mem_singleton_iff.mp hb2]
      have heq : CoordRing.ofPoly (F := F) r * (CoordRing.genW - CoordRing.ofPoly (-q₀)) =
          ⟨q, r⟩ := by
        apply CoordRing.ext
        · simp only [CoordRing.mul_re, CoordRing.sub_re, CoordRing.ofPoly_re, CoordRing.ofPoly_im,
            CoordRing.genW, hq₀]; ring
        · simp only [CoordRing.mul_im, CoordRing.sub_im, CoordRing.ofPoly_re, CoordRing.ofPoly_im,
            CoordRing.genW]; ring
      rw [heq]
      exact hqrI

lemma exists_mumford_equiv_of_pairIdeal {F : Polynomial ℚ} (hFdeg : F.natDegree = 5) :
    ∀ n : ℕ, ∀ U V : Polynomial ℚ, U.Monic → U.natDegree = n → U ∣ F - V ^ 2 →
      ∃ m : Mumford F, IdealEquiv (pairIdeal (F := F) U V) m.toIdeal := by
  have hFodd : Odd F.natDegree := by rw [hFdeg]; exact ⟨2, rfl⟩
  have : IsDomain (CoordRing F) := coordRing_isDomain hFodd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U V hUm hUdeg hdiv
    let V₀ := Polynomial.modByMonic V U
    have hV₀_sub : U ∣ V - V₀ := by
      have hdm := Polynomial.modByMonic_add_div V U
      refine ⟨Polynomial.divByMonic V U, ?_⟩
      dsimp only [V₀]
      calc V - Polynomial.modByMonic V U
          = Polynomial.modByMonic V U + U * Polynomial.divByMonic V U - Polynomial.modByMonic V U := by
            rw [hdm]
        _ = U * Polynomial.divByMonic V U := by ring
    have hdiv₀ : U ∣ F - V₀ ^ 2 := by
      have heq : F - V₀ ^ 2 = (F - V ^ 2) + (V - V₀) * (V + V₀) := by ring
      rw [heq]
      exact dvd_add hdiv (dvd_mul_of_dvd_left hV₀_sub _)
    have hpair₀ : pairIdeal (F := F) U V = pairIdeal (F := F) U V₀ :=
      pairIdeal_eq_of_dvd_sub hdiv hV₀_sub
    have hdegV₀ : V₀ = 0 ∨ V₀.natDegree < U.natDegree := by
      by_cases h0 : V₀ = 0
      · exact Or.inl h0
      · right
        have hU0 : U.natDegree ≠ 0 := by
          intro hdeg0
          have hU1 : U = 1 := Polynomial.eq_one_of_monic_natDegree_zero hUm hdeg0
          apply h0
          dsimp only [V₀]
          rw [hU1, Polynomial.modByMonic_one]
        have hlt : V₀.degree < U.degree := Polynomial.degree_modByMonic_lt V hUm
        exact (Polynomial.natDegree_lt_natDegree_iff h0).mpr hlt
    by_cases hle : U.natDegree ≤ 2
    · refine ⟨⟨U, V₀, hUm, hle, hdegV₀, hdiv₀⟩, ?_⟩
      rw [Mumford.toIdeal_eq_pairIdeal, hpair₀]
      exact IdealEquiv.refl _
    · rcases hdiv₀ with ⟨W, hW⟩
      have hW_ne : W ≠ 0 := by
        intro hW0
        rw [hW0, mul_zero] at hW
        have hFV : F = V₀ ^ 2 := sub_eq_zero.mp hW
        have hFne : F ≠ 0 := by
          intro hF0
          rw [hF0, natDegree_zero] at hFdeg
          omega
        have hV₀_ne : V₀ ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero] at hFV
          exact hFne hFV
        have hd : F.natDegree = 2 * V₀.natDegree := by
          rw [hFV, natDegree_pow]
        omega
      let c : ℚ := W.leadingCoeff⁻¹
      have hc_ne : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hW_ne)
      let U' : Polynomial ℚ := Polynomial.C c * W
      have hU'_monic : U'.Monic := by
        dsimp only [U', c]
        rw [Monic, leadingCoeff_mul, leadingCoeff_C,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hW_ne)]
      have hU'_dvd : U' ∣ F - (-V₀) ^ 2 := by
        refine ⟨Polynomial.C W.leadingCoeff * U, ?_⟩
        have h1 : Polynomial.C c * Polynomial.C W.leadingCoeff = 1 := by
          rw [← map_mul]
          dsimp only [c]
          rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hW_ne), map_one]
        calc F - (-V₀) ^ 2 = F - V₀ ^ 2 := by ring
          _ = U * W := hW
          _ = (Polynomial.C c * Polynomial.C W.leadingCoeff) * (U * W) := by rw [h1, one_mul]
          _ = (Polynomial.C c * W) * (Polynomial.C W.leadingCoeff * U) := by ring
      have hU'_deg_lt : U'.natDegree < n := by
        have hU'_deg : U'.natDegree = W.natDegree := by
          dsimp only [U']
          exact natDegree_C_mul hc_ne
        have hmul_deg : (F - V₀ ^ 2).natDegree = U.natDegree + W.natDegree := by
          rw [hW, natDegree_mul hUm.ne_zero hW_ne]
        have hsub_deg : (F - V₀ ^ 2).natDegree ≤ max F.natDegree (V₀ ^ 2).natDegree :=
          natDegree_sub_le F (V₀ ^ 2)
        have hVsq_deg : (V₀ ^ 2).natDegree ≤ 2 * (n - 1) := by
          rcases hdegV₀ with h0 | hlt
          · rw [h0]; simp
          · rw [natDegree_pow]
            omega
        rw [hU'_deg]
        omega
      have heq_step : IdealEquiv (pairIdeal (F := F) U V₀) (pairIdeal (F := F) U' (-V₀)) := by
        refine ⟨CoordRing.ofPoly U', CoordRing.genW - CoordRing.ofPoly V₀, ?_, ?_, ?_⟩
        · intro h0
          exact hU'_monic.ne_zero (CoordRing.ofPoly_injective (by simpa using h0))
        · intro h0
          have him : (CoordRing.genW (F := F) - CoordRing.ofPoly V₀).im = 0 :=
            congrArg CoordRing.im h0
          simp [CoordRing.genW] at him
        · have hneg : CoordRing.genW (F := F) - CoordRing.ofPoly (-V₀) =
              CoordRing.genW + CoordRing.ofPoly V₀ := by
            apply CoordRing.ext <;> simp [CoordRing.genW]
          have hprod : (CoordRing.genW (F := F) - CoordRing.ofPoly V₀) *
              (CoordRing.genW + CoordRing.ofPoly V₀) =
              CoordRing.ofPoly U' * CoordRing.ofPoly (Polynomial.C W.leadingCoeff * U) := by
            have h1 : Polynomial.C c * Polynomial.C W.leadingCoeff = 1 := by
              rw [← map_mul]
              dsimp only [c]
              rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hW_ne), map_one]
            rw [← map_mul]
            have hpoly : U' * (Polynomial.C W.leadingCoeff * U) = F - V₀ ^ 2 := by
              dsimp only [U']
              calc Polynomial.C c * W * (Polynomial.C W.leadingCoeff * U)
                  = (Polynomial.C c * Polynomial.C W.leadingCoeff) * (U * W) := by ring
                _ = U * W := by rw [h1, one_mul]
                _ = F - V₀ ^ 2 := hW.symm
            rw [hpoly]
            apply CoordRing.ext
            · simp only [CoordRing.mul_re, CoordRing.sub_re, CoordRing.add_re, CoordRing.sub_im,
                CoordRing.add_im, CoordRing.ofPoly_re, CoordRing.ofPoly_im, CoordRing.genW]
              ring
            · simp only [CoordRing.mul_im, CoordRing.sub_re, CoordRing.add_re, CoordRing.sub_im,
                CoordRing.add_im, CoordRing.ofPoly_re, CoordRing.ofPoly_im, CoordRing.genW]
              ring
          rw [pairIdeal, pairIdeal, hneg, Ideal.span_mul_span, Ideal.span_mul_span]
          apply le_antisymm
          · rw [Ideal.span_le]
            rintro _ ⟨a, ha, b, hb, rfl⟩
            dsimp only
            rw [Set.mem_singleton_iff.mp ha]
            rcases Set.mem_insert_iff.mp hb with rfl | hb2
            · have hU_eq : CoordRing.ofPoly (F := F) U' * CoordRing.ofPoly U =
                  CoordRing.ofPoly (Polynomial.C c) *
                    ((CoordRing.genW - CoordRing.ofPoly V₀) *
                      (CoordRing.genW + CoordRing.ofPoly V₀)) := by
                rw [hprod, ← map_mul, ← map_mul, ← map_mul]
                congr 1
                have h1 : Polynomial.C c * Polynomial.C W.leadingCoeff = 1 := by
                  rw [← map_mul]
                  dsimp only [c]
                  rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hW_ne), map_one]
                calc U' * U = U' * ((Polynomial.C c * Polynomial.C W.leadingCoeff) * U) := by
                      rw [h1, one_mul]
                  _ = Polynomial.C c * (U' * (Polynomial.C W.leadingCoeff * U)) := by ring
              rw [hU_eq]
              refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
              exact ⟨CoordRing.genW - CoordRing.ofPoly V₀, Set.mem_singleton _,
                CoordRing.genW + CoordRing.ofPoly V₀, Set.mem_insert_of_mem _ (Set.mem_singleton _),
                rfl⟩
            · rw [Set.mem_singleton_iff.mp hb2, mul_comm (CoordRing.ofPoly U')]
              exact Ideal.subset_span ⟨CoordRing.genW - CoordRing.ofPoly V₀, Set.mem_singleton _,
                CoordRing.ofPoly U', Set.mem_insert _ _, rfl⟩
          · rw [Ideal.span_le]
            rintro _ ⟨a, ha, b, hb, rfl⟩
            dsimp only
            rw [Set.mem_singleton_iff.mp ha]
            rcases Set.mem_insert_iff.mp hb with rfl | hb2
            · rw [mul_comm (CoordRing.genW - CoordRing.ofPoly V₀)]
              exact Ideal.subset_span ⟨CoordRing.ofPoly U', Set.mem_singleton _,
                CoordRing.genW - CoordRing.ofPoly V₀,
                Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
            · rw [Set.mem_singleton_iff.mp hb2, hprod]
              have hU_eq : CoordRing.ofPoly (F := F) U' *
                    CoordRing.ofPoly (Polynomial.C W.leadingCoeff * U) =
                  CoordRing.ofPoly (Polynomial.C W.leadingCoeff) *
                    (CoordRing.ofPoly U' * CoordRing.ofPoly U) := by
                rw [← map_mul, ← map_mul, ← map_mul]
                congr 1; ring
              rw [hU_eq]
              refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
              exact ⟨CoordRing.ofPoly U', Set.mem_singleton _, CoordRing.ofPoly U,
                Set.mem_insert _ _, rfl⟩
      obtain ⟨m, hm⟩ := ih U'.natDegree hU'_deg_lt U' (-V₀) hU'_monic rfl hU'_dvd
      exact ⟨m, (IdealEquiv.of_eq hpair₀).trans (heq_step.trans hm)⟩

theorem exists_mumford_equiv_of_deg5 {F : Polynomial ℚ} (hFdeg : F.natDegree = 5)
    {I : Ideal (CoordRing F)} (hI : I ≠ ⊥) :
    ∃ m : Mumford F, IdealEquiv I m.toIdeal := by
  have hFodd : Odd F.natDegree := by rw [hFdeg]; exact ⟨2, rfl⟩
  have : IsDomain (CoordRing F) := coordRing_isDomain hFodd
  obtain ⟨r, U, V, hr_ne, hUm, hdiv, hIeq⟩ := exists_pairIdeal_of_ne_bot hFodd hI
  obtain ⟨m, hm⟩ := exists_mumford_equiv_of_pairIdeal hFdeg U.natDegree U V hUm rfl hdiv
  have hr_ne' : CoordRing.ofPoly (F := F) r ≠ 0 := by
    intro h0
    exact hr_ne (CoordRing.ofPoly_injective (by simpa using h0))
  exact ⟨m, ((IdealEquiv.of_eq hIeq).trans (IdealEquiv.span_mul_left hr_ne' _)).trans hm⟩

theorem exists_mumford_equiv {I : Ideal (CoordRing FCurve)} (hI : I ≠ ⊥) :
    ∃ m : Mumford FCurve, IdealEquiv I m.toIdeal :=
  exists_mumford_equiv_of_deg5 FCurve_natDegree hI

theorem exists_mumford_classGroup (x : ClassGroup (CoordRing FCurve)) :
    ∃ m : Mumford FCurve,
      x = ClassGroup.mk0 ⟨m.toIdeal, mem_nonZeroDivisors_of_ne_zero m.toIdeal_ne_bot⟩ := by
  obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective x
  have hIne : I ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp hI
  obtain ⟨m, hm⟩ := exists_mumford_equiv hIne
  refine ⟨m, ?_⟩
  exact (idealEquiv_iff_classGroup_eq hIne m.toIdeal_ne_bot).mp hm

lemma natDegree_sub_eq_max_of_ne {p q : Polynomial ℚ} (h : p.natDegree ≠ q.natDegree) :
    (p - q).natDegree = max p.natDegree q.natDegree := by
  rw [sub_eq_add_neg]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hlt' : p.natDegree < (-q).natDegree := by simpa [natDegree_neg] using hlt
    rw [natDegree_add_eq_right_of_natDegree_lt hlt', natDegree_neg, max_eq_right (le_of_lt hlt)]
  · have hgt' : (-q).natDegree < p.natDegree := by simpa [natDegree_neg] using hgt
    rw [natDegree_add_eq_left_of_natDegree_lt hgt', max_eq_left (le_of_lt hgt)]

lemma isUnit_coordRing_im_eq_zero {F : Polynomial ℚ} (hF : Odd F.natDegree)
    {u : CoordRing F} (hu : IsUnit u) : u.im = 0 ∧ ∃ c : ℚ, c ≠ 0 ∧ u.re = Polynomial.C c := by
  rcases hu with ⟨⟨u, v, huv, _⟩, rfl⟩
  have hnorm : CoordRing.normPoly u * CoordRing.normPoly v = 1 := by
    rw [← CoordRing.normPoly_mul, huv]
    simp [CoordRing.normPoly]
  have hunit_norm : IsUnit (CoordRing.normPoly u) := isUnit_iff_exists_inv.mpr ⟨_, hnorm⟩
  have hdeg_norm : (CoordRing.normPoly u).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hunit_norm
  have hFne : F ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hF
    exact Nat.not_odd_zero hF
  have him0 : u.im = 0 := by
    by_contra him_ne
    have hdeg_imF : (u.im ^ 2 * F).natDegree = 2 * u.im.natDegree + F.natDegree := by
      rw [natDegree_mul (pow_ne_zero 2 him_ne) hFne, natDegree_pow]
    have hdeg_pos : 0 < (CoordRing.normPoly u).natDegree := by
      unfold CoordRing.normPoly
      by_cases hre0 : u.re = 0
      · rw [hre0, zero_pow two_ne_zero, zero_sub, natDegree_neg, hdeg_imF]
        rcases hF with ⟨k, hk⟩; omega
      · have hdeg_re : (u.re ^ 2).natDegree = 2 * u.re.natDegree := natDegree_pow _ _
        have hne_deg : (u.re ^ 2).natDegree ≠ (u.im ^ 2 * F).natDegree := by
          rw [hdeg_re, hdeg_imF]
          rcases hF with ⟨k, hk⟩; omega
        rw [natDegree_sub_eq_max_of_ne hne_deg, hdeg_imF]
        rcases hF with ⟨k, hk⟩; omega
    omega
  have hre_sq : u.re ^ 2 = CoordRing.normPoly u := by
    simp [CoordRing.normPoly, him0]
  have hre_ne : u.re ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hre_sq
    rw [← hre_sq, zero_mul] at hnorm
    exact zero_ne_one hnorm
  have hre_deg : u.re.natDegree = 0 := by
    have h1 : 2 * u.re.natDegree = 0 := by
      rw [← natDegree_pow, hre_sq, hdeg_norm]
    omega
  refine ⟨him0, u.re.coeff 0, ?_, ?_⟩
  · intro hc0
    apply hre_ne
    rw [Polynomial.eq_C_of_natDegree_eq_zero hre_deg, hc0, map_zero]
  · exact Polynomial.eq_C_of_natDegree_eq_zero hre_deg

lemma dvd_of_mem_span_ofPoly {F : Polynomial ℚ} {p : Polynomial ℚ} {x : CoordRing F}
    (hx : x ∈ Ideal.span {CoordRing.ofPoly (F := F) p}) : p ∣ x.re ∧ p ∣ x.im := by
  rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩
  exact ⟨⟨y.re, by simp [mul_comm]⟩, ⟨y.im, by simp [mul_comm]⟩⟩

theorem mumford_unique_of_deg5 {F : Polynomial ℚ} (hFsq : Squarefree F) (hFdeg : F.natDegree = 5)
    {m₁ m₂ : Mumford F} (h : IdealEquiv m₁.toIdeal m₂.toIdeal) : m₁ = m₂ := by
  have hFodd : Odd F.natDegree := by rw [hFdeg]; exact ⟨2, rfl⟩
  have hFne : F ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hFdeg; omega
  have : IsDomain (CoordRing F) := coordRing_isDomain hFodd
  rcases h with ⟨a, b, ha, hb, hab⟩
  let I : Ideal (CoordRing F) := m₁.toIdeal * pairIdeal m₂.U (-m₂.V)
  have hmul : Ideal.span {a} * I = Ideal.span {b * CoordRing.ofPoly m₂.U} := by
    dsimp only [I]
    calc Ideal.span {a} * (m₁.toIdeal * pairIdeal m₂.U (-m₂.V))
        = (Ideal.span {a} * m₁.toIdeal) * pairIdeal m₂.U (-m₂.V) := by ring
      _ = (Ideal.span {b} * m₂.toIdeal) * pairIdeal m₂.U (-m₂.V) := by rw [hab]
      _ = Ideal.span {b} * (pairIdeal m₂.U m₂.V * pairIdeal m₂.U (-m₂.V)) := by
          rw [Mumford.toIdeal_eq_pairIdeal]; ring
      _ = Ideal.span {b} * Ideal.span {CoordRing.ofPoly m₂.U} := by
          rw [pairIdeal_mul_conj hFsq m₂.dvd]
      _ = Ideal.span {b * CoordRing.ofPoly m₂.U} := Ideal.span_singleton_mul_span_singleton b _
  have hc_mem : b * CoordRing.ofPoly (F := F) m₂.U ∈ Ideal.span {a} * I := by
    rw [hmul]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨z, hzI, hza⟩ := Ideal.mem_span_singleton_mul.mp hc_mem
  have hI_eq : I = Ideal.span {z} := by
    apply le_antisymm
    · intro y hyI
      have hay : a * y ∈ Ideal.span {a * z} := by
        rw [hza, ← hmul]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hyI
      rcases Ideal.mem_span_singleton.mp hay with ⟨r, hr⟩
      have hy : y = z * r := mul_left_cancel₀ ha (by rw [hr]; ring)
      exact Ideal.mem_span_singleton.mpr ⟨r, hy⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hzI
  have hIconj : I.map CoordRing.conj = pairIdeal m₁.U (-m₁.V) * m₂.toIdeal := by
    dsimp only [I]
    rw [Ideal.map_mul, Mumford.toIdeal_eq_pairIdeal, pairIdeal_map_conj, pairIdeal_map_conj,
      neg_neg, Mumford.toIdeal_eq_pairIdeal]
  have hnorm_ideal : Ideal.span {CoordRing.ofPoly (CoordRing.normPoly z)} =
      Ideal.span {CoordRing.ofPoly (F := F) (m₁.U * m₂.U)} := by
    have h1 : I * I.map CoordRing.conj = Ideal.span {CoordRing.ofPoly (CoordRing.normPoly z)} := by
      rw [hI_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
        CoordRing.mul_conj]
    have h2 : I * I.map CoordRing.conj = Ideal.span {CoordRing.ofPoly (m₁.U * m₂.U)} := by
      rw [hIconj]
      dsimp only [I]
      calc m₁.toIdeal * pairIdeal m₂.U (-m₂.V) * (pairIdeal m₁.U (-m₁.V) * m₂.toIdeal)
          = (pairIdeal m₁.U m₁.V * pairIdeal m₁.U (-m₁.V)) *
            (pairIdeal m₂.U m₂.V * pairIdeal m₂.U (-m₂.V)) := by
            rw [Mumford.toIdeal_eq_pairIdeal, Mumford.toIdeal_eq_pairIdeal]; ring
        _ = Ideal.span {CoordRing.ofPoly m₁.U} * Ideal.span {CoordRing.ofPoly m₂.U} := by
            rw [pairIdeal_mul_conj hFsq m₁.dvd, pairIdeal_mul_conj hFsq m₂.dvd]
        _ = Ideal.span {CoordRing.ofPoly (m₁.U * m₂.U)} := by
            rw [Ideal.span_singleton_mul_span_singleton, map_mul]
    rw [← h1, h2]
  have hassoc : Associated (CoordRing.ofPoly (F := F) (CoordRing.normPoly z))
      (CoordRing.ofPoly (F := F) (m₁.U * m₂.U)) :=
    Ideal.span_singleton_eq_span_singleton.mp hnorm_ideal
  rcases hassoc with ⟨u, hu⟩
  obtain ⟨_, c, hc_ne, hu_re⟩ := isUnit_coordRing_im_eq_zero hFodd u.isUnit
  have hnorm_eq : CoordRing.normPoly z * Polynomial.C c = m₁.U * m₂.U := by
    have hre := congrArg CoordRing.re hu
    simp only [CoordRing.mul_re, CoordRing.ofPoly_re, CoordRing.ofPoly_im,
      zero_mul, add_zero] at hre
    rw [← hu_re]
    exact hre
  have hnorm_deg : (CoordRing.normPoly z).natDegree = m₁.U.natDegree + m₂.U.natDegree := by
    have h1 : (CoordRing.normPoly z * Polynomial.C c).natDegree = (CoordRing.normPoly z).natDegree := by
      rw [mul_comm]
      exact natDegree_C_mul hc_ne
    rw [← h1, hnorm_eq, natDegree_mul m₁.monic.ne_zero m₂.monic.ne_zero]
  have hzim : z.im = 0 := by
    by_contra hzim_ne
    have hdeg_imF : (z.im ^ 2 * F).natDegree = 2 * z.im.natDegree + 5 := by
      rw [natDegree_mul (pow_ne_zero 2 hzim_ne) hFne, natDegree_pow, hFdeg]
    have hge5 : 5 ≤ (CoordRing.normPoly z).natDegree := by
      unfold CoordRing.normPoly
      by_cases hre0 : z.re = 0
      · rw [hre0, zero_pow two_ne_zero, zero_sub, natDegree_neg, hdeg_imF]; omega
      · have hdeg_re : (z.re ^ 2).natDegree = 2 * z.re.natDegree := natDegree_pow _ _
        have hne_deg : (z.re ^ 2).natDegree ≠ (z.im ^ 2 * F).natDegree := by
          rw [hdeg_re, hdeg_imF]; omega
        rw [natDegree_sub_eq_max_of_ne hne_deg, hdeg_imF]; omega
    have hle4 : (CoordRing.normPoly z).natDegree ≤ 4 := by
      rw [hnorm_deg]; have := m₁.degU; have := m₂.degU; omega
    omega
  have hz_eq : z = CoordRing.ofPoly z.re := CoordRing.ext rfl hzim
  have hz_ne : z.re ≠ 0 := by
    intro h0
    have hz0 : z = 0 := CoordRing.ext h0 hzim
    rw [hz0] at hnorm_eq
    simp only [CoordRing.normPoly, CoordRing.zero_re, CoordRing.zero_im, zero_pow two_ne_zero,
      zero_mul, sub_zero, zero_mul] at hnorm_eq
    exact mul_ne_zero m₁.monic.ne_zero m₂.monic.ne_zero hnorm_eq.symm
  have h1_dvd : m₁.U ∣ z.re := by
    have hz1 : z ∈ m₁.toIdeal := Ideal.mul_le_left hzI
    have hmem := (mem_pairIdeal_iff m₁.dvd z).mp hz1
    simpa [hzim] using hmem
  have h2_dvd : m₂.U ∣ z.re := by
    have hz2 : z ∈ pairIdeal m₂.U (-m₂.V) := Ideal.mul_le_right hzI
    have hdiv2 : m₂.U ∣ F - (-m₂.V) ^ 2 := by simpa using m₂.dvd
    have hmem := (mem_pairIdeal_iff hdiv2 z).mp hz2
    simpa [hzim] using hmem
  have h2deg : 2 * z.re.natDegree = m₁.U.natDegree + m₂.U.natDegree := by
    rw [← hnorm_deg]
    simp [CoordRing.normPoly, hzim, natDegree_pow]
  have hle1 : m₁.U.natDegree ≤ z.re.natDegree := Polynomial.natDegree_le_of_dvd h1_dvd hz_ne
  have hle2 : m₂.U.natDegree ≤ z.re.natDegree := Polynomial.natDegree_le_of_dvd h2_dvd hz_ne
  have hdeg1 : m₁.U.natDegree = z.re.natDegree := by omega
  have hdeg2 : m₂.U.natDegree = z.re.natDegree := by omega
  have hUeq : m₁.U = m₂.U := by
    rcases h1_dvd with ⟨q₁, hq₁⟩
    rcases h2_dvd with ⟨q₂, hq₂⟩
    have hq₁_ne : q₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hq₁; exact hz_ne hq₁
    have hq₂_ne : q₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hq₂; exact hz_ne hq₂
    have hq₁_deg : q₁.natDegree = 0 := by
      have := natDegree_mul m₁.monic.ne_zero hq₁_ne
      rw [← hq₁] at this; omega
    have hq₂_deg : q₂.natDegree = 0 := by
      have := natDegree_mul m₂.monic.ne_zero hq₂_ne
      rw [← hq₂] at this; omega
    have hq₁C := Polynomial.eq_C_of_natDegree_eq_zero hq₁_deg
    have hq₂C := Polynomial.eq_C_of_natDegree_eq_zero hq₂_deg
    have hlc1 : z.re.leadingCoeff = q₁.coeff 0 := by
      calc z.re.leadingCoeff = (m₁.U * Polynomial.C (q₁.coeff 0)).leadingCoeff := by
            rw [hq₁]; conv_lhs => rw [hq₁C]
        _ = m₁.U.leadingCoeff * (Polynomial.C (q₁.coeff 0)).leadingCoeff := leadingCoeff_mul _ _
        _ = q₁.coeff 0 := by rw [m₁.monic.leadingCoeff, one_mul, leadingCoeff_C]
    have hlc2 : z.re.leadingCoeff = q₂.coeff 0 := by
      calc z.re.leadingCoeff = (m₂.U * Polynomial.C (q₂.coeff 0)).leadingCoeff := by
            rw [hq₂]; conv_lhs => rw [hq₂C]
        _ = m₂.U.leadingCoeff * (Polynomial.C (q₂.coeff 0)).leadingCoeff := leadingCoeff_mul _ _
        _ = q₂.coeff 0 := by rw [m₂.monic.leadingCoeff, one_mul, leadingCoeff_C]
    have hq_eq : q₁ = q₂ := by rw [hq₁C, hq₂C, ← hlc1, ← hlc2]
    have hmul_eq : m₁.U * q₁ = m₂.U * q₁ := by rw [← hq₁, hq_eq, ← hq₂]
    exact mul_right_cancel₀ hq₁_ne hmul_eq
  have hVeq : m₁.V = m₂.V := by
    have hmem_prod : (CoordRing.genW (F := F) - CoordRing.ofPoly m₁.V) *
        (CoordRing.genW - CoordRing.ofPoly (-m₂.V)) ∈ Ideal.span {CoordRing.ofPoly z.re} := by
      rw [← hz_eq, ← hI_eq]
      exact Ideal.mul_mem_mul
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hz_dvd_im : z.re ∣ m₂.V - m₁.V := by
      have him := (dvd_of_mem_span_ofPoly hmem_prod).2
      have him_eq : ((CoordRing.genW (F := F) - CoordRing.ofPoly m₁.V) *
          (CoordRing.genW - CoordRing.ofPoly (-m₂.V))).im = m₂.V - m₁.V := by
        simp only [CoordRing.mul_im, CoordRing.sub_re, CoordRing.sub_im, CoordRing.ofPoly_re,
          CoordRing.ofPoly_im, CoordRing.genW]
        ring
      rwa [him_eq] at him
    have hU_dvd_V : m₁.U ∣ m₂.V - m₁.V := dvd_trans h1_dvd hz_dvd_im
    by_contra hVne
    have hsub_ne : m₂.V - m₁.V ≠ 0 := sub_ne_zero.mpr (Ne.symm hVne)
    have hU_le : m₁.U.natDegree ≤ (m₂.V - m₁.V).natDegree :=
      Polynomial.natDegree_le_of_dvd hU_dvd_V hsub_ne
    have hlt_sub : (m₂.V - m₁.V).natDegree < m₁.U.natDegree := by
      rcases m₁.degV with h1 | h1 <;> rcases m₂.degV with h2 | h2
      · exfalso; exact hVne (h1.trans h2.symm)
      · rw [h1, sub_zero]; rw [hUeq]; exact h2
      · rw [h2, zero_sub, natDegree_neg]; exact h1
      · calc (m₂.V - m₁.V).natDegree ≤ max m₂.V.natDegree m₁.V.natDegree := natDegree_sub_le _ _
          _ < m₁.U.natDegree := max_lt (hUeq ▸ h2) h1
    omega
  cases m₁; cases m₂; simp only [Mumford.mk.injEq]; exact ⟨hUeq, hVeq⟩

theorem mumford_unique {m₁ m₂ : Mumford FCurve} (h : IdealEquiv m₁.toIdeal m₂.toIdeal) :
    m₁ = m₂ :=
  mumford_unique_of_deg5 squarefree_FCurve FCurve_natDegree h

/-! ### Concrete Mumford Divisors on `CoordRing FCurve` -/

/-- The trivial Mumford divisor `0` (`U = 1, V = 0`). -/
noncomputable def zero_mumford : Mumford FCurve where
  U := 1
  V := 0
  monic := monic_one
  degU := by simp
  degV := Or.inl rfl
  dvd := one_dvd _

/-- The 2-torsion Weierstrass Mumford divisor `T_u = [(0, 0) - ∞]` (`U = X, V = 0`). -/
noncomputable def T_u_mumford : Mumford FCurve where
  U := Polynomial.X
  V := 0
  monic := monic_X
  degU := by simp
  degV := Or.inl rfl
  dvd := by
    rw [zero_pow two_ne_zero, sub_zero, FCurve]
    exact dvd_mul_right Polynomial.X qU

/-- The rational point divisor `P₂ = [(2, 8) - ∞]` (`U = X - 2, V = 8`). -/
noncomputable def P2_u_mumford : Mumford FCurve where
  U := Polynomial.X - Polynomial.C (2 : ℚ)
  V := Polynomial.C (8 : ℚ)
  monic := monic_X_sub_C (2 : ℚ)
  degU := by rw [natDegree_X_sub_C]; omega
  degV := Or.inr (by rw [natDegree_C, natDegree_X_sub_C]; omega)
  dvd := by
    rw [Polynomial.dvd_iff_isRoot, IsRoot, eval_sub, eval_FCurve, eval_pow, eval_C]
    unfold FEval
    norm_num

/-- The opposite rational point divisor `-P₂ = [(2, -8) - ∞]` (`U = X - 2, V = -8`). -/
noncomputable def mP2_u_mumford : Mumford FCurve where
  U := Polynomial.X - Polynomial.C (2 : ℚ)
  V := Polynomial.C (-8 : ℚ)
  monic := monic_X_sub_C (2 : ℚ)
  degU := by rw [natDegree_X_sub_C]; omega
  degV := Or.inr (by rw [natDegree_C, natDegree_X_sub_C]; omega)
  dvd := by
    rw [Polynomial.dvd_iff_isRoot, IsRoot, eval_sub, eval_FCurve, eval_pow, eval_C]
    unfold FEval
    norm_num

lemma zero_mumford_toIdeal : zero_mumford.toIdeal = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem T_u_order_two :
    T_u_mumford.toIdeal ^ 2 = Ideal.span {CoordRing.ofPoly Polynomial.X} := by
  rw [sq, Mumford.toIdeal_eq_pairIdeal]
  have h0 : (-T_u_mumford.V) = T_u_mumford.V := by simp [T_u_mumford]
  conv_lhs => rhs; rw [← h0]
  exact pairIdeal_mul_conj squarefree_FCurve T_u_mumford.dvd

theorem T_u_sq_equiv_top : IdealEquiv (T_u_mumford.toIdeal ^ 2) ⊤ := by
  rw [T_u_order_two]
  exact IdealEquiv.span_singleton_equiv_top (by
    intro h0
    exact X_ne_zero (CoordRing.ofPoly_injective (by simpa using h0)))

theorem T_u_not_equiv_top : ¬ IdealEquiv T_u_mumford.toIdeal ⊤ := by
  intro h
  rw [← zero_mumford_toIdeal] at h
  have heq : T_u_mumford = zero_mumford := mumford_unique h
  have hU : (Polynomial.X : Polynomial ℚ) = 1 := congrArg Mumford.U heq
  have hdeg : (Polynomial.X : Polynomial ℚ).natDegree = (1 : Polynomial ℚ).natDegree :=
    congrArg Polynomial.natDegree hU
  simp at hdeg

theorem P2_u_mul_mP2_u :
    P2_u_mumford.toIdeal * mP2_u_mumford.toIdeal =
      Ideal.span {CoordRing.ofPoly (Polynomial.X - Polynomial.C (2 : ℚ))} := by
  rw [Mumford.toIdeal_eq_pairIdeal, Mumford.toIdeal_eq_pairIdeal]
  have hneg : mP2_u_mumford.V = -P2_u_mumford.V := by
    simp [mP2_u_mumford, P2_u_mumford]
  change pairIdeal P2_u_mumford.U P2_u_mumford.V * pairIdeal P2_u_mumford.U mP2_u_mumford.V = _
  rw [hneg]
  exact pairIdeal_mul_conj squarefree_FCurve P2_u_mumford.dvd

theorem P2_u_mul_mP2_u_equiv_top :
    IdealEquiv (P2_u_mumford.toIdeal * mP2_u_mumford.toIdeal) ⊤ := by
  rw [P2_u_mul_mP2_u]
  exact IdealEquiv.span_singleton_equiv_top (by
    intro h0
    exact (monic_X_sub_C (2 : ℚ)).ne_zero (CoordRing.ofPoly_injective (by simpa using h0)))

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
