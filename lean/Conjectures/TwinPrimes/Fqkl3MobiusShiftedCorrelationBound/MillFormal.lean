import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillPair
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillAlgebra
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillPowers
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillAPI
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JRadius

/- Adapted from PrimeGap186Kloosterman2Correlation, PairODE and PairSeries.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
open Dwork.Birch.Pair PowerSeries
open scoped Kronecker

section Formal

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

def line (d : ℕ) (U V : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  U.map PowerSeries.C + (X : PowerSeries R) ^ d • V.map PowerSeries.C

theorem coeff_left_line (d : ℕ) (U V : Matrix ι ι R) (A : Matrix ι ι (PowerSeries R))
    (n : ℕ) :
    (line d U V * A).map (coeff n) = U * A.map (coeff n) +
      if d ≤ n then V * A.map (coeff (n-d)) else 0 := by
  classical
  ext i j
  by_cases h : d ≤ n <;>
    simp only [line, add_mul, smul_mul_assoc, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, map_add, map_sum,
      coeff_X_pow_mul', coeff_C_mul, h, ite_true, ite_false, add_zero, Matrix.zero_apply]

theorem coeff_right_line (d : ℕ) (U V : Matrix ι ι R) (A : Matrix ι ι (PowerSeries R))
    (n : ℕ) :
    (A * line d U V).map (coeff n) = A.map (coeff n) * U +
      if d ≤ n then A.map (coeff (n-d)) * V else 0 := by
  classical
  ext i j
  by_cases h : d ≤ n <;>
    simp only [line, mul_add, mul_smul_comm, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, map_add, map_sum,
      coeff_X_pow_mul', coeff_mul_C, h, ite_true, ite_false, add_zero, Matrix.zero_apply]

theorem coeff_equation (δ : PowerSeries R → PowerSeries R) (p n : ℕ)
    (U V W : Matrix ι ι R) (A : Matrix ι ι (PowerSeries R))
    (h : Equation δ (p : PowerSeries R) A (line p U W) (line 1 U V)) :
    (A.map δ).map (coeff n) + (p : R) • (U * A.map (coeff n) +
        if p ≤ n then W * A.map (coeff (n-p)) else 0) =
      A.map (coeff n) * U + if 0 < n then A.map (coeff (n-1)) * V else 0 := by
  have e := congrArg (fun Z : Matrix ι ι (PowerSeries R) => Z.map (coeff n)) h
  change (A.map δ + (p : PowerSeries R) • (line p U W * A)).map (coeff n) = _ at e
  have e' (Z : Matrix ι ι (PowerSeries R)) :
      ((p : PowerSeries R) • Z).map (coeff n) = (p : R) • Z.map (coeff n) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Nat.cast_smul_eq_nsmul, map_nsmul]
  rw [Matrix.map_add _ (map_add _), e', coeff_left_line, coeff_right_line] at e
  exact e

end Formal

variable {p : ℕ} [Fact p.Prime]

theorem restrict_T {r s : PosReal} (h : r.1 ≤ s.1) :
    TateDisk.restrict h (TateDisk.T : TateDisk p s) = TateDisk.T :=
  TateDisk.ext fun _ => rfl

variable (r s : ℕ)

def cπ (p : ℕ) [Fact p.Prime] (r : ℕ) : TateDisk p (millC p r) :=
  algebraMap ℂ_[p] _ (dworkGamma p)

def symb (d : ℕ) (x : TateDisk p (millC p r)) :
    Matrix (Fin 3) (Fin 3) (PowerSeries (TateDisk p (millC p r))) :=
  nil3 + ((PowerSeries.C (cπ p r) * X ^ d) * PowerSeries.C x) • top3

set_option maxHeartbeats 900000 in
theorem scaled_ode (seed : MillSeed p)
    (z : TateDisk p (millC p r)) :
    Equation dj (p : PowerSeries (TateDisk p (millC p r))) (seed.K.map (scaled z))
      (symb r p (cπ p r ^ 2 * z ^ p)) (symb r 1 (cπ p r ^ 2 * z)) := by
  apply Matrix.ext
  intro i j
  have h := congrArg (scaled z) (seed.K_ode i j)
  have h1 : PowerSeries.C (cπ p r) * X ^ p * PowerSeries.C (cπ p r ^ 2 * z ^ p) =
      PowerSeries.C (cπ p r) ^ 3 * (PowerSeries.C z * X) ^ p := by simp only [map_mul, map_pow, mul_pow]; ring
  have h2 : PowerSeries.C (cπ p r) * X ^ 1 * PowerSeries.C (cπ p r ^ 2 * z) =
      PowerSeries.C (cπ p r) ^ 3 * (PowerSeries.C z * X) := by simp only [map_mul, map_pow, pow_one]; ring
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, symb,
    dj_scaled, smul_eq_mul, h1, h2, nil3_apply, top3_apply]
  simpa only [map_add, scaled_smul, map_natCast, map_sum, map_mul, three, Matrix.add_apply,
    Matrix.smul_apply, nil3_apply, top3_apply, map_smul, map_pow, TateDisk.frob_T,
    restrict_T, scaled_T, smul_eq_mul, apply_ite, map_one, map_zero, cπ] using h

theorem twist_ode (seed : MillSeed p) :
    dj (scaled (r := millC p r) 1 seed.theta) +
      (p : PowerSeries (TateDisk p (millC p r))) * (PowerSeries.C (cπ p r) * X ^ p * scaled 1 seed.theta) =
      scaled 1 seed.theta * (PowerSeries.C (cπ p r) * X ^ 1) := by
  rw [dj_scaled, seed.D_theta, map_mul, map_sub, scaled_smul, scaled_smul, scaled_T, map_pow,
    scaled_T, map_one, one_mul, map_mul, map_natCast, map_mul, map_natCast, cπ]
  ring

theorem lift_smul {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : R) (A : Matrix I9 I9 R) :
    (c • A).map f = (f c) • A.map f := by
  ext i j
  exact map_mul f c (A i j)

theorem R9_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) :
    (R9 x y).map f = R9 (f x) (f y) := by
  simp only [R9, Matrix.map_add _ (map_add f), lift_smul, JDisk.E1_map, JDisk.E2_map,
    Matrix.map_one _ (map_zero f) (map_one f)]

theorem F_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) :
    (F r s x y).map f = F r s (f x) (f y) := by
  simp only [F, Matrix.map_add _ (map_add f), lift_smul, JDisk.E1_map, JDisk.E2_map,
    map_mul, map_natCast]

theorem line_j (d : ℕ) (x y : TateDisk p (millC p r)) :
    (PowerSeries.C (cπ p r) * X ^ d) • (1 : Matrix I9 I9 (PowerSeries (TateDisk p (millC p r)))) +
        (symb r d x ⊗ₖ 1 + 1 ⊗ₖ symb r d y) = line d N9 (cπ p r • R9 x y) := by
  rw [line, JDisk.N9_map, lift_smul, R9_map]
  simp only [N9, N1, N2, symb, Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
    Matrix.kronecker_smul, R9, E1, E2, smul_add, smul_smul, mul_comm (X ^ d : PowerSeries (TateDisk p (millC p r))) _,
    mul_assoc]
  abel

theorem line_s (d : ℕ) (x y : TateDisk p (millC p r)) :
    (0 : PowerSeries (TateDisk p (millC p r))) • (1 : Matrix I9 I9 (PowerSeries (TateDisk p (millC p r)))) +
        (((r : PowerSeries (TateDisk p (millC p r))) • symb r d x) ⊗ₖ 1 +
         1 ⊗ₖ ((s : PowerSeries (TateDisk p (millC p r))) • symb r d y)) =
      line d (L r s) (cπ p r • F r s x y) := by
  rw [line, L_map, lift_smul, F_map]
  simp only [zero_smul, zero_add, L, N1, N2, symb, Matrix.add_kronecker, Matrix.kronecker_add,
    Matrix.smul_kronecker, Matrix.kronecker_smul, F, E1, E2, smul_add, smul_smul,
    mul_left_comm, mul_comm]
  abel

variable (seed : MillSeed p) (a b : ℂ_[p])

theorem form_j :
    Equation dj (p : PowerSeries (TateDisk p (millC p r))) (series r s seed.theta seed.K a b)
      (line p N9 (cπ p r • R9 (cπ p r ^ 2 * (a • TateDisk.T ^ r) ^ p)
        (cπ p r ^ 2 * (b • TateDisk.T ^ s) ^ p)))
      (line 1 N9 (cπ p r • R9 (cπ p r ^ 2 * (a • TateDisk.T ^ r))
        (cπ p r ^ 2 * (b • TateDisk.T ^ s)))) := by
  rw [← line_j, ← line_j]
  exact Equation.twist dj_mul (twist_ode r seed)
    (Equation.tensor dj_mul (scaled_ode r seed _) (scaled_ode r seed _))

theorem form_s :
    Equation ds (p : PowerSeries (TateDisk p (millC p r))) (series r s seed.theta seed.K a b)
      (line p (L r s) (cπ p r • F r s (cπ p r ^ 2 * (a • TateDisk.T ^ r) ^ p)
        (cπ p r ^ 2 * (b • TateDisk.T ^ s) ^ p)))
      (line 1 (L r s) (cπ p r • F r s (cπ p r ^ 2 * (a • TateDisk.T ^ r))
        (cπ p r ^ 2 * (b • TateDisk.T ^ s)))) := by
  rw [← line_s, ← line_s]
  refine Equation.twist ds_mul ?_ (Equation.tensor ds_mul
    (Equation.scale (scaled_ode r seed _) ?_)
    (Equation.scale (scaled_ode r seed _) ?_))
  · have h0 : TateDisk.D (1 : TateDisk p (millC p r)) = (0 : ℂ_[p]) • 1 := by simp
    simp [ds_scaled h0]

  · intro i j
    simp only [Matrix.map_apply, ds_scaled (D_monomial a r), dj_scaled, map_natCast]
  · intro i j
    simp only [Matrix.map_apply, ds_scaled (D_monomial b s), dj_scaled, map_natCast]

end Kl3Mill.Nine
end
