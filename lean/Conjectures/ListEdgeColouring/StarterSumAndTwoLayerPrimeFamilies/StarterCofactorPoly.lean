import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterCofactor
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum

open Matrix Finset Polynomial
open scoped BigOperators

namespace StarterCofactor

variable {n : ℕ} {R : Type*} [CommRing R]

theorem col_scalar (a : R) (j : Fin (n+1)) :
    colSum (algebraMap R (BigMat n R) a) j = a := by
  rw [Matrix.algebraMap_eq_diagonal]
  simp [colSum, Matrix.diagonal_apply]

def equalColAlg (n : ℕ) (R : Type*) [CommRing R] : Subalgebra R (BigMat n R) where
  toSubsemiring := (equalColRing n R).toSubsemiring
  algebraMap_mem' a := fun j => by rw [col_scalar, col_scalar]

def algCompress (n : ℕ) (R : Type*) [CommRing R] : equalColAlg n R →ₐ[R] SmallMat n R where
  toFun A := compress A.val
  map_zero' := (compressHom n R).map_zero
  map_one' := (compressHom n R).map_one
  map_add' a b := (compressHom n R).map_add ⟨a.val,a.prop⟩ ⟨b.val,b.prop⟩
  map_mul' a b := compress_mul _ _ b.prop
  commutes' a := by
    change compress (algebraMap R (BigMat n R) a) = algebraMap R (SmallMat n R) a
    rw [Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal]
    ext i j
    simp [compress, Matrix.diagonal_apply, Fin.succ_ne_zero]

private theorem scalar_sub_nilpotent [IsDomain R] [Fact (n+1).Prime] [CharP R (n+1)]
    (A : SmallMat n R) (hp : A^(n+1) = 1) (g : R[X]) :
    (aeval A g).det = (g.eval 1)^n := by
  have hn : 0 < n := by
    have := (Fact.out : (n+1).Prime).two_le
    omega
  let j : Fin n := ⟨0,hn⟩
  have hi : Function.Injective (algebraMap R (SmallMat n R)) := by
    intro a b hab
    simpa [Matrix.algebraMap_eq_diagonal] using congrArg (fun M : SmallMat n R => M j j) hab
  letI : CharP (SmallMat n R) (n+1) := charP_of_injective_ringHom hi (n+1)
  let W := A - 1
  have hw : IsNilpotent W := by
    refine ⟨n+1,?_⟩
    change (A - 1)^(n+1) = 0
    rw [sub_pow_char_of_commute (n+1) (Commute.one_right A), hp, one_pow, sub_self]
  obtain ⟨q, hq⟩ : X - C (1 : R) ∣ g - C (g.eval 1) :=
    dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  have hh := congrArg (aeval A) hq
  have hq' : aeval A g - algebraMap R (SmallMat n R) (g.eval 1) =
      W * aeval A q := by
    simpa only [map_sub,map_mul,aeval_C,aeval_X,map_one] using hh
  have hc : Commute W (aeval A q) := by
    have ht := (Commute.all (X - C (1 : R)) q).map (aeval A)
    simpa only [map_sub,aeval_X,aeval_C,map_one,W] using ht
  have he : aeval A g = (g.eval 1) • (1 : SmallMat n R) + W * aeval A q := by
    rw [Algebra.smul_def, mul_one, add_comm, ← hq', sub_add_cancel]
  rw [he, determinant_scalar_add_nilpotent _ (hc.isNilpotent_mul_right hw)]

theorem minor_det_poly [IsDomain R] [Fact (n+1).Prime] [CharP R (n+1)]
    (P : equalColAlg n R) (hp : P.val^(n+1) = 1)
    (hz : zeroCol (P.val - 1))
    (hd : (minor (P.val - 1)).det = 1)
    (g : R[X]) :
    (minor (aeval P.val ((X - 1) * g))).det = (g.eval 1)^n := by
  let G := aeval P g
  let cp := algCompress n R
  have hm : aeval P.val ((X - 1)*g) = G.val * (P.val - 1) := by
    rw [mul_comm, map_mul, map_sub, aeval_X, map_one]
    congr 1
    exact Polynomial.aeval_algHom_apply (equalColAlg n R).val P g
  rw [hm, minor_mul _ _ hz, Matrix.det_mul, hd, mul_one]
  have hco : aeval (cp P) g = compress G.val :=
    Polynomial.aeval_algHom_apply cp P g
  rw [← hco]
  have hp₀ : P^(n+1) = 1 := Subtype.ext hp
  apply scalar_sub_nilpotent
  rw [← map_pow, hp₀, map_one]

/-- A polynomial sum of shifts, divided by X-1 without any denominators. -/
noncomputable def shiftQuot {ι : Type*} [Fintype ι] (w : ι → R) (a b : ι → ℕ) : R[X] :=
  ∑ i, C (w i) * ((∑ j ∈ range (a i), X^j) - (∑ j ∈ range (b i), X^j))

noncomputable def shiftSymbol {ι : Type*} [Fintype ι] (w : ι → R) (a b : ι → ℕ) : R[X] :=
  ∑ i, C (w i) * (X^(a i) - X^(b i))

theorem shiftSymbol_factor {ι : Type*} [Fintype ι] (w : ι → R) (a b : ι → ℕ) :
    shiftSymbol w a b = (X - 1) * shiftQuot w a b := by
  unfold shiftSymbol shiftQuot
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_left_comm]
  congr 1
  rw [mul_sub, mul_geom_sum, mul_geom_sum]
  ring

theorem shiftQuot_eval {ι : Type*} [Fintype ι] (w : ι → R) (a b : ι → ℕ) :
    (shiftQuot w a b).eval 1 = ∑ i, w i * ((a i : R) - (b i : R)) := by
  unfold shiftQuot
  change Polynomial.evalRingHom (1 : R) (∑ i, C (w i) * _) = _
  simp only [map_sum, map_mul, map_sub, map_pow]
  simp [Polynomial.coe_evalRingHom]


end StarterCofactor
