import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix Finset
open scoped BigOperators

namespace StarterCofactor

variable {n : ℕ} {R : Type*} [CommRing R]

abbrev BigMat (n : ℕ) (R : Type*) := Matrix (Fin (n+1)) (Fin (n+1)) R
abbrev SmallMat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

def colSum (A : BigMat n R) (j : Fin (n+1)) : R := ∑ i, A i j

def equalCol (A : BigMat n R) : Prop := ∀ j, colSum A j = colSum A 0

def zeroCol (A : BigMat n R) : Prop := ∀ j, colSum A j = 0

def minor (A : BigMat n R) : SmallMat n R := A.submatrix Fin.succ Fin.succ

/-- Matrix of A on augmentation-zero vectors in the basis e_j-e_0. -/
def compress (A : BigMat n R) : SmallMat n R := fun i j => A i.succ j.succ - A i.succ 0

theorem minor_mul (A B : BigMat n R) (hb : zeroCol B) : minor (A * B) = compress A * minor B := by
  ext i j
  change (∑ k : Fin (n+1), A i.succ k * B k j.succ) =
    ∑ k : Fin n, (A i.succ k.succ - A i.succ 0) * B k.succ j.succ
  have h : B 0 j.succ + ∑ k : Fin n, B k.succ j.succ = 0 := by
    simpa only [colSum, Fin.sum_univ_succ] using hb j.succ
  rw [Fin.sum_univ_succ]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_left h]
  ring

theorem compress_mul (A B : BigMat n R) (hb : equalCol B) :
    compress (A * B) = compress A * compress B := by
  ext i j
  let D (k : Fin (n+1)) := B k j.succ - B k 0
  have h : D 0 + ∑ k : Fin n, D k.succ = 0 := by
    rw [← Fin.sum_univ_succ]
    unfold D
    rw [Finset.sum_sub_distrib]
    change colSum B j.succ - colSum B 0 = 0
    rw [hb j.succ, sub_self]
  unfold compress
  simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  change (∑ k : Fin (n+1), A i.succ k * D k) =
    ∑ k : Fin n, (A i.succ k.succ - A i.succ 0) * D k.succ
  rw [Fin.sum_univ_succ]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_left h]
  ring

theorem col_mul (A B : BigMat n R) (ha : equalCol A) (j : Fin (n+1)) :
    colSum (A*B) j = colSum A 0 * colSum B j := by
  unfold colSum
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => congrArg (· * B k j) (ha k)

@[simp] theorem cols_one (j : Fin (n+1)) : colSum (1 : BigMat n R) j = 1 := by
  simp [colSum, Matrix.one_apply]

def equalColRing (n : ℕ) (R : Type*) [CommRing R] : Subring (BigMat n R) :=
  { carrier := {A | equalCol A},
    one_mem' := fun j => by simp,
    zero_mem' := (fun j => by simp [colSum]), add_mem' := fun ha hb j => by
      simp only [colSum, Matrix.add_apply, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (ha j) (hb j),
    neg_mem' := fun h j => by
      simp only [colSum, Matrix.neg_apply, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (h j),
    mul_mem' := fun ha hb j => by rw [col_mul _ _ ha, col_mul _ _ ha, hb j] }

def compressHom (n : ℕ) (R : Type*) [CommRing R] : equalColRing n R →+* SmallMat n R where
  toFun A := compress A.val
  map_zero' := by ext; simp [compress]
  map_one' := by
    ext i j
    simp [compress, Matrix.one_apply, Fin.succ_ne_zero]
  map_add' A B := by
    ext i j
    change (A.val i.succ j.succ + B.val i.succ j.succ) -
      (A.val i.succ 0 + B.val i.succ 0) =
      (A.val i.succ j.succ - A.val i.succ 0) + (B.val i.succ j.succ - B.val i.succ 0)
    ring
  map_mul' A B := compress_mul A.val B.val B.prop

def colHom (n : ℕ) (R : Type*) [CommRing R] : equalColRing n R →+* R where
  toFun A := colSum A.val 0
  map_zero' := by simp [colSum]
  map_one' := cols_one 0
  map_add' A B := by change (∑ i, (A.val i 0 + B.val i 0)) = _; exact sum_add_distrib
  map_mul' A B := col_mul A.val B.val A.prop 0

theorem determinant_scalar_add_nilpotent [IsDomain R] (a : R)
    {A : SmallMat n R} (h : IsNilpotent A) : (a • (1 : SmallMat n R) + A).det = a^n := by
  have hn : IsNilpotent (-A) := h.neg
  have hp : (-A).charpoly = Polynomial.X ^ Fintype.card (Fin n) :=
    sub_eq_zero.mp ((Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero)
  have he := congrArg (Polynomial.eval a) hp
  simpa [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    sub_neg_eq_add] using he


end StarterCofactor
