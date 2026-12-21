import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterCofactorPoly
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Rotate

open Matrix Finset Polynomial Fin.NatCast
open scoped BigOperators

namespace StarterCofactor

variable {n m : ℕ} {R : Type*} [CommRing R]

def rotate (n : ℕ) (R : Type*) [CommRing R] : BigMat n R :=
  (finRotate (n+1)).permMatrix R

theorem rotate_pow_perm (k : ℕ) :
    (rotate n R)^k = ((finRotate (n+1))^k).permMatrix R := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ' (finRotate (n+1)), Matrix.permMatrix_mul, ← ih]
    rfl

private theorem rotate_perm_apply (k : ℕ) (i : Fin (n+1)) :
    ((finRotate (n+1))^k) i = i + (k : Fin (n+1)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,finRotate_apply,Nat.cast_succ]
    rw [ih]
    abel

theorem rotate_pow_apply (k : ℕ) (i j : Fin (n+1)) :
    ((rotate n R)^k) i j = if j = i+(k : Fin (n+1)) then 1 else 0 := by
  simp only [rotate_pow_perm, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, rotate_perm_apply]

@[simp] theorem rotate_period :
    (rotate n R)^(n+1) = 1 := by
  ext i j
  simp [rotate_pow_apply,Matrix.one_apply,eq_comm]

theorem rotate_cols (j : Fin (n+1)) : colSum (rotate n R) j = 1 := by
  classical
  simp only [colSum, rotate, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ((finRotate (n+1)).symm j)]
  · simp only [Equiv.apply_symm_apply,ite_true]
  · intro b _ hne
    have hh : finRotate (n+1) b ≠ j := by
      intro he
      exact hne ((finRotate (n+1)).eq_symm_apply.mpr he)
    simp only [Ne.symm hh,ite_false]
  · simp

def shift (n : ℕ) (R : Type*) [CommRing R] : equalColAlg n R :=
  ⟨rotate n R,fun j => by rw [rotate_cols,rotate_cols]⟩

theorem shift_sub_zeroCol :
    zeroCol (rotate n R - 1) := by
  intro j
  have h : colSum (rotate n R - 1) j = colSum (rotate n R) j - colSum 1 j :=
    Finset.sum_sub_distrib ..
  rw [h, rotate_cols, cols_one, sub_self]

private theorem not_rotate_back {i j : Fin n} (h : j ≤ i) :
    j.succ ≠ finRotate (n+1) i.succ := by
  intro hij
  have hv := congrArg Fin.val hij
  rw [coe_finRotate] at hv
  split at hv <;> simp only [Fin.val_succ] at hv
  · omega
  · have h' : j.val ≤ i.val := h
    omega

theorem shift_minor_det :
    (minor (rotate n R - 1)).det = (-1 : R)^n := by
  have ht : (minor (rotate n R - 1)).IsUpperTriangular := by
    intro i j h
    change j < i at h
    change (rotate n R) i.succ j.succ - (1 : BigMat n R) i.succ j.succ = 0
    have hv := not_rotate_back h.le
    simp only [rotate, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, hv,
      Matrix.one_apply, show i.succ ≠ j.succ from Fin.succ_injective _ |>.ne h.ne.symm,
      ite_false, sub_self]
  rw [Matrix.det_of_isUpperTriangular ht]
  have hh (i : Fin n) : minor (rotate n R - 1) i i = (-1 : R) := by
    change (rotate n R) i.succ i.succ - (1 : BigMat n R) i.succ i.succ = -1
    have hv : i.succ ≠ finRotate (n+1) i.succ := not_rotate_back le_rfl
    simp only [rotate, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, hv,
      Matrix.one_apply, ite_false, ite_true, zero_sub]
  simp [hh]

def widthClass (d : Fin m) : ℕ := d.val + 1

noncomputable def cyclicSymbol (w : Fin m → R) : R[X] :=
  shiftSymbol w widthClass (fun d => (m*2+1) - widthClass d)

noncomputable def cyclic (w : Fin m → R) : BigMat (m*2) R :=
  aeval (rotate (m*2) R) (cyclicSymbol w)

noncomputable def pfMinor (w : Fin m → R) : SmallMat (m*2) R := minor (cyclic w)

def firstMoment (w : Fin m → R) : R := 2 * ∑ d : Fin m, (widthClass d : R) * w d

theorem quotient_firstMoment [CharP R (m*2+1)] (w : Fin m → R) :
    (shiftQuot w widthClass (fun d => (m*2+1)-widthClass d)).eval 1 = firstMoment w := by
  rw [shiftQuot_eval,firstMoment,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : widthClass i ≤ m*2+1 := by have := i.isLt; unfold widthClass; omega
  have h := CharP.cast_eq_zero R (m*2+1)
  rw [Nat.cast_sub hi, h]
  ring

theorem pfMinor_det [IsDomain R] [Fact (m*2+1).Prime] [CharP R (m*2+1)]
    (w : Fin m → R) :
    (pfMinor w).det = (firstMoment w)^(m*2) := by
  unfold pfMinor cyclic cyclicSymbol
  rw [shiftSymbol_factor]
  have hd : (minor ((shift (m*2) R).val-1)).det = 1 := by
    change (minor (rotate (m*2) R - 1)).det = _
    rw [shift_minor_det, show m*2 = 2*m by omega, pow_mul]
    norm_num
  change (minor (aeval (shift (m*2) R).val ((X - 1) * shiftQuot w widthClass _))).det = _
  rw [minor_det_poly (shift (m*2) R) rotate_period shift_sub_zeroCol hd, quotient_firstMoment]

theorem cyclic_apply (w : Fin m → R) (i j : Fin (m*2+1)) :
    cyclic w i j =
    ∑ d : Fin m, w d * (
      (if j = i + (widthClass d : Fin (m*2+1)) then 1 else 0) -
      (if j = i + ((m*2+1 - widthClass d : ℕ) : Fin (m*2+1)) then 1 else 0)) := by
  unfold cyclic cyclicSymbol shiftSymbol
  simp only [map_sum,map_mul,map_sub,map_pow,aeval_C,aeval_X,Matrix.sum_apply,
    Matrix.algebraMap_eq_diagonal,Matrix.diagonal_mul,Matrix.sub_apply,rotate_pow_apply,Pi.algebraMap_apply,Algebra.algebraMap_self, RingHom.id_apply]


end StarterCofactor
