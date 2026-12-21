import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open Polynomial
open scoped BigOperators

namespace Oeis.A333593

variable {R : Type*} [CommRing R]

def ReflectsOdd (φ : R[X]) : Prop :=
  φ.comp (-1 - X) = -φ

noncomputable def oddBlock (p : ℕ) (φ : R[X]) : R[X] :=
  ∑ b : Fin p, (-1 : R[X]) ^ b.val * φ.comp ((p : R[X]) * X + (b.val : R[X]))

theorem eval_oddBlock (p : ℕ) (φ : R[X]) (x : R) :
    (oddBlock p φ).eval x = ∑ b : Fin p, (-1 : R) ^ b.val * φ.eval ((p : R) * x + b.val) := by
  simp [oddBlock, eval_finsetSum, eval_comp]

private theorem rev_add_val_succ {p : ℕ} (b : Fin p) : b.rev.val + b.val + 1 = p := by
  have hb := b.isLt
  rw [Fin.val_rev]
  omega

private theorem neg_one_pow_rev {p : ℕ} (hp : Odd p) (b : Fin p) :
    (-1 : R) ^ b.rev.val = (-1 : R) ^ b.val := by
  have hsum : Even (b.rev.val + b.val) := by
    obtain ⟨k, hk⟩ := hp
    refine ⟨k, ?_⟩
    have h := rev_add_val_succ b
    omega
  have hs : (-1 : R) ^ (b.rev.val + b.val) = 1 := hsum.neg_one_pow
  have hb : (-1 : R) ^ b.val * (-1 : R) ^ b.val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-1 : R) ^ b.rev.val = (-1 : R) ^ b.rev.val * ((-1 : R) ^ b.val * (-1 : R) ^ b.val) := by
      rw [hb, mul_one]
    _ = (-1 : R) ^ b.val := by rw [← mul_assoc, ← pow_add, hs, one_mul]

theorem reflectsOdd_oddBlock {p : ℕ} (hp : Odd p) {φ : R[X]} (hφ : ReflectsOdd φ) :
    ReflectsOdd (oddBlock p φ) := by
  unfold ReflectsOdd at hφ ⊢
  unfold oddBlock
  rw [sum_comp, ← Finset.sum_neg_distrib]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
  simp only [Fin.revPerm_apply, mul_comp, pow_comp, neg_comp, one_comp, comp_assoc]
  have hcast : (b.rev.val : R[X]) + (b.val : R[X]) + 1 = (p : R[X]) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : R[X])) (rev_add_val_succ b)
  have harg :
      ((p : R[X]) * X + (b.rev.val : R[X])).comp (-1 - X) =
        (-1 - X : R[X]).comp ((p : R[X]) * X + (b.val : R[X])) := by
    simp only [add_comp, mul_comp, natCast_comp, X_comp, sub_comp, neg_comp, one_comp]
    linear_combination hcast
  rw [harg, ← comp_assoc, hφ, neg_comp, neg_one_pow_rev hp b, mul_neg]

private theorem oddBlock_zmod_constant (p : ℕ) (φ : (ZMod p)[X]) :
    oddBlock p φ = C (∑ b : Fin p, (-1 : ZMod p) ^ b.val * φ.eval (b.val : ZMod p)) := by
  have hp : (p : (ZMod p)[X]) = 0 := by
    rw [← C_eq_natCast, ZMod.natCast_self, C_0]
  unfold oddBlock
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hp, zero_mul, zero_add, ← C_eq_natCast, comp_C]
  simp only [map_mul, map_pow, map_neg, map_one]

private theorem map_oddBlock {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (φ : R[X]) :
    (oddBlock p φ).map f = oddBlock p (φ.map f) := by
  unfold oddBlock
  rw [Polynomial.map_sum]
  exact Finset.sum_congr rfl fun b _ => by simp [Polynomial.map_comp]

theorem oddBlock_eq_C_mul {p : ℕ} (hp : Odd p) {φ : ℤ[X]} (hφ : ReflectsOdd φ) :
    ∃ ψ : ℤ[X], ReflectsOdd ψ ∧ oddBlock p φ = C (p : ℤ) * ψ := by
  let f := Int.castRingHom (ZMod p)
  have hφmod : ReflectsOdd (φ.map f) := by
    unfold ReflectsOdd at hφ ⊢
    simpa [Polynomial.map_comp] using congrArg (Polynomial.map f) hφ
  have hmod : (oddBlock p φ).map f = 0 := by
    rw [map_oddBlock]
    have hodd := reflectsOdd_oddBlock hp hφmod
    unfold ReflectsOdd at hodd
    rw [oddBlock_zmod_constant, C_comp, ← map_neg, C_inj] at hodd
    have hz := (ZMod.add_self_eq_zero_iff_eq_zero hp).mp (eq_neg_iff_add_eq_zero.mp hodd)
    rw [oddBlock_zmod_constant, hz, C_0]
  have hdvd : C (p : ℤ) ∣ oddBlock p φ := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
    simpa [f, coeff_map] using congrArg (fun P : (ZMod p)[X] => P.coeff i) hmod
  obtain ⟨ψ, hψ⟩ := hdvd
  refine ⟨ψ, ?_, hψ⟩
  have hodd := reflectsOdd_oddBlock hp hφ
  unfold ReflectsOdd at hodd ⊢
  rw [hψ, mul_comp, C_comp, ← mul_neg] at hodd
  exact mul_left_cancel₀ (C_ne_zero.mpr (by exact_mod_cast hp.pos.ne')) hodd

noncomputable def oddWeightedSum (L : ℕ) (w : ℕ → R) (φ : R[X]) : R :=
  ∑ k : Fin L, (-1 : R) ^ k.val * w k.val * φ.eval (k.val : R)

theorem oddWeightedSum_block {L p : ℕ} (hp : Odd p) {w v : ℕ → R}
    (hw : ∀ (k : Fin L) (b : Fin p), w (p * k.val + b.val) = v k.val) (φ : R[X]) :
    oddWeightedSum (L * p) w φ = oddWeightedSum L v (oddBlock p φ) := by
  unfold oddWeightedSum
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin L × Fin p ≃ Fin (L * p)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_oddBlock, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (-1 : R) ^ (b.val + p * k.val) * w (b.val + p * k.val) *
      φ.eval ((b.val + p * k.val : ℕ) : R) =
    (-1 : R) ^ k.val * v k.val * ((-1 : R) ^ b.val * φ.eval ((p : R) * k.val + b.val))
  rw [Nat.add_comm b.val, hw k b, pow_add, pow_mul, hp.neg_one_pow]
  push_cast
  ac_rfl

theorem oddWeightedSum_mod_step {L p q : ℕ} (hp : Odd p) {w v : ℕ → ZMod q}
    (hw : ∀ (k : Fin L) (b : Fin p), w (p * k.val + b.val) = v k.val)
    {φ : ℤ[X]} (hφ : ReflectsOdd φ) :
    ∃ ψ : ℤ[X], ReflectsOdd ψ ∧
      oddWeightedSum (L * p) w (φ.map (Int.castRingHom (ZMod q))) =
        (p : ZMod q) * oddWeightedSum L v (ψ.map (Int.castRingHom (ZMod q))) := by
  let f := Int.castRingHom (ZMod q)
  obtain ⟨ψ, hψ, hf⟩ := oddBlock_eq_C_mul hp hφ
  refine ⟨ψ, hψ, ?_⟩
  change oddWeightedSum (L * p) w (φ.map f) = (p : ZMod q) * oddWeightedSum L v (ψ.map f)
  rw [oddWeightedSum_block hp hw, ← map_oddBlock, hf]
  unfold oddWeightedSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [C_eq_natCast, Polynomial.map_mul, Polynomial.map_natCast, eval_mul, eval_natCast]
  ac_rfl

end Oeis.A333593
