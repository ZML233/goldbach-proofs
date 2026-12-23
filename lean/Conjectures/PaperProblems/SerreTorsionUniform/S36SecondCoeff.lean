import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/WittVector/SecondCoeff.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Finset MvPolynomial WittJet

noncomputable section

private abbrev powerFrob (S : Type*) [CommSemiring S] (p : ℕ) [ExpChar S p] := frobenius S p

namespace WittVector

variable (p : ℕ) {R : Type*} [CommRing R]

def carry (a b : R) : R := -∑ i ∈ Ioo 0 p, (p.choose i / p : ℕ) * a ^ i * b ^ (p - i)

theorem map_carry {R' Φ : Type*} [CommRing R'] [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ)
    (a b : R) : φ (carry p a b) = carry p (φ a) (φ b) := by
  simp [carry]

variable {p} [Fact p.Prime]

theorem natCast_mul_carry (a b : R) : p * carry p a b = a ^ p + b ^ p - (a + b) ^ p := by
  simp [carry, add_pow_prime_eq' (Fact.out : p.Prime), mul_comm, mul_assoc, mul_left_comm]

theorem derivation_carry {K : Type*} [CommRing K] [Algebra K R] (D : Derivation K R R) (a b : R) :
    D (carry p a b) = a ^ (p - 1) * D a + b ^ (p - 1) * D b - (a + b) ^ (p - 1) * D (a + b) := by

  have pderiv_eq (i : Fin 2) : pderiv i (carry p (X 0) (X 1) : MvPolynomial (Fin 2) ℤ) =
      X i ^ (p - 1) - (X 0 + X 1) ^ (p - 1) := by
    apply mul_left_cancel₀ (NeZero.natCast_ne p _)
    have eq := natCast_mul_carry (p := p) (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    apply_fun pderiv i at eq
    fin_cases i <;> simpa [mul_sub] using eq
  have chain : D (carry p a b) = (a ^ (p - 1) - (a + b) ^ (p - 1)) * D a +
      (b ^ (p - 1) - (a + b) ^ (p - 1)) * D b := by
    simpa [pderiv_eq, map_carry] using
      (D.restrictScalars ℤ).map_aeval_eq_sum_pderiv ![a, b] (carry p (X 0) (X 1))
  rw [chain, map_add]
  ring

theorem ghostComponent_one (x : WittVector p R) :
    ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
  simp [ghostComponent_apply, add_comm]

theorem add_coeff_one_eq_add_carry (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + carry p (x.coeff 0) (y.coeff 0) := by

  obtain ⟨x, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) y
  have ghost := map_add (ghostComponent 1) x y
  simp only [ghostComponent_one, add_coeff_zero] at ghost
  have over_int : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + carry p (x.coeff 0) (y.coeff 0) := by
    apply mul_left_cancel₀ (NeZero.natCast_ne p _)
    linear_combination ghost - natCast_mul_carry (p := p) (x.coeff 0) (y.coeff 0)
  rw [← map_add, map_coeff, over_int]
  simp [map_carry]

theorem carry_add_carry (a b c : R) :
    carry p a (b + c) + carry p b c = carry p a b + carry p (a + b) c := by
  have assoc := congrArg (fun x : WittVector p _ => x.coeff 1) (add_assoc (teichmuller p a) (teichmuller p b) (teichmuller p c))
  simp only [add_coeff_one_eq_add_carry, add_coeff_zero, teichmuller_coeff_zero] at assoc
  linear_combination -assoc

omit [Fact p.Prime] in

theorem valuation_carry_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {a b : R} {γ : Γ} (ha : v a ≤ γ) (hb : v b ≤ γ) :
    v (carry p a b) ≤ γ ^ p := by
  refine (v.map_neg _).trans_le (v.map_sum_le fun i hi ↦ ?_)
  grw [map_mul, map_mul, map_pow, map_pow, ha, hb, (v.mem_integer_iff _).1 (natCast_mem _ _),
    one_mul, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ioo.1 hi).2.le]

theorem mul_coeff_one [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by

  obtain ⟨x, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) y
  have ghost := map_mul (ghostComponent 1) x y
  simp only [ghostComponent_one, mul_coeff_zero] at ghost
  have over_int : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) :=
    mul_left_cancel₀ (NeZero.natCast_ne p _) (by linear_combination ghost)
  rw [← map_mul, map_coeff, over_int]
  simp

variable {K S σ : Type*} [CommRing K] [CommRing S] [Algebra K S]
  (f : MvPolynomial σ (WittVector p K))

theorem coeff_zero_eval₂ (z : σ → WittVector p S) :
    (valueAt z f).coeff 0 = aeval (fun l ↦ (z l).coeff 0) (f.map constantCoeff) := by
  rw [← constantCoeff_apply, eval₂_comp_left, aeval_def, eval₂_map]
  rfl

def coeffOneAtTeichmuller : MvPolynomial σ K :=
  (valueAt (fun l ↦ teichmuller p (X l)) f).coeff 1

theorem aeval_coeffOneAtTeichmuller (x : σ → S) :
    aeval x (coeffOneAtTeichmuller f) = (valueAt (teichmuller p ∘ x) f).coeff 1 := by
  rw [coeffOneAtTeichmuller, ← RingHom.coe_coe, ← map_coeff, eval₂_comp_left]
  congr 2 <;> ext <;> simp

variable [Fintype σ] [CharP S p]

theorem coeff_one_eval₂ (z : σ → WittVector p S) :
    (valueAt z f).coeff 1 =
      aeval (fun l ↦ (z l).coeff 0) (coeffOneAtTeichmuller f) + ∑ l, aeval (fun l ↦ (z l).coeff 0)
        (pderiv l (f.map constantCoeff)) ^ p * (z l).coeff 1 := by

  let δ (f : MvPolynomial σ (WittVector p K)) :=
    (valueAt z f).coeff 1 - (valueAt (teichmuller p ∘ fun l ↦ (z l).coeff 0) f).coeff 1
  suffices chain : ∀ f, δ f = ∑ l, (valueAt z (pderiv l f)).coeff 0 ^ p * (z l).coeff 1 by
    simpa only [← sub_eq_iff_eq_add', pderiv_map, aeval_coeffOneAtTeichmuller, ← coeff_zero_eval₂]
      using chain f
  apply eq_sum_pderiv_smul <| (powerFrob S p).comp <| constantCoeff.comp (eval₂Hom _ z)
  case const => simp [δ]
  case var => simp [δ]
  case add =>

    intro f g
    simp [δ, add_coeff_one_eq_add_carry, coeff_zero_eval₂]
    ring
  case mul =>

    intro f g
    simp only [RingHom.comp_apply, powerFrob, frobenius_def]
    simp [δ, mul_coeff_one, coeff_zero_eval₂]
    ring

theorem derivation_coeff_one_eval₂ (D : Derivation K S S) (z : σ → WittVector p S) :
    let Fd (y : WittVector p S) := D (y.coeff 1) + y.coeff 0 ^ (p - 1) * D (y.coeff 0)
    Fd (valueAt z f) = ∑ l, (valueAt z (pderiv l f)).coeff 0 ^ p * Fd (z l) := by

  intro Fd
  have add (x y) : Fd (x + y) = Fd x + Fd y := by

    simp only [Fd, add_coeff_zero, add_coeff_one_eq_add_carry, map_add, derivation_carry]
    ring
  have mul (x y) : Fd (x * y) = x.coeff 0 ^ p * Fd y + y.coeff 0 ^ p * Fd x := by
    have constant (a : S) : D (a ^ p) = 0 := by simp
    simp only [Fd, mul_coeff_zero, mul_coeff_one, map_add, D.leibniz, constant]
    rw [← pow_sub_one_mul (NeZero.ne p) (x.coeff 0), ← pow_sub_one_mul (NeZero.ne p) (y.coeff 0)]
    ring
  revert f
  apply eq_sum_pderiv_smul <| (powerFrob S p).comp <| constantCoeff.comp (eval₂Hom _ z)
  case const => simp [Fd]
  case var => simp
  case add => simp [add]
  case mul =>
    simp only [RingHom.comp_apply, powerFrob, frobenius_def]
    simp [mul]

end WittVector
