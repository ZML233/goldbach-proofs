import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S10Arithmetic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Functions/TorsionReduction.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Matrix SetLike
open scoped MatrixGroups

namespace Modular

variable {N : ℕ} {τ : ℍ} {O : ValuationSubring ℂ}

open WeierstrassCurve Affine.Point Classical in

theorem isUnit_sub_of_xRep_add_of_xRep_sub {R K : Type*} [CommRing R]
    [Field K] {f : R →+* K}
    (hf : Function.Injective f) {W : WeierstrassCurve R} [W.IsElliptic]
    {P Q : (W.map f).toAffine.Point}
    {x x' u v : R} (hP : P.xRep = ![f x, 1]) (hQ : Q.xRep = ![f x', 1])
    (add : (P + Q).xRep = ![f u, 1])
    (sub : (P - Q).xRep = ![f v, 1]) : IsUnit (x - x') := by

  let s := ![x * x', x + x', 1]
  have formula (i) : (W.addSubMap i).eval s = (x - x') ^ 2 * ![u * v, u + v, 1] i := hf <| by
    obtain ⟨t, -, ht⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
    simp [sym2x_eq, hP, hQ, add, sub, addSubMap, funext_iff, Fin.forall_fin_succ] at ht
    fin_cases i <;> simp [s, addSubMap, map_ofNat] <;> grind

  obtain ⟨c, bezout⟩ : ∃ c : Fin 3 → R, ∑ i, c i * (W.addSubMap i).eval s = 1 ^ 4 :=
    ⟨_, W.addSubMapCoeff_condition s 2⟩
  simp only [formula, mul_left_comm (c _), ← Finset.mul_sum, one_pow] at bezout
  exact (isUnit_pow_iff two_ne_zero).1 (.of_mul_eq_one _ bezout)

def IsCongruent (O : ValuationSubring ℂ) (N : ℕ) [NeZero N] (x y : MatMod N × ℍ) : Prop :=
  ∀ f ∈ arithmeticForms N 0, O.valuation (f x.1 x.2 - f y.1 y.2) < 1

theorem IsCongruent.symm [NeZero N] {x y} (near : IsCongruent O N x y) : IsCongruent O N y x :=
  fun f hf => (O.valuation.map_sub_swap ..).trans_lt (near f hf)

theorem IsCongruent.trans [NeZero N] {x y z} (near : IsCongruent O N x y)
    (near' : IsCongruent O N y z) : IsCongruent O N x z :=
  fun f hf => by simpa using O.valuation.map_add_lt (near f hf) (near' f hf)

theorem IsCongruent.smul [NeZero N] {Y y} (near : IsCongruent O N (Y, τ) y) (g : SL(2, ℤ)) :
    IsCongruent O N (reduce N g * Y, g • τ) y :=
  fun f hf => by simpa only [hf.apply_smul] using near f hf

theorem IsCongruent.det_eq [NeZero N] {x y} (near : IsCongruent O N x y)
    (unit : O.valuation N = 1) : x.1.det = y.1.det :=
  ZMod.injective_stdAddChar <| O.valuation.eq_of_pow_eq_one_of_map_sub_lt_one unit
    (stdAddChar_pow_eq_one _) (stdAddChar_pow_eq_one _) (near _ stdAddChar_det_mem_arithmeticForms)

theorem IsArithmeticForm.div_eta_pow_mem [NeZero N] {k : ℕ} {f} (hf : IsArithmeticForm k f)
    (Y : MatMod N) (hj : jInvariant τ ∈ O) : f Y τ / η τ ^ (2 * k) ∈ O := by
  obtain ⟨F, form, F_eq⟩ :=
    (pow_mem_graded (A := arithmeticForms N) 12 hf).exists_apply_eq_mul_div 0 0 k (by simp)
  have power : (f Y τ / η τ ^ (2 * k)) ^ 12 = F Y τ := by
    simp [F_eq, discriminant]
    ring
  rw [← O.pow_mem_iff (n := 12) (by simp), power]
  exact form.apply_mem Y hj

section Reduction

variable [NeZero N] (hN : O.valuation (6 * N) = 1) (hj : jInvariant τ ∈ O)
include hj

noncomputable def abscissa (a : Fin 2 → ZMod N) : O :=
  ⟨(6 * N) ^ 2 * torsionValue N a τ / η τ ^ 4, by
    simpa using (torsionForm_mem_arithmeticForms a).div_eta_pow_mem (k := 2) 1 hj⟩

include hN

open IsLocalRing

open WeierstrassCurve Classical in

theorem isUnit_abscissa_sub {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (distinct : ¬(a = b ∨ a = -b)) : IsUnit (abscissa hj a - abscissa hj b) := by

  have ne := eta_ne_zero τ.im_pos
  let u : O := ⟨E₄ τ / η τ ^ 8, by
    simpa using (levelOneMonomial_mem_arithmeticForms 1 0 0).div_eta_pow_mem (N := 1) (k := 4) 1 hj⟩
  let w : O := ⟨E₆ τ / η τ ^ 12, by
    simpa using (levelOneMonomial_mem_arithmeticForms 0 1 0).div_eta_pow_mem (N := 1) (k := 6) 1 hj⟩

  let W : WeierstrassCurve O := ⟨0, 0, 0, -27 * N ^ 4 * u, -54 * N ^ 6 * w⟩
  have W_eq : W.map O.subtype =
      ⟨0, 0, 0, -27 * N ^ 4 * (E₄ τ / η τ ^ 8), -54 * N ^ 6 * (E₆ τ / η τ ^ 12)⟩ := rfl
  let C : VariableChange ℂ := ⟨.mk0 (η τ ^ 2 / (6 * N)) (by simpa [NeZero.ne N]), 0, 0, 0⟩
  have model : C • weierstrassCurve τ = W.map O.subtype := by
    ext <;> simp [C, W_eq, weierstrassCurve, variableChange_def] <;> field
  have discr : (W.Δ : ℂ) = (6 * N) ^ 12 := by
    simp [C, ← O.subtype_apply, ← map_Δ, ← model, variableChange_Δ, discriminant]
    field
  have : W.IsElliptic := ⟨by simp [O.valuation_eq_one_iff, discr, -map_mul, hN]⟩

  obtain ⟨e, -, coordinates⟩ := exists_isTorsionBasis model N
  have xRep_eq {c} (hc : c ≠ 0) : (e c).xRep = ![O.subtype (abscissa hj c), 1] := by
    obtain ⟨y, h, point⟩ := coordinates c hc
    simp [C, point, abscissa, W_eq, b₂]
    field

  obtain ⟨add_ne, sub_ne⟩ : a + b ≠ 0 ∧ a - b ≠ 0 := by
    simpa [add_eq_zero_iff_eq_neg, sub_eq_zero, and_comm] using distinct
  exact isUnit_sub_of_xRep_add_of_xRep_sub O.subtype_injective
    (xRep_eq ha) (xRep_eq hb) (map_add e a b ▸ xRep_eq add_ne) (map_sub e a b ▸ xRep_eq sub_ne)

theorem mul_eq_or_eq_neg_of_residue_eq {G Z : MatMod N} (hG : IsUnit G)
    (eq : ∀ b, residue O (abscissa hj ((G * Z) *ᵥ b)) = residue O (abscissa hj (Z *ᵥ b))) :
    G * Z = Z ∨ G * Z = -Z :=
  eq_or_eq_neg_of_mulVec (mul_mulVec_eq_zero_iff · G Z hG) fun b ne ne' =>
    by_contra fun distinct => ((isUnit_abscissa_sub hN hj ne ne' distinct).map (residue O)).ne_zero
      (by rw [map_sub, eq b, sub_self])

omit [NeZero N] hj in

theorem valuation_six_mul_of_dvd {L : ℕ} (dvd : L ∣ N) : O.valuation (6 * L) = 1 :=
  mod_cast O.valuation.map_natCast_eq_one_of_dvd (mul_dvd_mul_left 6 dvd) (mod_cast hN)

variable {L : ℕ} [NeZero L] (dvd : L ∣ N) {g : SL(2, ℤ)} {Y : MatInt}
  (near : IsCongruent O N (reduce N g * reduce N Y, τ) (reduce N Y, τ))
include near

omit hN in

theorem IsCongruent.exists_residue_abscissa_eq_mul : ∃ w, w ^ 6 = 1 ∧
    ∀ (L) [NeZero L], L ∣ N → ∀ a ∈ Set.range (reduce L Y).mulVec,
      residue O (abscissa hj (reduce L g *ᵥ a)) = w * residue O (abscissa hj a) := by

  let X := g * Y
  let x (Z) (φ : arithmeticForms N 2) :=
    residue O ⟨_, φ.2.div_eta_pow_mem (k := 2) (reduce N Z) hj⟩
  have same (φ ψ) : x X φ ^ 5 * x X ψ = x Y φ ^ 5 * x Y ψ := by
    simp only [x, ← map_pow, ← map_mul, O.residue_eq_iff_valuation_sub_lt_one]
    have form : φ.1 ^ 5 * ψ.1 ∈ arithmeticForms N 12 := mul_mem_graded (pow_mem_graded 5 φ.2) ψ.2
    obtain ⟨f, hf, f_eq⟩ := form.exists_apply_eq_mul_div 0 0 1 rfl
    have value (Z) : f Z τ = (φ.1 Z τ / η τ ^ 4) ^ 5 * (ψ.1 Z τ / η τ ^ 4) := by
      simp [f_eq, discriminant]
      field
    simpa [value, X] using near f hf

  obtain ⟨w, root, scales⟩ : ∃ w, w ^ 6 = 1 ∧ ∀ ψ, x X ψ = w * x Y ψ := by
    by_cases! zero : ∀ φ, x Y φ = 0
    · exact ⟨1, one_pow 6, fun ψ => by simpa [zero] using same ψ ψ⟩
    obtain ⟨φ, ne⟩ := zero
    exact ⟨x X φ / x Y φ, by grind [same φ φ], fun ψ => by grind [same φ φ, same φ ψ]⟩

  refine ⟨w, root, ?_⟩
  rintro L _ dvd _ ⟨b, rfl⟩
  obtain ⟨ψ, hψ, ψ_eq⟩ := (torsionForm_mem_arithmeticForms b).exists_of_dvd dvd
  simpa only [x, ψ_eq, mapMatrix_reduce, torsionForm_apply, abscissa, mulVec_mulVec, ← map_mul]
    using scales ⟨ψ, hψ⟩

variable (unit : IsUnit (reduce L Y))
include dvd unit

theorem IsCongruent.reduce_pow_twelve_eq_one : reduce L g ^ 12 = 1 := by

  obtain ⟨w, root, scales⟩ := near.exists_residue_abscissa_eq_mul hj
  have step (a) := scales L dvd a (mulVec_surjective_iff_isUnit.2 unit a)
  have six_steps (a) : residue O (abscissa hj (reduce L g ^ 6 *ᵥ a)) =
      w ^ 6 * residue O (abscissa hj a) := by
    simp only [pow_succ', pow_zero, mul_one, ← mulVec_mulVec, step, mul_assoc]
  have sign : reduce L g ^ 6 * 1 = 1 ∨ reduce L g ^ 6 * 1 = -1 :=
    mul_eq_or_eq_neg_of_residue_eq (valuation_six_mul_of_dvd hN dvd) hj
      ((isUnit_reduce L g).pow 6) fun a => by
      rw [mul_one, six_steps, root, one_mul, one_mulVec]
  rw [mul_one] at sign
  obtain eq | eq := sign <;> simp [pow_mul _ 6 2, eq]

theorem levelStructure_rigidity {a a' : Fin 2 → ZMod L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (ne : ¬(a = a' ∨ a = -a')) (fixed : reduce L g *ᵥ a = a) (fixed' : reduce L g *ᵥ a' = a') :
    reduce N g * reduce N Y = reduce N Y ∨ reduce N g * reduce N Y = -reduce N Y := by

  obtain ⟨w, -, scales⟩ := near.exists_residue_abscissa_eq_mul hj
  have step (a) := scales L dvd a (mulVec_surjective_iff_isUnit.2 unit a)
  let d := residue O (abscissa hj a - abscissa hj a')
  have d_unit : IsUnit d :=
    (isUnit_abscissa_sub (valuation_six_mul_of_dvd hN dvd) hj ha ha' ne).map _
  have keeps : w * d = d := by simp only [d, map_sub, mul_sub, ← step, fixed, fixed']

  refine mul_eq_or_eq_neg_of_residue_eq hN hj (isUnit_reduce N g) fun b => ?_
  rw [← mulVec_mulVec, scales N dvd_rfl _ ⟨b, rfl⟩, d_unit.mul_eq_right.1 keeps, one_mul]

end Reduction

end Modular
