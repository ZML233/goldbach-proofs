import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Hecke/IntegerMatrix.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Matrix Finset
open scoped MatrixGroups CongruenceSubgroup

theorem Function.Periodic.sum_range_add_left {β : Type*} [AddCancelCommMonoid β] {f : ℕ → β}
    {d : ℕ} (hf : Function.Periodic f d) (c : ℕ) :
    ∑ b ∈ range d, f (c + b) = ∑ b ∈ range d, f b := by

  have split : ∑ b ∈ range c, f b + ∑ b ∈ range d, f (c + b) =
      ∑ b ∈ range d, f b + ∑ b ∈ range c, f (d + b) := by
    rw [← sum_range_add, ← sum_range_add, add_comm]
  simpa only [add_comm d, hf _, add_comm (∑ b ∈ range c, f b), add_left_inj] using split

theorem Function.Periodic.nsmul_sum_range_zmod {N : ℕ} [NeZero N] {β : Type*} [AddCancelCommMonoid β]
    {f : ZMod N → β} {d : ℕ} (hf : Function.Periodic (fun b : ℕ => f b) d) :
    N • ∑ b ∈ range d, f b = d • ∑ b, f b := by

  have shift (c : ZMod N) : ∑ b ∈ range d, f (c + b) = ∑ b ∈ range d, f b := by
    simpa using hf.sum_range_add_left c.val
  have translate (b : ZMod N) : ∑ c, f (c + b) = ∑ c, f c := Equiv.sum_comp (.addRight b) f
  calc N • ∑ b ∈ range d, f b = ∑ c, ∑ b ∈ range d, f (c + b) := by simp [shift]
    _ = ∑ b ∈ range d, ∑ c, f (c + b) := sum_comm
    _ = d • ∑ b, f b := by simp [translate]

namespace Modular

abbrev MatInt := Matrix (Fin 2) (Fin 2) ℤ

abbrev MatMod (N : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod N)

variable {X Y : MatInt}

section Reduction

variable {N : ℕ}

def reduce (N : ℕ) : MatInt →+* MatMod N := (Int.castRingHom (ZMod N)).mapMatrix

@[simp] theorem reduce_apply (X : MatInt) (i j) : reduce N X i j = X i j := rfl

theorem det_reduce (X : MatInt) : (reduce N X).det = X.det := (Int.cast_det X).symm

theorem adjugate_reduce (X : MatInt) : (reduce N X).adjugate = reduce N X.adjugate :=
  ((Int.castRingHom (ZMod N)).map_adjugate X).symm

theorem mapMatrix_reduce {L : ℕ} (dvd : N ∣ L) (X : MatInt) :
    (ZMod.castHom dvd (ZMod N)).mapMatrix (reduce L X) = reduce N X :=
  Matrix.ext fun i j => map_intCast (ZMod.castHom dvd (ZMod N)) (X i j)

theorem isUnit_reduce (N : ℕ) (g : SL(2, ℤ)) : IsUnit (reduce N g) := by
  simp [isUnit_iff_isUnit_det, det_reduce]

theorem mem_Gamma_iff_reduce {g : SL(2, ℤ)} : g ∈ Γ(N) ↔ reduce N g = 1 := Subtype.ext_iff

theorem reduce_eq_zero_iff : reduce N X = 0 ↔ ∃ Y, X = (N : ℤ) • Y := by
  simp only [← Matrix.ext_iff, reduce_apply, Matrix.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd,
    dvd_def, Classical.skolem]
  rfl

theorem reduce_mulVec (X : MatInt) (v : Fin 2 → ℤ) :
    reduce N X *ᵥ (Int.cast ∘ v) = Int.cast ∘ (X *ᵥ v) :=
  (funext ((Int.castRingHom _).map_mulVec X v)).symm

theorem exists_eq_mul_triangular (hX : X.det ≠ 0) : ∃ (g : SL(2, ℤ)) (a b d : ℤ),
    X = g * !![a, b; 0, d] ∧ 0 < a ∧ b ∈ Set.Ico 0 |d| := by

  let C (A : FixedDetMatrix (Fin 2) ℤ X.det) := ∃ (g : SL(2, ℤ)) (a b d : ℤ),
    A.1 = g * !![a, b; 0, d] ∧ 0 < a ∧ b ∈ Set.Ico 0 |d|
  have smul (γ : SL(2, ℤ)) (A) : C A → C (γ • A) := fun ⟨g, a, b, d, eq, bounds⟩ =>
    ⟨γ * g, a, b, d, by simp [FixedDetMatrices.smul_coe, eq, Matrix.mul_assoc], bounds⟩
  refine FixedDetMatrices.induction_on (C := C) (A := ⟨X, rfl⟩) hX ?_ (smul _) (smul _)
  exact fun A hc ha hb hd =>
    ⟨1, _, _, _, by simpa [hc] using A.1.eta_fin_two, ha, hb, lt_of_abs_lt hd⟩

theorem exists_coe_eq (M : SL(2, ZMod N)) : ∃ γ : SL(2, ℤ), γ = M := by

  obtain ⟨M, hM⟩ := M
  suffices ∃ g : SL(2, ℤ), reduce N g = M from this.imp fun _ => Subtype.ext
  nontriviality ZMod N
  obtain ⟨X, rfl⟩ : ∃ X, reduce N X = M := ZMod.intCast_surjective.comp_left.comp_left M
  rw [det_reduce] at hM
  obtain ⟨g, a, b, d, rfl, -⟩ :=
    exists_eq_mul_triangular (X := X) fun zero => by simp [zero] at hM
  have inverse : (a * d : ZMod N) = 1 := by simpa using hM
  let γ : SL(2, ℤ) := ⟨!![a, 1; a * d - 1, d] * !![1, d * (b - 1); 0, 1], by simp [-cons_mul]⟩
  have congruent : reduce N γ = reduce N !![a, b; 0, d] := by
    simp [γ, ← Matrix.ext_iff, ← mul_assoc, inverse]
  exact ⟨g * γ, by simp [congruent]⟩

end Reduction

section Hecke

variable {m : ℕ} {Z : MatInt}

def heckeReps (m : ℕ) : Finset MatInt :=
  (m.divisorsAntidiagonal.sigma fun x => range x.2).image fun ⟨(a, d), b⟩ => !![a, b; 0, d]

theorem mem_heckeReps : Z ∈ heckeReps m ↔
    ∃ a b d : ℕ, 0 < a ∧ b < d ∧ a * d = m ∧ Z = !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] := by
  simp only [heckeReps, mem_image, mem_sigma, Nat.mem_divisorsAntidiagonal, mem_range, Sigma.exists,
    Prod.exists]
  grind [mul_eq_zero]

theorem pos_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : 0 < m :=
  Nat.pos_of_ne_zero fun zero => by simp [heckeReps, zero] at hZ

theorem det_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : Z.det = m := by
  obtain ⟨a, b, d, -, -, rfl, rfl⟩ := mem_heckeReps.1 hZ
  simp

theorem det_pos_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : 0 < Z.det := by
  simpa [det_of_mem_heckeReps hZ] using pos_of_mem_heckeReps hZ

theorem sum_heckeReps {β : Type*} [AddCommMonoid β] (Φ : MatInt → β) :
    ∑ Z ∈ heckeReps m, Φ Z = ∑ x ∈ m.divisorsAntidiagonal, ∑ b ∈ range x.2,
      Φ !![(x.1 : ℤ), (b : ℤ); 0, (x.2 : ℤ)] := by
  rw [heckeReps, sum_image, sum_sigma]

  rintro ⟨⟨a, d⟩, b⟩ - ⟨⟨a', d'⟩, b'⟩ - eq
  simp_all

theorem exists_mem_heckeReps_adjugate_eq_vecMulVec {p : ℕ} [Fact p.Prime] {w : Fin 2 → ZMod p}
    (hw : w ≠ 0) : ∃ Z ∈ heckeReps p, Z 0 0 = (if w 1 = 0 then p else 1 : ℕ) ∧
      ∃ u ≠ 0, reduce p Z.adjugate = vecMulVec w u := by
  split_ifs with h
  ·
    have first : w 0 ≠ 0 := by simpa [funext_iff, h] using hw
    have mem : !![(p : ℤ), 0; 0, 1] ∈ heckeReps p :=
      mem_heckeReps.2 ⟨p, 0, 1, NeZero.pos p, one_pos, mul_one p, rfl⟩
    exact ⟨_, mem, rfl, ![(w 0)⁻¹, 0], by simp [← Matrix.ext_iff, h, first]⟩
  ·
    let b := (-w 0 / w 1).val
    have mem : !![1, (b : ℤ); 0, p] ∈ heckeReps p :=
      mem_heckeReps.2 ⟨1, b, p, one_pos, ZMod.val_lt _, one_mul p, rfl⟩
    exact ⟨_, mem, rfl, ![0, (w 1)⁻¹], by simp [b, ← Matrix.ext_iff, h, div_eq_mul_inv]⟩

theorem exists_eq_mul_heckeReps (hm : 0 < m) (hX : X.det = m) :
    ∃ Z ∈ heckeReps m, ∃ g : SL(2, ℤ), X = g * Z := by
  obtain ⟨g, a, b, d, rfl, ha, hb, hd⟩ := exists_eq_mul_triangular (X := X) (by omega)
  have det_eq : a * d = m := by simpa using hX
  have d_pos : 0 < d := pos_of_mul_pos_right (by omega) ha.le
  lift a to ℕ using ha.le
  lift b to ℕ using hb
  lift d to ℕ using d_pos.le
  exact ⟨_, mem_heckeReps.2 ⟨a, b, d, mod_cast ha, by simpa using hd, mod_cast det_eq, rfl⟩, g, rfl⟩

theorem mul_adjugate_eq_zero_iff (hX : X ∈ heckeReps m) (hZ : Z ∈ heckeReps m) :
    reduce m X * reduce m Z.adjugate = 0 ↔ X = Z := by

  refine ⟨fun kills => ?_,
    fun eq => by simp [eq, ← map_mul, mul_adjugate, det_of_mem_heckeReps hZ]⟩
  simp only [← map_mul, ← Matrix.ext_iff, reduce_apply, Matrix.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at kills
  obtain ⟨a, b, d, ha, hb, rfl, rfl⟩ := mem_heckeReps.1 hZ
  obtain ⟨a', b', d', -, hb', det_eq, rfl⟩ := mem_heckeReps.1 hX

  have a_dvd : a ∣ a' := by
    simpa [mul_dvd_mul_iff_right, hb.pos.ne', Int.natCast_dvd_natCast] using kills 0 0
  have d_dvd : d ∣ d' := by
    simpa [mul_comm, mul_dvd_mul_iff_left, ha.ne', Int.natCast_dvd_natCast] using kills 1 1

  obtain rfl : a = a' := Nat.dvd_antisymm a_dvd <|
    Nat.dvd_of_mul_dvd_mul_right hb.pos ((mul_dvd_mul_left a' d_dvd).trans det_eq.dvd)
  obtain rfl : d = d' := (mul_left_cancel₀ ha.ne' det_eq).symm

  have congruent : b ≡ b' [MOD d] := by
    simpa [Nat.modEq_iff_dvd, mul_comm _ (a : ℤ), neg_add_eq_sub, ← mul_sub,
      mul_dvd_mul_iff_left, ha.ne'] using kills 0 1
  rw [congruent.eq_of_lt_of_lt hb hb']

theorem eq_of_mem_heckeReps_of_mul_eq_mul {Z' : MatInt} (hZ : Z ∈ heckeReps m)
    (hZ' : Z' ∈ heckeReps m) {γ γ' : SL(2, ℤ)} (h : γ * Z = γ' * Z') : Z = Z' := by

  rw [← mul_adjugate_eq_zero_iff hZ hZ', ← (isUnit_reduce m γ).mul_right_eq_zero, ← mul_assoc,
    ← map_mul, h, map_mul, mul_assoc, (mul_adjugate_eq_zero_iff hZ' hZ').2 rfl, mul_zero]

theorem sum_heckeReps_adjugate (hZ : Z ∈ heckeReps m) (f : MatInt → ℂ) :
    ∑ X ∈ heckeReps m with reduce m X * reduce m Z.adjugate = 0, f X = f Z := by
  simp [filter_congr fun _ hX => mul_adjugate_eq_zero_iff hX hZ, filter_eq', hZ]

theorem sum_heckeReps_mul {β : Type*} [AddCommMonoid β] {Φ : MatInt → β}
    (hΦ : ∀ γ : SL(2, ℤ), ∀ Z ∈ heckeReps m, Φ (γ * Z) = Φ Z) (g : SL(2, ℤ)) :
    ∑ Z ∈ heckeReps m, Φ (Z * g) = ∑ Z ∈ heckeReps m, Φ Z := by

  choose! ρ mem γ hρ using fun Z (hZ : Z ∈ heckeReps m) => exists_eq_mul_heckeReps
    (X := Z * g) (pos_of_mem_heckeReps hZ) (by simp [det_of_mem_heckeReps hZ])
  have injOn : Set.InjOn ρ (heckeReps m) := fun Z hZ Z' hZ' eq => by

    refine eq_of_mem_heckeReps_of_mul_eq_mul hZ hZ' (γ := (γ Z)⁻¹) (γ' := (γ Z')⁻¹)
      (g.toGL.mul_left_inj.1 ?_)
    simp [hρ Z hZ, hρ Z' hZ', eq, Matrix.mul_assoc, ← Matrix.mul_assoc (adjugate _), adjugate_mul]
  refine sum_nbij ρ mem injOn (surjOn_of_injOn_of_card_le ρ mem injOn le_rfl) fun Z hZ => ?_
  rw [hρ Z hZ, hΦ _ _ (mem Z hZ)]

end Hecke

end Modular
