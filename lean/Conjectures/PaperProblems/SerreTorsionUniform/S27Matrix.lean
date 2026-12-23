import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S13Hecke

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Galois/Matrix.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix
open ProfiniteInt (cyclotomic isUnit_cyclotomic)
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace Modular

variable {N : ℕ} [NeZero N] {σ ρ : ℂ ≃+* ℂ} {τ τ' τ'' τ₁ τ₂ τ₁' τ₂' : ℍ} {M M' : MatMod N}
  {X : MatInt}

def IsGaloisMatrix (σ : ℂ ≃+* ℂ) (τ τ' : ℍ) (M : MatMod N) : Prop :=
  ∀ f ∈ arithmeticForms N 0, σ (f 1 τ) = f M τ'

namespace IsGaloisMatrix

theorem map_apply (h : IsGaloisMatrix σ τ τ' M) {f} (hf : f ∈ arithmeticForms N 0) (Y) :
    σ (f Y τ) = f (M * Y) τ' := by
  simpa only [one_mul] using h _ (hf.comp_mul_right Y)

theorem map_jInvariant (h : IsGaloisMatrix σ τ τ' M) : σ (jInvariant τ) = jInvariant τ' := by
  simpa using h _ jFunction_mem_arithmeticForms

theorem det_eq (h : IsGaloisMatrix σ τ τ' M) : M.det = (cyclotomic σ).reduce N :=
  ZMod.injective_stdAddChar <| by
    simpa [map_stdAddChar] using (h _ stdAddChar_det_mem_arithmeticForms).symm

theorem isUnit (h : IsGaloisMatrix σ τ τ' M) : IsUnit M := by
  simp [isUnit_iff_isUnit_det, h.det_eq, (isUnit_cyclotomic σ).map]

theorem trans (h : IsGaloisMatrix σ τ τ' M) (h' : IsGaloisMatrix ρ τ' τ'' M') :
    IsGaloisMatrix (σ.trans ρ) τ τ'' (M' * M) := fun f hf ↦ by
  rw [RingEquiv.trans_apply, h f hf, h'.map_apply hf]

theorem symm (h : IsGaloisMatrix σ τ τ' M) (inverse : M * M' = 1) :
    IsGaloisMatrix σ.symm τ' τ M' := fun f hf ↦ by
  rw [σ.symm_apply_eq, h.map_apply hf, inverse]

theorem smul (h : IsGaloisMatrix σ τ τ' M) (g : SL(2, ℤ)) :
    IsGaloisMatrix σ τ (g • τ') (reduce N g * M) := fun f hf ↦ by
  rw [h f hf, hf.apply_smul]

theorem of_dvd {L : ℕ} [NeZero L] (h : IsGaloisMatrix σ τ τ' (reduce L X)) (dvd : N ∣ L) :
    IsGaloisMatrix σ τ τ' (reduce N X) := fun f hf ↦ by
  obtain ⟨F, hF, F_eq⟩ := hf.exists_of_dvd dvd
  simpa only [F_eq, map_one, mapMatrix_reduce] using h F hF

end IsGaloisMatrix

variable (N τ) in

def galoisGraph : Subgroup ((ℂ ≃+* ℂ) × GL (Fin 2) (ZMod N)) where
  carrier := {x | IsGaloisMatrix x.1 τ τ x.2.1}
  one_mem' _ _ := rfl
  mul_mem' h h' := h'.trans h
  inv_mem' h := h.symm (Units.mul_inv _)

variable (N τ) in

abbrev galoisImage : Subgroup (GL (Fin 2) (ZMod N)) := (galoisGraph N τ).map (.snd ..)

theorem exists_isGaloisMatrix (hj : σ (jInvariant τ) = jInvariant τ') (N : ℕ) [NeZero N] :
    ∃ M : MatMod N, IsGaloisMatrix σ τ τ' M := by

  obtain ⟨W, hW⟩ := exists_sheet_map_apply_eq_of_isConjugate (N := N) hj (1 : MatMod N)
  refine ⟨cyclotomicMatrix N σ * W, fun f hf => ?_⟩
  simpa [-cons_mul] using hW _ hf.mem_forms _ (hf.isConjugate σ)

theorem NonCM.eq_or_eq_neg_of_forall_eq (hτ : NonCM τ)
    (eq : ∀ f ∈ arithmeticForms N 0, f M τ = f M' τ) : M = M' ∨ M = -M' := by

  by_contra ne
  obtain ⟨k, f, hf, separates⟩ := exists_mem_arithmeticForms_ne ne
  obtain ⟨F, hF, F_eq⟩ := hf.exists_apply_eq_mul_div k k k (by ring)
  simpa [F_eq, ModularForm.discriminant_ne_zero, mul_ne_zero_iff.1 hτ.E₄_mul_E₆_ne_zero,
    separates τ] using (eq F hF).symm

theorem IsGaloisMatrix.exists_isIsogeny_map_apply_reduce_eq (hM : IsGaloisMatrix σ τ₁ τ₁' M)
    (hX : IsIsogeny X τ₁ τ₂)
    (h₂ : σ (jInvariant τ₂) = jInvariant τ₂') : ∃ X', IsIsogeny X' τ₁' τ₂' ∧ X'.det = X.det ∧
      ∀ f ∈ arithmeticForms N 0, σ (f (reduce N X) τ₂) = f (reduce N X' * M) τ₂' := by

  obtain ⟨m, Z, hZ, γ, rfl, rfl⟩ := hX.exists_mem_heckeReps
  let χ (ρ : ℂ ≃+* ℂ) (W τ Z) : arithmeticForms N 0 →* ℂ :=
    ⟨⟨fun f => ρ (f.1 (reduce N Z * W) (moebiusAct Z τ)), map_one ρ⟩, fun _ _ => map_mul ρ _ _⟩
  have trace (f) : ∑ Z ∈ heckeReps m, χ σ 1 τ₁ Z f = ∑ Z ∈ heckeReps m, χ (.refl ℂ) M τ₁' Z f := by
    simpa [χ, heckeOperator_apply, slash] using hM _ (f.2.heckeOperator m)
  obtain ⟨Z', hZ', eq⟩ := MonoidHom.exists_eq_of_sum_eq trace hZ
  have conj (f) (hf : f ∈ arithmeticForms N 0) :
      σ (f (reduce N Z) (moebiusAct Z τ₁)) = f (reduce N Z' * M) (moebiusAct Z' τ₁') := by
    simpa [χ] using congr($eq.symm ⟨f, hf⟩)
  obtain ⟨γ', rfl⟩ : ∃ γ' : SL(2, ℤ), γ' • moebiusAct Z' τ₁' = τ₂' := by
    rw [← jInvariant_eq_iff, ← h₂, jInvariant_smul, ← coe_jFunction N,
      conj _ jFunction_mem_arithmeticForms]
  refine ⟨γ' * Z', (isIsogeny_coe_iff.2 rfl).mul (isIsogeny_moebiusAct hZ' _), ?_, fun f hf => ?_⟩
  · simp [det_of_mem_heckeReps hZ, det_of_mem_heckeReps hZ']
  · simp only [map_mul, mul_assoc, hf.apply_smul, conj f hf]

theorem IsGaloisMatrix.exists_isIsogeny_mul_eq (hM : IsGaloisMatrix σ τ₁ τ₁' M)
    (hM' : IsGaloisMatrix σ τ₂ τ₂' M') (hτ : NonCM τ₂') (hX : IsIsogeny X τ₁ τ₂) :
    ∃ X', IsIsogeny X' τ₁' τ₂' ∧ X'.det = X.det ∧ M' * reduce N X = reduce N X' * M := by

  obtain ⟨Y, hY, det_Y, conj⟩ := hM.exists_isIsogeny_map_apply_reduce_eq hX hM'.map_jInvariant
  obtain comm | comm : M' * reduce N X = reduce N Y * M ∨ M' * reduce N X = -(reduce N Y * M) :=
    hτ.eq_or_eq_neg_of_forall_eq fun f hf => (hM'.map_apply hf _).symm.trans (conj f hf)
  · exact ⟨Y, hY, det_Y, comm⟩
  · exact ⟨(-1 : ℤ) • Y, (isIsogeny_smul_iff (by simp)).2 hY, by simp [det_Y, det_neg],
      by simp [comm]⟩

theorem NonCM.conj (hτ : NonCM τ) (hj : σ (jInvariant τ) = jInvariant τ') : NonCM τ' := by

  refine fun X hX => ⟨X 1 1, hX.eq_smul_one ?_⟩
  let N := (X 1 0).natAbs + 1
  obtain ⟨M, hM⟩ := exists_isGaloisMatrix (σ.symm_apply_eq.2 hj.symm) N
  obtain ⟨X', hX', -, comm⟩ := hM.exists_isIsogeny_mul_eq hM hτ hX
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, X' = k • 1 := hτ X' hX'

  have scalar : reduce N X = k • 1 :=
    hM.isUnit.mul_left_cancel (by simp [comm, Int.cast_comm])
  have dvd : (N : ℤ) ∣ X 1 0 := by
    simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd] using congr($scalar 1 0)
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (Nat.lt_succ_self _)]

end Modular
