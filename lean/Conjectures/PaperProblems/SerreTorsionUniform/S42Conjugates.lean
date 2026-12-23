import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S24CentralCurve
import Conjectures.PaperProblems.SerreTorsionUniform.S02SquareClasses
import Conjectures.PaperProblems.SerreTorsionUniform.S25FewPoles
import Conjectures.PaperProblems.SerreTorsionUniform.S35Interpolation

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Conjugates.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Modular NumberField Module Real IntermediateField
open scoped MatrixGroups CongruenceSubgroup Classical

section
variable (N : ℕ) [NeZero N]
variable {N} in

noncomputable def Modular.evalAt (Y : MatMod N) (z : ℍ) : arithmeticForms N 0 →* ℂ where
  toFun f := f.1 Y z
  map_one' := rfl
  map_mul' _ _ := rfl

variable {N} in

theorem Modular.evalAt_smul (g : SL(2, ℤ)) (Y : MatMod N) (z : ℍ) :
    evalAt (reduce N g * Y) (g • z) = evalAt Y z :=
  MonoidHom.ext fun f ↦ f.2.apply_smul ..

@[simp] theorem Modular.evalAt_apply {N : ℕ} [NeZero N] (Y : MatMod N) (z : ℍ)
    (f : arithmeticForms N 0) : evalAt Y z f = f.1 Y z := rfl

end

def ValuationSubring.DividesProd (O : ValuationSubring ℂ) (c : ℂ) (Y : Set ℂ) : Prop :=
  ∃ s : Finset ℂ, ↑s ⊆ Y ∧ ∏ y ∈ s, O.valuation y ≤ O.valuation c

namespace Serre

structure SmallImagePoint (p : ℕ) [Fact p.Prime] where
  five_le : 5 ≤ p

  P : ℍ

  nonCM : NonCM P

  isCentral : IsCentral (jInvariant P)

  isAlgebraic : IsAlgebraic ℚ (jInvariant P)

  not_ker_det_le : ¬GeneralLinearGroup.det.ker ≤ galoisImage p P

namespace SmallImagePoint

variable {p : ℕ} [Fact p.Prime] (S : SmallImagePoint p)

noncomputable def conjugates : Finset ℍ :=
  (S.isAlgebraic.finite_orbit (ℂ ≃+* ℂ)).toFinset.image
    (Function.surjInv jInvariant_surjective)

theorem card_conjugates_le {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {j : F}
    (hj : algebraMap F ℂ j = jInvariant S.P) : S.conjugates.card ≤ finrank ℚ F := by

  grw [conjugates, Finset.card_image_le, ← Embeddings.card F ℂ]
  refine Finset.card_le_card_of_surjOn (s := .univ) (· j) fun y hy ↦ ?_
  obtain ⟨σ, rfl⟩ := (Set.Finite.mem_toFinset _).1 hy
  exact ⟨(σ : ℂ →+* ℂ).comp (algebraMap F ℂ), by simp, by simp [hj]⟩

theorem exists_conjugate (σ : ℂ ≃+* ℂ) : ∃ Q : S.conjugates, σ (jInvariant S.P) = jInvariant Q := by

  let Q := Function.surjInv jInvariant_surjective (σ (jInvariant S.P))
  have mem : Q ∈ S.conjugates := Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 ⟨σ, rfl⟩)
  have j_eq : jInvariant Q = σ (jInvariant S.P) := Function.surjInv_eq ..
  exact ⟨⟨Q, mem⟩, j_eq.symm⟩

theorem jInvariant_injOn : Set.InjOn jInvariant (S.conjugates : Set ℍ) := by
  simp +contextual [Set.InjOn, conjugates, Function.surjInv_eq, MulAction.mem_orbit_iff]

variable (Q : S.conjugates)

theorem isConjugate : ∃ σ : ℂ ≃+* ℂ, σ (jInvariant S.P) = jInvariant Q := by
  obtain ⟨e, mem, eq⟩ := Finset.mem_image.1 Q.2
  simpa [← eq, Function.surjInv_eq] using! mem

theorem nonCM_conjugate : NonCM Q := S.nonCM.conj (S.isConjugate Q).choose_spec

noncomputable def isogenyGenerator : MatInt :=
  ((S.nonCM_conjugate Q).exists_generatesIsogenies S.P).choose

theorem generatesIsogenies : GeneratesIsogenies (S.isogenyGenerator Q) Q S.P :=
  ((S.nonCM_conjugate Q).exists_generatesIsogenies _).choose_spec

abbrev IsIsogenous : Prop := IsIsogeny (S.isogenyGenerator Q) Q S.P

section Level

variable (N : ℕ) [NeZero N]

noncomputable def levelField : IntermediateField ℚ ℂ :=
  adjoin ℚ (.range (evalAt (1 : MatMod N) S.P))

theorem finrank_levelField_le : FiniteDimensional ℚ (S.levelField N) ∧
    finrank ℚ (S.levelField N) ≤ S.conjugates.card * N ^ 4 := by

  let values (x : ℍ × MatMod N) := ⇑(evalAt x.2 x.1)
  let pairs : Finset (ℍ × MatMod N) := S.conjugates ×ˢ .univ
  have mem (σ : ℂ ≃+* ℂ) : σ • values (S.P, 1) ∈ pairs.image values := by
    obtain ⟨Q, hQ⟩ := S.exists_conjugate σ
    obtain ⟨Y, hY⟩ : ∃ Y : MatMod N, IsGaloisMatrix σ S.P Q Y := exists_isGaloisMatrix hQ N
    have moved : σ • values (S.P, 1) = values (Q, Y) := funext fun f ↦ hY f f.2
    rw [moved]
    exact Finset.mem_image_of_mem _ (by simp [pairs])
  obtain ⟨finite, le_card⟩ := finrank_adjoin_le_card_of_forall_smul_mem ℚ mem
  refine ⟨finite, ?_⟩
  calc finrank ℚ (S.levelField N) ≤ (pairs.image values).card := le_card
    _ ≤ pairs.card := Finset.card_image_le
    _ = S.conjugates.card * Nat.card (MatMod N) := by simp [pairs]
    _ = S.conjugates.card * N ^ 4 := by
        rw [card_matrix]
        simp

instance : NumberField (S.levelField N) where
  to_finiteDimensional := (S.finrank_levelField_le N).1

variable {N}

noncomputable def value : arithmeticForms N 0 →* S.levelField N :=
  (evalAt 1 S.P).codRestrict _ fun f ↦ subset_adjoin _ _ ⟨f, rfl⟩

noncomputable abbrev levelConjugate (τ : S.levelField N →ₐ[ℚ] ℂ) : arithmeticForms N 0 →* ℂ :=
  .comp τ S.value

theorem exists_isGaloisMatrix_of_embedding (τ : S.levelField N →ₐ[ℚ] ℂ) :
    ∃ (σ : ℂ ≃+* ℂ) (Q : S.conjugates) (Y : MatMod N),
      IsGaloisMatrix σ S.P Q Y ∧ S.levelConjugate τ = evalAt Y Q := by
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_eq (algebraMap _ ℂ) τ.toRingHom
  obtain ⟨Q, hQ⟩ := S.exists_conjugate σ
  obtain ⟨Y, hY⟩ := exists_isGaloisMatrix hQ N
  exact ⟨σ, Q, Y, hY, MonoidHom.ext fun f ↦ (hσ _).symm.trans (hY f f.2)⟩

theorem eq_val_iff {τ : S.levelField N →ₐ[ℚ] ℂ} : τ = IntermediateField.val _ ↔ S.levelConjugate τ = evalAt 1 S.P :=
  ⟨congrArg _, fun fixes ↦ adjoin_algHom_ext ℚ (by rintro _ ⟨f, rfl⟩; exact congr($fixes f))⟩

noncomputable def lambdaField : IntermediateField ℚ ℂ := ℚ⟮modularLambda S.P⟯

theorem lambdaField_le (even : 2 ∣ N) : S.lambdaField ≤ S.levelField N := by
  obtain ⟨f, hf, f_eq⟩ := exists_apply_eq_mul_modularLambda even
  have mem : f 1 S.P ∈ S.levelField N := (S.value ⟨f, hf⟩).2
  have lam_eq : modularLambda S.P = f 1 S.P / (12 ^ 12 : ℕ) := by simp [f_eq, -Nat.reducePow]
  rw [lambdaField, adjoin_simple_le_iff, lam_eq]
  exact div_mem mem (IntermediateField.natCast_mem ..)

end Level

instance : NumberField S.lambdaField where
  to_finiteDimensional := .of_injective (inclusion (S.lambdaField_le dvd_rfl)).toLinearMap
    (inclusion_injective (S.lambdaField_le dvd_rfl))

theorem finrank_le : finrank ℚ S.lambdaField ≤ 16 * S.conjugates.card := by
  grw [finrank_le_of_le_right (S.lambdaField_le dvd_rfl), (S.finrank_levelField_le 2).2, mul_comm]
  rfl

noncomputable def lambda : S.lambdaField := AdjoinSimple.gen ℚ _

theorem map_lambda : algebraMap _ ℂ S.lambda = modularLambda S.P := rfl

theorem map_legendreJ_lambda : algebraMap _ ℂ (legendreJ S.lambda) = jInvariant S.P := by
  rw [map_legendreJ, S.map_lambda, legendreJ_modularLambda]

theorem lambda_ne : S.lambda ≠ 0 ∧ S.lambda ≠ 1 := by
  simpa only [sub_ne_zero, ← Subtype.coe_ne_coe] using! modularLambda_ne_zero S.P

noncomputable def isogenyDegree : ℕ := (S.isogenyGenerator Q).det.natAbs

structure HasSmallIsogeny : Prop where

  isIsogeny : S.IsIsogenous Q
  le_sq : S.isogenyDegree Q ≤ p ^ 2

noncomputable def smallIsogenyCount : ℕ := Finset.card {Q | S.HasSmallIsogeny Q}

section Degree

variable {S Q} {Q' : S.conjugates}

theorem exists_eq_sq_mul_isogenyDegree {d : ℕ}
    (link : IsIsogenousInDegree d (jInvariant Q) (jInvariant S.P)) :
    S.IsIsogenous Q ∧ ∃ k, d = k ^ 2 * S.isogenyDegree Q := by
  obtain ⟨Y, hY, det_Y⟩ := link rfl rfl
  obtain ⟨k, rfl⟩ := S.generatesIsogenies Q Y hY
  exact ⟨(S.generatesIsogenies Q).isIsogeny hY, k.natAbs,
    by simpa [isogenyDegree, Int.natAbs_mul, -zsmul_eq_mul] using congrArg Int.natAbs det_Y.symm⟩

theorem le_isogenyDegree (isogeny : S.IsIsogenous Q)
    (singular : (reduce p (S.isogenyGenerator Q)).det = 0) : p ≤ S.isogenyDegree Q := by
  rw [det_reduce, ZMod.intCast_zmod_eq_zero_iff_dvd] at singular
  exact Int.natAbs_le_of_dvd_ne_zero singular isogeny.1.ne'

theorem eq_of_isIsogenousInDegree_sq {a : ℤ}
    (link : IsIsogenousInDegree (a ^ 2) (jInvariant Q) (jInvariant Q')) : Q = Q' := by
  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  obtain ⟨ρ, hρ⟩ := S.isConjugate Q'
  refine Subtype.ext (S.jInvariant_injOn Q.2 Q'.2 ?_)
  rw [← hσ, ← hρ] at link ⊢
  exact (S.isCentral.map_eq_map link).symm

theorem exists_isIsogenousInDegree {d : ℤ}
    (link : IsIsogenousInDegree d (jInvariant Q) (jInvariant Q')) :
    ∃ R : S.conjugates, IsIsogenousInDegree d (jInvariant R) (jInvariant S.P) := by
  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  obtain ⟨ρ, hρ⟩ := S.isConjugate Q'
  obtain ⟨R, hR⟩ := S.exists_conjugate (σ.trans ρ.symm)
  exact ⟨R, by simpa [← hσ, ← hρ, ← hR] using link.map ρ.symm⟩

end Degree

open Finset in

theorem smallIsogenyCount_pow_le {T : ℝ} (hT : ∀ d ≤ p ^ 2, #d.divisors ≤ T) :
    S.smallIsogenyCount ^ 8 ≤ T ^ 32 * #S.conjugates := by

  let s : Finset S.conjugates := {Q | S.IsIsogenous Q}
  let d := S.isogenyDegree
  have ne_zero (Q) (hQ : Q ∈ s) : d Q ≠ 0 := Int.natAbs_ne_zero.2 ((mem_filter_univ Q).1 hQ).1.ne'

  have link {Q Q'} (hQ : Q ∈ s) (hQ' : Q' ∈ s) :
      IsIsogenousInDegree (d Q * d Q' : ℕ) (jInvariant Q) (jInvariant Q') := by
    rw [mem_filter_univ] at hQ hQ'
    simpa [d, isogenyDegree, abs_of_pos hQ.1, abs_of_pos hQ'.1] using
      hQ.isIsogenousInDegree.trans hQ'.isIsogenousInDegree.symm
  have closed (Q) (hQ : Q ∈ s) (Q') (hQ' : Q' ∈ s) : ∃ R ∈ s, IsSquare (d Q * d Q' * d R) := by
    obtain ⟨R, hR⟩ := exists_isIsogenousInDegree (link hQ hQ')
    obtain ⟨isogeny, k, eq⟩ := exists_eq_sq_mul_isogenyDegree hR
    exact ⟨R, (mem_filter_univ R).2 isogeny, k * d R, by grind⟩
  have distinct (Q) (hQ : Q ∈ s) (Q') (hQ' : Q' ∈ s) : IsSquare (d Q * d Q') → Q = Q' :=
    fun ⟨a, ha⟩ ↦ eq_of_isIsogenousInDegree_sq (a := a) (by simpa [ha, sq] using link hQ hQ')
  calc (S.smallIsogenyCount : ℝ) ^ 8 ≤ T ^ 32 * #s :=
        card_pow_le_of_card_divisors_le (monotone_filter_right _ fun _ _ ↦ (·.isIsogeny)) ne_zero
          closed distinct fun Q hQ ↦ hT _ ((mem_filter_univ Q).1 hQ).le_sq
    _ ≤ _ := by grw [card_le_univ s, Fintype.card_coe]

noncomputable def poleModulus : ℕ :=
  (exists_jInvariant_integral_away_log_le S.map_legendreJ_lambda S.not_ker_det_le).choose

theorem poleModulus_spec : S.poleModulus ≠ 0 ∧
    (∀ O : ValuationSubring ℂ, O.valuation S.poleModulus = 1 → jInvariant S.P ∈ O) ∧
    log S.poleModulus ≤ finrank ℚ S.lambdaField / p *
    (3 * absLogHeight₁ (jInvariant S.P) + (14 * log p + 76)) :=
  (exists_jInvariant_integral_away_log_le S.map_legendreJ_lambda S.not_ker_det_le).choose_spec

noncomputable def badModulus : ℕ :=
  12 * p * S.poleModulus * ∏ Q with S.HasSmallIsogeny Q, S.isogenyDegree Q

instance : NeZero S.badModulus := ⟨by
  simpa [badModulus, S.poleModulus_spec.1, NeZero.ne p, Finset.prod_eq_zero_iff, isogenyDegree]
    using fun _ _ (hQ : S.HasSmallIsogeny _) ↦ hQ.isIsogeny.1.ne'⟩

theorem mul_dvd_badModulus : 12 * p ∣ S.badModulus := (dvd_mul_right ..).mul_right _

theorem two_dvd_badModulus : 2 ∣ S.badModulus := .trans (by omega) S.mul_dvd_badModulus

theorem dvd_badModulus : p ∣ S.badModulus := dvd_of_mul_left_dvd S.mul_dvd_badModulus

theorem HasSmallIsogeny.dvd_badModulus {S : SmallImagePoint p} {Q} (hQ : S.HasSmallIsogeny Q) :
    4 * S.isogenyDegree Q ∣ S.badModulus :=
  mul_dvd_mul ⟨3 * p * S.poleModulus, by ring⟩ (Finset.dvd_prod_of_mem _ (by simpa))

section Good

variable {O : ValuationSubring ℂ} (unit : O.valuation S.badModulus = 1)
include unit

theorem valuation_six_mul_badModulus : O.valuation (6 * S.badModulus) = 1 := by
  have six_dvd : 6 ∣ S.badModulus := .trans (by omega) S.mul_dvd_badModulus
  simpa [unit] using O.valuation.map_natCast_eq_one_of_dvd six_dvd unit

theorem valuation_twelve : O.valuation 12 = 1 :=
  O.valuation.map_natCast_eq_one_of_dvd (dvd_of_mul_right_dvd S.mul_dvd_badModulus) unit

theorem jInvariant_mem : jInvariant S.P ∈ O :=
  S.poleModulus_spec.2.1 O
    (O.valuation.map_natCast_eq_one_of_dvd ((dvd_mul_left ..).mul_right _) unit)

theorem jInvariant_conjugate_mem : jInvariant Q ∈ O := by
  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  exact hσ ▸ S.jInvariant_mem (O := O.comap σ)
    ((O.valuation_comap_eq_one_iff _).2 (by simpa))

end Good

noncomputable def referenceHeight : ℝ :=
  absLogHeight₁ (jInvariant S.P) + (1 + log p) ^ 5 + log S.badModulus

theorem referenceHeight_nonneg : 0 ≤ S.referenceHeight := by
  unfold referenceHeight
  positivity [absLogHeight₁_nonneg (jInvariant S.P)]

theorem log_badModulus_le : log S.badModulus ≤ 12 * (1 + S.smallIsogenyCount) * (1 + log p) +
    finrank ℚ S.lambdaField / p * (79 * S.referenceHeight) := by

  obtain ⟨pole_ne, -, log_pole_le⟩ := S.poleModulus_spec
  have le : S.badModulus ≤ 12 * p * S.poleModulus * (p ^ 2) ^ S.smallIsogenyCount :=
    Nat.mul_le_mul_left _ <| Finset.prod_le_pow_card _ _ _ fun Q hQ ↦
      (Finset.mem_filter.1 hQ).2.le_sq
  have log_nonneg := log_natCast_nonneg p
  have height_le : 3 * absLogHeight₁ (jInvariant S.P) + (14 * log p + 76) ≤
      79 * S.referenceHeight := by
    grw [referenceHeight, ← le_self_pow₀ (n := 5) (by linarith) (by simp)]
    linarith [absLogHeight₁_nonneg (jInvariant S.P), log_natCast_nonneg S.badModulus]
  set s := S.smallIsogenyCount
  calc log S.badModulus ≤ log (12 * p * S.poleModulus * (p ^ 2) ^ s : ℕ) :=
        log_le_log (mod_cast NeZero.pos _) (mod_cast le)
    _ = log 12 + (1 + 2 * s) * log p + log S.poleModulus := by
        simp [log_mul, pole_ne, NeZero.ne p]
        ring
    _ ≤ _ := by

        grw [log_pole_le, height_le, log_le_self (x := 12) (by norm_num)]
        nlinarith [s.cast_nonneg (α := ℝ)]

structure IsCongruentIsogeny (O : ValuationSubring ℂ) (X : MatInt) (R : ℍ) : Prop where
  isIsogeny : IsIsogeny X Q R

  isCongruent : IsCongruent O S.badModulus (1, R) (1, S.P)
  ne : modularLambda R ≠ modularLambda S.P

  exists_isGaloisMatrix : ∃ σ, IsGaloisMatrix σ Q S.P (reduce S.badModulus X)

noncomputable def congruentDifferences (d : ℕ) (O : ValuationSubring ℂ) : Set ℂ :=
  (modularLambda S.P - modularLambda ·) '' {R | ∃ Q X, S.IsCongruentIsogeny Q O X R ∧ X.det ≤ d}

inductive IsIsogenousImage (d : ℕ) : (arithmeticForms S.badModulus 0 →* ℂ) → Prop
  | intro {σ} {Q : S.conjugates} {Y B z} (hY : IsGaloisMatrix σ S.P Q Y) (hB : IsIsogeny B Q z)
    (le : B.det ≤ d) : IsIsogenousImage d (evalAt (reduce _ B * Y) z)

theorem isIsogenousImage_levelConjugate {d : ℕ} (hd : 1 ≤ d) (τ) :
    S.IsIsogenousImage d (S.levelConjugate τ) := by
  obtain ⟨σ, Q, Y, hY, conj⟩ := S.exists_isGaloisMatrix_of_embedding τ
  simpa [conj] using IsIsogenousImage.intro hY (.refl _) (by simpa)

variable {S} {O : ValuationSubring ℂ} {d : ℕ} (unit : O.valuation S.badModulus = 1)
include unit

theorem IsIsogenousImage.apply_mem {x} (image : S.IsIsogenousImage d x) (f) : x f ∈ O :=
  have ⟨_, isogeny, _⟩ := image
  f.2.apply_mem _ (isogeny.jInvariant_mem (S.jInvariant_conjugate_mem _ unit))

theorem exists_mem_congruentDifferences {x} (image : S.IsIsogenousImage d x)
    (near : ∀ f, O.valuation (x f - evalAt 1 S.P f) < 1) (ne : x ≠ evalAt 1 S.P) :
    ∃ R, modularLambda S.P - modularLambda R ∈ S.congruentDifferences d O ∧ x = evalAt 1 R := by

  obtain @⟨σ, Q, Y, B, z, hY, hB, le⟩ := image
  set A := reduce _ B * Y
  replace near : IsCongruent O S.badModulus (A, z) (1, S.P) := fun f hf ↦ near ⟨f, hf⟩
  have det_eq : A.det = 1 := (near.det_eq unit).trans det_one

  obtain ⟨g, hg⟩ := exists_coe_eq (⟨A, det_eq⟩ : SL(2, _))⁻¹
  have cancel : reduce _ g * A = 1 := by
    have cancelGroup := eq_inv_iff_mul_eq_one.1 hg
    exact congrArg (fun M : SL(2, ZMod S.badModulus) => M.1) cancelGroup
  have inverse : Y * reduce _ (g * B) = 1 := by rw [mul_eq_one_comm, map_mul, mul_assoc, cancel]
  have same : evalAt A z = evalAt 1 (g • z) := by rw [← cancel, evalAt_smul]
  have congruent : IsCongruent O S.badModulus (1, g • z) (1, S.P) := cancel ▸ near.smul g

  have lambda_ne : modularLambda (g • z) ≠ modularLambda S.P := fun eq ↦ ne <| by
    obtain ⟨γ, hγ, smul_eq⟩ : ∃ γ ∈ Γ(S.badModulus), γ • g • z = S.P :=
      congruent.exists_smul_eq_of_modularLambda_eq S.two_dvd_badModulus
        (S.valuation_six_mul_badModulus unit) (S.jInvariant_mem unit) eq
    rw [same, ← evalAt_smul γ, mem_Gamma_iff_reduce.1 hγ, one_mul, smul_eq]
  have image : S.IsCongruentIsogeny Q O (g * B) (g • z) :=
    { isIsogeny := (isIsogeny_coe_iff.2 rfl).mul hB
      isCongruent := congruent
      ne := lambda_ne
      exists_isGaloisMatrix := ⟨σ.symm, hY.symm inverse⟩ }
  exact ⟨g • z, ⟨_, ⟨Q, g * B, image, by simpa⟩, rfl⟩, same⟩

theorem dividesProd_of_sum_le {ι : Type} [Fintype ι] {x : ι → _}
    (images : ∀ i, S.IsIsogenousImage d (x i)) {i₀ : ι} (eq_iff : ∀ i, i = i₀ ↔ x i = evalAt 1 S.P)
    {c : ι → ℂ} (ne : c i₀ ≠ 0) {r}
    (sum_le : ∀ f, O.valuation (∑ i, c i * x i f) ≤ O.valuation r) :
    O.DividesProd (r / c i₀) (S.congruentDifferences d O) := by

  have base : x i₀ = evalAt 1 S.P := (eq_iff i₀).1 rfl
  let u : ℂ := 12 ^ 12
  have u_unit : O.valuation u = 1 := by rw [map_pow, S.valuation_twelve unit, one_pow]
  obtain ⟨f₀, f₀_eq⟩ : ∃ f₀ : arithmeticForms S.badModulus 0,
      ∀ τ, evalAt 1 τ f₀ = u * modularLambda τ := by
    simpa using exists_apply_eq_mul_modularLambda S.two_dvd_badModulus
  have covers (i) (ne : i ≠ i₀) (near : ∀ f, O.valuation (x i f - x i₀ f) < 1) :
      ∃ y ∈ S.congruentDifferences d O, x i₀ f₀ - x i f₀ = u * y := by
    obtain ⟨R, mem, same : x i = evalAt 1 R⟩ :=
      exists_mem_congruentDifferences unit (images i) (by rwa [← base]) (mt (eq_iff i).2 ne)
    exact ⟨_, mem, by rw [base, same, f₀_eq, f₀_eq, mul_sub]⟩
  have integral (i f) : O.valuation (x i f) ≤ 1 :=
    O.valuation_le_one ⟨_, (images i).apply_mem unit f⟩

  obtain ⟨s, subset, le : O.valuation (c i₀) * ∏ y ∈ s, O.valuation (u * y) ≤ O.valuation r⟩ :=
    O.valuation.exists_map_mul_prod_sub_le integral sum_le i₀ covers
  refine ⟨s, subset, ?_⟩
  rw [map_div₀, le_div_iff₀' (by simpa [zero_lt_iff])]
  simpa [u_unit] using le

end SmallImagePoint

end Serre
