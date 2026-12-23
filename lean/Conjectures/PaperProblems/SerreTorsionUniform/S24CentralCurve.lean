import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S27Matrix

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Galois/CentralCurve.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix

namespace Modular

variable {τ τ' : ℍ} {X : MatInt} {σ ρ : ℂ ≃+* ℂ} {m n a : ℤ} {x y y' : ℂ}

def IsIsogenousInDegree (m : ℤ) (y y' : ℂ) : Prop :=
  ∀ ⦃τ τ'⦄, jInvariant τ = y → jInvariant τ' = y' → ∃ X, IsIsogeny X τ τ' ∧ X.det = m

theorem IsIsogeny.isIsogenousInDegree (hX : IsIsogeny X τ τ') (σ : ℂ ≃+* ℂ := .refl ℂ) :
    IsIsogenousInDegree X.det (σ (jInvariant τ)) (σ (jInvariant τ')) := fun _ _ h h' => by
  obtain ⟨M, hM⟩ := exists_isGaloisMatrix h.symm 1
  obtain ⟨X', hX', det_eq, -⟩ := hM.exists_isIsogeny_map_apply_reduce_eq hX h'.symm
  exact ⟨X', hX', det_eq⟩

namespace IsIsogenousInDegree

variable (h : IsIsogenousInDegree m y y')
include h

theorem symm : IsIsogenousInDegree m y' y := fun _ _ h₁ h₂ =>
  (h h₂ h₁).elim fun _ hX => ⟨_, hX.1.adjugate, by simp [det_adjugate, hX.2]⟩

theorem trans (h' : IsIsogenousInDegree n y' x) : IsIsogenousInDegree (m * n) y x := by
  intro _ _ h₁ h₂
  obtain ⟨τ, hτ⟩ := jInvariant_surjective y'
  obtain ⟨⟨X, hX, rfl⟩, X', hX', rfl⟩ := And.intro (h h₁ hτ) (h' hτ h₂)
  exact ⟨_, hX'.mul hX, by rw [det_mul, mul_comm]⟩

theorem map (σ : ℂ ≃+* ℂ) : IsIsogenousInDegree m (σ y) (σ y') := by
  obtain ⟨⟨τ, rfl⟩, τ', rfl⟩ := And.intro (jInvariant_surjective y) (jInvariant_surjective y')
  obtain ⟨X, hX, rfl⟩ := h rfl rfl
  exact hX.isIsogenousInDegree σ

end IsIsogenousInDegree

def IsCentral (y : ℂ) : Prop := ∀ ⦃σ : ℂ ≃+* ℂ⦄ ⦃a⦄, IsIsogenousInDegree (a ^ 2) y (σ y) → σ y = y

theorem exists_dvd_iff_forall_dvd_mul {ι : Type*} [Fintype ι] (A : ι → MatInt) {a : ι → ℤ}
    (ne : ∀ i, a i ≠ 0) : ∃ G : MatInt, 0 < G.det ∧ ∀ X, G ∣ X ↔ ∀ i, ↑(a i) ∣ A i * X := by
  let L := ⨅ i, (a i : MatInt).mulVecLin.range.comap (A i).mulVecLin
  obtain ⟨G, spans⟩ := exists_range_mulVecLin_eq L
  have dvd_iff (X) : G ∣ X ↔ ∀ i, ↑(a i) ∣ A i * X := by
    simp only [dvd_def, exists_eq_mul_iff_forall_col_mem, spans, L, Submodule.mem_iInf]
    exact forall_comm

  have dvd : G ∣ ↑(∏ i, a i) := (dvd_iff _).2 fun i => by
    rw [← Int.cast_comm]
    exact (Int.cast_dvd_cast _ _ (Finset.dvd_prod_of_mem a (by simp))).mul_right _
  obtain neg | pos : G.det < 0 ∨ 0 < G.det :=
    (det_ne_zero_of_dvd_intCast (by simp [Finset.prod_eq_zero_iff, ne]) dvd).lt_or_gt
  ·
    have unit : IsUnit !![(1 : ℤ), 0; 0, -1] := by simp [isUnit_iff_isUnit_det]
    exact ⟨G * _, by simpa, fun X => unit.mul_right_dvd.trans (dvd_iff X)⟩
  · exact ⟨G, pos, dvd_iff⟩

theorem NonCM.exists_existsUnique_isIsogenousInDegree (hτ : NonCM τ) {S : Set ℂ} [Fintype S]
    (mem : jInvariant τ ∈ S) (links : ∀ i : S, ∃ a, IsIsogenousInDegree (a ^ 2) (jInvariant τ) i) :
    ∃ m, ∃! x, ∀ i : S, IsIsogenousInDegree m x i := by

  choose point j_eq using jInvariant_surjective
  choose a link using links
  choose A hA det_A using fun i => link i rfl (j_eq i)
  have a_ne (i) : a i ≠ 0 := by simpa [det_A, sq_pos_iff] using (hA i).1

  obtain ⟨G, pos, dvd_iff⟩ := exists_dvd_iff_forall_dvd_mul A a_ne
  let z := moebiusAct G.adjugate τ
  have dual : IsIsogeny G.adjugate τ z := ⟨by simpa [det_adjugate], rfl⟩
  have hG : IsIsogeny G z τ := by simpa [adjugate_adjugate'] using dual.adjugate
  refine ⟨G.det, jInvariant z, fun i => ?_, fun x other => ?_⟩
  ·
    obtain ⟨C, eq⟩ : ∃ C, A i * G = a i • C := by simpa using! (dvd_iff G).1 dvd_rfl i
    have hC : IsIsogeny C z (point i) := by
      rw [← isIsogeny_smul_iff (a_ne i), ← eq]
      exact (hA i).mul hG
    have det_C : C.det = G.det := by simpa [↓det_smul, det_A, a_ne] using congr(det $eq.symm)
    simpa [j_eq, det_C] using hC.isIsogenousInDegree
  ·

    obtain ⟨w, rfl⟩ := jInvariant_surjective x
    obtain ⟨R, hR, det_R⟩ := other ⟨_, mem⟩ rfl rfl
    obtain ⟨W, rfl⟩ : G ∣ R := (dvd_iff R).2 fun i => by
      obtain ⟨D, hD, det_D⟩ := other i rfl (j_eq i)
      obtain eq | eq : A i * R = a i • D ∨ A i * R = -(a i • D) :=
        (hτ.of_isIsogeny hR.adjugate).eq_or_eq_neg ((isIsogeny_smul_iff (a_ne i)).2 hD)
          ((hA i).mul hR) (by simp [↓det_smul, *])
      all_goals simp [eq]

    have hW : IsIsogeny W w z := by
      simpa only [← mul_assoc, adjugate_mul, smul_one_mul, isIsogeny_smul_iff pos.ne'] using
        dual.mul hR
    exact jInvariant_eq_iff.2 ⟨⟨W, by simpa [pos.ne'] using det_R⟩, isIsogeny_coe_iff.1 hW⟩

theorem NonCM.exists_isCentral (hτ : NonCM τ) (algebraic : IsAlgebraic ℚ (jInvariant τ)) :
    ∃ z B, IsIsogeny B τ z ∧ IsCentral (jInvariant z) := by

  set y := jInvariant τ
  let S := {i ∈ MulAction.orbit (ℂ ≃+* ℂ) y | ∃ a, IsIsogenousInDegree (a ^ 2) y i}
  have : Fintype S := ((algebraic.finite_orbit _).sep _).fintype
  have mem : y ∈ S := ⟨⟨1, rfl⟩, 1, (IsIsogeny.refl τ).isIsogenousInDegree⟩
  obtain ⟨m, x, centre, unique⟩ := hτ.exists_existsUnique_isIsogenousInDegree mem fun ⟨_, _, h⟩ => h
  obtain ⟨z, rfl⟩ := jInvariant_surjective x
  have near : IsIsogenousInDegree m (jInvariant z) y := centre ⟨y, mem⟩
  obtain ⟨B, hB, -⟩ := near.symm rfl rfl

  refine ⟨z, B, hB, fun σ a link => unique _ ?_⟩
  rintro ⟨_, ⟨ρ, rfl⟩, b, link'⟩
  have chain : IsIsogenousInDegree ((m * a * b) ^ 2) (σ y) (ρ y) := by

    rw [show (m * a * b) ^ 2 = m * a ^ 2 * m * b ^ 2 by ring]
    exact (((near.map σ).symm.trans link.symm).trans near).trans link'
  have back : σ.symm (ρ y) ∈ S := ⟨⟨ρ.trans σ.symm, rfl⟩, _, by simpa using chain.map σ.symm⟩
  simpa using (centre ⟨_, back⟩).map σ

theorem IsCentral.map_eq_map (central : IsCentral y)
    (link : IsIsogenousInDegree (a ^ 2) (σ y) (ρ y)) : ρ y = σ y :=
  σ.symm_apply_eq.1 (central (σ := ρ.trans σ.symm) (by simpa using link.map σ.symm))

theorem IsCentral.map_eq (central : IsCentral y) (link : IsIsogenousInDegree n x y) (hσ : σ x = x) :
    σ y = y :=
  central (a := n) (by simpa [sq, hσ] using (link.symm.trans (by simpa [hσ] using link.map σ)))

end Modular
