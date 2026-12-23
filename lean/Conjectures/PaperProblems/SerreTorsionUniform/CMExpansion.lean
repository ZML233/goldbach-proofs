import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.S26Kronecker

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

open UpperHalfPlane Modular LaurentSeries Matrix
open Function.Periodic (qParam)
open scoped MatrixGroups
noncomputable section
namespace CMJ

variable {p : ℕ} [hp : Fact p.Prime] {X : MatInt}

def Branch (p : ℕ) [NeZero p] (φ : ℂ⸨X⸩) : Prop :=
  φ = substXPow p (jFunction p).series ∨
    ∃ ξ : ℂˣ, ξ ^ p = 1 ∧ φ = rescale ξ (jFunction 1).series

theorem large_expansion (p : ℕ) [NeZero p] :
    HasQExpansion p (fun z => jInvariant (moebiusAct !![(p : ℤ),0;0,1] z))
      (substXPow p (jFunction p).series) := by
  intro z
  have hv : qParam p (moebiusAct !![(p : ℤ),0;0,1] z) = qParam p z ^ p := by
    simpa using qParam_moebiusAct_upperTriangular (N := p) (M := p) (d := 1) (e := 1)
      (NeZero.pos p) (by simp) 0 z
  rw [hasSum_substXPow_iff]
  simpa only [hv, coe_jFunction] using (jFunction p).hasQExpansion (moebiusAct !![(p : ℤ),0;0,1] z)

theorem small_expansion (p : ℕ) [NeZero p] (b : ℤ) :
    ∃ ξ : ℂˣ, ξ ^ p = 1 ∧
      HasQExpansion p (fun z => jInvariant (moebiusAct !![1,b;0,(p : ℤ)] z))
        (rescale ξ (jFunction 1).series) := by
  let ξ := (ZMod.stdAddChar.val_isUnit (b : ZMod p)).unit
  refine ⟨ξ, ?_, ?_⟩
  · apply Units.ext
    simp [ξ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  · intro z
    have hv : qParam 1 (moebiusAct !![1,b;0,(p : ℤ)] z) = (ξ : ℂ) * qParam p z := by
      simpa [ξ] using qParam_moebiusAct_upperTriangular (N := 1) (M := p) (d := p) (e := 1)
        (a := 1) one_pos (by simp) b z
    simpa [hv, mul_zpow, mul_assoc, mul_left_comm] using
      (jFunction 1).hasQExpansion (moebiusAct !![1,b;0,(p : ℤ)] z)

theorem branch_of_rep {f : QSeriesFunction p} (hX : X ∈ heckeReps p)
    (h : ∀ z : ℍ, f z = jInvariant (moebiusAct X z)) : Branch p f.series := by
  obtain ⟨a,b,d,ha,hb,eq,rfl⟩ := mem_heckeReps.mp hX
  have hfun := funext h
  rcases hp.out.eq_one_or_self_of_dvd a (dvd_of_mul_right_eq d eq) with rfl|ea
  · rw [one_mul] at eq
    subst d
    obtain ⟨ξ,hξ,hex⟩ := small_expansion p b
    refine .inr ⟨ξ,hξ,f.hasQExpansion.unique ?_⟩
    rw [hfun]
    simpa using hex
  · subst a
    have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hp.out.pos (by simpa using eq)
    have hb' : b = 0 := by omega
    subst d b
    apply Or.inl
    apply f.hasQExpansion.unique
    rw [hfun]
    simpa using large_expansion p

theorem branch_of_det {f : QSeriesFunction p} (hX : X.det = p)
    (h : ∀ z : ℍ, f z = jInvariant (moebiusAct X z)) : Branch p f.series := by
  obtain ⟨Y,hY,g,rfl⟩ := exists_eq_mul_heckeReps hp.out.pos hX
  apply branch_of_rep hY
  intro z
  rw [h,moebiusAct_coe_mul g (det_pos_of_mem_heckeReps hY),jInvariant_smul]

theorem exists_neighbor (hX : X.det = p) :
    ∃ f ∈ forms p SL(2, ZMod p) 0, (∀ z, f 1 z = jInvariant (moebiusAct X z)) ∧
      (∀ (O : ValuationSubring ℂ) i, (f i).series ∈ coeffSubring O.toSubring) ∧
      ∀ i, Branch p (f i).series := by
  obtain ⟨F,hF,ev⟩ := exists_apply_eq_moebiusAct jFunction_mem_arithmeticForms hX dvd_rfl
  have val (z : ℍ) : F 1 z = jInvariant (moebiusAct X z) := by rw [ev, coe_jFunction]
  refine ⟨fun i => F i.1, mem_forms_zero.mpr ?_, val,
    fun O i => hF.mem_coeffSubring_valuationSubring O _, ?_⟩
  · exact fun g i z => hF.apply_smul i.1 g z
  · intro i
    obtain ⟨g,rfl⟩ := exists_coe_eq i
    have hinv : ((g⁻¹ : SL(2, ℤ)).1).det = 1 := (g⁻¹).2
    refine branch_of_det (X := X * (g⁻¹ : SL(2,ℤ)).1) (by rw [det_mul, hinv, mul_one, hX]) ?_
    intro z
    have E := hF.apply_smul 1 g (g⁻¹ • z)
    rw [mul_one, smul_inv_smul, val] at E
    rw [moebiusAct_mul _ (by rw [hinv]; decide), moebiusAct_coe]
    exact E

theorem series_level (p : ℕ) [NeZero p] :
    (jFunction p).series = substXPow p (jFunction 1).series := by
  apply (jFunction p).hasQExpansion.unique
  exact (hasQExpansion_substXPow_iff (one_mul p)).mpr
    (by simpa using (jFunction 1).hasQExpansion)

end CMJ
