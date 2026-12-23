import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S57SlopeTwo
import Conjectures.PaperProblems.SerreTorsionUniform.S49Main

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Explicit.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField Module Real Matrix
open scoped Classical

namespace Serre

theorem abcBound {a : ℕ} (ha : 109 ≤ a) : AbcBound (2 ^ 2 ^ a) := by

  intro F _ _ x hx₀ hx₁
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 22 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (4096 * (0 + 1)) ^ 9 := ⟨_, rfl⟩
  set d := finrank ℚ F
  have abc : absLogHeight₁ x ≤
      3 * (logRadical x + log (rootDiscr F)) + 2 ^ c * (1 + log d) ^ 2 ^ s := by
    rw [hs, hc, show (3 : ℝ) = 2 + 1 / ((0 : ℕ) + 1) by norm_num]
    exact Abc.abc_inequality_slope_two 0 hx₀ hx₁
  have log_le : (1 + log d) ^ 2 ^ s ≤ (2 ^ (s + 1)) ^ 2 ^ s * √d := by

    have root : (1 + log d / 2 / (2 ^ s : ℕ)) ^ 2 ^ s ≤ √d := by
      grw [one_add_div_pow_le_exp (neg_le_iff_add_nonneg.2 (by positivity)), exp_half,
        exp_log (mod_cast finrank_pos)]
    have base : 1 + log d ≤ 2 ^ (s + 1) * (1 + log d / 2 / (2 ^ s : ℕ)) := by
      norm_num [hs]
      linarith
    grw [base, mul_pow, root]
  have constant_le : (2 ^ c * (2 ^ (s + 1)) ^ 2 ^ s : ℝ) ≤ 2 ^ 2 ^ a := by
    have exponent_le : c + (s + 1) * 2 ^ s ≤ 2 ^ 109 := by norm_num [hc, hs]
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (exponent_le.trans (Nat.pow_le_pow_right two_pos ha))
  grw [abc, log_le, ← mul_assoc, constant_le]

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ}

theorem hasLargeImage [W.IsElliptic] (hW : ¬W.HasComplexMultiplication) {b : ℕ} (hb : 145 ≤ b)
    (hp : p.Prime) (hlt : 2 ^ 2 ^ b * finrank ℚ F ^ 4 < p) : HasLargeImage W p := by
  have := Fact.mk hp
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, b = a + 9 := ⟨b - 9, by omega⟩
  have large : exp (2 ^ 135) ≤ 2 ^ 2 ^ a := exp_le_two_pow <| by
    rw [← pow_succ', Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have le_p : ((2 : ℝ) ^ 2 ^ a) ^ 448 * finrank ℚ F ^ 4 ≤ p := by
    grw [pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by norm_num : 448 ≤ 2 ^ 9), ← pow_mul,
      ← pow_add]
    exact_mod_cast hlt.le
  exact hasLargeImage_of_abcBound hW (abcBound (by omega)) large le_p

theorem HasLargeImage.exists_addEquiv (large : HasLargeImage W p) :
    ∃ e : (Fin 2 → ZMod p) ≃+ AddSubgroup.torsionBy W.GeometricPoint p,
      ∀ g : GL (Fin 2) (ZMod p), g.1.det = 1 ∨ ¬(p : ℤ) ∣ discr F →
        ∃ σ, ∀ v, W.galoisAction σ (e v) = e (g.1 *ᵥ v) := by
  obtain ⟨e, ⟨injective, onto⟩, contains, eq_top⟩ := large
  have range : e.range = AddSubgroup.torsionBy _ p := by
    ext P
    rw [AddSubgroup.torsionBy.nsmul_iff]
    refine ⟨?_, onto P⟩
    rintro ⟨v, rfl⟩
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero]
  refine ⟨(AddMonoidHom.ofInjective injective).trans (.addSubgroupCongr range), fun g ↦ ?_⟩
  rintro (det_eq | unramified)
  · exact contains (Units.ext det_eq)
  · exact (Subgroup.eq_top_iff' _).1 (eq_top unramified) g

theorem HasLargeImage.exists_galoisAction_eq (large : HasLargeImage W p)
    (unramified : ¬(p : ℤ) ∣ discr F) (φ : AddAut (AddSubgroup.torsionBy W.GeometricPoint p)) :
    ∃ σ, ∀ P, W.galoisAction σ P.1 = φ P := by

  obtain ⟨e, induced⟩ := large.exists_addEquiv
  let ψ := (e.trans φ).trans e.symm
  obtain ⟨g, matrix⟩ : ∃ g : GL (Fin 2) (ZMod p), ∀ v, g.1 *ᵥ v = ψ v :=
    ⟨GeneralLinearGroup.toLin.symm (.ofLinearEquiv (ψ.toLinearEquiv (ZMod.map_smul ψ))),
      fun v ↦ LinearMap.toMatrix'_mulVec _ v⟩
  obtain ⟨σ, acts⟩ := induced g (.inr unramified)
  exact ⟨σ, e.surjective.forall.2 fun v ↦ by simp [acts, matrix, ψ]⟩

end Serre
