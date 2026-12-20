import Conjectures.MathEncyclopedia.TransGammaReciprocal.Primitive

-- SPDX-License-Identifier: Apache-2.0
/-!
# A common number field

Assuming algebraicity, include the Gamma value, a primitive root of unity,
the two equal coordinates of our basepoint, i and the sine in Euler reflection.
-/

noncomputable section
namespace GammaReciprocal
open Complex IntermediateField

def sine (n : ℕ) : ℂ := sin (Real.pi * (1 / (n:ℂ)))

private theorem alg_sine (n : ℕ) : IsAlgebraic ℚ (sine n) := by
  have h := isAlgebraic_sin_rat_mul_pi (1 / (n:ℚ))
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, mul_comm] at h
  exact IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int h

theorem common_field {n : ℕ} (hn : 0 < n) (hg : IsAlgebraic ℚ (Real.Gamma (1 / (n:ℝ)))) :
    ∃ (K : IntermediateField ℚ ℂ) (ζ : ℂ), NumberField K ∧ IsPrimitiveRoot ζ n ∧
      ζ ∈ K ∧ I ∈ K ∧ root n (1/2) ∈ K ∧ sine n ∈ K ∧ Gamma (1 / (n:ℂ)) ∈ K := by
  have hG : IsAlgebraic ℚ (Gamma (1 / (n:ℂ))) := by
    have h : IsAlgebraic ℚ (↑(Real.Gamma (1 / (n:ℝ))) : ℂ) :=
      hg.algHom ofRealHom.toRatAlgHom
    rwa [← Gamma_ofReal, ofReal_div, ofReal_one, ofReal_natCast] at h
  let ζ := exp (2 * Real.pi * I / n)
  have hp : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n hn.ne'
  have hz : IsAlgebraic ℚ ζ :=
    IsAlgebraic.of_pow hn (by rw [hp.pow_eq_one]; exact isAlgebraic_one)
  have hi : IsAlgebraic ℚ I :=
    IsAlgebraic.of_pow (n := 2) (by decide) (by rw [I_sq]; exact isAlgebraic_one.neg)
  have hr : IsAlgebraic ℚ (root n (1/2)) := by
    apply IsAlgebraic.of_pow hn
    rw [root_pow hn]
    rw [one_div]
    have ht : IsAlgebraic ℚ (2 : ℂ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
    exact ht.inv
  let S : Set ℂ := {ζ, I, root n (1/2), sine n, Gamma (1 / (n:ℂ))}
  let K := IntermediateField.adjoin ℚ S
  have hf : S.Finite := by simp [S]
  have : Finite S := hf
  have hd : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z h
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact hz.isIntegral
    · exact hi.isIntegral
    · exact hr.isIntegral
    · exact (alg_sine n).isIntegral
    · exact hG.isIntegral
  refine ⟨K, ζ, NumberField.of_module_finite ℚ K, hp, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply IntermediateField.subset_adjoin ℚ S; simp [S]

end GammaReciprocal
