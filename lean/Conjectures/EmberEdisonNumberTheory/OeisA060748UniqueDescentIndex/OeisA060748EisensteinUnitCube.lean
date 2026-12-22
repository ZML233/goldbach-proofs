import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748CubeSupport

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

private theorem eisensteinUnit_cube {ω : K} (hω : IsPrimitiveRoot ω 3) (u : (𝓞 K)ˣ) :
    (u : 𝓞 K) ^ 3 = 1 ∨ (u : 𝓞 K) ^ 3 = -1 := by
  have hω₃ := hω.toInteger_cube_eq_one
  have hω₆ : (hω.toInteger ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, hω₃, one_pow]
  have hu := IsCyclotomicExtension.Rat.Three.Units.mem hω u
  fin_cases hu <;>
    simp [hω₃, hω₆, (by decide : Odd (3 : ℕ)).neg_pow]

theorem eisenstein_unit_exponent_eq_of_cube {ω : K} (hω : IsPrimitiveRoot ω 3)
    (i j : Fin 3) (t : K)
    (h : algebraMap (𝓞 K) K (hω.toInteger ^ i.val) =
      algebraMap (𝓞 K) K (hω.toInteger ^ j.val) * t ^ 3) : i = j := by
  let f := algebraMap (𝓞 K) K
  let η := (hω.toInteger_isPrimitiveRoot.isUnit (by decide)).unit
  let v := η ^ i.val * (η ^ j.val)⁻¹
  have hfactor : η ^ j.val * v = η ^ i.val := by
    change η ^ j.val * (η ^ i.val * (η ^ j.val)⁻¹) = η ^ i.val
    rw [mul_left_comm, mul_inv_cancel, mul_one]
  have hfactorVal : hω.toInteger ^ j.val * (v : 𝓞 K) = hω.toInteger ^ i.val := by
    exact congrArg (fun u : (𝓞 K)ˣ => (u : 𝓞 K)) hfactor
  have hfactor' : f (hω.toInteger ^ j.val) * f (v : 𝓞 K) = f (hω.toInteger ^ i.val) := by
    rw [← map_mul, hfactorVal]
  have hj : f (hω.toInteger ^ j.val) ≠ 0 := by
    have hj' : hω.toInteger ^ j.val ≠ 0 := Units.ne_zero (η ^ j.val)
    simpa only [map_zero] using (IsFractionRing.injective (𝓞 K) K).ne hj'
  have hcube : t ^ 3 = f (v : 𝓞 K) :=
    mul_left_cancel₀ hj (h.symm.trans hfactor'.symm)
  have hint : IsIntegral (𝓞 K) (t ^ 3) :=
    IsIntegrallyClosed.isIntegral_iff.mpr ⟨v, hcube.symm⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < (3 : ℕ)) hint
  have ha₃ : a ^ 3 = (v : 𝓞 K) := by
    apply IsFractionRing.injective (𝓞 K) K
    change f (a ^ 3) = f (v : 𝓞 K)
    rw [map_pow, ha, hcube]
  have hunit : IsUnit a := (isUnit_pow_iff (by decide : (3 : ℕ) ≠ 0)).1 (by rw [ha₃]; exact v.isUnit)
  have hc : hω.toInteger ^ j.val * a ^ 3 = hω.toInteger ^ i.val := by
    rw [ha₃, hfactorVal]
  have hsign : a ^ 3 = 1 ∨ a ^ 3 = -1 := eisensteinUnit_cube hω hunit.unit
  rcases hsign with h₁ | hneg
  · apply Fin.ext
    exact hω.toInteger_isPrimitiveRoot.pow_inj i.isLt j.isLt
      (by simpa only [h₁, mul_one] using hc.symm)
  · have hpow (k : ℕ) : (hω.toInteger ^ k) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm k 3, pow_mul, hω.toInteger_cube_eq_one, one_pow]
    have hbad := congrArg (fun x : 𝓞 K => x ^ 3) hc
    simp only [hneg, mul_pow, hpow] at hbad
    norm_num at hbad

end OEIS.A060748
