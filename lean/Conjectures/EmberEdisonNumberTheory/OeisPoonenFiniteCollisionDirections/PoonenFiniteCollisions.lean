import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/bombieri_lang_consequences.md
-/

namespace PolynomialMapsFromAlpoge

open MvPolynomial

theorem exists_cube_translate_avoiding (S : Finset ℚ) :
    ∃ b : ℚ, ∀ x : ℚ, x ^ 3 + b ∉ S := by
  obtain ⟨p, hpS, hp⟩ := Nat.exists_infinite_primes ((S.sup Rat.den).succ)
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hinv : padicValRat p ((p : ℚ)⁻¹) = -1 := by
    rw [padicValRat.inv, padicValRat.self hp.one_lt]
  refine ⟨(p : ℚ)⁻¹, fun x hx => ?_⟩
  let a : ℚ := x ^ 3 + (p : ℚ)⁻¹
  change a ∈ S at hx
  have hden : a.den < p := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup hx)) hpS
  have ha_val : 0 ≤ padicValRat p a := by
    rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt a.den_pos hden),
      Int.ofNat_zero, sub_zero]
    exact Int.natCast_nonneg _
  have hx_eq : x ^ 3 = -(p : ℚ)⁻¹ + a := by dsimp [a]; ring
  by_cases ha : a = 0
  · have hx_val := congrArg (padicValRat p) hx_eq
    rw [ha, add_zero, padicValRat.neg, hinv, padicValRat.pow] at hx_val
    norm_num at hx_val
    omega
  · have hsum : -(p : ℚ)⁻¹ + a ≠ 0 := by
      intro h
      have ha' : a = (p : ℚ)⁻¹ := by linear_combination h
      rw [ha', hinv] at ha_val
      omega
    have hlt : padicValRat p (-(p : ℚ)⁻¹) < padicValRat p a := by
      rw [padicValRat.neg, hinv]
      omega
    have hx_val := congrArg (padicValRat p) hx_eq
    rw [padicValRat.pow, padicValRat.add_eq_of_lt hsum (neg_ne_zero.mpr (inv_ne_zero hp0)) ha hlt,
      padicValRat.neg, hinv] at hx_val
    norm_num at hx_val
    omega

theorem exists_injective_polynomial_of_finite_collisions (G : MvPolynomial (Fin 2) ℚ)
    (hfinite : {xy : (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      xy.1 ≠ xy.2 ∧ G.eval xy.1 = G.eval xy.2}.Finite) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ => f.eval x := by
  classical
  let S := hfinite.toFinset.image fun xy => xy.1 0
  obtain ⟨b, hav⟩ := exists_cube_translate_avoiding S
  let g (i : Fin 2) : MvPolynomial (Fin 2) ℚ := X i ^ 3 + C b
  let lift (x : Fin 2 → ℚ) (i : Fin 2) : ℚ := x i ^ 3 + b
  have hinj : Function.Injective lift := by
    intro x y h
    funext i
    apply (show Odd (3 : ℕ) by decide).pow_injective
    exact add_right_cancel (congrFun h i)
  have heval (x : Fin 2 → ℚ) : (bind₁ g G).eval x = G.eval (lift x) := by
    simp only [← aeval_eq_eval, aeval_bind₁, g, lift, map_add, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_self_apply]
  refine ⟨bind₁ g G, ?_⟩
  intro x y hxy
  apply hinj
  by_contra hne
  apply hav (x 0)
  exact Finset.mem_image.mpr ⟨(lift x, lift y),
    hfinite.mem_toFinset.mpr ⟨hne, by simpa only [heval] using hxy⟩, rfl⟩

end PolynomialMapsFromAlpoge
