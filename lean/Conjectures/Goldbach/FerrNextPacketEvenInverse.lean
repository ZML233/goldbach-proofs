import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.GCongr
open Finset
set_option maxHeartbeats 1000000 in

theorem Conjectures.Goldbach.FerrNextPacketEvenInverse : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ G : DirichletCharacter ℂ N → ℂ,
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (G χ) * G (χ*η)
    let H := fun x : (ZMod N)ˣ => ∑ χ : DirichletCharacter ℂ N, G χ * star (χ (x : ZMod N))
    let R := fun x : (ZMod N)ˣ => (star (H (-x)) * H x).re
    ∀ x : (ZMod N)ˣ,
    (∑ η ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η (-1) = 1), T η * star (η (x : ZMod N))) = (R x : ℂ)) := by
  classical
  intro N _ _ _ G T H R x
  have full (y : (ZMod N)ˣ) :
      (∑ η : DirichletCharacter ℂ N, T η * star (η (y : ZMod N))) = star (H (-y)) * H y := by
    unfold T H
    simp only [star_sum, star_mul', star_star, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft χ)]
    have hm : χ (y:ZMod N) * star (χ (y:ZMod N)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', DirichletCharacter.unit_norm_eq_one]
      norm_num
    refine sum_congr rfl fun η _ => ?_
    have hv : (Equiv.mulLeft χ) η = χ * η := rfl
    simp only [hv, Units.val_neg, ← neg_one_mul (y:ZMod N),
      map_mul, MulChar.mul_apply, star_mul']
    linear_combination -(χ (-1) * star (G χ) * G (χ * η) * star (η (y:ZMod N))) * hm
  have avg (z : ℂ) : z + star z = 2 * (z.re:ℂ) := by
    apply Complex.ext <;> simp <;> ring
  apply mul_left_cancel₀ (two_ne_zero (α:=ℂ))
  change _ = 2 * ((star (H (-x)) * H x).re:ℂ)
  have hx := full (-x)
  rw [neg_neg] at hx
  rw [← avg, star_mul, star_star, ← full, ← hx]
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun η _ => ?_
  have hv : η (-1) * η (-1) = 1 := by rw [← map_mul]; simp
  rw [Units.val_neg, ← neg_one_mul (x:ZMod N), map_mul, star_mul']
  rcases mul_self_eq_one_iff.mp hv with h|h <;> norm_num [h] <;> ring
