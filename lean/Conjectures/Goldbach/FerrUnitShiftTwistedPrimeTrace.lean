import Mathlib
open Finset
open scoped Classical
namespace TwistPair
variable {N : ℕ} [NeZero N]

lemma delta (a b : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ (b : ZMod N)) * χ (a : ZMod N)) =
      if b = -a then (N.totient : ℂ) else 0 := by
  have he (χ : DirichletCharacter ℂ N) :
      χ (-1) * star (χ (b : ZMod N)) * χ (a : ZMod N) =
      χ (b : ZMod N)⁻¹ * χ ((-a : (ZMod N)ˣ) : ZMod N) := by
    rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply,
      Ring.inverse_unit,ZMod.inv_coe_unit,Units.val_neg,← neg_one_mul (a:ZMod N),map_mul]
    ring
  simp_rw [he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit]
  simp only [Units.ext_iff]

lemma trace (f : (ZMod N)ˣ → ℂ) (η : DirichletCharacter ℂ N) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (∑ a, f a * χ (a : ZMod N)) *
      (∑ a, f a * (χ * η) (a : ZMod N))) =
      (N.totient : ℂ) * ∑ a, f a * star (f (-a)) * η (a : ZMod N) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [star_sum,star_mul, mul_sum, sum_mul]
  rw [sum_comm]
  have he (b : (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
      χ (-1) * (star (χ (b:ZMod N)) * star (f b)) * (f a * (χ * η) (a:ZMod N)) =
      (f a * star (f b) * η (a : ZMod N)) * (χ (-1) * star (χ (b:ZMod N)) * χ (a:ZMod N)) := by
    rw [MulChar.mul_apply]
    ring
  simp_rw [he, ← mul_sum,delta, mul_ite,mul_zero]
  rw [sum_ite_eq',if_pos (mem_univ _),mul_comm]

end TwistPair


theorem Conjectures.Goldbach.FerrUnitShiftTwistedPrimeTrace : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      let f := fun a : (ZMod N)ˣ => if Nat.Prime (a : ZMod N).val then (1 : ℂ) else 0
      let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, f a * χ (a : ZMod N)
      let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
      ∀ η : DirichletCharacter ℂ N, T η = (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, f a * f (-a) * η (a : ZMod N)) := by
  intro N _ _ _
  dsimp only
  intro η
  simpa only [apply_ite star, star_one,star_zero] using TwistPair.trace
    (fun a : (ZMod N)ˣ => if Nat.Prime (a : ZMod N).val then (1:ℂ) else 0) η
