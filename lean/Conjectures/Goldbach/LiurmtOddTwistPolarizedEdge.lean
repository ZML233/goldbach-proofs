import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

import Mathlib.Algebra.Star.BigOperators

/- Finite odd projection without any hypothesis on the input weights.
   Author 郎海成. -/
noncomputable section
namespace Twist168
open Finset DirichletCharacter
open scoped Classical
variable {N : ℕ} [NeZero N]
def O (N : ℕ) [NeZero N] := (univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
def F (u : (ZMod N)ˣ → ℂ) (χ : DirichletCharacter ℂ N) :=
    ∑ a : (ZMod N)ˣ, u a * χ (a:ZMod N)

theorem delta (a b : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) =
      if a=b then (N.totient:ℂ) else 0 := by
  have h (χ : DirichletCharacter ℂ N) : star (χ (a:ZMod N)) = χ ((a:ZMod N)⁻¹) := by
    rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
  simp_rw [h]
  rw [sum_char_inv_mul_char_eq ℂ a.isUnit]
  simp only [Units.val_inj]

theorem full (u v : (ZMod N)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ N, star (F u χ) * F v χ) =
    N.totient * ∑ a : (ZMod N)ˣ, star (u a) * v a := by
  unfold F
  simp only [star_sum,star_mul,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ b : (ZMod N)ˣ, (star (u a) * v b) *
        (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N))*χ (b:ZMod N)) := by
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      ring
    _ = _ := by
      simp only [delta, mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
      ring

theorem negF (v : (ZMod N)ˣ → ℂ) (χ : DirichletCharacter ℂ N) :
    F (fun a => v (-a)) χ = χ (-1) * F v χ := by
  unfold F
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N)ˣ) (fun a : (ZMod N)ˣ => v (-a) * χ (a:ZMod N)), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change v (- -a) * χ ((↑(-a)):ZMod N) = _
  rw [neg_neg,Units.val_neg,← neg_one_mul,map_mul]
  ring

theorem odd (u v : (ZMod N)ˣ → ℂ) :
    2 * (∑ χ ∈ O N, star (F u χ) * F v χ) =
    N.totient * ∑ a : (ZMod N)ˣ, (star (u a) - star (u (-a))) * v a := by
  have e : (2:ℂ) * (∑ χ ∈ O N, star (F u χ) * F v χ) =
      (∑ χ : DirichletCharacter ℂ N, star (F u χ) * F v χ) -
      (∑ χ : DirichletCharacter ℂ N, star (F (fun a => u (-a)) χ) * F v χ) := by
    rw [O,sum_filter,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun χ _ => ?_
    rw [negF,star_mul]
    rcases χ.even_or_odd with h|h
    · change χ (-1) = 1 at h
      simp [h,show (1:ℂ) ≠ -1 by norm_num]
    · change χ (-1) = -1 at h
      simp only [h,ite_true,star_neg,star_one]
      ring
  rw [e,full,full,←mul_sub,←sum_sub_distrib]
  simp only [sub_mul]

theorem twist (u v : (ZMod N)ˣ → ℂ) (η : DirichletCharacter ℂ N) :
    2 * (∑ χ ∈ O N, star (F u χ) * F v (χ*η)) =
    N.totient * ∑ a : (ZMod N)ˣ, (star (u a) - star (u (-a))) * v a * η (a:ZMod N) := by
  have eq (χ : DirichletCharacter ℂ N) :
      F v (χ*η) = F (fun a => v a * η (a:ZMod N)) χ := by
    refine sum_congr rfl fun a _ => ?_
    rw [MulChar.mul_apply]
    ring
  simp_rw [eq]
  rw [odd]
  simp only [mul_assoc]

end Twist168
end

theorem Conjectures.Goldbach.LiurmtOddTwistPolarizedEdge : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let L := fun a : (ZMod N)ˣ => ArithmeticFunction.vonMangoldt (a : ZMod N).val
    let d := (N.totient : ℂ)
    ∀ U V : (ZMod N)ˣ → ℂ,
    let B := fun (W : (ZMod N)ˣ → ℂ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, W a * (L a : ℂ) * χ (a : ZMod N)
    ∀ η : DirichletCharacter ℂ N, η (-1) = 1 →
    2 * (∑ χ ∈ O, star (B U χ) * B V (χ*η)) = d * ∑ a : (ZMod N)ˣ,
      (star (U a) * (L a : ℂ) - star (U (-a)) * (L (-a) : ℂ)) * V a * (L a : ℂ) * η (a : ZMod N)) := by
  classical
  intro N inst n even O L d U V B η hη
  have h := Twist168.twist (fun a => U a * (L a : ℂ)) (fun a => V a * (L a : ℂ)) η
  have sc (a : (ZMod N)ˣ) : star (U a * (L a:ℂ)) = star (U a) * (L a:ℂ) := by
    rw [star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm]
  simp only [sc,mul_assoc] at h
  simpa only [B,mul_assoc,Twist168.F,Twist168.O, O, d] using h
