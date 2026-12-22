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

noncomputable section
namespace Twist168
open Finset
variable {N : ℕ} [NeZero N]

theorem reflected (L : (ZMod N)ˣ → ℝ) (η : DirichletCharacter ℂ N) :
    (N.totient : ℂ) * (∑ a : (ZMod N)ˣ, (L a : ℂ)^2 * η (a : ZMod N)) -
      2 * (∑ χ ∈ O N, star (F (fun a => (L a:ℂ)) χ) * F (fun a => (L a:ℂ)) (χ*η)) =
    N.totient * ∑ a : (ZMod N)ˣ, (L a : ℂ) * L (-a) * η (a : ZMod N) := by
  rw [twist, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring
end Twist168
end

theorem Conjectures.Goldbach.LiurmtOddTwistPhaseSector : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let L := fun a : (ZMod N)ˣ => ArithmeticFunction.vonMangoldt (a : ZMod N).val
    let d := (N.totient : ℂ)
    let A := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ) * χ (a : ZMod N)
    let C := fun η : DirichletCharacter ℂ N => ∑ χ ∈ O, star (A χ) * A (χ * η)
    let D := fun η : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ)^2 * η (a : ZMod N)
    ∀ η : DirichletCharacter ℂ N, η (-1) = 1 →
    η * η = 1 →
    let B := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => η (a : ZMod N) = -1)
    d * (D 1 - D η) - 2 * (C 1 - C η) = 2 * d * ∑ a ∈ B, (L a : ℂ) * (L (-a) : ℂ)) := by
  classical
  intro N inst hn he O L d A C D η hη hsq B
  have r (χ : DirichletCharacter ℂ N) : d * D χ - 2 * C χ =
      d * ∑ a : (ZMod N)ˣ, (L a:ℂ) * L (-a) * χ (a:ZMod N) :=
    Twist168.reflected L χ
  have e (a : (ZMod N)ˣ) : η (a:ZMod N) = 1 ∨ η (a:ZMod N) = -1 := by
    have f : (η * η) (a:ZMod N) = 1 := by rw [hsq, MulChar.one_apply_coe]
    rw [MulChar.mul_apply,←sq] at f
    exact sq_eq_one_iff.mp f
  rw [show d * (D 1 - D η) - 2 * (C 1 - C η) =
      d * D 1 - 2*C 1 - (d*D η - 2*C η) by ring,r,r,←mul_sub,← Finset.sum_sub_distrib,
      show 2*d=d*2 by ring,mul_assoc d 2 (∑ a ∈ B, (L a : ℂ) * (L (-a) : ℂ))]
  congr 1
  dsimp only [B]
  rw [Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MulChar.one_apply_coe]
  rcases e a with h | h
  · rw [h, if_neg (show (1:ℂ) ≠ -1 by norm_num)]
    ring
  · rw [h,if_pos rfl]
    ring
