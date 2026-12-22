import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
open Finset
namespace Jac
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
-- The dilation and norm argument follow Goldbach Proofs, SharpSingularSeriesRatios.
theorem bound {N : ZMod p} (hn : N ≠ 0) (χ ψ : DirichletCharacter ℂ p)
    (hne : χ ≠ 1 ∨ ψ ≠ 1) :
    ‖∑ x : ZMod p, star (χ x * ψ (N-x))‖^2 ≤ (p:ℝ) := by
  have h := Equiv.sum_comp (Equiv.mulLeft₀ N hn) (fun a : ZMod p => χ a * ψ (N-a))
  have e : (∑ a : ZMod p, χ a * ψ (N-a)) = (χ N * ψ N) * jacobiSum χ ψ := by
    rw [← h, jacobiSum,mul_sum]
    apply sum_congr rfl
    intro a _
    change χ (N*a) * ψ (N-N*a) = _
    rw [← mul_one_sub, map_mul, map_mul]
    ring
  have v (θ : DirichletCharacter ℂ p) : ‖θ N‖=1 :=
    θ.unit_norm_eq_one (isUnit_iff_ne_zero.mpr hn).unit
  rw [← star_sum,e,norm_star,norm_mul,norm_mul,v,v,one_mul,one_mul]
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  by_cases hc : χ = 1
  · subst χ
    rw [jacobiSum_one_nontrivial (hne.resolve_left (not_not.mpr rfl)),norm_neg,norm_one,one_pow]
    exact h1
  by_cases hd : ψ = 1
  · subst ψ
    rw [jacobiSum_comm,jacobiSum_one_nontrivial hc,norm_neg,norm_one,one_pow]
    exact h1
  by_cases he : χ * ψ = 1
  · have hi : ψ = χ⁻¹ := by rw [eq_inv_iff_mul_eq_one,mul_comm,he]
    rw [hi,jacobiSum_nontrivial_inv hc,norm_neg,χ.norm_neg_one,one_pow]
    exact h1
  have hj : star (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
    simp only [jacobiSum,star_sum,star_mul',MulChar.star_apply']
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ringChar.eq ℂ 0]
    exact hp.out.ne_zero.symm
  have eq := congrArg (fun z : ℂ => ‖z‖) (jacobiSum_mul_jacobiSum_inv hchar hc hd he)
  simp only [← hj,norm_mul,norm_star,ZMod.card,Complex.norm_natCast] at eq
  exact le_of_eq (by rw [sq,eq])

lemma ortho (x y : ZMod p) (hx : x = 0 → y ≠ 0) :
    ∑ χ : DirichletCharacter ℂ p, χ⁻¹ x * χ y =
      if x = y then (p:ℂ)-1 else 0 := by
  by_cases h : x = 0
  · have hn := hx h
    simp [h,Ne.symm hn,MulChar.map_zero]
  simp only [MulChar.inv_apply',DirichletCharacter.sum_char_inv_mul_char_eq ℂ
    (isUnit_iff_ne_zero.mpr h),Nat.totient_prime hp.out,Nat.cast_sub hp.out.one_le,Nat.cast_one]
end Jac
