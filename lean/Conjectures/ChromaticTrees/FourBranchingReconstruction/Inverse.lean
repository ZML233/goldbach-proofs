import Conjectures.ChromaticTrees.FourBranchingReconstruction.Fringe
import Mathlib.RingTheory.Algebraic.Basic

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial nonZeroDivisors

local instance (priority := high) scalarOnF : Algebra ℚ F :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

private def mirrorPoly : ℚ[X] →+* F := (aeval (R:=ℚ) u0⁻¹).toRingHom

set_option maxHeartbeats 650000 in
private theorem well : ℚ[X]⁰ ≤ F⁰.comap mirrorPoly := by
  have h : Transcendental ℚ u0⁻¹ := by
    have w : Transcendental ℚ u0 := by
      change Transcendental ℚ (RatFunc.X : F)
      exact RatFunc.transcendental_X (K:=ℚ)
    exact fun y => w (IsAlgebraic.inv_iff.mp y)
  have f : Function.Injective mirrorPoly := transcendental_iff_injective.mp h
  intro z hz
  change mirrorPoly z ∈ F⁰
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact fun e => mem_nonZeroDivisors_iff_ne_zero.mp hz (f (e.trans (map_zero _).symm))

def mirror : F →+* F := RatFunc.liftRingHom mirrorPoly well

lemma mirror_u : mirror u0 = u0⁻¹ := by
  change mirror RatFunc.X = _
  rw [mirror,RatFunc.liftRingHom_X]
  exact aeval_X _

lemma mirror_factor (g : ℕ) :
    mirror (1-u0^g) = (-1)*(u0^g)⁻¹*(1-u0^g) := by
  rw [map_sub,map_one,map_pow,mirror_u,inv_pow]
  have nz := pow_ne_zero g u0_ne
  field_simp
  ring

lemma mirror_decay (L : Multiset ℕ) :
    mirror (decay u0 L) = (-1)^L.card * (u0^L.sum)⁻¹ * decay u0 L := by
  induction L using Multiset.induction_on with
  | empty => simp [decay]
  | cons i L ih =>
    have q : decay u0 (i ::ₘ L) = (1-u0^i)*decay u0 L := by simp [decay]
    rw [q,map_mul,mirror_factor,ih,Multiset.card_cons,Multiset.sum_cons,
      pow_succ,pow_add u0,mul_inv]
    ring

lemma mirror_fringe (g : ℕ) (L : Multiset ℕ) :
    mirror (fringe g L) = -((-1)^L.card) * u0^L.sum * (u0^g * fringe g L) := by
  rw [fringe,map_mul,map_inv₀,map_pow,mirror_u,inv_pow,inv_inv,map_div₀,mirror_factor,mirror_decay]
  have e : (-(1:F))⁻¹ = -1 := by simp
  simp only [div_eq_mul_inv,mul_inv,inv_inv,← inv_pow,e]
  ring

theorem reflected {A D M N : Multiset ℕ} {g h s r δ : ℕ}
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (l : D.sum=A.sum+δ)
    (fe : fringe g A + fringe h D = fringe s M + fringe r N) :
    u0^g * fringe g A + u0^(δ+h) * fringe h D =
      u0^s * fringe s M + u0^(δ+r) * fringe r N := by
  have z := congrArg mirror fe
  simp only [map_add,mirror_fringe,← ad,← mn,← am,← i,← j,l,pow_add] at z
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr
    (pow_ne_zero A.card (neg_ne_zero.mpr (one_ne_zero : (1:F)≠0))))
    (pow_ne_zero A.sum u0_ne))
  rw [pow_add,pow_add]
  linear_combination z

end FourHub
