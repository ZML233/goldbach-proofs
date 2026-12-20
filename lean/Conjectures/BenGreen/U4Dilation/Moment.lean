import Conjectures.BenGreen.U4Dilation.Rank
import Conjectures.BenGreen.U4Quadratic

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] 
open PFRLogM.Inverse

def wave (f : V p n → ℂ) (m y : V p n) := f (m+y) * conj (f (m-y))

lemma wigner_ft (f : V p n → ℂ) (m ξ : V p n) :
    wigner f m ξ = ft (wave f m) ((2:ZMod p) • ξ) := by
  let g (x : V p n) := f (2 • m - x) * star (f x) * eChar p (2 * dotV ξ (x-m))
  have he : wigner f m ξ = 𝔼 x, g x := by
    rw [Fintype.expect_eq_sum_div_card, cardV, Nat.cast_pow, div_eq_inv_mul]
    rfl
  rw [he, ft]
  symm
  apply Fintype.expect_equiv (Equiv.subLeft m)
  intro y
  change wave f m y * ZMod.stdAddChar (-dotV ((2:ZMod p) • ξ) y) = g (m-y)
  unfold wave g
  rw [Complex.star_def, show 2 • m - (m-y) = m+y by abel,
    eChar_std, dotV_smul_left, dotV_sub_right, dotV_sub_right]
  ring_nf

private def convolutionSq (d : V p n → ℂ) (z : V p n) := 𝔼 x, d x * d (z-x)

private lemma conv_ft (d : V p n → ℂ) (ξ : V p n) :
    ft (convolutionSq d) ξ = (ft d ξ)^2 := by
  simp only [ft, convolutionSq, expect_mul]
  rw [expect_comm, sq, expect_mul]
  apply avg_eq
  intro x
  rw [mul_expect]
  symm
  apply Fintype.expect_equiv (Equiv.addRight x)
  intro y
  change d x * χ ξ x * (d y * χ ξ y) = d x * d (y+x-x) * χ ξ (y+x)
  rw [add_sub_cancel_right, chi_add']
  ring

private lemma deriv_wave (f : V p n → ℂ) (m h : V p n) :
    (𝔼 y, deriv (wave f m) h y) = convolutionSq (deriv f h) ((2:ZMod p) • m - h) := by
  unfold convolutionSq
  apply Fintype.expect_equiv (Equiv.addLeft m)
  intro y
  change deriv (wave f m) h y = deriv f h (m+y) * deriv f h ((2:ZMod p) • m - h - (m+y))
  rw [two_smul, show m+m-h-(m+y) = m-(y+h) by abel]
  simp only [PFRLogM.Inverse.deriv, wave, map_mul, starRingEnd_self_apply, add_assoc, sub_add_eq_sub_sub,
    sub_add_cancel]
  ring

private lemma wave_fourth (hp : 5 ≤ p) (f : V p n → ℂ) (m : V p n) :
    ∑ ξ, (‖wigner f m ξ‖^2)^2 = 𝔼 h, ‖𝔼 y, deriv (wave f m) h y‖^2 := by
  rw [← fourth]
  exact Fintype.sum_equiv (Equiv.smulRight (Reflection.two_ne hp)) _ _ fun ξ =>
    by rw [wigner_ft]; rfl

theorem moment (hp : 5 ≤ p) (f : V p n → ℂ) :
    u3Avg f = 𝔼 m, ∑ ξ, (‖wigner f m ξ‖^2)^2 := by
  have he : u3Avg f = cube f := by
    have h := unpack f
    rw [← cube_eq, Complex.conj_ofReal] at h
    exact congrArg Complex.re h
  simp_rw [he, wave_fourth hp f, deriv_wave]
  rw [expect_comm, cube]
  refine expect_congr rfl fun h _ => ?_
  rw [← fourth]
  let d := deriv f h
  have ht : ∑ ξ, (‖ft d ξ‖^2)^2 = 𝔼 z, ‖convolutionSq d z‖^2 := by
    rw [← parseval]
    simp only [conv_ft, norm_pow]
  rw [ht]
  symm
  exact Fintype.expect_equiv ((Equiv.smulRight (Reflection.two_ne hp)).trans
    (Equiv.subRight h)) _ _ fun _ => rfl

end
end GreenDilation
