import Conjectures.Goldbach.FctBalanced.OddJet

/-
SPDX-License-Identifier: Apache-2.0
Two implicit derivative formulas on the normalized Gaussian cover.
One uses the square coordinate, the other uses the cube coordinate.
-/
noncomputable section
namespace SquareProfile.Odd
open OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime] {r S W : PadicAlgCl p}
    {u z h f d b l t : ℝ}

lemma six (h3 : VExact p (3 : PadicAlgCl p) z) :
    VBound p ((6:ℕ) : PadicAlgCl p) z := by
  have he := (numer (p:=p) 2).mul h3.bound
  norm_num at he ⊢
  exact he

lemma twelve (h3 : VExact p (3 : PadicAlgCl p) z) :
    VBound p ((12:ℕ) : PadicAlgCl p) z := by
  have he := (numer (p:=p) 4).mul h3.bound
  norm_num at he ⊢
  exact he

lemma sixteen (h2 : VExact p (2 : PadicAlgCl p) 0) :
    VExact p (16 : PadicAlgCl p) 0 := by
  convert h2.pow 4 using 1 <;> norm_num

lemma x_derivative (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z)
    (hr : VBound p r u) (hu : 0 ≤ u) (he : u ≤ 2/3*z)
    (hD : VExact p (D r) h) (hQ : VExact p (Q r) b)
    (hS : JExact S f d) (hX : P r = S*D r^6)
    (h₀ : l ≤ 9*u) (h₁ : l ≤ d+6*h) (h₂ : l ≤ f+z+5*h)
    (ht : 2*b+t ≤ l+h) : JBound r 0 t := by
  refine ⟨hr.mono hu,fun j => ?_⟩
  have hs := solve_power hS.val.bound hD.bound (hS.der j)
    (jet_D j (hr.mono hu)).err (six h3) (l:=l)
    (by norm_num; linarith [hS.le]) (by norm_num; linarith) (by norm_num; linarith)
  have hp := (jet_P j hr hu h3 hz he).err.mono h₀
  rw [← hX] at hs
  have hb := (hs.sub hp).mul hD.coe.bound
  have hv := ((sixteen h2).neg.mul (hQ.pow 2)).coe
  refine cancel hv (hb.congr ?_) (by push_cast; linarith only [ht])
  rw [← derivative_X,hX]
  simp only [PadicComplex.coe_eq,map_mul,map_sub,map_pow,map_ofNat]
  norm_num
  ring

lemma y_derivative (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z)
    (hr : VBound p r u) (hu : 0 ≤ u) (he : u ≤ 2/3*z)
    (hD : VExact p (D r) h) (hQ : VExact p (Q r) b)
    (hP : VExact p (P r) f) (hW : JExact W d (d-1))
    (hY : R r*Q r^3 = W*D r^12)
    (h₀ : l ≤ b) (h₁ : l ≤ z+9/2*u)
    (h₂ : l+2*b ≤ d-1+12*h) (h₃ : l+2*b ≤ d+z+11*h)
    (ht : f+t ≤ l+h) : JBound r 0 t := by
  refine ⟨hr.mono hu,fun j => ?_⟩
  have hw := solve_power hW.val.bound hD.bound (hW.der j)
    (jet_D j (hr.mono hu)).err (twelve h3) (l:=l+2*b)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hR := jet_R j (hr.mono hu)
  have hq := lift_power 3 hR.val hQ.bound hR.err (jet_Q j hr hu h3 hz he).err
    (show VBound p ((3:ℕ) : PadicAlgCl p) z by simpa using h3.bound) (l:=l+2*b)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  rw [← hY] at hw
  have hb := (hw.sub hq).mul hD.coe.bound
  have hv := ((h2.mul hP).mul (hQ.pow 2)).coe
  refine cancel hv (hb.congr ?_) (by push_cast; linarith only [ht])
  rw [← derivative_Y]
  have hm := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) hY
  simp only [PadicComplex.coe_eq,map_mul,map_sub,map_add,map_pow,map_ofNat] at hm ⊢
  norm_num
  linear_combination -12 * (algebraMap (PadicAlgCl p) ℂ_[p]) (D' r) * j.D r * hm

end SquareProfile.Odd
end
