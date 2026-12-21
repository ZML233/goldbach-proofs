import Conjectures.Goldbach.FctBalanced.SquareJet

/-
SPDX-License-Identifier: Apache-2.0
Solving the derivative system by its determinant.
-/
noncomputable section
namespace SquareProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : ℕ} [Fact p.Prime] {Y a e S : PadicAlgCl p} {x y n h b r z q m : ℝ}

lemma viaSquare (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (hx : 2 ≤ x) (hn : n=0) :
    ∃ S, JExact S ((x-n)/2) (-1) ∧ e*Z a = S*a^6 := by
  have he : (e*Z a/a^6)^2 = 1-Y := by
    rw [div_pow,v.square,← pow_mul,show 6*2=12 by rfl,
      mul_div_cancel_right₀ _ (pow_ne_zero _ v.nz)]
  exact ⟨_,u.square_root he h2 (by unfold toll; split <;> linarith),
    (div_mul_cancel₀ _ (pow_ne_zero _ v.nz)).symm⟩

lemma solve_a (h2 : VExact p (2 : PadicAlgCl p) 1) (ha : VExact p a h)
    (hB : VExact p (B a) b) (he : VBound p e q) (he' : e^2=M a) (hs : e*Z a=S*a^6)
    (hZ : VBound p (Z a) z)
    (hE : ∀ j : Jet p, VBound p (↑e*j.D e-↑(a-1)*j.D a) (-1))
    (hF : ∀ j : Jet p, VBound p (↑(Z a)*j.D e+↑(F a e S)*j.D a) r)
    (ht : 1+2*b+m ≤ min (q+r) (z+ -1)+h) : JExact a h m := by
  refine ⟨ha,fun j => ?_⟩
  have h₁ := he.coe.mul (hF j)
  have h₂ := hZ.coe.mul (hE j)
  have hv := (h2.mul (hB.pow 2)).coe
  have hb := (h₁.sub_min h₂).mul ha.coe.bound
  refine cancel hv (hb.congr ?_) (by simpa using ht)
  rw [← determinant he' hs]
  simp only [PadicComplex.coe_eq,map_mul,map_add]
  ring

lemma solve_e (h2 : VExact p (2 : PadicAlgCl p) 1) (ha : VExact p a 0)
    (hB : VExact p (B a) 0) (he : VBound p e (1/2)) (he' : e^2=M a)
    (hs : e*Z a=S*a^6) (hu : VBound p (a-1) (1/2)) (hF : VBound p (F a e S) (1/2))
    (hE : ∀ j : Jet p, VBound p (↑e*j.D e-↑(a-1)*j.D a) (-1))
    (hR : ∀ j : Jet p, VBound p (↑(Z a)*j.D e+↑(F a e S)*j.D a) (-1)) :
    JBound e (1/2) (-3/2) := by
  refine ⟨he,fun j => ?_⟩
  have h₁ := hu.coe.mul (hR j)
  have h₂ := hF.coe.mul (hE j)
  have hv := (h2.mul (hB.pow 2)).coe
  have hb := (h₁.add h₂).mul ha.coe.bound
  refine cancel hv (hb.congr ?_) (by norm_num)
  rw [← determinant he' hs]
  simp only [PadicComplex.coe_eq,map_mul,map_add]
  ring

lemma F_bound (ha : VBound p a 0) (he : VBound p e (1/2)) (hs : VBound p S (1/2)) :
    VBound p (F a e S) (1/2) := by
  have h2 : VBound p (2 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 2
  have h3 : VBound p (3 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 3
  have h4 : VBound p (4 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 4
  have h6 : VBound p (6 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 6
  have h27 : VBound p (27 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 27
  have hL : VBound p (L a) 0 := by
    exact (((ha.pow 2).mono (by simp)).sub ((h4.mul ha).mono (by simp))).add h6
  have hC : VBound p (C a) 0 :=
    ((ha.pow 3).mono (by simp)).sub ((h27.mul (vA_int ha)).mono (by simp))
  have hl : VBound p (L' a) 0 := ((h2.mul ha).mono (by simp)).sub h4
  have hc : VBound p (C' a) 0 := ((h3.mul (ha.pow 2)).mono (by simp)).sub
    ((h27.mul (h2.mul (ha.sub VExact.one.bound))).mono (by simp))
  have hz : VBound p (Z' a) 0 := by simpa [Z'] using (hL.mul hc).add (hC.mul hl)
  exact ((he.mul hz).mono (by simp)).sub (((hs.mul h6).mul (ha.pow 5)).mono (by simp))

end SquareProfile.Dyad
end
