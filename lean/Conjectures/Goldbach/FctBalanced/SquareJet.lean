import Conjectures.Goldbach.FctBalanced.DyadDepth

/-
SPDX-License-Identifier: Apache-2.0
The differential system in a and e above the square. The determinant
has a particularly simple expression in terms of B.
-/
noncomputable section
namespace SquareProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

section
variable {K : Type*} [Field K]
def L' (a : K) := 2*a-4
def C' (a : K) := 3*a^2-27*(2*(a-1))
def Z' (a : K) := L a*C' a + C a*L' a
def F (a e S : K) := e*Z' a-S*6*a^5

lemma determinant {a e S : K} (he : e^2=M a) (hs : e*Z a = S*a^6) :
    (e*F a e S + (a-1)*Z a)*a = 2*B a^2 := by
  rw [F,show (e*(e*Z' a-S*6*a^5)+(a-1)*Z a)*a =
      e^2*(a*Z' a-6*Z a)+a*(a-1)*Z a+6*e*(e*Z a-S*a^6) by ring,he,hs]
  unfold Z' L' C' M B Z L C A
  ring
end

variable {p : ℕ} [Fact p.Prime] {a e S : PadicAlgCl p} {m y r f h z : ℝ}

lemma L_proxy (j : Jet p) (ha : VBound p a 0) : j.Proxy (L a) (↑(L' a)*j.D a) 0 := by
  have h4 : j.Proxy (4 : PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 4
  have h6 : j.Proxy (6 : PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 6
  have ht := (j.proxy ha).pow 2
  simp only [mul_zero] at ht
  have hq := (h4.mul (j.proxy ha))
  simp only [add_zero] at hq
  unfold L
  convert (ht.sub hq).add h6 using 1
  simp only [L',PadicComplex.coe_eq,map_mul,map_sub,map_ofNat]
  norm_num
  ring

lemma C_proxy (j : Jet p) (ha : VBound p a 0) : j.Proxy (C a) (↑(C' a)*j.D a) 0 := by
  have h27 : j.Proxy (27 : PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 27
  have ht := (j.proxy ha).pow 3
  simp only [mul_zero] at ht
  have hq := h27.mul (A_proxy j ha le_rfl)
  simp only [mul_zero,add_zero] at hq
  unfold C
  convert ht.sub hq using 1
  simp only [C',PadicComplex.coe_eq,map_mul,map_pow,map_sub,map_one,map_ofNat]
  norm_num
  ring

lemma Z_error (j : Jet p) (ha : VBound p a 0) (hL : VBound p (L a) r)
    (hC : VBound p (C a) r) (hr : 0 ≤ r) :
    VBound p (j.D (Z a) - ↑(Z' a)*j.D a) r := by
  have hb := (j.mul_err hL hC).mono (show r ≤ r+r by linarith)
  have hc := (hL.coe.mul (C_proxy j ha).err).mono (show r ≤ r+0 by linarith)
  have hl := (hC.coe.mul (L_proxy j ha).err).mono (show r ≤ r+0 by linarith)
  apply ((hb.add hc).add hl).congr
  simp only [Z,Z',PadicComplex.coe_eq,map_mul,map_add]
  ring

lemma de (j : Jet p) (ha : VBound p a 0) (he : VBound p e 0)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (he' : e^2=M a) :
    VBound p (↑e*j.D e-↑(a-1)*j.D a) (-1) := by
  have hx := (j.proxy he).pow 2
  have ha' := A_proxy j ha le_rfl
  simp only [mul_zero] at hx ha'
  have hz := (ha'.add Jet.Proxy.one).err
  rw [show A a+1=M a by unfold M A; ring,← he'] at hz
  refine cancel h2.coe ((hz.sub hx.err).congr ?_) (by norm_num)
  simp only [PadicComplex.coe_eq,map_mul,map_ofNat]
  norm_num
  ring

lemma ds (j : Jet p) (ha : VExact p a h) (he : VBound p e 0)
    (hZ : VBound p (Z a) r) (hZ' : VBound p (j.D (Z a) - ↑(Z' a)*j.D a) r)
    (hS : JExact S f m) (hs : e*Z a = S*a^6)
    (hl : r ≤ m+6*h) :
    VBound p (↑(Z a)*j.D e+↑(F a e S)*j.D a) r := by
  have h₁ := solve_power hS.val.bound ha.bound (hS.der j) (j.proxy ha.bound).err
    (numer (p:=p) 6) (l:=r) (by norm_num; linarith [hS.le])
    (by norm_num; linarith) (by norm_num; linarith [hS.le])
  have h₂ := j.mul_err he hZ
  have h₃ := he.coe.mul hZ'
  rw [hs] at h₂
  simp only [zero_add] at h₂ h₃
  apply ((h₁.sub h₂).sub h₃).congr
  simp only [F,PadicComplex.coe_eq,map_mul,map_pow,map_sub,map_ofNat]
  norm_num
  ring

end SquareProfile.Dyad
end
