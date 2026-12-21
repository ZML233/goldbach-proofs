import Conjectures.Goldbach.FctBalanced.Fibre

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace SquareProfile.Odd

variable {K : Type*} [Field K]

def D (r : K) : K := 2*r^2 - 6*r + 3
def D' (r : K) : K := 4*r - 6

def R (r : K) : K := 4*r^5 - 20*r^4 + 40*r^3 - 40*r^2 + 21*r - 5
def R' (r : K) : K := 20*r^4 - 80*r^3 + 120*r^2 - 80*r + 21

def Q (r : K) : K := -16*r^6 + 36*r^5 + 36*r^4 - 216*r^3 + 324*r^2 - 243*r + 81
def Q' (r : K) : K := -96*r^5 + 180*r^4 + 144*r^3 - 648*r^2 + 648*r - 243

def P (r : K) : K := 64*r^12 + 896*r^11 - 10752*r^10 + 48320*r^9 - 130032*r^8 + 247104*r^7 - 362880*r^6 + 
    427680*r^5 - 399492*r^4 + 281880*r^3 - 139968*r^2 + 43740*r - 6561
def P' (r : K) : K := 768*r^11 + 9856*r^10 - 107520*r^9 + 434880*r^8 - 1040256*r^7 + 1729728*r^6 - 2177280*r^5 + 
    2138400*r^4 - 1597968*r^3 + 845640*r^2 - 279936*r + 43740


lemma balance (r : K) : P r ^ 2 + 16*R r*Q r ^ 3 = D r ^ 12 := by
  unfold P R Q D
  ring

lemma derivative_X (r : K) :
    P' r * D r - 6*P r*D' r = -16*Q r ^ 2 := by
  unfold P' P D D' Q
  ring

lemma derivative_Y (r : K) :
    (R' r*Q r+3*R r*Q' r)*D r - 12*D' r*R r*Q r = 2*P r := by
  unfold P R R' D D' Q Q'
  ring

lemma Q_eq (r : K) : Q r = -2*D r^3-27*R r := by
  unfold Q D R
  ring

structure Lane (Y a e r : K) : Prop extends Point Y a e where
  pair : 2*(r-1) = e-(a-1)

variable {Y a e r : K}

lemma lane [CharZero K] (h : Point Y a e) :
    Lane Y a e ((e-(a-1))/2+1) :=
  ⟨h,by ring⟩

namespace Lane
variable (h : Lane Y a e r)
include h

lemma val_eq [CharZero K] (i : K) : mark i a e = 2*i*(r-1)^2 := by
  unfold mark
  rw [A_sq]
  have hm := h.aux
  rw [M_sq] at hm
  linear_combination -i/2 * hm - i/2*(2*(r-1)+e-(a-1))*h.pair

lemma mul_eq [CharZero K] : 2*(r-1)*(a-1) = 1-2*(r-1)^2 := by
  have hm := h.aux
  rw [M_sq] at hm
  linear_combination hm/2 + (2*(r-1)+a-1+e)/2*h.pair

lemma eqD [CharZero K] : D r = -2*(r-1)*a := by
  unfold D
  linear_combination h.mul_eq

lemma eqR [CharZero K] : R r = 4*(r-1)^3*A a := by
  unfold R
  rw [A_sq]
  linear_combination -(r-1)*(2*(r-1)*(a-1)+1-2*(r-1)^2)*h.mul_eq

lemma eqQ [CharZero K] : Q r = 4*(r-1)^3*B a := by
  rw [Q_eq,h.eqD,h.eqR,B]
  ring

lemma relY [CharZero K] : 16*R r*Q r ^3 = Y*D r^12 := by
  rw [h.eqR,h.eqQ,h.eqD]
  linear_combination 4096*(r-1)^12*h.rel

lemma relX [CharZero K] : P r ^ 2 = (1-Y)*D r^12 := by
  linear_combination balance r - h.relY

end Lane
end SquareProfile.Odd
end
