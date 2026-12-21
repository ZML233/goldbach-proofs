import Conjectures.Goldbach.FctBalanced.OddSolve
import Conjectures.Goldbach.FctBalanced.Entries

/-
SPDX-License-Identifier: Apache-2.0
Integral coordinates at odd primes, with a chart for the unit roots.
-/
noncomputable section
namespace SquareProfile.Odd.Lane
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real

variable {p : ℕ} [Fact p.Prime] {r Y a e i : PadicAlgCl p}
    {x y n h k b z d : ℝ}
    (v : Lane Y a e r)
include v

lemma s_unit (h2 : VExact p (2 : PadicAlgCl p) 0) (ha : VBound p a 0) :
    VExact p (r-1) 0 := by
  have hu : VBound p (a-1) 0 := ha.sub VExact.one.bound
  have he : VBound p e 0 := by
    by_cases hz : e = 0
    · rw [hz]; exact VBound.zero
    obtain ⟨t,ht⟩ := VExact.exists (p:=p) hz
    have hh := ht.pow 2
    rw [v.aux,M_sq] at hh
    have hm := hh.bound_iff.mp (((hu.pow 2).mono (by simp)).add h2.bound)
    apply ht.bound.mono
    push_cast at hm
    linarith
  have hh := (he.sub hu).div h2
  rw [← v.pair,mul_div_cancel_left₀ _ h2.ne,sub_zero] at hh
  have ht : VExact p ((r-1)*(e+(a-1))) 0 := by
    have he' := v.aux
    rw [M_sq] at he'
    rw [show (r-1)*(e+(a-1))=1 by
      linear_combination (e+(a-1))/2*v.pair + he'/2]
    exact VExact.one
  have hn := (he.add hu).mul ht.inv.bound
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (right_ne_zero_of_mul ht.ne),one_mul,
    neg_zero,add_zero] at hn
  obtain ⟨t,ht⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul ht.ne)
  rw [show t=0 by linarith [ht.bound_iff.mp hh,ht.inv.bound_iff.mp hn]] at ht
  exact ht

lemma vD (h2 : VExact p (2 : PadicAlgCl p) 0) (hs : VExact p (r-1) 0)
    (ha : VExact p a h) : VExact p (D r) h := by
  rw [v.eqD]
  simpa using (h2.neg.mul hs).mul ha

lemma vQ (hs : VExact p (r-1) 0) (h2 : VExact p (2 : PadicAlgCl p) 0)
    (hB : VExact p (B a) b) : VExact p (Q r) b := by
  have h4 : VExact p (4:PadicAlgCl p) 0 := by convert h2.pow 2 using 1 <;> norm_num
  rw [v.eqQ]
  simpa using (h4.mul (hs.pow 3)).mul hB

lemma vP (u : Entry Y x y n) (hD : VExact p (D r) h) :
    VExact p (P r) ((x-n)/2+6*h) := by
  have hh := u.square.val.mul (hD.pow 12)
  rw [← v.relX] at hh
  apply align (hh.of_pow (by decide)) rfl
  push_cast
  ring

lemma root (hD : VExact p (D r) h) :
    (P r / D r^6)^2 = 1-Y := by
  rw [div_pow,← pow_mul,v.relX,mul_div_cancel_right₀ _ (pow_ne_zero _ hD.ne)]

lemma ratioY : R r * Q r^3 = Y/16*D r^12 := by
  linear_combination v.relY/16

lemma unit_mark (hi : i^2 = -1) (h2 : VExact p (2 : PadicAlgCl p) 0)
    (hs : VExact p (r-1) 0) : VExact p (mark i a e) 0 := by
  rw [v.val_eq]
  simpa using (h2.mul (i_unit hi)).mul (hs.pow 2)

lemma jet_mark (hi : i^2 = -1) (h2 : VExact p (2 : PadicAlgCl p) 0)
    (hr : JBound r 0 d) (hd : d ≤ 0) : JBound (mark i a e) 0 d := by
  have ht : JBound (2 : PadicAlgCl p) 0 d := by
    simpa using (JBound.natCast (p:=p) 2).mono le_rfl hd
  have hi' := (i_jet hi h2).bound.mono le_rfl (by simpa using hd : d ≤ -(0:ℝ))
  have hs := hr.sub (JExact.one.bound.mono le_rfl hd)
  rw [v.val_eq,pow_two]
  simpa using (ht.mul hi').mul (hs.mul hs)

lemma jet_A (h2 : VExact p (2 : PadicAlgCl p) 0) (hs : VExact p (r-1) 0)
    (hr : JBound r 0 0) (hQ : VExact p (Q r) 0)
    (hD : VExact p (D r) 0) (u : Entry Y x y n) :
    JExact (A a) (y-n) (y-n-1) := by
  have hd : JExact (D r) 0 0 := by
    refine ⟨hD,fun j => ?_⟩
    have hh := jet_D j hr.val
    rw [hh.der_iff le_rfl]
    have h4 : VBound p (4:PadicAlgCl p) 0 := by simpa using numer (p:=p) 4
    have h6 : VBound p (6:PadicAlgCl p) 0 := by simpa using numer (p:=p) 6
    have ht : VBound p (D' r) 0 := ((h4.mul hr.val).mono (by simp)).sub h6
    simpa using ht.coe.mul (hr.der j)
  have hj : JBound a 0 0 := by
    have h₂ : JBound (2:PadicAlgCl p) 0 0 := by simpa using JBound.natCast (p:=p) 2
    have hv := jmul h₂.neg (hr.sub JExact.one.bound)
    have ht := hv.exact (show VExact p (-(2:PadicAlgCl p)*(r-1)) 0 by simpa using h2.neg.mul hs)
    have hh := jmul hd.bound (junit ht)
    rwa [v.eqD,mul_right_comm,mul_inv_cancel₀ ht.val.ne,one_mul] at hh
  have ha : VExact p a 0 := by
    have hhh := hD.div (h2.neg.mul hs)
    rw [v.eqD,mul_div_cancel_left₀ _ (mul_ne_zero h2.neg.ne hs.ne)] at hhh
    simpa using hhh
  have hc : JBound (A a) 0 0 := by rw [A_sq]; exact (jpow (hj.sub JExact.one.bound) 2).add JExact.one.bound
  have hb : JBound (B a) 0 0 :=
    (jmul (by simpa using JBound.natCast (p:=p) 4) (jpow hj 3)).sub
      (jmul (by simpa using JBound.natCast (p:=p) 27) hc)
  have h4 : VExact p (4:PadicAlgCl p) 0 := by convert h2.pow 2 using 1 <;> norm_num
  have hv := hQ.div (h4.mul (hs.pow 3))
  rw [v.eqQ,mul_div_cancel_left₀ _ (mul_ne_zero h4.ne (pow_ne_zero _ hs.ne))] at hv
  have hB : VExact p (B a) 0 := by simpa using hv
  have h₁ := (integral_unit hj ha).pow_loss 12
  have h₂ := (integral_unit hb hB).pow_loss 3
  have hm := (u.ratY.mul_loss h₁).div_loss h₂
  rw [← v.rel,mul_div_cancel_right₀ _ (pow_ne_zero _ hB.ne)] at hm
  simpa using hm

end SquareProfile.Odd.Lane
end
