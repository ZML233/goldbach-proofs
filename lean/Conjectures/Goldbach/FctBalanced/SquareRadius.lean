import Conjectures.Goldbach.FctBalanced.SquareSolve

/-
SPDX-License-Identifier: Apache-2.0
Two different dyadic radii over an even square.
-/
noncomputable section
namespace SquareProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : ℕ} [Fact p.Prime] {Y a e S : PadicAlgCl p} {x y n : ℝ}

lemma at_half (he : e^2=M a) (hA : VExact p (A a) (3/2)) : VExact p e 0 := by
  have hh : VExact p (e^2) 0 := by
    rw [he,show M a=1+A a by unfold M A; ring]
    exact VExact.one.add_of_lt hA.bound (by norm_num)
  simpa using hh.of_pow (by decide)

lemma radius_sum (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a (1/2)) (hA : VExact p (A a) (3/2)) :
    VBound p (C a+27*L a) 2 := by
  have h56 : VBound p (56 : PadicAlgCl p) (3/2) := by
    have hh := (v4 h2).bound.mul (numer (p:=p) 14)
    norm_num at hh
    exact hh.mono (by norm_num)
  have h108 : VBound p (108 : PadicAlgCl p) 2 := by
    have hh := (v4 h2).bound.mul (numer (p:=p) 27)
    norm_num at hh
    exact hh
  have ht := hA.bound.add ((h2.mul ha).bound.mono (by norm_num))
  rw [show C a+27*L a=a*(A a+2*a-56)+108 by unfold C L A; ring]
  exact ((ha.bound.mul (ht.sub h56)).mono (by norm_num)).add h108

lemma radius (h2 : VExact p (2 : PadicAlgCl p) 1)
    (h3 : VExact p (3 : PadicAlgCl p) 0)
    (ha : VExact p a (1/2)) (hA : VExact p (A a) (3/2))
    (he : VExact p e 0) (hS : VExact p S ((x-n)/2)) (hs : e*Z a=S*a^6)
    (hx : 2 ≤ x) (hn : n=0) : VBound p (L a) 2 ∧ VBound p (C a) 2 := by
  have hh := hS.mul (ha.pow 6)
  rw [← hs] at hh
  have hz := he.cancel_left (hh.bound.mono (show 0+4 ≤ (x-n)/2+(6:ℕ)*(1/2) by
    norm_num; linarith))
  have hc := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh.ne).2
  have hl := val hc.1
  have hr := radius_sum h2 ha hA
  have hl' : VBound p (L a) 2 := by
    rw [hl.bound_iff]
    by_contra! h
    have hh' := ((v27 h3).mul hl).neg.add_of_lt hr (by linarith)
    rw [show -(27*L a)+(C a+27*L a) = C a by ring] at hh'
    have hu := (hl.mul hh').bound_iff.mp hz
    linarith
  have hq := hr.sub (((v27 h3).bound.mul hl').mono (by norm_num))
  exact ⟨hl',by simpa using hq⟩

lemma C_split (h2 : VExact p (2 : PadicAlgCl p) 1) (ha : VBound p a 0) :
    VBound p (C a-(a-1)*a^2) 1 := by
  have h13 : VBound p (13 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 13
  have h27 : VBound p (27 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 27
  have hh : VBound p (13*a^2-27*a+27) 0 :=
    (((h13.mul (ha.pow 2)).mono (by simp)).sub ((h27.mul ha).mono (by simp))).add h27
  have hv := h2.neg.bound.mul hh
  rw [add_zero] at hv
  exact hv.congr (by unfold C A; ring)

lemma at_unit (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a 0) (hA : VExact p (A a) 0)
    (he : e^2=M a) (hS : VExact p S ((x-n)/2)) (hs : e*Z a=S*a^6)
    (hx : 2 ≤ x) (hn : n=0) :
    VBound p (a-1) (1/2) ∧ VBound p e (1/2) ∧ VBound p (Z a) (1/2) := by
  have hL : VExact p (L a) 0 := by
    rw [show L a=A a+(4-2*a) by unfold L A; ring]
    exact hA.add_of_lt ((v4 h2).bound.sub_min (h2.mul ha).bound) (by norm_num)
  have hC := C_split h2 ha.bound
  have hh := hS.mul (ha.pow 6)
  rw [← hs] at hh
  have hu : VBound p (a-1) (1/2) := by
    by_contra h
    have ht := val (show a-1 ≠ 0 by intro he'; rw [he'] at h; exact h VBound.zero)
    have hd : padVal (a-1)<1/2 := lt_of_not_ge (mt ht.bound_iff.mpr h)
    have hM : VExact p (e^2) (2*padVal (a-1)) := by
      rw [he,M_sq]
      have hq := ht.pow 2
      push_cast at hq
      exact hq.add_of_lt h2.bound (by linarith)
    have hc := (ht.mul (ha.pow 2)).add_of_lt hC (by push_cast; linarith)
    rw [add_sub_cancel] at hc
    have hq := ((hM.of_pow (by decide)).mul (hL.mul hc)).unique hh
    push_cast at hq
    linarith
  have hv := val (mul_ne_zero_iff.mp hh.ne).1
  have hb : VBound p (e^2) 1 := by
    rw [he,M_sq]
    exact ((hu.pow 2).mono (by norm_num)).add h2.bound
  have hz : VBound p (C a) (1/2) := by
    have hq := (hC.mono (show 1/2 ≤ (1:ℝ) by norm_num)).add ((hu.mul (ha.bound.pow 2)).mono (by norm_num))
    simpa using hq
  exact ⟨hu,hv.bound_iff.mpr (by have hq := (hv.pow 2).bound_iff.mp hb
                                 push_cast at hq
                                 linarith),by simpa [Z] using hL.bound.mul hz⟩
end SquareProfile.Dyad
end
