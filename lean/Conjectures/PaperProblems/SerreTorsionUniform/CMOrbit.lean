import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMQuadratic

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

open UpperHalfPlane Matrix Modular
open scoped MatrixGroups Classical
noncomputable section
namespace CMJ

variable {d : ℕ} {z w : ℍ} {a b c : ℤ}

def point (d : ℕ) (a b : ℤ) : ℍ := ofComplex ((delta d - b) / (2 * (a : ℂ)))

theorem coe_point (hd : 0 < d) (ha : 0 < a) (b : ℤ) :
    (point d a b : ℂ) = (delta d - b) / (2 * (a : ℂ)) := by
  have him : 0 < ((delta d - (b : ℂ)) / (2 * (a : ℂ))).im := by
    simp [Complex.div_im]
    positivity
  rw [point, ofComplex_apply_of_im_pos him]

theorem Form.eq_point (h : Form d z a b c) : z = point d a b := by
  apply UpperHalfPlane.ext
  rw [coe_point h.dpos h.pos, eq_div_iff (by simp [h.pos.ne'])]
  linear_combination h.root

theorem form_point (hd : 0 < d) (ha : 0 < a) (eq : 4*a*c = b^2 + d) :
    Form d (point d a b) a b c := by
  refine ⟨ha,eq,?_⟩
  rw [coe_point hd ha]
  field [ha.ne']

def principal (d : ℕ) := point d 1 ↑(d % 2)

theorem principal_val (hd : 0 < d) :
    (principal d : ℂ) = (delta d - ↑(d % 2)) / 2 := by
  rw [principal, coe_point hd (show (0:ℤ) < 1 by decide), Int.cast_one, mul_one, Int.cast_natCast]

theorem principal_im (hd : 0 < d) : (principal d).im = Real.sqrt d / 2 := by
  rw [← UpperHalfPlane.coe_im, principal_val hd]
  simp

theorem j_of_int_shift (k : ℤ) (eq : (w : ℂ) = (z : ℂ) - k) :
    jInvariant z = jInvariant w := by
  let g : SL(2, ℤ) := ⟨!![1,-k;0,1], by simp [det_fin_two]⟩
  refine jInvariant_eq_iff.mpr ⟨g, isIsogeny_coe_iff.mp (isIsogeny_iff_div_eq.mpr ?_)⟩
  simp [g, eq, sub_eq_add_neg]

theorem Form.shear (h : Form d z a b c) (k : ℤ) :
    ∃ w : ℍ, Form d w a (b + 2*a*k) (a*k^2 + b*k + c) ∧ jInvariant z = jInvariant w := by
  let w : ℍ := ⟨(z : ℂ) - k, by simpa using z.im_pos⟩
  refine ⟨w, ⟨h.pos, ?_, ?_⟩, j_of_int_shift k rfl⟩
  · linear_combination h.disc
  · simp only [w]
    push_cast
    linear_combination h.root

theorem Form.swap (h : Form d z a b c) :
    ∃ w : ℍ, Form d w c (-b) a ∧ jInvariant z = jInvariant w := by
  let g : SL(2, ℤ) := ⟨!![0,-1;1,0], by simp [det_fin_two]⟩
  have eq := isIsogeny_iff_div_eq.mp ((isIsogeny_coe_iff (g := g) (τ := z)).mpr rfl)
  have val : ((g • z : ℍ) : ℂ) * z = -1 := by
    simpa [g, z.ne_zero] using ((div_eq_iff (denom_ne_zero_of_det_pos
      (show 0 < (g.1 : MatInt).det by simp) z)).mp eq).symm
  refine ⟨g • z, ⟨h.cpos, ?_, ?_⟩, jInvariant_eq_iff.mpr ⟨g,rfl⟩⟩
  · rw [neg_sq]; linear_combination h.disc
  · have hq := h.quad
    unfold Quadratic at hq
    push_cast
    apply mul_right_cancel₀ z.ne_zero
    linear_combination 2 * (c : ℂ) * val - 2 * hq + (z : ℂ) * h.root

theorem Form.principal_of_one (h : Form d z 1 b c) :
    jInvariant z = jInvariant (principal d) := by
  have hb := discr_parity h.disc
  let k : ℤ := (↑(d % 2) - b) / 2
  have ek : 2 * k = ↑(d % 2) - b := by unfold k; omega
  have ek' : 2 * (k : ℂ) = ↑(d % 2) - (b : ℂ) := by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℂ) ek
  have er : 2 * (z : ℂ) + b = delta d := by simpa using h.root
  refine j_of_int_shift k ?_
  rw [principal_val h.dpos]
  linear_combination (ek' - er) / 2

theorem Form.reduced (h : Form d z a b c) :
    ∃ (w : ℍ) (A B C : ℤ), Form d w A B C ∧ A ≤ d ∧ -↑d ≤ B ∧ B ≤ d ∧
      jInvariant z = jInvariant w := by
  let P (n : ℕ) := ∃ (w : ℍ) (A B C : ℤ), Form d w A B C ∧ jInvariant z = jInvariant w ∧ n = A.natAbs
  have some : ∃ n, P n := ⟨_,z,a,b,c,h,rfl,rfl⟩
  obtain ⟨u,A,B,C,hu,ej,en⟩ := Nat.find_spec some
  let k := (A - B) / (2*A)
  let r := B + 2*A*k
  let t := A*k^2 + B*k + C
  obtain ⟨w, hw, ew⟩ := hu.shear k
  change Form d w A r t at hw
  have hA := hu.pos
  have hr : -A < r ∧ r ≤ A := by
    have := Int.emod_add_mul_ediv (A-B) (2*A)
    have := Int.emod_nonneg (A-B) (by omega : 2*A ≠ 0)
    have := Int.emod_lt_of_pos (A-B) (by omega : 0 < 2*A)
    dsimp only [r,k]
    omega
  have At : A ≤ t := by
    obtain ⟨v,hv,ev⟩ := hw.swap
    have hv' := hv.pos
    have le := Nat.find_min' some (show P t.natAbs from ⟨_,_,_,_,hv,ej.trans (ew.trans ev),rfl⟩)
    omega
  have hD := hw.disc
  have hbound : A ≤ (d : ℤ) := by
    have hprod : 0 ≤ (A-r)*(A+r) := mul_nonneg (by omega) (by omega)
    nlinarith [mul_le_mul_of_nonneg_left At hA.le, mul_le_mul_of_nonneg_left
      (show 1 ≤ A by omega) hA.le]
  exact ⟨w,A,r,t,hw,hbound,by omega,by omega,ej.trans ew⟩

def orbit (d : ℕ) : Set ℂ := {j | ∃ (z : ℍ) (a b c : ℤ), Form d z a b c ∧ j = jInvariant z}

theorem Form.mem (h : Form d z a b c) : jInvariant z ∈ orbit d := ⟨_,_,_,_,h,rfl⟩

theorem finite_orbit (d : ℕ) : (orbit d).Finite := by
  let s := (Set.Icc (1 : ℤ) ↑d) ×ˢ Set.Icc (-(d : ℤ)) ↑d
  have hs : s.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (hs.image (fun ab => jInvariant (point d ab.1 ab.2))).subset
  rintro _ ⟨z,a,b,c,h,rfl⟩
  obtain ⟨w,A,B,C,hw,hA,hB,hB',eq⟩ := h.reduced
  exact ⟨(A,B), ⟨⟨hw.pos,hA⟩,hB,hB'⟩, by simpa only [← hw.eq_point] using eq.symm⟩

end CMJ
