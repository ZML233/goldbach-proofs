import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMClass
import Conjectures.PaperProblems.SerreTorsionUniform.CMPeriod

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

def Quadratic (z : ℍ) (a b c : ℤ) : Prop :=
  (a : ℂ) * (z : ℂ)^2 + (b : ℂ) * z + c = 0

variable {z w : ℍ} {a b c : ℤ} {d : ℕ}

theorem quadratic_of_nonScalar (hn : ¬NonCM z) : ∃ a b c : ℤ, 0 < a ∧ Quadratic z a b c := by
  unfold NonCM GeneratesIsogenies at hn
  push Not at hn
  obtain ⟨X, hX, ns⟩ := hn
  have hc : X 1 0 ≠ 0 := fun e => ns (X 1 1) (hX.eq_smul_one (by simp [e]))
  have eq := (div_eq_iff (denom_ne_zero_of_det_pos hX.1 z)).mp (isIsogeny_iff_div_eq.mp hX)
  simp only [rowValue] at eq
  rcases hc.lt_or_gt with hneg|hpos
  · refine ⟨-X 1 0, X 0 0 - X 1 1, X 0 1, by omega, ?_⟩
    unfold Quadratic
    push_cast
    linear_combination eq
  · refine ⟨X 1 0, X 1 1 - X 0 0, -X 0 1, hpos, ?_⟩
    unfold Quadratic
    push_cast
    linear_combination -eq

theorem primitive_quadratic (hn : ¬NonCM z) :
    ∃ a b c : ℤ, 0 < a ∧ Quadratic z a b c ∧ Primitive a b c := by
  let P (n : ℕ) := ∃ a b c : ℤ, 0 < a ∧ Quadratic z a b c ∧ n = a.natAbs
  have some : ∃ n, P n := by
    obtain ⟨a,b,c,h,e⟩ := quadratic_of_nonScalar hn
    exact ⟨_,a,b,c,h,e,rfl⟩
  obtain ⟨a,b,c,ha,eq,he⟩ := Nat.find_spec some
  refine ⟨a,b,c,ha,eq,?_⟩
  let g := Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs
  have all : g ∣ a.natAbs ∧ g ∣ b.natAbs ∧ g ∣ c.natAbs := by
    simpa only [← Nat.dvd_gcd_iff, and_assoc] using
      (show g ∣ Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) from by rw [← Nat.gcd_assoc])
  have hg : 0 < g := Nat.pos_of_dvd_of_pos all.1 (Int.natAbs_pos.mpr ha.ne')
  change g = 1
  by_contra hne
  have hg' : 1 < (g : ℤ) := by omega
  have cast {x : ℤ} (h : g ∣ x.natAbs) : (g : ℤ) ∣ x :=
    Int.natAbs_dvd_natAbs.mp (by simpa using h)
  obtain ⟨A,hA⟩ := cast all.1
  obtain ⟨B,hB⟩ := cast all.2.1
  obtain ⟨C,hC⟩ := cast all.2.2
  have pos : 0 < A := pos_of_mul_pos_right (hA ▸ ha : 0 < (g : ℤ)*A) (by omega)
  have sm : A < a := by rw [hA]; nlinarith
  have van : Quadratic z A B C := by
    apply mul_left_cancel₀ (show (↑g : ℂ) ≠ 0 by exact_mod_cast hg.ne')
    unfold Quadratic at eq
    rw [hA,hB,hC] at eq
    push_cast at eq
    linear_combination eq
  have le := Nat.find_min' some (show P A.natAbs from ⟨A,B,C,pos,van,rfl⟩)
  omega

def delta (d : ℕ) : ℂ := Complex.I * ↑(Real.sqrt d)

@[simp] theorem delta_im (d : ℕ) : (delta d).im = Real.sqrt d := by simp [delta]
@[simp] theorem delta_re (d : ℕ) : (delta d).re = 0 := by simp [delta]

theorem delta_sq (d : ℕ) : (delta d)^2 = -(d : ℂ) := by
  rw [delta, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  simp

structure Form (d : ℕ) (z : ℍ) (a b c : ℤ) : Prop where
  pos : 0 < a
  disc : 4*a*c = b^2 + d
  root : 2 * (a : ℂ) * z + b = delta d

theorem sq_four (b : ℤ) : b^2 % 4 = 0 ∨ b^2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  have h : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

theorem discr_mod (eq : 4*a*c = b^2 + d) : d % 4 = 0 ∨ d % 4 = 3 := by
  rw [mul_assoc] at eq
  have := sq_four b
  omega

theorem discr_parity (eq : 4*a*c = b^2 + d) : b % 2 = ↑(d % 2) := by
  have hb : b^2 % 2 = b % 2 := by
    rw [sq, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one b with e|e <;> rw [e] <;> decide
  rw [mul_assoc] at eq
  omega

theorem Quadratic.toForm (hq : Quadratic z a b c) (ha : 0 < a) :
    ∃ d : ℕ, Form d z a b c := by
  let x := 2 * (a : ℂ) * z + b
  let D := 4*a*c - b^2
  have hx : x^2 = -(D : ℂ) := by
    unfold x D
    push_cast
    unfold Quadratic at hq
    linear_combination 4 * (a : ℂ) * hq
  have pos : 0 < x.im := by
    simp [x]
    positivity
  have hzero : x.re = 0 := by
    have he := congrArg Complex.im hx
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.intCast_im, neg_zero] at he
    exact (mul_eq_zero.mp (show x.re * x.im = 0 by linarith)).resolve_right pos.ne'
  have he : x.im ^ 2 = (D : ℝ) := by
    have h := congrArg Complex.re hx
    simp [sq, hzero] at h
    nlinarith
  have hd : 0 < D := by exact_mod_cast (he ▸ sq_pos_of_pos pos : (0 : ℝ) < D)
  have hn : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hd.le
  refine ⟨D.natAbs, ha, by rw [hn]; unfold D; ring, ?_⟩
  change x = _
  apply Complex.ext
  · simpa using hzero
  rw [delta_im, ← Int.cast_natCast, hn, ← he, Real.sqrt_sq pos.le]

theorem primitive_form (hn : ¬NonCM z) :
    ∃ (d : ℕ) (a b c : ℤ), Form d z a b c ∧ Primitive a b c := by
  obtain ⟨a,b,c,ha,hq,hp⟩ := primitive_quadratic hn
  obtain ⟨d,hf⟩ := hq.toForm ha
  exact ⟨d,a,b,c,hf,hp⟩

namespace Form

theorem im (h : Form d z a b c) : 2 * (a : ℝ) * z.im = Real.sqrt d := by
  simpa using congrArg Complex.im h.root

theorem re (h : Form d z a b c) : 2 * (a : ℝ) * z.re + b = 0 := by
  simpa using congrArg Complex.re h.root

theorem dpos (h : Form d z a b c) : 0 < d := by
  have ha := h.pos
  have hpos : 0 < Real.sqrt d := by rw [← h.im]; positivity
  exact_mod_cast Real.sqrt_pos.mp hpos

theorem dge (h : Form d z a b c) : 3 ≤ d := by
  have := h.dpos
  have := discr_mod h.disc
  omega

theorem cpos (h : Form d z a b c) : 0 < c := by
  have := h.disc
  have hd := h.dpos
  exact pos_of_mul_pos_right (by rw [h.disc]; positivity : 0 < 4*a*c)
    (mul_nonneg (by decide) h.pos.le)

theorem quad (h : Form d z a b c) : Quadratic z a b c := by
  have e : (4:ℂ)*a*c = (b : ℂ)^2 + d := by exact_mod_cast h.disc
  have e' := delta_sq d
  rw [← h.root] at e'
  have := h.pos
  unfold Quadratic
  apply mul_left_cancel₀ (show 4 * (a : ℂ) ≠ 0 by simp [h.pos.ne'])
  linear_combination e' + e

theorem unique (h : Form d z a b c) {c' : ℤ} (h' : Form d w a b c') : z = w := by
  have := h.pos
  apply UpperHalfPlane.ext
  exact mul_left_cancel₀ (by simp [h.pos.ne'] : 2 * (a : ℂ) ≠ 0)
    (add_right_cancel (h.root.trans h'.root.symm))

end Form
end CMJ
