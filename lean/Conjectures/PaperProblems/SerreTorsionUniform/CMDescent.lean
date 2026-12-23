import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMChange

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

variable {d p m n : ℕ} {z w : ℍ} {a b c : ℤ} {s : Finset ℕ} {q : ℚ}

def Preserves (d : ℕ) (q : ℚ) (s : Finset ℕ) : Prop :=
  ∀ (p : ℕ), Nat.Prime p → p ∉ s → ∀ {z w : ℍ} {X : MatInt},
    jInvariant z ∈ orbit d → jInvariant w ∈ orbit d →
    IsIsogeny X z w → X.det = p → jInvariant z = ↑q → jInvariant w = ↑q

theorem Form.factor (h : Form d z ↑(p*m) b c) (hp : 0 < p) :
    ∃ (w : ℍ) (X : MatInt), Form d w ↑m b (↑p*c) ∧ IsIsogeny X z w ∧ X.det = p := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by exact_mod_cast h.pos : 0 < p*m)
  have pos : 0 < ((p : ℂ)*z).im := by simp [hp, z.im_pos]
  let w : ℍ := ⟨↑p*z,pos⟩
  refine ⟨w,!![(p : ℤ),0;0,1],⟨by exact_mod_cast hm,?_,?_⟩,?_,by simp [det_fin_two]⟩
  · rw [← h.disc, Nat.cast_mul]
    ring
  · have eq := h.root
    simp only [w]
    push_cast at eq
    linear_combination eq
  · rw [isIsogeny_iff_div_eq]
    simp [w]

theorem Form.ascend (h : Form d z ↑n b c) (hp : Preserves d q s)
    (avoid : ∀ p ∈ s, ¬p ∣ n) :
    jInvariant z = ↑q ↔ jInvariant (principal d) = ↑q := by
  induction n using Nat.strong_induction_on generalizing z b c with
  | ind n ih =>
    by_cases e : n = 1
    · subst n
      rw [Nat.cast_one] at h
      rw [h.principal_of_one]
    obtain ⟨p,prime,m,rfl⟩ := Nat.exists_prime_and_dvd e
    have hpos : 0 < p*m := by exact_mod_cast h.pos
    have hm := Nat.pos_of_mul_pos_left hpos
    have small : m < p*m := by nlinarith [prime.two_le]
    obtain ⟨w,X,hw,iso,det⟩ := h.factor prime.pos
    have good : p ∉ s := fun hmem => avoid p hmem (dvd_mul_right p m)
    have goodm : ∀ l ∈ s, ¬l ∣ m :=
      fun l hl dvd => avoid l hl (dvd_mul_of_dvd_right dvd p)
    rw [← ih m small hw goodm]
    exact ⟨hp p prime good h.mem hw.mem iso det, hp p prime good hw.mem h.mem
      iso.adjugate (by simpa [Matrix.det_adjugate] using det)⟩

theorem Form.principal_iff (h : Form d z a b c) (prim : Primitive a b c)
    (hs : ∀ p ∈ s, Nat.Prime p) (hp : Preserves d q s) :
    jInvariant z = ↑q ↔ jInvariant (principal d) = ↑q := by
  obtain ⟨w,n,B,C,hw,ej,avoid⟩ := h.avoid prim hs
  rw [ej]
  exact hw.ascend hp avoid

theorem Good.of_preserves (hd : 0 < d) (hs : ∀ p ∈ s, Nat.Prime p)
    (hp : Preserves d q s) (he : jInvariant (principal d) = ↑q) : Good d := by
  intro a b c ha eq prim
  have h := form_point hd (by omega : 0 < a) eq
  exact h.bound ha (((h.principal_iff prim hs hp).mpr he).trans he.symm)

theorem classification_of_preserves (hp : ∀ (d : ℕ) (q : ℚ),
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ Preserves d q s)
    (ej : jInvariant z = ↑q) (hn : ¬NonCM z) :
    ∃ d ∈ discriminants, jInvariant (principal d) = ↑q := by
  obtain ⟨d,a,b,c,h,prim⟩ := primitive_form hn
  obtain ⟨s,hs,stable⟩ := hp d q
  have he := (h.principal_iff prim hs stable).mp ej
  exact ⟨d,(Good.of_preserves h.dpos hs stable he).mem h.dge (discr_mod h.disc),he⟩

end CMJ
