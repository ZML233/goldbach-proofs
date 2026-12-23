import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMIntegral
import Conjectures.PaperProblems.SerreTorsionUniform.CMPreserve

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

open UpperHalfPlane Modular Matrix
open scoped MatrixGroups
noncomputable section
namespace CMJ

def kappa (d : ℕ) : ℤ := if d = 3 then 2 else if d = 4 ∨ d = 16 then 1 else 0
def second (d : ℕ) : ℤ := ((d % 2 : ℕ) ^ 2 + d) / 4
def degree (d : ℕ) := (kappa d ^ 2 - ((d % 2 : ℕ) : ℤ) * kappa d + second d).toNat

theorem table : ∀ d ∈ discriminants, 0 < d ∧
    4 * second d = ((d % 2 : ℕ) : ℤ)^2 + d ∧ (degree d).Prime ∧
    (degree d : ℤ) = kappa d ^ 2 - ↑(d % 2) * kappa d + second d := by
  decide +kernel

theorem self_isogeny {d : ℕ} (hd : d ∈ discriminants) :
    ∃ X : MatInt, IsIsogeny X (principal d) (principal d) ∧ X.det = degree d := by
  obtain ⟨hpos,eq,hp,hdg⟩ := table d hd
  let b : ℤ := ↑(d % 2)
  let X : MatInt := !![kappa d - b, -second d;1,kappa d]
  have he : X.det = degree d := by
    rw [hdg]
    simp [X,det_fin_two,b]
    ring
  have hdet : 0 < X.det := by rw [he]; exact_mod_cast hp.pos
  have hf : Form d (principal d) 1 b (second d) :=
    form_point hpos one_pos (by simpa [b] using eq)
  refine ⟨X,isIsogeny_iff_div_eq.mpr ((div_eq_iff (denom_ne_zero_of_det_pos hdet _)).mpr ?_),he⟩
  have h := hf.quad
  simp [Quadratic] at h
  simp [X]
  linear_combination -h

theorem principal_integral {d : ℕ} (hd : d ∈ discriminants) :
    IsIntegral ℤ (jInvariant (principal d)) := by
  have : Fact (degree d).Prime := ⟨(table d hd).2.2.1⟩
  obtain ⟨X,hX,hdet⟩ := self_isogeny hd
  exact integral_of_self_isogeny hX hdet

theorem candidates {z : ℍ} {q : ℚ} (ej : jInvariant z = ↑q) (hn : ¬NonCM z) :
    ∃ d ∈ discriminants, ∃ n : ℤ, q = ↑n ∧ jInvariant (principal d) = ↑n := by
  obtain ⟨d,hd,he⟩ := rational_principal ej hn
  have hi := principal_integral hd
  rw [he] at hi
  have hq : IsIntegral ℤ q := isIntegral_algebraMap_iff (B := ℂ) |>.mp (by simpa using hi)
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
  have eq : q = (n : ℚ) := by simpa using hn.symm
  exact ⟨d,hd,n,eq,by simpa [eq] using he⟩

end CMJ
