import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Tests

/-
SPDX-License-Identifier: Apache-2.0
Residue tables for detecting squares and cubes.
-/

/-
Modular certificates for the square and cube tests.
-/
namespace Neighbours.Check

lemma residue2_53599 : allBits 2 53599 bits53599 = true := by decide +kernel

lemma residue3_53599 : allBits 3 53599 bits53599 = true := by decide +kernel

lemma residue2_31680 : allBits 2 31680 bits31680 = true := by decide +kernel

lemma residue2_11339 : allBits 2 11339 bits11339 = true := by decide +kernel

lemma residue2_65231 : allBits 2 65231 bits65231 = true := by decide +kernel

lemma residue3_14319 : allBits 3 14319 bits14319 = true := by decide +kernel

lemma residue3_4087 : allBits 3 4087 bits4087 = true := by decide +kernel

lemma residue3_5767 : allBits 3 5767 bits5767 = true := by decide +kernel

lemma notSquare_ok (v : ℕ) (h : notSquare (v^2) = true) : False := by
  rw [notSquare,
    allBits_ok (by decide) residue2_31680 v,Bool.cond_true,
    allBits_ok (by decide) residue2_11339 v,Bool.cond_true,
    allBits_ok (by decide) residue2_65231 v,Bool.cond_true] at h
  exact gap_ok h v rfl

lemma notCube_ok (v : ℕ) (h : notCube (v^3) = true) : False := by
  rw [notCube,
    allBits_ok (by decide) residue3_14319 v,Bool.cond_true,
    allBits_ok (by decide) residue3_4087 v,Bool.cond_true,
    allBits_ok (by decide) residue3_5767 v,Bool.cond_true] at h
  exact gap_ok h v rfl

lemma reject_square (v : ℕ) (h : reject (v^2) = true) : False := by
  rw [reject,allBits_ok (by decide) residue2_53599 v,Bool.cond_true,Bool.and_eq_true] at h
  exact notSquare_ok v h.1

lemma reject_cube (v : ℕ) (h : reject (v^3) = true) : False := by
  rw [reject,allBits_ok (by decide) residue3_53599 v,Bool.cond_true,Bool.and_eq_true] at h
  exact notCube_ok v h.2

end Neighbours.Check
