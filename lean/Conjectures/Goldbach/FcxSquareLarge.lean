import Conjectures.Goldbach.FcxBelow
import Conjectures.Goldbach.FcxSquareLarge.Reduction
import Conjectures.Goldbach.FcxSquareLarge.EndApply
import Conjectures.Goldbach.FcxSquareLarge.Builtn

/-
SPDX-License-Identifier: Apache-2.0
Fermat–Catalan solutions with a nontrivial square.
-/

theorem SquareLarge.remaining : SquareLarge.Remaining := by
  intro p hp hp' x y z hx hy hz hxy hxz hyz he hl
  exact EndGrid.close LargeProfile.Extended.pos_table
    (HighGrid.Verify.clear_all HighGrid.Verify.ndone HighGrid.Verify.nzero)
    (EndGrid.Verify.clear_all EndGrid.Verify.ndone EndGrid.Verify.nzero)
    hp hp' hx hy hz hxy hxz hyz he (by omega) le_rfl (by omega)

theorem Conjectures.Goldbach.FcxSquareLarge : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let table : Finset (ℕ × ℕ × ℕ) := {(1, 8, 9), (32, 49, 81), (169, 343, 512), (128, 4913, 5041), (243, 14641, 14884), (410338673, 443688652450511, 443689062789184), (2827145944, 4899400744681, 4902227890625), (794537372728, 234466010672089, 235260548044817), (11688200277601, 890888060733048, 902576261010649), (1406408618241, 2399506333156, 3805914951397)}
    ∀ x a y b z c : ℕ, sol x a y b z c → 1 < x → b = 2 → (x^a,y^b,z^c) ∈ table) := by
  intro sol table x a y b z c hs hx h
  subst b
  apply Conjectures.Goldbach.FcxBelow x a y 2 z c hs
  obtain ⟨_,hy,hz,ha,_,hc,ht,hxy,hl,he⟩ := hs
  have hy' : 1 < y := by
    by_contra! he'
    rw [show y = 1 by omega, one_pow] at hl
    have := Nat.one_lt_pow (show a ≠ 0 by omega) hx
    omega
  exact SquareLarge.bound SquareLarge.remaining hy' hx hz ha hc (by nlinarith only [ht]) hxy.symm hl
    ((Nat.add_comm _ _).trans he)
