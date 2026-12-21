import Conjectures.Goldbach.FcxBelow
import Conjectures.Goldbach.FcxSquareSum.Reduction

/-
SPDX-License-Identifier: Apache-2.0
Fermat–Catalan solutions with a nontrivial square.
-/

theorem Conjectures.Goldbach.FcxSquareSum : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let table : Finset (ℕ × ℕ × ℕ) := {(1, 8, 9), (32, 49, 81), (169, 343, 512), (128, 4913, 5041), (243, 14641, 14884), (410338673, 443688652450511, 443689062789184), (2827145944, 4899400744681, 4902227890625), (794537372728, 234466010672089, 235260548044817), (11688200277601, 890888060733048, 902576261010649), (1406408618241, 2399506333156, 3805914951397)}
    ∀ x a y b z c : ℕ, sol x a y b z c → 1 < x → c = 2 → (x^a,y^b,z^c) ∈ table) := by
  intro sol table x a y b z c hs hx h
  subst c
  apply Conjectures.Goldbach.FcxBelow x a y b z 2 hs
  obtain ⟨_,hy,hz,ha,hb,_,ht,hxy,hl,he⟩ := hs
  have hx' := Nat.one_lt_pow (show a ≠ 0 by omega) hx
  have hy' : 1 < y := by
    by_contra! he'
    rw [show y = 1 by omega, one_pow] at hl
    omega
  have hz' : 1 < z := by
    by_contra! he'
    rw [show z = 1 by omega, one_pow] at he
    omega
  have cp : Nat.Coprime (x^a) (y^b) := (hxy.pow_left _).pow_right _
  have hxz : Nat.Coprime x z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < a by omega),
      ← Nat.coprime_pow_right_iff (show 0 < 2 by decide), ← he, Nat.coprime_self_add_right]
    exact cp
  have hyz : Nat.Coprime y z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < b by omega),
      ← Nat.coprime_pow_right_iff (show 0 < 2 by decide), ← he, Nat.coprime_add_self_right]
    exact cp.symm
  exact SquareSum.bound hz' hx hy' ha hb (by nlinarith only [ht]) hxz.symm hyz.symm hxy he
