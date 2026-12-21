import Conjectures.Goldbach.FcxSquareSmall.Finish
import Conjectures.Goldbach.FcxSquareSmall.Fulln
import Conjectures.Goldbach.FcxSquareSmall.Fullp
import Conjectures.Goldbach.FcxSquareSmall.ZeroFulln
import Conjectures.Goldbach.FcxSquareSmall.ZeroFullp
import Conjectures.Goldbach.FctLargepair

/-
SPDX-License-Identifier: Apache-2.0
Fermat–Catalan solutions with the smaller summand a nontrivial square.
-/

namespace SquareSmall

theorem complete : ∀ neg g, Clear neg g := by
  intro neg
  cases neg
  · exact Verify.clear_all Verify.pdone Verify.pzero
  exact Verify.clear_all Verify.ndone Verify.nzero

end SquareSmall

theorem Conjectures.Goldbach.FcxSquareSmall : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let table : Finset (ℕ × ℕ × ℕ) := {(1, 8, 9), (32, 49, 81), (169, 343, 512), (128, 4913, 5041), (243, 14641, 14884), (410338673, 443688652450511, 443689062789184), (2827145944, 4899400744681, 4902227890625), (794537372728, 234466010672089, 235260548044817), (11688200277601, 890888060733048, 902576261010649), (1406408618241, 2399506333156, 3805914951397)}
    ∀ x a y b z c : ℕ, sol x a y b z c → 1 < x → a = 2 → (x^a,y^b,z^c) ∈ table) := by
  intro sol table x a y b z c hs hx ha
  subst a
  apply Conjectures.Goldbach.FcxBelow x 2 y b z c hs
  obtain ⟨_,hy,hz,_,hb,hc,ht,hxy,hl,he⟩ := hs
  exact SquareSmall.bound SquareSmall.complete Conjectures.Goldbach.FctLargepair
    hx hy hz hb hc ht hxy hl he
