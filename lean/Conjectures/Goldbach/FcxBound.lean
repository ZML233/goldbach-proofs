import Conjectures.Goldbach.FcxBound.FctCube8
import Conjectures.Goldbach.FcxBound.FctCube10
import Conjectures.Goldbach.FcxBound.Finish

/-
SPDX-License-Identifier: Apache-2.0
The uniform Fermat–Catalan height bound.
-/

theorem Conjectures.Goldbach.FcxBound : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    ∀ x a y b z c : ℕ, sol x a y b z c → z^c ≤ 902576261010649) := by
  intro sol x a y b z c hs
  obtain ⟨hx,hy,hz,ha,hb,hc,ht,hxy,hle,he⟩ := hs
  exact CombinedBound.bound CombinedBound.eight CombinedBound.ten
    x a y b z c hx hy hz ha hb hc ht hxy hle he
