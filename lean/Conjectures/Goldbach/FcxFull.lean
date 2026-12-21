import Conjectures.Goldbach.FcxFull.FctCube8
import Conjectures.Goldbach.FcxFull.FctCube10
import Conjectures.Goldbach.FcxFull.Finish
import Conjectures.Goldbach.FcxFull.TableChecked
import Conjectures.Goldbach.FcxFull.Classify

/-
SPDX-License-Identifier: Apache-2.0
The Fermat–Catalan classification, in both directions.
-/

theorem Conjectures.Goldbach.FcxFull : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let listed := fun (x a y b z c : ℕ) =>
      (x = 1 ∧ 7 ≤ a ∧ y = 2 ∧ b = 3 ∧ z = 3 ∧ c = 2) ∨
      (x,a,y,b,z,c) ∈ ( {(2, 5, 7, 2, 3, 4), (13, 2, 7, 3, 2, 9), (2, 7, 17, 3, 71, 2), (3, 5, 11, 4, 122, 2), (17, 7, 76271, 3, 21063928, 2), (1414, 3, 2213459, 2, 65, 7), (9262, 3, 15312283, 2, 113, 7), (43, 8, 96222, 3, 30042907, 2), (33, 8, 1549034, 2, 15613, 3)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    ∀ x a y b z c : ℕ, (sol x a y b z c ↔ listed x a y b z c)) := by
  intro sol listed x a y b z c
  constructor
  · intro hs
    apply FullCheck.recover hs
    obtain ⟨hx,hy,hz,ha,hb,hc,ht,hxy,hle,he⟩ := hs
    have h := CombinedBound.bound CombinedBound.eight CombinedBound.ten
      x a y b z c hx hy hz ha hb hc ht hxy hle he
    exact FullCheck.finish FullCheck.checked hx hy hz ha hb hc ht hxy hle he h
  exact FullCheck.verify
