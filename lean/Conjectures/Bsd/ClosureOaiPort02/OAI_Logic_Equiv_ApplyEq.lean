import Mathlib.Logic.Equiv.Defs

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/Logic/Equiv/ApplyEq.lean
   Original module: OAI.Logic.Equiv.ApplyEq -/
/-! Moving an equivalence from one side of an equation to the other. -/
section

namespace Equiv

/-- Move an equivalence on the left-hand side to its inverse on the right. -/
theorem apply_eq_iff_eq_symm {α β : Type*} (e : α ≃ β) {x : α} {y : β} :
    e x = y ↔ x = e.symm y :=
  e.eq_symm_apply.symm

end Equiv
