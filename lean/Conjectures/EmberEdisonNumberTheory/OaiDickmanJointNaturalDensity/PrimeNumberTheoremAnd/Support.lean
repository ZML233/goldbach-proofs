import Mathlib.Algebra.Notation.Support

/-
Adapted from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/Erdos970/Mathlib/Algebra/Notation/Support.lean
Apache License 2.0.
-/

namespace Erdos970

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : Function.support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : Function.support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function

end Erdos970
