import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Group/Translation.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

def translation : AddChar R SL(2, R) where
  toFun t := ⟨!![1, t; 0, 1], by simp⟩
  map_zero_eq_one' := Subtype.ext one_fin_two.symm
  map_add_eq_mul' s t := Subtype.ext (show _ = !![1, s; 0, 1] * !![1, t; 0, 1] by simp [add_comm])

@[simp] theorem coe_translation (t : R) : (translation t).1 = !![1, t; 0, 1] := rfl

theorem inv_mul_translation_mul {γ : SL(2, R)} (zero : γ 1 0 = 0) (t : R) :
    γ⁻¹ * translation t * γ = translation (γ 1 1 ^ 2 * t) := by
  apply ext
  simp [adjugate_fin_two, vecMul, dotProduct, zero]
  grind [(det_fin_two γ.1).symm.trans γ.det_coe]

end Matrix.SpecialLinearGroup
