import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Tests

/-
SPDX-License-Identifier: Apache-2.0
Kernel checks for the ten ranges of the pure cube case.
-/

/-
Dyadic ranges for the factors of the cube root minus one.
-/
namespace Neighbours.Check

lemma rectangle0 : rectangle 1 256 128 = true := by decide +kernel

lemma rectangle1 : rectangle 2 128 128 = true := by decide +kernel

lemma rectangle2 : rectangle 4 32 128 = true := by decide +kernel

lemma rectangle3 : rectangle 8 16 128 = true := by decide +kernel

lemma rectangle4 : rectangle 16 4 128 = true := by decide +kernel

lemma rectangle5 : rectangle 32 2 128 = true := by decide +kernel

lemma rectangle6 : rectangle 64 1 64 = true := by decide +kernel

lemma rectangle7 : rectangle 128 1 32 = true := by decide +kernel

lemma rectangle8 : rectangle 256 1 8 = true := by decide +kernel

lemma rectangle9 : rectangle 512 1 4 = true := by decide +kernel

end Neighbours.Check
