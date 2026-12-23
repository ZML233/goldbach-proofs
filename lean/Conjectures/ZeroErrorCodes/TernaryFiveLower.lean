import Conjectures.ZeroErrorCodes.TernaryFiveLower.Fibres
import Conjectures.ZeroErrorCodes.TernaryFiveLower.Cases

/-
移植自 Ada Folio (Pan Arabica Systems) 在 leaps-in-bounds 的数学证书。
原始来源：https://github.com/daniel-munro/leaps-in-bounds/pull/342
上游提交：2e82f63600246a2774522801c9978c3aa06b6fe6
数理依据：Kamps 与 van Lint (1967)；Östergård 与 Weakley (2002) 第 2 节。
保留原证书的归属；此版本适配冻结命题和平台的核验规则。

MIT License

Copyright (c) 2025 Daniel Munro

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# Why 26 tickets cannot cover the five-match football pool

Kamps and van Lint proved the optimum in 1967. This proof uses the
initial segment-count inequalities of Östergård and Weakley and a finite refutation
at size 26. The search checks occupancies through four coordinates.
-/


namespace TernaryFiveCertificate

open Fibres

theorem lower (C : Finset (Fin 5 → Fin 3)) (hc : IsCovering 1 C) :
    27 ≤ C.card := by
  by_contra hsmall
  obtain ⟨D, _, hcover, hsize⟩ := pad C hc (by omega)
  obtain ⟨q, hTotal, hSplit, hCap, hCover⟩ :=
    hierarchy (numeric D) ((numTotal D).trans hsize) (numCap D) (numCover D hcover)
  exact impossible q hTotal hSplit hCap hCover

end TernaryFiveCertificate

theorem Conjectures.ZeroErrorCodes.TernaryFiveLower : (by
  classical
  exact
    let dist : (n q : ℕ) → (Fin n → Fin q) → (Fin n → Fin q) → ℕ :=
      fun n q x y => (Finset.univ.filter (fun i => x i ≠ y i)).card
    let Covers : (n q : ℕ) → Finset (Fin n → Fin q) → Prop :=
      fun n q C => ∀ x : Fin n → Fin q, ∃ c ∈ C, dist n q x c ≤ 1
    ∀ C : Finset (Fin 5 → Fin 3), Covers 5 3 C → 27 ≤ C.card) := by
  classical
  change ∀ C : Finset (Fin 5 → Fin 3),
    TernaryFiveCertificate.Fibres.IsCovering 1 C → 27 ≤ C.card
  exact TernaryFiveCertificate.lower
