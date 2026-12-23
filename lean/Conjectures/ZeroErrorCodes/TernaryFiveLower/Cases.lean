import Conjectures.ZeroErrorCodes.TernaryFiveLower.Core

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

namespace TernaryFiveCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_3_0 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 2] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 2] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z9 : 3 ≤ 1 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z12 : 3 ≤ 2 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 0 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z18 : 3 ≤ 0 + (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) := (h.2 18 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z24 : 3 ≤ 1 + (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) := (h.2 24 (by decide)).1
  have z25 : 3 ≤ 0 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 9 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 15 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 16 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 22 (by decide)).2
  have z51 : (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 24 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 25 (by decide)).2
  have z57 : s 3 ≤ 0 := h.1 3 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z79 : s 25 ≤ 0 := h.1 25 (by decide)
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z84 : 0 ≤ s 3 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 z0) (Nat.add_le_add (Nat.mul_le_mul_left 35 z1) (Nat.mul_le_mul_left 56 z3))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 25 z9) (Nat.mul_le_mul_left 7 z11)) (Nat.add_le_add (Nat.mul_le_mul_left 56 z14) (Nat.mul_le_mul_left 77 z16)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 z18) (Nat.add_le_add z23 (Nat.mul_le_mul_left 38 z24))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 31 z25) (Nat.mul_le_mul_left 22 z29)) (Nat.add_le_add (Nat.mul_le_mul_left 21 z31) (Nat.mul_le_mul_left 26 z34))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 z35) (Nat.add_le_add (Nat.mul_le_mul_left 73 z37) (Nat.mul_le_mul_left 16 z40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 z42) (Nat.mul_le_mul_left 51 z48)) (Nat.add_le_add (Nat.mul_le_mul_left 7 z49) (Nat.mul_le_mul_left 112 z57)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 104 z68) (Nat.add_le_add (Nat.mul_le_mul_left 112 z72) (Nat.mul_le_mul_left 144 z79))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 188 z89) (Nat.mul_le_mul_left 18 z91)) (Nat.add_le_add (Nat.mul_le_mul_left 70 z103) (Nat.mul_le_mul_left 252 c0))))))
    clear * - cut
    omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 z4) (Nat.add_le_add (Nat.mul_le_mul_left 105 z7) (Nat.mul_le_mul_left 105 z8))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 157 z10) (Nat.mul_le_mul_left 3 z12)) (Nat.add_le_add (Nat.mul_le_mul_left 108 z15) (Nat.mul_le_mul_left 24 z21)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 z22) (Nat.add_le_add (Nat.mul_le_mul_left 245 z27) (Nat.mul_le_mul_left 101 z28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 z29) (Nat.mul_le_mul_left 46 z30)) (Nat.add_le_add (Nat.mul_le_mul_left 46 z36) (Nat.mul_le_mul_left 21 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 z41) (Nat.add_le_add (Nat.mul_le_mul_left 146 z43) (Nat.mul_le_mul_left 27 z51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 z52) (Nat.mul_le_mul_left 292 z62)) (Nat.add_le_add (Nat.mul_le_mul_left 198 z82) (Nat.mul_le_mul_left 308 z83)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 300 z84) (Nat.add_le_add (Nat.mul_le_mul_left 90 z90) (Nat.mul_le_mul_left 110 z95))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 294 z99) (Nat.mul_le_mul_left 44 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 202 z106) (Nat.mul_le_mul_left 706 c0))))))
    clear * - cut
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_3_1 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 1, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 1, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 0 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z18 : 3 ≤ 0 + (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) := (h.2 18 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 9 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 15 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 16 (by decide)).2
  have z45 : (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 18 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z55 : s 1 ≤ 0 := h.1 1 (by decide)
  have z57 : s 3 ≤ 0 := h.1 3 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z64 : s 10 ≤ 0 := h.1 10 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z69 : s 15 ≤ 0 := h.1 15 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z76 : s 22 ≤ 0 := h.1 22 (by decide)
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z96 : 0 ≤ s 15 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 z0) (Nat.add_le_add (Nat.mul_le_mul_left 22 z1) (Nat.mul_le_mul_left 28 z3))) (Nat.add_le_add (Nat.mul_le_mul_left 4 z11) (Nat.add_le_add (Nat.mul_le_mul_left 28 z14) (Nat.mul_le_mul_left 19 z16)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 z18) (Nat.add_le_add (Nat.mul_le_mul_left 19 z26) (Nat.mul_le_mul_left 15 z29))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z31) (Nat.mul_le_mul_left 35 z35)) (Nat.add_le_add (Nat.mul_le_mul_left 15 z36) (Nat.mul_le_mul_left 3 z37))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35 z42) (Nat.add_le_add (Nat.mul_le_mul_left 3 z47) (Nat.mul_le_mul_left 6 z48))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 38 z49) (Nat.mul_le_mul_left 62 z55)) (Nat.add_le_add (Nat.mul_le_mul_left 86 z57) (Nat.mul_le_mul_left 24 z64)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 z68) (Nat.add_le_add (Nat.mul_le_mul_left 62 z72) (Nat.mul_le_mul_left 24 z74))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 z89) (Nat.mul_le_mul_left 66 z96)) (Nat.add_le_add (Nat.mul_le_mul_left 88 z103) (Nat.mul_le_mul_left 126 c0))))))
    clear * - cut
    omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 z4) (Nat.add_le_add (Nat.mul_le_mul_left 17 z8) (Nat.mul_le_mul_left 38 z10))) (Nat.add_le_add (Nat.mul_le_mul_left 17 z15) (Nat.add_le_add (Nat.mul_le_mul_left 3 z20) (Nat.mul_le_mul_left 26 z21)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z22) (Nat.add_le_add (Nat.mul_le_mul_left 29 z27) (Nat.mul_le_mul_left 14 z28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z30) (Nat.mul_le_mul_left 10 z36)) (Nat.add_le_add (Nat.mul_le_mul_left 13 z38) (Nat.mul_le_mul_left 23 z40))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z41) (Nat.add_le_add (Nat.mul_le_mul_left 16 z43) (Nat.mul_le_mul_left 43 z45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 z50) (Nat.mul_le_mul_left 34 z62)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z69) (Nat.mul_le_mul_left 28 z76)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z82) (Nat.add_le_add (Nat.mul_le_mul_left 36 z83) (Nat.mul_le_mul_left 50 z90))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 z95) (Nat.mul_le_mul_left 96 z99)) (Nat.add_le_add (Nat.mul_le_mul_left 70 z101) (Nat.mul_le_mul_left 130 c0))))))
    clear * - cut
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_3_2 : ¬ Possible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 0, 1, 2] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 0, 1, 2] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 0 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 1 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 1 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z6 : 3 ≤ 1 + (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) := (h.2 6 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z9 : 3 ≤ 0 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 1 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z12 : 3 ≤ 1 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 1 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 1 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z19 : 3 ≤ 0 + (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) := (h.2 19 (by decide)).1
  have z22 : 3 ≤ 1 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 9 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 4 (by decide)).2
  have z32 : (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 5 (by decide)).2
  have z33 : (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 6 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 7 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 9 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z39 : (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 12 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 13 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 15 (by decide)).2
  have z46 : (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 19 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 22 (by decide)).2
  have z54 : s 0 ≤ 0 := h.1 0 (by decide)
  have z71 : s 17 ≤ 1 := h.1 17 (by decide)
  have z73 : s 19 ≤ 0 := h.1 19 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z75 : s 21 ≤ 0 := h.1 21 (by decide)
  have z78 : s 24 ≤ 0 := h.1 24 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z100 : 0 ≤ s 19 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z102 : 0 ≤ s 21 := Nat.zero_le _
  have z105 : 0 ≤ s 24 := Nat.zero_le _
  by_cases c0 : s 1 ≤ 0
  · by_cases c1 : s 2 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z0) (Nat.mul_le_mul_left 5 z1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z2) (Nat.add_le_add (Nat.mul_le_mul_left 2 z12) (Nat.mul_le_mul_left 2 z15)))) (Nat.add_le_add (Nat.add_le_add z22 z30) (Nat.add_le_add z31 (Nat.add_le_add z32 (Nat.mul_le_mul_left 2 z33))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z34 (Nat.mul_le_mul_left 4 z36)) (Nat.add_le_add z40 (Nat.add_le_add (Nat.mul_le_mul_left 10 z54) (Nat.mul_le_mul_left 2 z71)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z73) (Nat.mul_le_mul_left 4 z74)) (Nat.add_le_add (Nat.mul_le_mul_left 2 z75) (Nat.add_le_add (Nat.mul_le_mul_left 16 c0) (Nat.mul_le_mul_left 16 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 2 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 z3) (Nat.add_le_add (Nat.mul_le_mul_left 12 z4) (Nat.mul_le_mul_left 9 z6))) (Nat.add_le_add (Nat.mul_le_mul_left 4 z7) (Nat.add_le_add (Nat.mul_le_mul_left 20 z9) (Nat.mul_le_mul_left 3 z10)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z14) (Nat.add_le_add (Nat.mul_le_mul_left 4 z19) (Nat.mul_le_mul_left 24 z27))) (Nat.add_le_add (Nat.mul_le_mul_left 29 z28) (Nat.add_le_add (Nat.mul_le_mul_left 29 z29) z38)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 z39) (Nat.add_le_add (Nat.mul_le_mul_left 7 z42) (Nat.mul_le_mul_left 8 z49))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z78) (Nat.add_le_add (Nat.mul_le_mul_left 68 z81) (Nat.mul_le_mul_left 88 z82)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z89) (Nat.add_le_add (Nat.mul_le_mul_left 4 z90) (Nat.mul_le_mul_left 26 z100))) (Nat.add_le_add (Nat.mul_le_mul_left 26 z101) (Nat.add_le_add (Nat.mul_le_mul_left 14 z102) (Nat.mul_le_mul_left 112 c1))))))
      clear * - cut
      omega
  · have c0 : 1 ≤ s 1 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z3) (Nat.mul_le_mul_left 3 z6)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z9) (Nat.add_le_add z11 (Nat.mul_le_mul_left 4 z13)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z16) (Nat.add_le_add (Nat.mul_le_mul_left 4 z27) (Nat.mul_le_mul_left 7 z28))) (Nat.add_le_add (Nat.mul_le_mul_left 3 z29) (Nat.add_le_add (Nat.mul_le_mul_left 7 z37) (Nat.mul_le_mul_left 5 z39))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z42) (Nat.mul_le_mul_left 4 z46)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z81) (Nat.add_le_add (Nat.mul_le_mul_left 16 z83) (Nat.mul_le_mul_left 4 z90)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z91) (Nat.add_le_add (Nat.mul_le_mul_left 22 z100) (Nat.mul_le_mul_left 6 z101))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z102) (Nat.add_le_add (Nat.mul_le_mul_left 2 z105) (Nat.mul_le_mul_left 32 c0))))))
    clear * - cut
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_3_3 : ¬ Possible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 1, 1, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 1, 1, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 0 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 1 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 1 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z5 : 3 ≤ 1 + (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) := (h.2 5 (by decide)).1
  have z6 : 3 ≤ 1 + (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) := (h.2 6 (by decide)).1
  have z9 : 3 ≤ 0 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 1 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z12 : 3 ≤ 1 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 1 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 1 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z17 : 3 ≤ 1 + (2 * s 17 + (s 8 + (s 11 + (s 14 + (s 15 + (s 16 + (s 26 + 0))))))) := (h.2 17 (by decide)).1
  have z19 : 3 ≤ 0 + (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) := (h.2 19 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z22 : 3 ≤ 1 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z25 : 3 ≤ 1 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 4 (by decide)).2
  have z32 : (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 5 (by decide)).2
  have z33 : (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 6 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 9 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z39 : (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 12 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 15 (by decide)).2
  have z46 : (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 19 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 25 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 26 (by decide)).2
  have z54 : s 0 ≤ 0 := h.1 0 (by decide)
  have z73 : s 19 ≤ 0 := h.1 19 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z75 : s 21 ≤ 0 := h.1 21 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z88 : 0 ≤ s 7 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z92 : 0 ≤ s 11 := Nat.zero_le _
  have z96 : 0 ≤ s 15 := Nat.zero_le _
  have z100 : 0 ≤ s 19 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z102 : 0 ≤ s 21 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  have z107 : 0 ≤ s 26 := Nat.zero_le _
  by_cases c0 : s 2 ≤ 0
  · by_cases c1 : s 1 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 z0) (Nat.add_le_add (Nat.mul_le_mul_left 63 z1) (Nat.mul_le_mul_left 63 z2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 z12) (Nat.mul_le_mul_left 17 z15)) (Nat.add_le_add (Nat.mul_le_mul_left 6 z22) (Nat.mul_le_mul_left 6 z23)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 z30) (Nat.add_le_add (Nat.mul_le_mul_left 16 z31) (Nat.mul_le_mul_left 16 z32))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 z33) (Nat.mul_le_mul_left 10 z34)) (Nat.add_le_add (Nat.mul_le_mul_left 10 z35) (Nat.mul_le_mul_left 46 z36))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z37) (Nat.add_le_add (Nat.mul_le_mul_left 5 z38) (Nat.mul_le_mul_left 2 z40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z41) (Nat.mul_le_mul_left 146 z54)) (Nat.add_le_add (Nat.mul_le_mul_left 64 z73) (Nat.mul_le_mul_left 64 z74)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 z75) (Nat.add_le_add (Nat.mul_le_mul_left 18 z90) (Nat.mul_le_mul_left 8 z96))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z106) (Nat.mul_le_mul_left 4 z107)) (Nat.add_le_add (Nat.mul_le_mul_left 204 c0) (Nat.mul_le_mul_left 204 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 1 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z3 (Nat.add_le_add (Nat.mul_le_mul_left 8 z5) z6)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z9) (Nat.add_le_add (Nat.mul_le_mul_left 4 z11) (Nat.mul_le_mul_left 16 z13)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z16) (Nat.add_le_add (Nat.mul_le_mul_left 24 z20) (Nat.mul_le_mul_left 11 z22))) (Nat.add_le_add (Nat.mul_le_mul_left 11 z25) (Nat.add_le_add (Nat.mul_le_mul_left 36 z28) (Nat.mul_le_mul_left 40 z37))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 z39) (Nat.add_le_add (Nat.mul_le_mul_left 3 z42) (Nat.mul_le_mul_left 32 z46))) (Nat.add_le_add (Nat.mul_le_mul_left 17 z50) (Nat.add_le_add (Nat.mul_le_mul_left 9 z53) (Nat.mul_le_mul_left 26 z81)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z88) (Nat.add_le_add (Nat.mul_le_mul_left 34 z90) (Nat.mul_le_mul_left 112 z91))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 94 z100) (Nat.mul_le_mul_left 6 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 16 z102) (Nat.mul_le_mul_left 144 c1))))))
      clear * - cut
      omega
  · have c0 : 1 ≤ s 2 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z3 (Nat.add_le_add (Nat.mul_le_mul_left 8 z4) z6)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z9) (Nat.add_le_add (Nat.mul_le_mul_left 4 z10) (Nat.mul_le_mul_left 16 z14)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z17) (Nat.add_le_add (Nat.mul_le_mul_left 24 z19) (Nat.mul_le_mul_left 11 z23))) (Nat.add_le_add (Nat.mul_le_mul_left 11 z26) (Nat.add_le_add (Nat.mul_le_mul_left 36 z29) (Nat.mul_le_mul_left 40 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 z39) (Nat.add_le_add (Nat.mul_le_mul_left 3 z42) (Nat.mul_le_mul_left 32 z47))) (Nat.add_le_add (Nat.mul_le_mul_left 17 z49) (Nat.add_le_add (Nat.mul_le_mul_left 9 z52) (Nat.mul_le_mul_left 26 z81)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z89) (Nat.add_le_add (Nat.mul_le_mul_left 34 z90) (Nat.mul_le_mul_left 112 z92))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z100) (Nat.mul_le_mul_left 94 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 16 z102) (Nat.mul_le_mul_left 144 c0))))))
    clear * - cut
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_3_4 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 6, 0, 1, 0, 1, 1, 0, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 6, 0, 1, 0, 1, 1, 0, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z9 : 3 ≤ 1 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 0 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z24 : 3 ≤ 1 + (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) := (h.2 24 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 9 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 15 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 16 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z51 : (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 24 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 26 (by decide)).2
  have z55 : s 1 ≤ 0 := h.1 1 (by decide)
  have z57 : s 3 ≤ 0 := h.1 3 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z64 : s 10 ≤ 0 := h.1 10 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z69 : s 15 ≤ 0 := h.1 15 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z76 : s 22 ≤ 0 := h.1 22 (by decide)
  have z79 : s 25 ≤ 0 := h.1 25 (by decide)
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z84 : 0 ≤ s 3 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z96 : 0 ≤ s 15 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 z0) (Nat.add_le_add (Nat.mul_le_mul_left 10 z2) (Nat.mul_le_mul_left 32 z3))) (Nat.add_le_add z4 (Nat.add_le_add z7 (Nat.mul_le_mul_left 10 z9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z14) (Nat.add_le_add (Nat.mul_le_mul_left 37 z16) z21)) (Nat.add_le_add (Nat.add_le_add z24 (Nat.mul_le_mul_left 37 z26)) (Nat.add_le_add (Nat.mul_le_mul_left 40 z35) (Nat.mul_le_mul_left 26 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35 z40) (Nat.add_le_add (Nat.mul_le_mul_left 40 z42) (Nat.mul_le_mul_left 35 z50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 58 z55) (Nat.mul_le_mul_left 112 z57)) (Nat.add_le_add (Nat.mul_le_mul_left 58 z72) (Nat.mul_le_mul_left 76 z79)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z89) (Nat.add_le_add (Nat.mul_le_mul_left 14 z91) (Nat.mul_le_mul_left 32 z95))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z96) (Nat.mul_le_mul_left 14 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 68 z103) (Nat.mul_le_mul_left 144 c0))))))
    clear * - cut
    omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 z8) (Nat.add_le_add (Nat.mul_le_mul_left 26 z11) (Nat.mul_le_mul_left 35 z13))) (Nat.add_le_add (Nat.mul_le_mul_left 40 z15) (Nat.add_le_add (Nat.mul_le_mul_left 35 z23) (Nat.mul_le_mul_left 46 z27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 z29) (Nat.add_le_add (Nat.mul_le_mul_left 32 z30) z31)) (Nat.add_le_add (Nat.add_le_add z34 (Nat.mul_le_mul_left 10 z36)) (Nat.add_le_add (Nat.mul_le_mul_left 32 z41) (Nat.mul_le_mul_left 37 z43))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z48 (Nat.add_le_add z51 (Nat.mul_le_mul_left 37 z53))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z62) (Nat.mul_le_mul_left 14 z64)) (Nat.add_le_add (Nat.mul_le_mul_left 32 z68) (Nat.mul_le_mul_left 32 z69)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 z74) (Nat.add_le_add (Nat.mul_le_mul_left 68 z76) (Nat.mul_le_mul_left 58 z82))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 112 z84) (Nat.mul_le_mul_left 58 z99)) (Nat.add_le_add (Nat.mul_le_mul_left 76 z106) (Nat.mul_le_mul_left 144 c0))))))
    clear * - cut
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_3_5 : ¬ Possible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 6, 0, 0, 0, 1, 1, 0, 1, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 6, 0, 0, 0, 1, 1, 0, 1, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 0 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 1 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 1 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z5 : 3 ≤ 1 + (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) := (h.2 5 (by decide)).1
  have z6 : 3 ≤ 1 + (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) := (h.2 6 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 1 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z9 : 3 ≤ 0 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 1 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z12 : 3 ≤ 1 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 1 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 1 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z17 : 3 ≤ 1 + (2 * s 17 + (s 8 + (s 11 + (s 14 + (s 15 + (s 16 + (s 26 + 0))))))) := (h.2 17 (by decide)).1
  have z19 : 3 ≤ 0 + (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) := (h.2 19 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z22 : 3 ≤ 1 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z25 : 3 ≤ 1 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 10 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 4 (by decide)).2
  have z32 : (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 5 (by decide)).2
  have z33 : (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 6 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 10 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z39 : (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 12 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 15 (by decide)).2
  have z46 : (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 19 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 20 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 25 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 26 (by decide)).2
  have z54 : s 0 ≤ 0 := h.1 0 (by decide)
  have z63 : s 9 ≤ 0 := h.1 9 (by decide)
  have z73 : s 19 ≤ 0 := h.1 19 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z75 : s 21 ≤ 0 := h.1 21 (by decide)
  have z78 : s 24 ≤ 0 := h.1 24 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z92 : 0 ≤ s 11 := Nat.zero_le _
  have z100 : 0 ≤ s 19 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z102 : 0 ≤ s 21 := Nat.zero_le _
  have z105 : 0 ≤ s 24 := Nat.zero_le _
  by_cases c0 : s 1 ≤ 0
  · by_cases c1 : s 2 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 z0) (Nat.add_le_add (Nat.mul_le_mul_left 18 z1) (Nat.mul_le_mul_left 18 z2))) (Nat.add_le_add (Nat.mul_le_mul_left 5 z12) (Nat.add_le_add (Nat.mul_le_mul_left 5 z15) z22))) (Nat.add_le_add (Nat.add_le_add z23 (Nat.add_le_add z25 z26)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z30) (Nat.mul_le_mul_left 4 z31)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z32) (Nat.mul_le_mul_left 3 z33))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z34) (Nat.add_le_add (Nat.mul_le_mul_left 4 z35) (Nat.mul_le_mul_left 12 z36))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z37) (Nat.add_le_add (Nat.mul_le_mul_left 2 z38) (Nat.mul_le_mul_left 42 z54)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 z73) (Nat.add_le_add (Nat.mul_le_mul_left 18 z74) (Nat.mul_le_mul_left 4 z75))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z78) (Nat.mul_le_mul_left 6 z90)) (Nat.add_le_add (Nat.mul_le_mul_left 56 c0) (Nat.mul_le_mul_left 56 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 2 := Nat.lt_of_not_ge c1
      by_cases c2 : s 10 ≤ 0
      · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z3) (Nat.mul_le_mul_left 3 z6)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z9) (Nat.mul_le_mul_left 5 z10))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 z19) (Nat.mul_le_mul_left 2 z23)) (Nat.add_le_add (Nat.mul_le_mul_left 2 z26) (Nat.add_le_add (Nat.mul_le_mul_left 7 z27) (Nat.mul_le_mul_left 5 z29))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z39) (Nat.mul_le_mul_left 2 z42)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z47) (Nat.mul_le_mul_left 3 z49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z52) (Nat.mul_le_mul_left 10 z73)) (Nat.add_le_add (Nat.mul_le_mul_left 10 z81) (Nat.add_le_add (Nat.mul_le_mul_left 20 c1) (Nat.mul_le_mul_left 20 c2))))))
        clear * - cut
        omega
      · have c2 : 1 ≤ s 10 := Nat.lt_of_not_ge c2
        have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z4) (Nat.mul_le_mul_left 3 z7)) (Nat.add_le_add z14 (Nat.add_le_add z17 (Nat.mul_le_mul_left 7 z28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z29) (Nat.add_le_add z30 z33)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z37) (Nat.add_le_add (Nat.mul_le_mul_left 3 z38) z49)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z52 (Nat.mul_le_mul_left 12 z81)) (Nat.add_le_add (Nat.mul_le_mul_left 14 z82) (Nat.add_le_add (Nat.mul_le_mul_left 6 z90) (Nat.mul_le_mul_left 10 z92)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 z100) (Nat.add_le_add (Nat.mul_le_mul_left 6 z101) (Nat.mul_le_mul_left 2 z102))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z105) (Nat.add_le_add (Nat.mul_le_mul_left 16 c1) (Nat.mul_le_mul_left 16 c2))))))
        clear * - cut
        omega
  · have c0 : 1 ≤ s 1 := Nat.lt_of_not_ge c0
    by_cases c1 : s 11 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z3) (Nat.mul_le_mul_left 2 z6)) (Nat.add_le_add (Nat.mul_le_mul_left 7 z9) (Nat.mul_le_mul_left 5 z11))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z20) (Nat.mul_le_mul_left 3 z22)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z25) (Nat.add_le_add (Nat.mul_le_mul_left 3 z27) (Nat.mul_le_mul_left 5 z28))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z39) (Nat.mul_le_mul_left 3 z42)) (Nat.add_le_add (Nat.mul_le_mul_left 7 z46) (Nat.mul_le_mul_left 2 z50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z53) (Nat.mul_le_mul_left 10 z63)) (Nat.add_le_add (Nat.mul_le_mul_left 10 z100) (Nat.add_le_add (Nat.mul_le_mul_left 20 c0) (Nat.mul_le_mul_left 20 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 11 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z5) (Nat.mul_le_mul_left 3 z8)) (Nat.add_le_add z13 (Nat.add_le_add z16 (Nat.mul_le_mul_left 3 z28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 z29) (Nat.add_le_add z30 z33)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z37) (Nat.add_le_add (Nat.mul_le_mul_left 3 z38) z50)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z53 (Nat.mul_le_mul_left 12 z81)) (Nat.add_le_add (Nat.mul_le_mul_left 14 z83) (Nat.add_le_add (Nat.mul_le_mul_left 6 z90) (Nat.mul_le_mul_left 10 z91)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z100) (Nat.add_le_add (Nat.mul_le_mul_left 12 z101) (Nat.mul_le_mul_left 2 z102))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z105) (Nat.add_le_add (Nat.mul_le_mul_left 16 c0) (Nat.mul_le_mul_left 16 c1))))))
      clear * - cut
      omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_3_6 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 3, 0, 5, 0, 1, 0, 1, 1, 0, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 3, 0, 5, 0, 1, 0, 1, 1, 0, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z9 : 3 ≤ 1 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 0 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z18 : 3 ≤ 0 + (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) := (h.2 18 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z24 : 3 ≤ 1 + (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) := (h.2 24 (by decide)).1
  have z25 : 3 ≤ 0 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 9 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 10 := (h.2 15 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 16 (by decide)).2
  have z45 : (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 18 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z51 : (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 24 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 25 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 26 (by decide)).2
  have z55 : s 1 ≤ 0 := h.1 1 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z69 : s 15 ≤ 0 := h.1 15 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z76 : s 22 ≤ 0 := h.1 22 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z84 : 0 ≤ s 3 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z92 : 0 ≤ s 11 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · by_cases c1 : s 2 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 184 z0) (Nat.add_le_add (Nat.mul_le_mul_left 155 z1) (Nat.mul_le_mul_left 219 z2))) (Nat.add_le_add (Nat.mul_le_mul_left 24 z11) (Nat.add_le_add (Nat.mul_le_mul_left 126 z13) (Nat.mul_le_mul_left 56 z16)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 z21) (Nat.add_le_add (Nat.mul_le_mul_left 16 z22) (Nat.mul_le_mul_left 10 z23))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z25) (Nat.mul_le_mul_left 80 z30)) (Nat.add_le_add (Nat.mul_le_mul_left 69 z31) (Nat.mul_le_mul_left 79 z34))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 z36) (Nat.add_le_add (Nat.mul_le_mul_left 175 z37) (Nat.mul_le_mul_left 80 z41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 z45) z47) (Nat.add_le_add (Nat.mul_le_mul_left 25 z51) (Nat.mul_le_mul_left 390 z55)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 140 z62) (Nat.add_le_add (Nat.mul_le_mul_left 20 z69) (Nat.mul_le_mul_left 170 z72))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 z74) (Nat.mul_le_mul_left 160 z76)) (Nat.add_le_add (Nat.mul_le_mul_left 640 c0) (Nat.mul_le_mul_left 800 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 2 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 z3) (Nat.add_le_add (Nat.mul_le_mul_left 16 z4) (Nat.mul_le_mul_left 29 z7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 z9) (Nat.mul_le_mul_left 47 z10)) (Nat.add_le_add (Nat.mul_le_mul_left 48 z14) (Nat.mul_le_mul_left 32 z18)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 z23) (Nat.add_le_add (Nat.mul_le_mul_left 22 z24) (Nat.mul_le_mul_left 67 z27))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 43 z28) (Nat.mul_le_mul_left 105 z29)) (Nat.add_le_add (Nat.mul_le_mul_left 16 z35) (Nat.mul_le_mul_left 16 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 z40) (Nat.add_le_add (Nat.mul_le_mul_left 16 z42) (Nat.mul_le_mul_left 45 z48))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 z49) (Nat.mul_le_mul_left 15 z52)) (Nat.add_le_add (Nat.mul_le_mul_left 44 z68) (Nat.mul_le_mul_left 192 z81)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 166 z82) (Nat.add_le_add (Nat.mul_le_mul_left 108 z89) (Nat.mul_le_mul_left 32 z92))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z99) (Nat.mul_le_mul_left 80 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 122 z103) (Nat.mul_le_mul_left 352 c1))))))
      clear * - cut
      omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z4 (Nat.add_le_add (Nat.mul_le_mul_left 8 z7) (Nat.mul_le_mul_left 49 z8))) (Nat.add_le_add (Nat.mul_le_mul_left 71 z10) (Nat.add_le_add (Nat.mul_le_mul_left 49 z15) (Nat.mul_le_mul_left 41 z20)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41 z21) (Nat.add_le_add (Nat.mul_le_mul_left 34 z24) (Nat.mul_le_mul_left 140 z27))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z29) (Nat.mul_le_mul_left 80 z36)) (Nat.add_le_add (Nat.mul_le_mul_left 10 z40) (Nat.mul_le_mul_left 52 z43))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 98 z45) (Nat.add_le_add (Nat.mul_le_mul_left 18 z50) (Nat.mul_le_mul_left 14 z52))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 z53) (Nat.mul_le_mul_left 28 z62)) (Nat.add_le_add (Nat.mul_le_mul_left 92 z82) (Nat.mul_le_mul_left 114 z83)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 98 z84) (Nat.add_le_add (Nat.mul_le_mul_left 278 z90) (Nat.mul_le_mul_left 28 z95))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 300 z99) (Nat.mul_le_mul_left 112 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 84 z106) (Nat.mul_le_mul_left 490 c0))))))
    clear * - cut
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_3_7 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z5 : 3 ≤ 2 + (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) := (h.2 5 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z25 : 3 ≤ 0 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 8 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 9 := (h.2 14 (by decide)).2
  have z45 : (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 18 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 25 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 26 (by decide)).2
  have z57 : s 3 ≤ 0 := h.1 3 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z79 : s 25 ≤ 0 := h.1 25 (by decide)
  have z84 : 0 ≤ s 3 := Nat.zero_le _
  have z88 : 0 ≤ s 7 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z102 : 0 ≤ s 21 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 5 ≤ 0
  · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z2) (Nat.add_le_add (Nat.mul_le_mul_left 6 z3) (Nat.mul_le_mul_left 8 z4))) (Nat.add_le_add (Nat.mul_le_mul_left 6 z5) (Nat.add_le_add (Nat.mul_le_mul_left 6 z8) (Nat.mul_le_mul_left 9 z10)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z14) (Nat.add_le_add (Nat.mul_le_mul_left 5 z23) (Nat.mul_le_mul_left 9 z25))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z27) (Nat.mul_le_mul_left 5 z28)) (Nat.add_le_add (Nat.mul_le_mul_left 9 z34) (Nat.mul_le_mul_left 6 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 z40) (Nat.add_le_add (Nat.mul_le_mul_left 8 z47) (Nat.mul_le_mul_left 3 z48))) (Nat.add_le_add (Nat.mul_le_mul_left 5 z49) (Nat.add_le_add (Nat.mul_le_mul_left 6 z53) (Nat.mul_le_mul_left 20 z57)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z62) (Nat.add_le_add (Nat.mul_le_mul_left 8 z68) (Nat.mul_le_mul_left 2 z91))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 z99) (Nat.mul_le_mul_left 18 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 2 z106) (Nat.mul_le_mul_left 48 c0))))))
    clear * - cut
    omega
  · have c0 : 1 ≤ s 5 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 z0) (Nat.add_le_add (Nat.mul_le_mul_left 2 z1) (Nat.mul_le_mul_left 3 z7))) (Nat.add_le_add (Nat.mul_le_mul_left 3 z11) (Nat.add_le_add (Nat.mul_le_mul_left 3 z13) (Nat.mul_le_mul_left 6 z20)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z21) (Nat.add_le_add (Nat.mul_le_mul_left 4 z22) (Nat.mul_le_mul_left 5 z26))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z29) (Nat.mul_le_mul_left 4 z30)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z31) (Nat.mul_le_mul_left 6 z35))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z37) (Nat.add_le_add (Nat.mul_le_mul_left 2 z41) (Nat.mul_le_mul_left 6 z45))) (Nat.add_le_add (Nat.mul_le_mul_left 8 z50) (Nat.add_le_add (Nat.mul_le_mul_left 2 z52) (Nat.mul_le_mul_left 4 z72)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z79) (Nat.add_le_add (Nat.mul_le_mul_left 2 z84) (Nat.mul_le_mul_left 4 z88))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 z89) (Nat.mul_le_mul_left 6 z95)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z102) (Nat.mul_le_mul_left 30 c0))))))
    clear * - cut
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_3_8 : ¬ Possible 3 [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 1 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z5 : 3 ≤ 1 + (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) := (h.2 5 (by decide)).1
  have z6 : 3 ≤ 1 + (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) := (h.2 6 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z9 : 3 ≤ 1 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z12 : 3 ≤ 1 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z18 : 3 ≤ 0 + (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) := (h.2 18 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z24 : 3 ≤ 1 + (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) := (h.2 24 (by decide)).1
  have z25 : 3 ≤ 0 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 10 := (h.2 3 (by decide)).2
  have z32 : (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 5 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 16 (by decide)).2
  have z45 : (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 18 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z51 : (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 24 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 25 (by decide)).2
  have z55 : s 1 ≤ 0 := h.1 1 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z76 : s 22 ≤ 0 := h.1 22 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z87 : 0 ≤ s 6 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z92 : 0 ≤ s 11 := Nat.zero_le _
  have z97 : 0 ≤ s 16 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · by_cases c1 : s 2 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z0) (Nat.mul_le_mul_left 5 z1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 z2) z13)) (Nat.add_le_add (Nat.add_le_add z21 z22) (Nat.add_le_add z23 (Nat.add_le_add z25 (Nat.mul_le_mul_left 2 z30))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z32) (Nat.mul_le_mul_left 3 z34)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z37) (Nat.add_le_add (Nat.mul_le_mul_left 2 z45) (Nat.mul_le_mul_left 2 z47)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 z55) (Nat.mul_le_mul_left 6 z76)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z97) (Nat.add_le_add (Nat.mul_le_mul_left 16 c0) (Nat.mul_le_mul_left 16 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 2 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 z3) (Nat.add_le_add (Nat.mul_le_mul_left 17 z4) (Nat.mul_le_mul_left 40 z6))) (Nat.add_le_add (Nat.mul_le_mul_left 17 z7) (Nat.add_le_add (Nat.mul_le_mul_left 12 z9) (Nat.mul_le_mul_left 8 z10)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 z18) (Nat.add_le_add (Nat.mul_le_mul_left 8 z22) (Nat.mul_le_mul_left 11 z23))) (Nat.add_le_add (Nat.mul_le_mul_left 8 z25) (Nat.add_le_add (Nat.mul_le_mul_left 11 z26) (Nat.mul_le_mul_left 96 z27))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 88 z28) (Nat.add_le_add (Nat.mul_le_mul_left 68 z29) (Nat.mul_le_mul_left 11 z40))) (Nat.add_le_add (Nat.mul_le_mul_left 11 z43) (Nat.add_le_add (Nat.mul_le_mul_left 41 z48) (Nat.mul_le_mul_left 41 z51)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 z74) (Nat.add_le_add (Nat.mul_le_mul_left 192 z81) (Nat.mul_le_mul_left 298 z82))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 82 z91) (Nat.mul_le_mul_left 48 z92)) (Nat.add_le_add (Nat.mul_le_mul_left 38 z99) (Nat.mul_le_mul_left 320 c1))))))
      clear * - cut
      omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z4 (Nat.add_le_add (Nat.mul_le_mul_left 2 z5) z7)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z10) (Nat.add_le_add (Nat.mul_le_mul_left 2 z12) (Nat.mul_le_mul_left 3 z20)))) (Nat.add_le_add (Nat.add_le_add z21 (Nat.add_le_add z24 (Nat.mul_le_mul_left 6 z27))) (Nat.add_le_add z28 (Nat.add_le_add (Nat.mul_le_mul_left 3 z29) (Nat.mul_le_mul_left 3 z36))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z40) (Nat.add_le_add z45 (Nat.mul_le_mul_left 2 z49))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z50) (Nat.add_le_add (Nat.mul_le_mul_left 2 z52) (Nat.mul_le_mul_left 6 z82)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z83) (Nat.add_le_add (Nat.mul_le_mul_left 4 z87) (Nat.mul_le_mul_left 8 z90))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z99) (Nat.mul_le_mul_left 8 z103)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z106) (Nat.mul_le_mul_left 20 c0))))))
    clear * - cut
    omega

private theorem symmetry_0 : mapOK 1 [0, 2, 1] := by decide +kernel
private theorem symmetry_1 : mapOK 1 [1, 0, 2] := by decide +kernel
private theorem symmetry_2 : mapOK 1 [1, 2, 0] := by decide +kernel
private theorem symmetry_3 : mapOK 1 [2, 0, 1] := by decide +kernel
private theorem symmetry_4 : mapOK 1 [2, 1, 0] := by decide +kernel
private theorem symmetry_5 : mapOK 2 [0, 1, 2, 6, 7, 8, 3, 4, 5] := by decide +kernel
private theorem symmetry_6 : mapOK 2 [0, 2, 1, 3, 5, 4, 6, 8, 7] := by decide +kernel
private theorem symmetry_7 : mapOK 2 [0, 2, 1, 6, 8, 7, 3, 5, 4] := by decide +kernel
private theorem symmetry_8 : mapOK 2 [1, 0, 2, 4, 3, 5, 7, 6, 8] := by decide +kernel
private theorem symmetry_9 : mapOK 2 [1, 0, 2, 7, 6, 8, 4, 3, 5] := by decide +kernel
private theorem symmetry_10 : mapOK 2 [1, 2, 0, 4, 5, 3, 7, 8, 6] := by decide +kernel
private theorem symmetry_11 : mapOK 2 [1, 2, 0, 7, 8, 6, 4, 5, 3] := by decide +kernel
private theorem symmetry_12 : mapOK 2 [2, 0, 1, 5, 3, 4, 8, 6, 7] := by decide +kernel
private theorem symmetry_13 : mapOK 2 [2, 0, 1, 8, 6, 7, 5, 3, 4] := by decide +kernel
private theorem symmetry_14 : mapOK 2 [2, 1, 0, 5, 4, 3, 8, 7, 6] := by decide +kernel
private theorem symmetry_15 : mapOK 2 [2, 1, 0, 8, 7, 6, 5, 4, 3] := by decide +kernel
private theorem symmetry_16 : mapOK 2 [3, 0, 6, 4, 1, 7, 5, 2, 8] := by decide +kernel
private theorem symmetry_17 : mapOK 2 [3, 0, 6, 5, 2, 8, 4, 1, 7] := by decide +kernel
private theorem symmetry_18 : mapOK 2 [3, 6, 0, 4, 7, 1, 5, 8, 2] := by decide +kernel
private theorem symmetry_19 : mapOK 2 [3, 6, 0, 5, 8, 2, 4, 7, 1] := by decide +kernel
private theorem symmetry_20 : mapOK 2 [4, 1, 7, 5, 2, 8, 3, 0, 6] := by decide +kernel
private theorem symmetry_21 : mapOK 2 [4, 7, 1, 3, 6, 0, 5, 8, 2] := by decide +kernel
private theorem symmetry_22 : mapOK 2 [4, 7, 1, 5, 8, 2, 3, 6, 0] := by decide +kernel
private theorem symmetry_23 : mapOK 2 [5, 8, 2, 3, 6, 0, 4, 7, 1] := by decide +kernel
private theorem symmetry_24 : mapOK 2 [5, 8, 2, 4, 7, 1, 3, 6, 0] := by decide +kernel
private theorem symmetry_25 : mapOK 2 [6, 0, 3, 7, 1, 4, 8, 2, 5] := by decide +kernel
private theorem symmetry_26 : mapOK 2 [6, 0, 3, 8, 2, 5, 7, 1, 4] := by decide +kernel
private theorem symmetry_27 : mapOK 2 [7, 1, 4, 8, 2, 5, 6, 0, 3] := by decide +kernel
private theorem symmetry_28 : mapOK 3 [0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 11, 10, 12, 14, 13, 15, 17, 16, 18, 20, 19, 21, 23, 22, 24, 26, 25] := by decide +kernel
private theorem symmetry_29 : mapOK 3 [0, 3, 6, 1, 4, 7, 2, 5, 8, 9, 12, 15, 10, 13, 16, 11, 14, 17, 18, 21, 24, 19, 22, 25, 20, 23, 26] := by decide +kernel
private theorem symmetry_30 : mapOK 3 [0, 3, 6, 2, 5, 8, 1, 4, 7, 9, 12, 15, 11, 14, 17, 10, 13, 16, 18, 21, 24, 20, 23, 26, 19, 22, 25] := by decide +kernel
private theorem symmetry_31 : mapOK 3 [1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9, 11, 13, 12, 14, 16, 15, 17, 19, 18, 20, 22, 21, 23, 25, 24, 26] := by decide +kernel
private theorem symmetry_32 : mapOK 3 [1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24] := by decide +kernel
private theorem symmetry_33 : mapOK 3 [1, 4, 7, 0, 3, 6, 2, 5, 8, 10, 13, 16, 9, 12, 15, 11, 14, 17, 19, 22, 25, 18, 21, 24, 20, 23, 26] := by decide +kernel
private theorem symmetry_34 : mapOK 3 [1, 4, 7, 2, 5, 8, 0, 3, 6, 10, 13, 16, 11, 14, 17, 9, 12, 15, 19, 22, 25, 20, 23, 26, 18, 21, 24] := by decide +kernel
private theorem symmetry_35 : mapOK 3 [10, 11, 9, 13, 14, 12, 16, 17, 15, 1, 2, 0, 4, 5, 3, 7, 8, 6, 19, 20, 18, 22, 23, 21, 25, 26, 24] := by decide +kernel
private theorem symmetry_36 : mapOK 3 [10, 9, 11, 13, 12, 14, 16, 15, 17, 1, 0, 2, 4, 3, 5, 7, 6, 8, 19, 18, 20, 22, 21, 23, 25, 24, 26] := by decide +kernel
private theorem symmetry_37 : mapOK 3 [11, 10, 9, 14, 13, 12, 17, 16, 15, 2, 1, 0, 5, 4, 3, 8, 7, 6, 20, 19, 18, 23, 22, 21, 26, 25, 24] := by decide +kernel
private theorem symmetry_38 : mapOK 3 [11, 9, 10, 14, 12, 13, 17, 15, 16, 2, 0, 1, 5, 3, 4, 8, 6, 7, 20, 18, 19, 23, 21, 22, 26, 24, 25] := by decide +kernel
private theorem symmetry_39 : mapOK 3 [18, 21, 24, 0, 3, 6, 9, 12, 15, 19, 22, 25, 1, 4, 7, 10, 13, 16, 20, 23, 26, 2, 5, 8, 11, 14, 17] := by decide +kernel
private theorem symmetry_40 : mapOK 3 [18, 21, 24, 0, 3, 6, 9, 12, 15, 20, 23, 26, 2, 5, 8, 11, 14, 17, 19, 22, 25, 1, 4, 7, 10, 13, 16] := by decide +kernel
private theorem symmetry_41 : mapOK 3 [19, 22, 25, 1, 4, 7, 10, 13, 16, 20, 23, 26, 2, 5, 8, 11, 14, 17, 18, 21, 24, 0, 3, 6, 9, 12, 15] := by decide +kernel
private theorem symmetry_42 : mapOK 3 [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25] := by decide +kernel
private theorem symmetry_43 : mapOK 3 [2, 1, 0, 5, 4, 3, 8, 7, 6, 11, 10, 9, 14, 13, 12, 17, 16, 15, 20, 19, 18, 23, 22, 21, 26, 25, 24] := by decide +kernel
private theorem symmetry_44 : mapOK 3 [2, 5, 8, 0, 3, 6, 1, 4, 7, 11, 14, 17, 9, 12, 15, 10, 13, 16, 20, 23, 26, 18, 21, 24, 19, 22, 25] := by decide +kernel
private theorem symmetry_45 : mapOK 3 [2, 5, 8, 1, 4, 7, 0, 3, 6, 11, 14, 17, 10, 13, 16, 9, 12, 15, 20, 23, 26, 19, 22, 25, 18, 21, 24] := by decide +kernel
private theorem symmetry_46 : mapOK 3 [21, 18, 24, 3, 0, 6, 12, 9, 15, 22, 19, 25, 4, 1, 7, 13, 10, 16, 23, 20, 26, 5, 2, 8, 14, 11, 17] := by decide +kernel
private theorem symmetry_47 : mapOK 3 [21, 18, 24, 3, 0, 6, 12, 9, 15, 23, 20, 26, 5, 2, 8, 14, 11, 17, 22, 19, 25, 4, 1, 7, 13, 10, 16] := by decide +kernel
private theorem symmetry_48 : mapOK 3 [22, 19, 25, 4, 1, 7, 13, 10, 16, 21, 18, 24, 3, 0, 6, 12, 9, 15, 23, 20, 26, 5, 2, 8, 14, 11, 17] := by decide +kernel
private theorem symmetry_49 : mapOK 3 [22, 19, 25, 4, 1, 7, 13, 10, 16, 23, 20, 26, 5, 2, 8, 14, 11, 17, 21, 18, 24, 3, 0, 6, 12, 9, 15] := by decide +kernel
private theorem symmetry_50 : mapOK 3 [23, 20, 26, 5, 2, 8, 14, 11, 17, 21, 18, 24, 3, 0, 6, 12, 9, 15, 22, 19, 25, 4, 1, 7, 13, 10, 16] := by decide +kernel
private theorem symmetry_51 : mapOK 3 [23, 20, 26, 5, 2, 8, 14, 11, 17, 22, 19, 25, 4, 1, 7, 13, 10, 16, 21, 18, 24, 3, 0, 6, 12, 9, 15] := by decide +kernel
private theorem symmetry_52 : mapOK 3 [3, 0, 6, 4, 1, 7, 5, 2, 8, 12, 9, 15, 13, 10, 16, 14, 11, 17, 21, 18, 24, 22, 19, 25, 23, 20, 26] := by decide +kernel
private theorem symmetry_53 : mapOK 3 [3, 0, 6, 5, 2, 8, 4, 1, 7, 12, 9, 15, 14, 11, 17, 13, 10, 16, 21, 18, 24, 23, 20, 26, 22, 19, 25] := by decide +kernel
private theorem symmetry_54 : mapOK 3 [4, 1, 7, 3, 0, 6, 5, 2, 8, 13, 10, 16, 12, 9, 15, 14, 11, 17, 22, 19, 25, 21, 18, 24, 23, 20, 26] := by decide +kernel
private theorem symmetry_55 : mapOK 3 [4, 1, 7, 5, 2, 8, 3, 0, 6, 13, 10, 16, 14, 11, 17, 12, 9, 15, 22, 19, 25, 23, 20, 26, 21, 18, 24] := by decide +kernel
private theorem symmetry_56 : mapOK 3 [5, 2, 8, 3, 0, 6, 4, 1, 7, 14, 11, 17, 12, 9, 15, 13, 10, 16, 23, 20, 26, 21, 18, 24, 22, 19, 25] := by decide +kernel
private theorem symmetry_57 : mapOK 3 [5, 2, 8, 4, 1, 7, 3, 0, 6, 14, 11, 17, 13, 10, 16, 12, 9, 15, 23, 20, 26, 22, 19, 25, 21, 18, 24] := by decide +kernel
private theorem symmetry_58 : mapOK 3 [6, 0, 3, 7, 1, 4, 8, 2, 5, 15, 9, 12, 16, 10, 13, 17, 11, 14, 24, 18, 21, 25, 19, 22, 26, 20, 23] := by decide +kernel
private theorem symmetry_59 : mapOK 3 [6, 0, 3, 8, 2, 5, 7, 1, 4, 15, 9, 12, 17, 11, 14, 16, 10, 13, 24, 18, 21, 26, 20, 23, 25, 19, 22] := by decide +kernel
private theorem symmetry_60 : mapOK 3 [7, 1, 4, 6, 0, 3, 8, 2, 5, 16, 10, 13, 15, 9, 12, 17, 11, 14, 25, 19, 22, 24, 18, 21, 26, 20, 23] := by decide +kernel
private theorem symmetry_61 : mapOK 3 [7, 1, 4, 8, 2, 5, 6, 0, 3, 16, 10, 13, 17, 11, 14, 15, 9, 12, 25, 19, 22, 26, 20, 23, 24, 18, 21] := by decide +kernel
private theorem symmetry_62 : mapOK 3 [8, 2, 5, 6, 0, 3, 7, 1, 4, 17, 11, 14, 15, 9, 12, 16, 10, 13, 26, 20, 23, 24, 18, 21, 25, 19, 22] := by decide +kernel
private theorem symmetry_63 : mapOK 3 [8, 2, 5, 7, 1, 4, 6, 0, 3, 17, 11, 14, 16, 10, 13, 15, 9, 12, 26, 20, 23, 25, 19, 22, 24, 18, 21] := by decide +kernel
private theorem symmetry_64 : mapOK 3 [9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26] := by decide +kernel
private theorem symmetry_65 : mapOK 3 [9, 11, 10, 12, 14, 13, 15, 17, 16, 0, 2, 1, 3, 5, 4, 6, 8, 7, 18, 20, 19, 21, 23, 22, 24, 26, 25] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_2_0 : ¬ Possible 2 [2, 3, 3, 2, 3, 3, 5, 2, 3] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [1, 4, 7, 2, 0, 5, 3, 6, 8] (by decide) h
  have hslices : slices 2 [2, 3, 3, 2, 3, 3, 5, 2, 3] [1, 4, 7, 2, 0, 5, 3, 6, 8] = [
    [1, 0, 2, 1, 2, 0, 0, 1, 1],
    [1, 0, 2, 1, 2, 0, 0, 1, 2],
    [0, 1, 1, 0, 1, 1, 5, 0, 0],
    [0, 1, 1, 0, 1, 1, 5, 0, 1],
    [1, 1, 1, 1, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 1, 2],
    [0, 1, 2, 0, 2, 1, 4, 0, 0],
    [0, 1, 2, 0, 2, 1, 4, 0, 1],
    [1, 2, 0, 1, 0, 2, 0, 1, 1],
    [1, 2, 0, 1, 0, 2, 0, 1, 2],
    [0, 2, 1, 0, 1, 2, 4, 0, 0],
    [0, 2, 1, 0, 1, 2, 4, 0, 1]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 2, 3, 3, 5, 2, 3] [1, 4, 7, 2, 0, 5, 3, 6, 8] = [
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 2],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 1, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 5, 1, 1, 0, 1, 1, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 5, 1, 1, 0, 1, 2, 0],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 2, 0, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 5, 1, 1, 0, 2, 1, 0],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 0, 0, 0, 1, 1, 0, 1, 2],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 0, 0, 0, 1, 1, 0, 2, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 0, 1, 2],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 0, 2, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 0, 0, 0, 1, 1, 0, 1, 2],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 0, 0, 0, 1, 1, 0, 2, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 0, 0, 0, 1, 1, 1, 1, 1],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 0, 1, 0, 1, 1, 0, 2],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 0, 1, 0, 1, 1, 1, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 5, 1, 1, 0, 1, 1, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 5, 1, 1, 0, 1, 2, 0],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 0, 1, 0, 1, 2, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 5, 1, 1, 0, 2, 1, 0],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 0, 5, 1, 1, 0, 1, 1, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 0, 5, 1, 1, 0, 1, 2, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 5, 0, 1, 0, 1, 1, 0, 2],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 5, 0, 1, 0, 1, 1, 1, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 0, 5, 1, 1, 0, 2, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 5, 0, 1, 0, 1, 2, 0, 1]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_3_0 hp
  · exact reject_3_1 hp
  · exact reject_3_1 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_37 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_35 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_38 (by decide +kernel) hp)
  · exact reject_3_2 hp
  · exact reject_3_2 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_36 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_3 hp
  · exact reject_3_1 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_65 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_64 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_43 (by decide +kernel) hp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_2_1 : ¬ Possible 2 [2, 3, 3, 2, 3, 3, 6, 2, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [1, 2, 0, 4, 7, 5, 3, 6, 8] (by decide) h
  have hslices : slices 2 [2, 3, 3, 2, 3, 3, 6, 2, 2] [1, 2, 0, 4, 7, 5, 3, 6, 8] = [
    [1, 0, 2, 1, 2, 0, 0, 1, 1],
    [1, 0, 2, 1, 2, 0, 1, 1, 1],
    [0, 1, 1, 0, 1, 1, 5, 0, 0],
    [0, 1, 1, 0, 1, 1, 6, 0, 0],
    [0, 1, 1, 0, 1, 2, 5, 0, 0],
    [0, 1, 1, 0, 2, 1, 5, 0, 0],
    [1, 1, 1, 1, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1],
    [0, 1, 2, 0, 1, 1, 5, 0, 0],
    [0, 1, 2, 0, 2, 1, 4, 0, 0],
    [0, 1, 2, 0, 2, 1, 5, 0, 0],
    [1, 2, 0, 1, 0, 2, 0, 1, 1],
    [1, 2, 0, 1, 0, 2, 1, 1, 1],
    [0, 2, 1, 0, 1, 1, 5, 0, 0],
    [0, 2, 1, 0, 1, 2, 4, 0, 0],
    [0, 2, 1, 0, 1, 2, 5, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 2, 3, 3, 6, 2, 2] [1, 2, 0, 4, 7, 5, 3, 6, 8] = [
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 6, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 6, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 5, 1, 1, 0, 1, 1, 0],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 0, 1, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 1, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 1, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 1, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 6, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 6, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 1, 1, 0, 1, 1],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 6, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 6, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 0, 6, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 1, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 6, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 5, 0, 1, 0, 1, 1, 0, 1]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_3_1 (relabel _ symmetry_54 (by decide +kernel) hp)
  · exact reject_3_4 hp
  · exact reject_3_4 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_56 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_61 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_63 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_52 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_59 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_29 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_30 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_58 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_53 (by decide +kernel) hp)
  · exact reject_3_4 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_5 hp
  · exact reject_3_4 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_33 (by decide +kernel) hp)
  · exact reject_3_5 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_5 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_44 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_34 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_45 (by decide +kernel) hp)
  · exact reject_3_4 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_62 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_60 (by decide +kernel) hp)
  · exact reject_3_4 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_57 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_55 (by decide +kernel) hp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_2_2 : ¬ Possible 2 [2, 3, 3, 3, 2, 3, 4, 4, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [2, 5, 8, 1, 0, 3, 4, 6, 7] (by decide) h
  have hslices : slices 2 [2, 3, 3, 3, 2, 3, 4, 4, 2] [2, 5, 8, 1, 0, 3, 4, 6, 7] = [
    [1, 2, 0, 1, 0, 2, 0, 2, 1],
    [1, 0, 1, 1, 0, 2, 1, 4, 0],
    [0, 2, 1, 1, 0, 2, 3, 2, 0],
    [0, 1, 2, 2, 1, 0, 2, 0, 1],
    [0, 1, 2, 0, 1, 1, 4, 1, 0],
    [0, 1, 2, 2, 0, 1, 2, 3, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 3, 2, 3, 4, 4, 2] [2, 5, 8, 1, 0, 3, 4, 6, 7] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_2_3 : ¬ Possible 2 [2, 2, 4, 2, 5, 2, 5, 2, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [2, 0, 1, 4, 7, 6, 8, 5, 3] (by decide) h
  have hslices : slices 2 [2, 2, 4, 2, 5, 2, 5, 2, 2] [2, 0, 1, 4, 7, 6, 8, 5, 3] = [
    [0, 1, 1, 0, 2, 1, 5, 0, 0],
    [1, 0, 1, 0, 5, 0, 2, 0, 1],
    [0, 1, 2, 1, 0, 1, 3, 1, 0],
    [1, 0, 2, 1, 3, 0, 0, 1, 1],
    [0, 0, 3, 0, 4, 0, 4, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 2, 4, 2, 5, 2, 5, 2, 2] [2, 0, 1, 4, 7, 6, 8, 5, 3] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_2_4 : ¬ Possible 2 [2, 3, 3, 2, 3, 4, 5, 2, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [6, 0, 3, 1, 2, 4, 5, 7, 8] (by decide) h
  have hslices : slices 2 [2, 3, 3, 2, 3, 4, 5, 2, 2] [6, 0, 3, 1, 2, 4, 5, 7, 8] = [
    [1, 0, 2, 1, 2, 0, 0, 1, 1],
    [1, 0, 2, 1, 2, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 2, 0, 1, 1],
    [1, 2, 0, 1, 0, 2, 0, 1, 1],
    [1, 2, 0, 1, 0, 3, 0, 1, 1],
    [1, 1, 0, 0, 0, 4, 2, 1, 0],
    [0, 1, 2, 0, 2, 1, 4, 0, 0],
    [0, 1, 2, 0, 2, 2, 4, 0, 0],
    [0, 2, 1, 0, 1, 2, 4, 0, 0],
    [0, 2, 1, 0, 1, 3, 4, 0, 0],
    [0, 1, 1, 0, 1, 1, 5, 0, 0],
    [0, 1, 1, 0, 1, 2, 5, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 2, 3, 4, 5, 2, 2] [6, 0, 3, 1, 2, 4, 5, 7, 8] = [
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 2, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 3, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 2, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 1, 2, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 2, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 1, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 2, 1, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 2, 1, 1, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 2, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 1, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 1, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 3, 0, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 3, 1, 0, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 3, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 1, 2, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 1, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 3, 0, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 2, 0, 2, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 1, 1, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 2, 2, 0, 5, 0, 0, 0, 1, 1, 0, 1, 1]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_3_0 (relabel _ symmetry_46 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_6 hp
  · exact reject_3_0 (relabel _ symmetry_47 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_7 hp
  · exact reject_3_2 (relabel _ symmetry_39 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_8 hp
  · exact reject_3_2 (relabel _ symmetry_40 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_48 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_50 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_49 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_41 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_51 (by decide +kernel) hp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_2_5 : ¬ Possible 2 [2, 2, 4, 3, 4, 2, 4, 3, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [2, 0, 1, 4, 7, 5, 8, 6, 3] (by decide) h
  have hslices : slices 2 [2, 2, 4, 3, 4, 2, 4, 3, 2] [2, 0, 1, 4, 7, 5, 8, 6, 3] = [
    [0, 1, 1, 2, 0, 1, 3, 2, 0],
    [1, 0, 1, 2, 3, 0, 0, 2, 1],
    [0, 1, 2, 0, 1, 1, 4, 0, 0],
    [1, 0, 2, 0, 4, 0, 1, 0, 1],
    [0, 0, 3, 2, 2, 0, 2, 2, 0],
    [0, 0, 3, 1, 3, 0, 3, 1, 0],
    [0, 0, 3, 0, 4, 0, 4, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 2, 4, 3, 4, 2, 4, 3, 2] [2, 0, 1, 4, 7, 5, 8, 6, 3] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_2_6 : ¬ Possible 2 [2, 3, 3, 3, 2, 4, 4, 3, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [1, 2, 0, 5, 8, 6, 7, 3, 4] (by decide) h
  have hslices : slices 2 [2, 3, 3, 3, 2, 4, 4, 3, 2] [1, 2, 0, 5, 8, 6, 7, 3, 4] = [
    [1, 0, 2, 1, 1, 0, 0, 2, 1],
    [1, 1, 0, 2, 0, 3, 0, 1, 1],
    [1, 1, 0, 0, 0, 4, 2, 2, 0],
    [0, 1, 1, 2, 1, 0, 3, 0, 1],
    [0, 1, 2, 2, 0, 2, 2, 2, 0],
    [0, 1, 2, 0, 1, 2, 4, 0, 0],
    [0, 2, 1, 1, 0, 3, 3, 1, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 3, 2, 4, 4, 3, 2] [1, 2, 0, 5, 8, 6, 7, 3, 4] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_2_7 : ¬ Possible 2 [2, 3, 3, 3, 3, 3, 4, 2, 3] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [1, 2, 0, 4, 7, 6, 3, 5, 8] (by decide) h
  have hslices : slices 2 [2, 3, 3, 3, 3, 3, 4, 2, 3] [1, 2, 0, 4, 7, 6, 3, 5, 8] = [
    [1, 0, 2, 0, 2, 2, 1, 1, 0],
    [1, 1, 0, 2, 0, 2, 0, 1, 2],
    [1, 1, 0, 0, 2, 2, 2, 0, 2],
    [0, 1, 1, 2, 1, 0, 3, 0, 2],
    [0, 1, 2, 2, 0, 2, 2, 1, 0],
    [0, 1, 2, 2, 2, 0, 2, 0, 2],
    [0, 1, 2, 1, 2, 0, 3, 0, 1],
    [0, 1, 2, 1, 2, 1, 3, 0, 1],
    [0, 1, 2, 0, 2, 1, 4, 0, 0],
    [0, 1, 2, 0, 2, 2, 4, 0, 0],
    [0, 2, 1, 2, 1, 0, 2, 0, 2],
    [0, 2, 1, 2, 1, 1, 2, 0, 2],
    [0, 2, 1, 1, 1, 1, 3, 0, 1],
    [0, 2, 1, 1, 1, 2, 3, 0, 1],
    [0, 2, 1, 0, 1, 1, 4, 0, 0],
    [0, 2, 1, 0, 1, 2, 4, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 3, 3, 3, 4, 2, 3] [1, 2, 0, 4, 7, 6, 3, 5, 8] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_1_0 : ¬ Possible 1 [7, 7, 12] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [7, 7, 12] [0, 1, 2] = [
    [2, 2, 6],
    [2, 2, 7]] := by decide +kernel
  have tab : children 1 [7, 7, 12] [0, 1, 2] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_1_1 : ¬ Possible 1 [7, 8, 11] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [7, 8, 11] [0, 1, 2] = [
    [2, 2, 6],
    [2, 2, 7],
    [2, 3, 5],
    [2, 3, 6]] := by decide +kernel
  have tab : children 1 [7, 8, 11] [0, 1, 2] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_1_2 : ¬ Possible 1 [7, 9, 10] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [7, 9, 10] [0, 1, 2] = [
    [2, 2, 6],
    [2, 3, 5],
    [2, 3, 6],
    [2, 4, 4],
    [2, 4, 5],
    [2, 5, 3]] := by decide +kernel
  have tab : children 1 [7, 9, 10] [0, 1, 2] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_1_3 : ¬ Possible 1 [8, 8, 10] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [8, 8, 10] [0, 1, 2] = [
    [2, 2, 5],
    [2, 2, 6],
    [2, 3, 4],
    [2, 3, 5],
    [2, 3, 6],
    [3, 2, 4],
    [3, 2, 5],
    [3, 2, 6],
    [3, 3, 2],
    [3, 3, 3],
    [3, 3, 4],
    [3, 3, 5],
    [3, 3, 6]] := by decide +kernel
  have tab : children 1 [8, 8, 10] [0, 1, 2] = [
    [2, 3, 3, 2, 3, 3, 5, 2, 3],
    [2, 3, 3, 2, 3, 3, 5, 3, 2],
    [2, 3, 3, 2, 3, 3, 6, 2, 2],
    [2, 3, 3, 3, 2, 3, 4, 4, 2],
    [2, 3, 3, 3, 3, 2, 4, 2, 4],
    [3, 2, 3, 2, 3, 3, 4, 4, 2],
    [3, 3, 2, 2, 3, 3, 4, 2, 4],
    [3, 2, 3, 3, 2, 3, 2, 5, 3],
    [3, 2, 3, 3, 2, 3, 2, 6, 2],
    [3, 2, 3, 3, 3, 2, 2, 4, 4],
    [3, 3, 2, 3, 2, 3, 2, 4, 4],
    [3, 3, 2, 3, 3, 2, 2, 2, 6],
    [3, 3, 2, 3, 3, 2, 2, 3, 5],
    [3, 2, 3, 3, 2, 3, 3, 5, 2],
    [3, 3, 2, 3, 3, 2, 3, 2, 5]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_2_0 hp
  · exact reject_2_0 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_1 hp
  · exact reject_2_2 hp
  · exact reject_2_2 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_1 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_1 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_14 (by decide +kernel) hp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_1_4 : ¬ Possible 1 [8, 9, 9] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [8, 9, 9] [0, 1, 2] = [
    [2, 2, 5],
    [2, 3, 4],
    [2, 3, 5],
    [2, 4, 3],
    [2, 4, 4],
    [2, 5, 2],
    [2, 5, 3],
    [3, 2, 3],
    [3, 2, 4],
    [3, 2, 5],
    [3, 3, 2],
    [3, 3, 3],
    [3, 3, 4],
    [3, 4, 2],
    [3, 4, 3],
    [3, 4, 4],
    [3, 5, 2],
    [4, 2, 2]] := by decide +kernel
  have tab : children 1 [8, 9, 9] [0, 1, 2] = [
    [2, 2, 4, 2, 5, 2, 5, 2, 2],
    [2, 3, 3, 2, 3, 4, 5, 2, 2],
    [2, 3, 3, 2, 4, 3, 5, 2, 2],
    [2, 4, 2, 2, 2, 5, 5, 2, 2],
    [2, 2, 4, 3, 4, 2, 4, 3, 2],
    [2, 3, 3, 3, 2, 4, 4, 3, 2],
    [2, 3, 3, 3, 3, 3, 4, 2, 3],
    [2, 3, 3, 3, 3, 3, 4, 3, 2],
    [2, 3, 3, 3, 4, 2, 4, 2, 3],
    [2, 4, 2, 3, 2, 4, 4, 2, 3],
    [2, 3, 3, 3, 3, 3, 5, 2, 2],
    [2, 2, 4, 4, 3, 2, 3, 4, 2],
    [2, 3, 3, 4, 2, 3, 3, 3, 3],
    [2, 3, 3, 4, 2, 3, 3, 4, 2],
    [2, 3, 3, 4, 3, 2, 3, 2, 4],
    [2, 3, 3, 4, 3, 2, 3, 3, 3],
    [2, 4, 2, 4, 2, 3, 3, 2, 4],
    [2, 3, 3, 4, 2, 3, 4, 3, 2],
    [2, 3, 3, 4, 3, 2, 4, 2, 3],
    [2, 2, 4, 5, 2, 2, 2, 5, 2],
    [2, 3, 3, 5, 2, 2, 2, 3, 4],
    [2, 3, 3, 5, 2, 2, 2, 4, 3],
    [2, 4, 2, 5, 2, 2, 2, 2, 5],
    [2, 3, 3, 5, 2, 2, 3, 3, 3],
    [3, 2, 3, 2, 3, 4, 3, 4, 2],
    [3, 2, 3, 2, 4, 3, 3, 3, 3],
    [3, 2, 3, 2, 4, 3, 3, 4, 2],
    [3, 2, 3, 2, 5, 2, 3, 2, 4],
    [3, 2, 3, 2, 5, 2, 3, 3, 3],
    [3, 3, 2, 2, 2, 5, 3, 3, 3],
    [3, 3, 2, 2, 2, 5, 3, 4, 2],
    [3, 3, 2, 2, 3, 4, 3, 2, 4],
    [3, 3, 2, 2, 3, 4, 3, 3, 3],
    [3, 3, 2, 2, 4, 3, 3, 2, 4],
    [3, 2, 3, 2, 4, 3, 4, 3, 2],
    [3, 2, 3, 2, 5, 2, 4, 2, 3],
    [3, 3, 2, 2, 2, 5, 4, 3, 2],
    [3, 3, 2, 2, 3, 4, 4, 2, 3],
    [3, 2, 3, 3, 2, 4, 2, 5, 2],
    [3, 2, 3, 3, 3, 3, 2, 4, 3],
    [3, 2, 3, 3, 3, 3, 2, 5, 2],
    [3, 2, 3, 3, 4, 2, 2, 3, 4],
    [3, 2, 3, 3, 4, 2, 2, 4, 3],
    [3, 3, 2, 3, 2, 4, 2, 3, 4],
    [3, 3, 2, 3, 2, 4, 2, 4, 3],
    [3, 3, 2, 3, 3, 3, 2, 2, 5],
    [3, 3, 2, 3, 3, 3, 2, 3, 4],
    [3, 3, 2, 3, 4, 2, 2, 2, 5],
    [3, 2, 3, 3, 3, 3, 3, 4, 2],
    [3, 2, 3, 3, 4, 2, 3, 3, 3],
    [3, 3, 2, 3, 2, 4, 3, 3, 3],
    [3, 3, 2, 3, 3, 3, 3, 2, 4],
    [3, 2, 3, 4, 2, 3, 2, 5, 2],
    [3, 2, 3, 4, 3, 2, 2, 4, 3],
    [3, 3, 2, 4, 2, 3, 2, 3, 4],
    [3, 3, 2, 4, 3, 2, 2, 2, 5],
    [4, 2, 2, 2, 2, 5, 2, 5, 2],
    [4, 2, 2, 2, 3, 4, 2, 4, 3],
    [4, 2, 2, 2, 4, 3, 2, 3, 4],
    [4, 2, 2, 2, 5, 2, 2, 2, 5]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_2_3 hp
  · exact reject_2_4 hp
  · exact reject_2_4 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_5 hp
  · exact reject_2_6 hp
  · exact reject_2_7 hp
  · exact reject_2_7 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_27 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_5 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_7 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_5 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_7 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_22 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_24 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_5 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_7 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_20 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_9 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_19 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_9 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_17 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_16 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_13 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_18 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_13 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_11 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_11 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_15 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_15 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_26 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_9 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_23 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_21 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_13 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_25 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_11 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_15 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_14 (by decide +kernel) hp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem reject_0_0 : ¬ Possible 0 [26] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 0 (by decide) _ [0] (by decide) h
  have hslices : slices 0 [26] [0] = [
    [7],
    [8],
    [9],
    [10],
    [11],
    [12]] := by decide +kernel
  have tab : children 0 [26] [0] = [
    [7, 7, 12],
    [7, 8, 11],
    [7, 9, 10],
    [7, 10, 9],
    [7, 11, 8],
    [7, 12, 7],
    [8, 7, 11],
    [8, 8, 10],
    [8, 9, 9],
    [8, 10, 8],
    [8, 11, 7],
    [9, 7, 10],
    [9, 8, 9],
    [9, 9, 8],
    [9, 10, 7],
    [10, 7, 9],
    [10, 8, 8],
    [10, 9, 7],
    [11, 7, 8],
    [11, 8, 7],
    [12, 7, 7]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_1_0 hp
  · exact reject_1_1 hp
  · exact reject_1_2 hp
  · exact reject_1_2 (relabel _ symmetry_0 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_0 (by decide +kernel) hp)
  · exact reject_1_0 (relabel _ symmetry_0 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_1 (by decide +kernel) hp)
  · exact reject_1_3 hp
  · exact reject_1_4 hp
  · exact reject_1_3 (relabel _ symmetry_0 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_3 (by decide +kernel) hp)
  · exact reject_1_2 (relabel _ symmetry_1 (by decide +kernel) hp)
  · exact reject_1_4 (relabel _ symmetry_1 (by decide +kernel) hp)
  · exact reject_1_4 (relabel _ symmetry_3 (by decide +kernel) hp)
  · exact reject_1_2 (relabel _ symmetry_3 (by decide +kernel) hp)
  · exact reject_1_2 (relabel _ symmetry_2 (by decide +kernel) hp)
  · exact reject_1_3 (relabel _ symmetry_2 (by decide +kernel) hp)
  · exact reject_1_2 (relabel _ symmetry_4 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_2 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_4 (by decide +kernel) hp)
  · exact reject_1_0 (relabel _ symmetry_2 (by decide +kernel) hp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem impossible (q : Nat → Nat → Nat) (hTotal : q 0 0 = 26)
    (hSplit : ∀ m < 4, ∀ x < 3^m, q m x = q (m+1) (3*x) + q (m+1) (3*x+1)+q (m+1) (3*x+2))
    (hCap : ∀ m ≤ 4, ∀ x < 3^m, q m x ≤ 3^(5-m))
    (hCover : ∀ m ≤ 4, ∀ x < 3^m, 3^(5-m) ≤ (11-2*m)*q m x + ((adj m x).map (q m)).sum) : False := by
  apply reject_0_0
  refine ⟨q, ⟨fun k _ => hSplit k,fun k _ => hCap k,fun k _ => hCover k⟩, ?_⟩
  intro i hi; have hlt : i < 1 := hi; have : i=0 := by omega
  subst i; exact hTotal

end TernaryFiveCertificate
