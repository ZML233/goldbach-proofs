import Conjectures.Goldbach.FctBalanced.ShortZeroSegp0

/-
SPDX-License-Identifier: Apache-2.0
Packed short-vector witnesses for the reduced binary cubics.
-/

namespace ShortGrid.Verify

theorem prow1 : ZeroRow false 1 := (together (first (P:=ZeroPair false 1) (i:=0) ppair1_0) (first (P:=ZeroPair false 1) (i:=1) ppair1_1))
theorem prow2 : ZeroRow false 2 := (together (first (P:=ZeroPair false 2) (i:=0) ppair2_0) (together (first (P:=ZeroPair false 2) (i:=1) ppair2_1) (first (P:=ZeroPair false 2) (i:=2) ppair2_2)))
theorem prow3 : ZeroRow false 3 := (together (together (first (P:=ZeroPair false 3) (i:=0) ppair3_0) (first (P:=ZeroPair false 3) (i:=1) ppair3_1)) (together (first (P:=ZeroPair false 3) (i:=2) ppair3_2) (first (P:=ZeroPair false 3) (i:=3) ppair3_3)))
theorem prow4 : ZeroRow false 4 := (together (together (first (P:=ZeroPair false 4) (i:=0) ppair4_0) (first (P:=ZeroPair false 4) (i:=1) ppair4_1)) (together (first (P:=ZeroPair false 4) (i:=2) ppair4_2) (together (first (P:=ZeroPair false 4) (i:=3) ppair4_3) (first (P:=ZeroPair false 4) (i:=4) ppair4_4))))
theorem prow5 : ZeroRow false 5 := (together (together (first (P:=ZeroPair false 5) (i:=0) ppair5_0) (together (first (P:=ZeroPair false 5) (i:=1) ppair5_1) (first (P:=ZeroPair false 5) (i:=2) ppair5_2))) (together (first (P:=ZeroPair false 5) (i:=3) ppair5_3) (together (first (P:=ZeroPair false 5) (i:=4) ppair5_4) (first (P:=ZeroPair false 5) (i:=5) ppair5_5))))
theorem prow6 : ZeroRow false 6 := (together (together (first (P:=ZeroPair false 6) (i:=0) ppair6_0) (together (first (P:=ZeroPair false 6) (i:=1) ppair6_1) (first (P:=ZeroPair false 6) (i:=2) ppair6_2))) (together (together (first (P:=ZeroPair false 6) (i:=3) ppair6_3) (first (P:=ZeroPair false 6) (i:=4) ppair6_4)) (together (first (P:=ZeroPair false 6) (i:=5) ppair6_5) (first (P:=ZeroPair false 6) (i:=6) ppair6_6))))
theorem prow7 : ZeroRow false 7 := (together (together (together (first (P:=ZeroPair false 7) (i:=0) ppair7_0) (first (P:=ZeroPair false 7) (i:=1) ppair7_1)) (together (first (P:=ZeroPair false 7) (i:=2) ppair7_2) (first (P:=ZeroPair false 7) (i:=3) ppair7_3))) (together (together (first (P:=ZeroPair false 7) (i:=4) ppair7_4) (first (P:=ZeroPair false 7) (i:=5) ppair7_5)) (together (first (P:=ZeroPair false 7) (i:=6) ppair7_6) (first (P:=ZeroPair false 7) (i:=7) ppair7_7))))

theorem pzero : AllZero false := (together (together (first (P:=ZeroRow false) (i:=1) prow1) (together (first (P:=ZeroRow false) (i:=2) prow2) (first (P:=ZeroRow false) (i:=3) prow3))) (together (together (first (P:=ZeroRow false) (i:=4) prow4) (first (P:=ZeroRow false) (i:=5) prow5)) (together (first (P:=ZeroRow false) (i:=6) prow6) (first (P:=ZeroRow false) (i:=7) prow7))))

end ShortGrid.Verify
