import Conjectures.Goldbach.FctBalanced.ShortCoverp0

/-
SPDX-License-Identifier: Apache-2.0
Packed short-vector witnesses for the reduced binary cubics.
-/

namespace ShortGrid.Verify

theorem plev1 : Level false 1 := (first (P:=Column false 1) (i:=0) pcol1_0)
theorem plev2 : Level false 2 := (together (first (P:=Column false 2) (i:=0) pcol2_0) (first (P:=Column false 2) (i:=1) pcol2_1))
theorem plev3 : Level false 3 := (together (first (P:=Column false 3) (i:=0) pcol3_0) (first (P:=Column false 3) (i:=1) pcol3_1))
theorem plev4 : Level false 4 := (together (first (P:=Column false 4) (i:=0) pcol4_0) (together (first (P:=Column false 4) (i:=1) pcol4_1) (first (P:=Column false 4) (i:=2) pcol4_2)))
theorem plev5 : Level false 5 := (together (first (P:=Column false 5) (i:=0) pcol5_0) (together (first (P:=Column false 5) (i:=1) pcol5_1) (first (P:=Column false 5) (i:=2) pcol5_2)))
theorem plev6 : Level false 6 := (together (together (first (P:=Column false 6) (i:=0) pcol6_0) (first (P:=Column false 6) (i:=1) pcol6_1)) (together (first (P:=Column false 6) (i:=2) pcol6_2) (first (P:=Column false 6) (i:=3) pcol6_3)))
theorem plev7 : Level false 7 := (together (together (first (P:=Column false 7) (i:=0) pcol7_0) (first (P:=Column false 7) (i:=1) pcol7_1)) (together (first (P:=Column false 7) (i:=2) pcol7_2) (first (P:=Column false 7) (i:=3) pcol7_3)))
theorem plev8 : Level false 8 := (together (together (first (P:=Column false 8) (i:=0) pcol8_0) (first (P:=Column false 8) (i:=1) pcol8_1)) (together (first (P:=Column false 8) (i:=2) pcol8_2) (together (first (P:=Column false 8) (i:=3) pcol8_3) (first (P:=Column false 8) (i:=4) pcol8_4))))
theorem plev9 : Level false 9 := (together (together (first (P:=Column false 9) (i:=0) pcol9_0) (first (P:=Column false 9) (i:=1) pcol9_1)) (together (first (P:=Column false 9) (i:=2) pcol9_2) (together (first (P:=Column false 9) (i:=3) pcol9_3) (first (P:=Column false 9) (i:=4) pcol9_4))))
theorem plev10 : Level false 10 := (together (together (first (P:=Column false 10) (i:=0) pcol10_0) (together (first (P:=Column false 10) (i:=1) pcol10_1) (first (P:=Column false 10) (i:=2) pcol10_2))) (together (first (P:=Column false 10) (i:=3) pcol10_3) (together (first (P:=Column false 10) (i:=4) pcol10_4) (first (P:=Column false 10) (i:=5) pcol10_5))))
theorem plev11 : Level false 11 := (together (together (first (P:=Column false 11) (i:=0) pcol11_0) (together (first (P:=Column false 11) (i:=1) pcol11_1) (first (P:=Column false 11) (i:=2) pcol11_2))) (together (first (P:=Column false 11) (i:=3) pcol11_3) (together (first (P:=Column false 11) (i:=4) pcol11_4) (first (P:=Column false 11) (i:=5) pcol11_5))))
theorem plev12 : Level false 12 := (together (together (first (P:=Column false 12) (i:=0) pcol12_0) (together (first (P:=Column false 12) (i:=1) pcol12_1) (first (P:=Column false 12) (i:=2) pcol12_2))) (together (together (first (P:=Column false 12) (i:=3) pcol12_3) (first (P:=Column false 12) (i:=4) pcol12_4)) (together (first (P:=Column false 12) (i:=5) pcol12_5) (first (P:=Column false 12) (i:=6) pcol12_6))))

theorem pdone : Complete false := (together (together (together (first (P:=Level false) (i:=1) plev1) (together (first (P:=Level false) (i:=2) plev2) (first (P:=Level false) (i:=3) plev3))) (together (first (P:=Level false) (i:=4) plev4) (together (first (P:=Level false) (i:=5) plev5) (first (P:=Level false) (i:=6) plev6)))) (together (together (first (P:=Level false) (i:=7) plev7) (together (first (P:=Level false) (i:=8) plev8) (first (P:=Level false) (i:=9) plev9))) (together (first (P:=Level false) (i:=10) plev10) (together (first (P:=Level false) (i:=11) plev11) (first (P:=Level false) (i:=12) plev12)))))

end ShortGrid.Verify
