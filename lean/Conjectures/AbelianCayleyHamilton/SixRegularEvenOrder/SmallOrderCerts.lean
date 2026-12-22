import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallOrderCertsPart0

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_81 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 6 14 10 2 8 0 12 4)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 11 3 15 7 13 5 1 9) (packN8 12 4 0 8 14 6 2 10)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_81 : TreeSexticCert := { v0 := (.nd (packN8 0 10 5 8 1 4 9 12) (packN8 2 15 7 13 6 3 11 14)), v0Inv := (.nd (packN8 0 12 10 14 1 8 3 15) (packN8 2 6 4 13 11 7 5 9)), s0 := (.nd (packN8 2 13 3 14 1 15 5 0) (packN8 6 11 7 12 8 10 9 4)), v1 := (.nd (packN8 0 7 8 15 12 11 4 3) (packN8 1 6 9 14 10 13 2 5)), v1Inv := (.nd (packN8 0 4 6 2 7 3 9 13) (packN8 1 5 15 11 14 10 8 12)), s1 := (.nd (packN8 1 9 2 10 7 8 11 3) (packN8 12 4 0 15 5 13 6 14)), v2 := (.nd (packN8 0 10 8 2 12 14 4 1) (packN8 11 9 6 3 7 13 5 15)), v2Inv := (.nd (packN8 0 4 6 2 12 8 5 10) (packN8 14 9 7 11 13 1 3 15)), s2 := (.nd (packN8 11 6 5 7 3 9 4 13) (packN8 15 14 10 2 1 12 8 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_81 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_81) := checkTreeSextic_sound soNbr_81 soC_81 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_82 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 6 14 10 2 8 0 12 4) (packN8 7 15 11 3 9 1 13 5)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 10 2 14 6 12 4 0 8) (packN8 11 3 15 7 13 5 1 9)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_82 : TreeSexticCert := { v0 := (.nd (packN8 0 6 5 11 2 10 13 15) (packN8 1 8 3 9 4 12 7 14)), v0Inv := (.nd (packN8 0 9 3 11 2 10 8 15) (packN8 1 13 4 6 5 12 7 14)), s0 := (.nd (packN8 1 10 5 11 4 12 8 0) (packN8 2 15 3 7 13 9 6 14)), v1 := (.nd (packN8 0 12 10 8 5 3 14 1) (packN8 6 2 4 7 11 9 13 15)), v1Inv := (.nd (packN8 0 12 5 8 9 4 1 6) (packN8 14 11 2 7 10 3 13 15)), s1 := (.nd (packN8 6 7 14 2 3 4 5 13) (packN8 15 8 11 12 9 10 1 0)), v2 := (.nd (packN8 0 1 12 5 8 13 4 9) (packN8 2 11 6 7 14 15 3 10)), v2Inv := (.nd (packN8 0 2 6 4 1 15 5 3) (packN8 8 14 12 10 7 9 13 11)), s2 := (.nd (packN8 2 14 3 6 8 0 4 12) (packN8 11 10 7 15 1 13 9 5)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_82 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_82) := checkTreeSextic_sound soNbr_82 soC_82 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_83 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 7 15 11 3 9 1 13 5) (packN8 8 0 12 4 10 2 14 6)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 10 2 14 6 12 4 0 8)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_83 : TreeSexticCert := { v0 := (.nd (packN8 0 13 9 6 2 5 3 15) (packN8 1 12 10 8 11 7 4 14)), v0Inv := (.nd (packN8 0 13 7 9 2 5 12 15) (packN8 1 4 10 8 6 3 11 14)), s0 := (.nd (packN8 1 15 13 5 11 3 8 0) (packN8 2 10 7 12 4 9 6 14)), v1 := (.nd (packN8 0 5 15 10 3 11 13 7) (packN8 2 4 6 8 1 12 14 9)), v1Inv := (.nd (packN8 0 13 9 11 1 12 5 7) (packN8 3 15 8 6 2 10 14 4)), s1 := (.nd (packN8 2 7 11 10 3 8 13 5) (packN8 15 0 4 14 1 12 9 6)), v2 := (.nd (packN8 0 2 3 10 14 8 6 13) (packN8 7 9 5 11 12 1 4 15)), v2Inv := (.nd (packN8 0 10 7 3 8 12 6 2) (packN8 11 9 5 14 4 13 1 15)), s2 := (.nd (packN8 7 1 2 3 9 11 4 12) (packN8 10 8 6 15 5 13 14 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_83 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_83) := checkTreeSextic_sound soNbr_83 soC_83 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_84 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 14 6 2 10 0 8 4 12))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 15 5 13 9 1) (packN8 4 12 8 0 6 14 10 2)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_84 : TreeSexticCert := { v0 := (.nd (packN8 0 1 15 8 11 3 6 10) (packN8 12 4 2 9 14 7 5 13)), v0Inv := (.nd (packN8 0 12 9 1 5 14 6 3) (packN8 8 13 7 15 10 2 11 4)), s0 := (.nd (packN8 12 9 3 11 6 13 5 15) (packN8 4 10 1 0 7 14 8 2)), v1 := (.nd (packN8 0 5 11 13 6 14 4 12) (packN8 3 2 7 9 10 1 8 15)), v1Inv := (.nd (packN8 0 7 6 14 9 3 2 10) (packN8 11 13 8 12 1 4 5 15)), s1 := (.nd (packN8 3 5 8 15 14 11 10 1) (packN8 13 12 2 9 6 7 4 0)), v2 := (.nd (packN8 0 13 15 6 2 10 8 5) (packN8 1 14 11 9 3 7 12 4)), v2Inv := (.nd (packN8 0 6 15 7 2 10 12 9) (packN8 1 13 14 8 3 5 11 4)), s2 := (.nd (packN8 1 12 0 13 3 7 9 10) (packN8 2 5 4 14 15 8 6 11)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_84 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_84) := checkTreeSextic_sound soNbr_84 soC_84 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_85 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 14 6 2 10 0 8 4 12))) (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 6 14 10 2 8 0 12 4)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 15 5 13 9 1) (packN8 4 12 8 0 6 14 10 2)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 11 3 15 7 13 5 1 9) (packN8 12 4 0 8 14 6 2 10)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_85 : TreeSexticCert := { v0 := (.nd (packN8 0 10 8 4 14 2 12 6) (packN8 1 15 13 5 9 3 7 11)), v0Inv := (.nd (packN8 0 4 12 6 10 8 14 2) (packN8 1 3 13 5 11 15 7 9)), s0 := (.nd (packN8 1 13 5 7 3 15 11 9) (packN8 14 8 6 12 4 0 10 2)), v1 := (.nd (packN8 0 14 2 4 8 6 10 12) (packN8 5 3 13 1 7 9 11 15)), v1Inv := (.nd (packN8 0 2 12 14 4 6 10 8) (packN8 13 11 1 5 9 7 3 15)), s1 := (.nd (packN8 5 7 1 15 13 11 9 3) (packN8 12 4 8 10 6 14 2 0)), v2 := (.nd (packN8 0 2 12 4 8 6 10 14) (packN8 3 1 9 15 11 7 5 13)), v2Inv := (.nd (packN8 0 2 12 4 8 6 10 14) (packN8 9 5 7 15 1 3 11 13)), s2 := (.nd (packN8 3 11 15 9 1 5 7 13) (packN8 6 10 2 0 8 12 4 14)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_85 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_85) := checkTreeSextic_sound soNbr_85 soC_85 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_86 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 6 14 10 2 8 0 12 4) (packN8 7 15 11 3 9 1 13 5)) (.lf 0))) (.nd (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 10 2 14 6 12 4 0 8) (packN8 11 3 15 7 13 5 1 9)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_86 : TreeSexticCert := { v0 := (.nd (packN8 0 13 5 2 7 4 15 11) (packN8 6 14 9 12 1 8 3 10)), v0Inv := (.nd (packN8 0 11 10 13 12 15 1 9) (packN8 3 5 4 8 7 14 2 6)), s0 := (.nd (packN8 6 2 8 11 12 0 7 4) (packN8 5 15 9 14 13 10 1 3)), v1 := (.nd (packN8 0 7 8 12 10 1 2 5) (packN8 4 11 14 6 9 13 3 15)), v1Inv := (.nd (packN8 0 4 1 12 6 2 13 5) (packN8 10 3 14 11 7 9 8 15)), s1 := (.nd (packN8 4 14 10 6 3 9 5 2) (packN8 13 8 15 12 7 1 11 0)), v2 := (.nd (packN8 0 5 10 13 2 3 15 8) (packN8 1 4 14 7 6 9 11 12)), v2Inv := (.nd (packN8 0 14 9 15 2 4 3 5) (packN8 1 11 8 12 10 7 13 6)), s2 := (.nd (packN8 1 12 3 0 6 14 10 15) (packN8 2 13 4 7 9 5 8 11)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_86 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_86) := checkTreeSextic_sound soNbr_86 soC_86 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_87 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 7 15 11 3 9 1 13 5) (packN8 8 0 12 4 10 2 14 6)) (.lf 0))) (.nd (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 10 2 14 6 12 4 0 8)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_87 : TreeSexticCert := { v0 := (.nd (packN8 0 7 13 4 10 12 2 14) (packN8 1 3 9 5 6 8 11 15)), v0Inv := (.nd (packN8 0 11 12 10 6 2 3 14) (packN8 1 5 13 4 9 7 8 15)), s0 := (.nd (packN8 1 4 5 8 11 6 13 15) (packN8 10 2 14 9 12 7 3 0)), v1 := (.nd (packN8 0 10 14 2 8 15 4 5) (packN8 9 11 13 1 7 6 3 12)), v1Inv := (.nd (packN8 0 2 6 15 12 8 11 4) (packN8 13 1 14 5 7 9 3 10)), s1 := (.nd (packN8 9 7 3 0 1 11 2 13) (packN8 5 8 12 4 10 15 14 6)), v2 := (.nd (packN8 0 3 13 9 11 14 8 6) (packN8 4 2 1 5 12 10 15 7)), v2Inv := (.nd (packN8 0 6 1 3 9 11 14 10) (packN8 5 12 13 4 8 2 15 7)), s2 := (.nd (packN8 4 15 11 13 14 9 7 10) (packN8 8 5 6 1 2 12 0 3)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_87 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_87) := checkTreeSextic_sound soNbr_87 soC_87 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_88 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 10 2 14 6 12 4 0 8) (packN8 11 3 15 7 13 5 1 9))) (.nd (.nd (packN8 7 15 11 3 9 1 13 5) (packN8 8 0 12 4 10 2 14 6)) (.lf 0))) (.nd (.nd (.nd (packN8 6 14 10 2 8 0 12 4) (packN8 7 15 11 3 9 1 13 5)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 10 2 14 6 12 4 0 8)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_88 : TreeSexticCert := { v0 := (.nd (packN8 0 10 11 7 5 2 13 15) (packN8 6 1 12 14 4 8 3 9)), v0Inv := (.nd (packN8 0 11 3 5 10 8 1 13) (packN8 9 15 2 6 7 4 12 14)), s0 := (.nd (packN8 6 7 11 13 8 1 5 15) (packN8 2 0 4 3 10 12 14 9)), v1 := (.nd (packN8 0 5 3 10 11 8 6 13) (packN8 1 14 12 4 2 9 15 7)), v1Inv := (.nd (packN8 0 10 13 5 3 12 6 9) (packN8 1 11 8 14 4 2 15 7)), s1 := (.nd (packN8 1 9 13 6 3 4 15 8) (packN8 11 10 14 7 12 2 0 5)), v2 := (.nd (packN8 0 4 12 7 11 13 9 8) (packN8 10 14 2 1 5 6 3 15)), v2Inv := (.nd (packN8 0 14 8 4 5 1 11 9) (packN8 13 6 3 10 7 2 12 15)), s2 := (.nd (packN8 10 15 14 2 9 11 7 13) (packN8 8 3 12 6 4 5 1 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_88 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_88) := checkTreeSextic_sound soNbr_88 soC_88 rfl

end AlspachSixReg
