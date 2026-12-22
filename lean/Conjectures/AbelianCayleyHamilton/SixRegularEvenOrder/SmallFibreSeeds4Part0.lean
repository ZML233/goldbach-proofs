import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreHelper

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_7 : BTree Nat := (.nd (.nd (packN8 1 5 3 7 0 4 2 6) (packN8 5 1 7 3 4 0 6 2)) (.nd (packN8 2 6 4 0 3 7 5 1) (packN8 6 2 0 4 7 3 1 5)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_7_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_7_1 : BTree Nat := (packN8 1 5 3 7 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_7_2 : BTree Nat := (packN8 2 6 4 0 3 7 5 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_7_3 : BTree Nat := (packN8 3 7 5 1 2 6 4 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_7_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_7_5 : BTree Nat := (packN8 5 1 7 3 4 0 6 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_7_6 : BTree Nat := (packN8 6 2 0 4 7 3 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_7_7 : BTree Nat := (packN8 7 3 1 5 6 2 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_7 (t : Fin 8) : BTree Nat :=
  match t.val with
  | 0 => sfTw_7_0
  | 1 => sfTw_7_1
  | 2 => sfTw_7_2
  | 3 => sfTw_7_3
  | 4 => sfTw_7_4
  | 5 => sfTw_7_5
  | 6 => sfTw_7_6
  | _ => sfTw_7_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_7_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_0_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 9 14 26 19 30 3) (packN8 25 23 7 13 20 10 29 4)) (.nd (packN8 1 22 15 12 28 11 24 6) (packN8 27 18 31 5 17 8 21 2))), v0Inv := (.nd (.nd (packN8 0 16 23 13 30 6 25 5) (packN8 31 19 22 4 29 17 24 12)) (.nd (packN8 1 7 8 2 27 15 26 14) (packN8 28 20 21 3 10 18 9 11))), s0 := (.nd (.nd (packN8 1 22 14 29 2 17 13 20) (packN8 0 19 8 28 4 23 12 24)) (.nd (packN8 25 9 15 27 3 16 5 21) (packN8 6 11 10 26 31 18 7 30))), v1 := (.nd (.nd (packN8 0 3 19 9 23 14 29 26) (packN8 16 7 30 10 20 13 4 25)) (.nd (packN8 8 2 27 12 21 15 5 31) (packN8 17 6 28 18 22 11 1 24))), v1Inv := (.nd (.nd (packN8 0 2 1 31 14 6 25 11) (packN8 17 27 26 28 19 7 20 10)) (.nd (packN8 15 3 24 30 13 5 22 12) (packN8 16 8 23 9 18 4 21 29))), s1 := (.nd (.nd (packN8 8 17 16 0 1 22 10 29) (packN8 7 26 18 31 14 19 15 28)) (.nd (packN8 3 23 12 24 4 20 11 5) (packN8 2 27 9 30 6 21 13 25))), v2 := (.nd (.nd (packN8 0 16 19 29 9 10 4 14) (packN8 7 26 25 3 13 23 20 30)) (.nd (packN8 5 24 17 27 8 15 12 22) (packN8 1 2 28 11 21 31 18 6))), v2Inv := (.nd (.nd (packN8 0 16 5 17 12 14 13 11) (packN8 19 15 20 18 31 29 28 30)) (.nd (packN8 3 9 4 10 1 7 6 24) (packN8 26 8 27 25 2 22 21 23))), s2 := (.nd (.nd (packN8 5 24 13 26 12 18 20 4) (packN8 10 16 15 2 0 30 22 6)) (.nd (packN8 9 25 8 28 7 19 21 27) (packN8 11 17 14 3 1 31 23 29))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_0_e : TransverseLayerDecomp 4 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_0 sfItw_7_0 sfC_7_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 6 21 0 1 18 20 0) (packN8 9 11 13 0 15 22 2 0)) (.nd (packN8 8 14 5 0 7 19 4 0) (packN8 17 10 12 0 23 16 3 0))), v0Inv := (.nd (.nd (packN8 0 23 1 0 13 12 11 0) (packN8 14 20 19 0 16 22 17 0)) (.nd (packN8 4 3 2 0 9 8 10 0) (packN8 15 21 18 0 5 7 6 0))), s0 := (.nd (.nd (packN8 8 0 9 0 2 4 20 0) (packN8 3 19 18 0 14 16 11 0)) (.nd (packN8 7 1 17 0 13 5 12 0) (packN8 6 22 10 0 15 21 23 0))), v1 := (.nd (.nd (packN8 0 6 18 0 7 13 11 0) (packN8 3 14 21 0 17 10 12 0)) (.nd (packN8 1 22 16 0 23 15 9 0) (packN8 5 8 19 0 20 2 4 0))), v1Inv := (.nd (.nd (packN8 0 9 19 0 15 7 14 0) (packN8 23 8 22 0 16 17 18 0)) (.nd (packN8 1 6 13 0 3 10 20 0) (packN8 2 11 12 0 4 5 21 0))), s1 := (.nd (.nd (packN8 1 21 13 0 6 18 4 0) (packN8 0 16 2 0 22 14 8 0)) (.nd (packN8 3 20 12 0 7 19 15 0) (packN8 5 11 9 0 23 17 10 0))), v2 := (.nd (.nd (packN8 0 21 10 0 9 18 19 0) (packN8 4 22 16 0 14 7 11 0)) (.nd (packN8 5 20 8 0 15 2 3 0) (packN8 1 23 17 0 12 6 13 0))), v2Inv := (.nd (.nd (packN8 0 10 9 0 2 17 7 0) (packN8 21 20 8 0 23 18 6 0)) (.nd (packN8 3 11 4 0 1 16 15 0) (packN8 13 12 14 0 22 19 5 0))), s2 := (.nd (.nd (packN8 5 17 16 0 1 22 10 0) (packN8 7 2 8 0 0 23 12 0)) (.nd (packN8 9 19 15 0 4 20 21 0) (packN8 11 3 13 0 6 18 14 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_0_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_0 sfItw_7_0 sfC_7_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_7_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_0 (by decide))) := extend_tree_zero (by decide) sfHor_7 sfTw_7_0 sfTr_7_0_e sfTr_7_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_7_1 : BTree Nat := (packN8 1 5 3 7 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_1_e : TreeLayerCert := { v0 := (.nd (packN8 0 10 8 7 11 14 1 4) (packN8 2 12 9 6 13 15 3 5)), v0Inv := (.nd (packN8 0 4 14 9 1 8 13 10) (packN8 6 5 15 3 7 2 12 11)), s0 := (.nd (packN8 2 9 5 14 11 12 4 15) (packN8 3 1 0 8 10 13 6 7)), v1 := (.nd (packN8 0 8 2 5 14 4 11 15) (packN8 6 1 3 13 7 12 10 9)), v1Inv := (.nd (packN8 0 8 10 11 4 7 1 2) (packN8 9 15 12 13 5 6 3 14)), s1 := (.nd (packN8 6 1 12 5 3 8 14 7) (packN8 4 0 13 15 11 10 2 9)), v2 := (.nd (packN8 0 2 3 9 7 13 15 14) (packN8 1 4 6 11 5 12 10 8)), v2Inv := (.nd (packN8 0 15 9 11 8 7 5 14) (packN8 1 12 3 10 4 13 2 6)), s2 := (.nd (packN8 1 0 13 9 4 2 15 8) (packN8 7 11 3 12 6 14 5 10)), d0 := (.lf false), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_1_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_1 sfItw_7_1 sfC_7_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 13 0 3 20 10 0) (packN8 7 23 14 0 4 9 19 0)) (.nd (packN8 6 17 11 0 1 12 2 0) (packN8 5 22 15 0 21 8 18 0))), v0Inv := (.nd (.nd (packN8 0 16 23 0 6 20 21 0) (packN8 13 15 12 0 1 19 10 0)) (.nd (packN8 5 17 22 0 3 7 8 0) (packN8 4 14 9 0 2 18 11 0))), s0 := (.nd (.nd (.nd (.nd (packN2 6 17) (.lf 0)) (packN4 21 12 9 0)) (packN8 19 16 2 0 7 20 15 0)) (.nd (packN8 4 23 8 0 3 13 11 0) (packN8 1 18 14 0 5 22 10 0))), v1 := (.nd (.nd (packN8 0 13 19 0 10 9 14 0) (packN8 4 16 23 0 3 20 7 0)) (.nd (packN8 2 8 21 0 18 17 22 0) (packN8 12 1 6 0 11 5 15 0))), v1Inv := (.nd (.nd (packN8 0 18 17 0 2 22 3 0) (packN8 1 5 4 0 11 13 12 0)) (.nd (packN8 19 21 20 0 23 9 16 0) (packN8 6 8 7 0 14 10 15 0))), s1 := (.nd (.nd (packN8 2 1 16 0 12 5 10 0) (packN8 4 3 18 0 14 7 22 0)) (.nd (packN8 9 20 17 0 0 23 8 0) (packN8 11 21 19 0 15 6 13 0))), v2 := (.nd (.nd (packN8 0 23 13 0 3 16 10 0) (packN8 7 20 14 0 4 19 9 0)) (.nd (packN8 1 18 12 0 6 22 11 0) (packN8 2 21 8 0 5 17 15 0))), v2Inv := (.nd (.nd (packN8 0 20 11 0 6 18 9 0) (packN8 3 17 12 0 5 21 10 0)) (.nd (packN8 1 23 14 0 7 19 8 0) (packN8 4 22 13 0 2 16 15 0))), s2 := (.nd (.nd (packN8 1 22 10 0 5 21 14 0) (packN8 3 20 11 0 4 19 8 0)) (.nd (packN8 7 0 15 0 13 16 12 0) (packN8 6 17 9 0 2 18 23 0))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_1_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_1 sfItw_7_1 sfC_7_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_7_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_1 (by decide))) := extend_tree_nz (by decide) sfHor_7 sfTw_7_1 sfTr_7_1_e sfTr_7_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_7_2 : BTree Nat := (packN8 6 2 0 4 7 3 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_2_e : TreeLayerCert := { v0 := (.nd (packN8 0 3 10 15 9 13 12 8) (packN8 1 5 4 14 11 7 6 2)), v0Inv := (.nd (packN8 0 14 5 6 15 4 7 13) (packN8 1 2 9 10 8 3 11 12)), s0 := (.nd (packN8 1 2 12 6 0 4 3 8) (packN8 9 11 13 7 5 10 15 14)), v1 := (.nd (packN8 0 2 6 10 11 9 1 13) (packN8 5 3 7 15 14 12 4 8)), v1Inv := (.nd (packN8 0 15 7 11 8 12 4 3) (packN8 6 10 1 14 9 2 5 13)), s1 := (.nd (packN8 5 0 2 10 3 15 7 6) (packN8 4 12 11 8 9 14 1 13)), v2 := (.nd (packN8 0 9 7 11 4 1 10 12) (packN8 6 15 2 13 5 3 8 14)), v2Inv := (.nd (packN8 0 7 2 14 5 6 1 15) (packN8 10 8 3 13 11 12 4 9)), s2 := (.nd (packN8 6 9 5 14 10 8 4 0) (packN8 3 15 7 12 11 13 2 1)), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_2_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_2 sfItw_7_2 sfC_7_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 10 0 9 23 3 0) (packN8 4 16 19 0 14 20 7 0)) (.nd (packN8 2 21 11 0 12 18 5 0) (packN8 1 22 17 0 8 6 15 0))), v0Inv := (.nd (.nd (packN8 0 18 7 0 2 22 5 0) (packN8 1 21 8 0 23 19 6 0)) (.nd (packN8 3 11 4 0 13 17 16 0) (packN8 12 10 9 0 14 20 15 0))), s0 := (.nd (.nd (packN8 2 22 10 0 1 6 14 0) (packN8 4 20 11 0 0 23 8 0)) (.nd (packN8 9 3 12 0 7 16 21 0) (packN8 5 17 19 0 15 18 13 0))), v1 := (.nd (.nd (packN8 0 20 23 0 13 14 10 0) (packN8 3 7 16 0 9 19 4 0)) (.nd (packN8 1 21 17 0 8 22 18 0) (packN8 11 6 2 0 15 5 12 0))), v1Inv := (.nd (.nd (packN8 0 10 5 0 14 16 15 0) (packN8 11 13 12 0 19 21 20 0)) (.nd (packN8 1 9 6 0 23 17 4 0) (packN8 2 22 3 0 18 8 7 0))), s1 := (.nd (.nd (packN8 1 2 9 0 12 21 20 0) (packN8 10 4 18 0 14 19 22 0)) (.nd (packN8 3 16 15 0 0 7 8 0) (packN8 11 5 13 0 6 17 23 0))), v2 := (.nd (.nd (packN8 0 10 7 0 19 9 4 0) (packN8 16 14 3 0 23 20 13 0)) (.nd (packN8 8 15 2 0 21 17 5 0) (packN8 18 11 6 0 1 22 12 0))), v2Inv := (.nd (.nd (packN8 0 2 1 0 12 22 15 0) (packN8 9 3 16 0 11 23 18 0)) (.nd (packN8 7 21 20 0 13 5 14 0) (packN8 10 4 19 0 8 6 17 0))), s2 := (.nd (.nd (packN8 8 18 16 0 5 22 10 0) (packN8 3 19 15 0 4 0 11 0)) (.nd (packN8 7 20 17 0 13 23 12 0) (packN8 6 21 9 0 2 1 14 0))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_2_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_2 sfItw_7_2 sfC_7_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_7_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_2 (by decide))) := extend_tree_nz (by decide) sfHor_7 sfTw_7_2 sfTr_7_2_e sfTr_7_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_7_3 : BTree Nat := (packN8 7 3 1 5 6 2 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_3_e : TreeLayerCert := { v0 := (.nd (packN8 0 14 7 4 10 9 13 3) (packN8 2 8 15 1 5 11 12 6)), v0Inv := (.nd (packN8 0 9 12 7 1 2 15 8) (packN8 13 10 3 6 14 11 4 5)), s0 := (.nd (packN8 2 9 1 14 10 5 0 8) (packN8 3 11 7 12 6 4 15 13)), v1 := (.nd (packN8 0 4 7 13 10 3 9 14) (packN8 8 5 1 6 12 11 2 15)), v1Inv := (.nd (packN8 0 1 8 3 7 2 13 14) (packN8 5 6 9 12 10 11 4 15)), s1 := (.nd (packN8 8 10 5 7 4 12 14 15) (packN8 9 2 3 6 11 13 1 0)), v2 := (.nd (packN8 0 4 10 3 14 7 9 13) (packN8 1 6 15 8 11 2 12 5)), v2Inv := (.nd (packN8 0 13 8 7 11 4 9 2) (packN8 1 6 15 14 12 3 10 5)), s2 := (.nd (packN8 1 13 6 4 3 15 7 11) (packN8 14 12 0 5 8 10 2 9)), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_3_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_3 sfItw_7_3 sfC_7_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 12 18 0 23 22 3 0) (packN8 9 8 7 0 2 21 19 0)) (.nd (packN8 1 13 20 0 17 16 11 0) (packN8 15 14 5 0 10 6 4 0))), v0Inv := (.nd (.nd (packN8 0 21 18 0 15 9 16 0) (packN8 6 8 7 0 23 20 19 0)) (.nd (packN8 1 5 2 0 11 22 17 0) (packN8 12 14 13 0 10 4 3 0))), s0 := (.nd (.nd (packN8 1 21 14 0 12 7 13 0) (packN8 10 20 18 0 0 16 22 0)) (.nd (packN8 9 2 15 0 3 6 8 0) (packN8 11 4 19 0 5 17 23 0))), v1 := (.nd (.nd (packN8 0 11 20 0 7 17 1 0) (packN8 3 8 19 0 14 18 5 0)) (.nd (packN8 2 10 21 0 15 16 4 0) (packN8 6 9 22 0 12 23 13 0))), v1Inv := (.nd (.nd (packN8 0 21 18 0 13 8 7 0) (packN8 1 22 17 0 3 11 6 0)) (.nd (packN8 12 20 19 0 14 9 15 0) (packN8 2 10 16 0 4 23 5 0))), s1 := (.nd (.nd (packN8 2 18 9 0 5 21 20 0) (packN8 3 23 8 0 7 1 12 0)) (.nd (packN8 4 16 17 0 13 19 11 0) (packN8 6 22 10 0 15 0 14 0))), v2 := (.nd (.nd (packN8 0 6 21 0 17 1 12 0) (packN8 18 2 15 0 22 16 11 0)) (.nd (packN8 5 4 13 0 20 3 9 0) (packN8 19 7 10 0 23 8 14 0))), v2Inv := (.nd (.nd (packN8 0 22 23 0 17 5 12 0) (packN8 18 2 11 0 16 6 15 0)) (.nd (packN8 20 4 13 0 1 8 9 0) (packN8 21 3 14 0 19 7 10 0))), s2 := (.nd (.nd (.nd (.nd (packN2 5 8) (.lf 0)) (packN4 2 22 9 0)) (packN8 7 19 12 0 4 23 6 0)) (.nd (packN8 3 20 11 0 18 13 15 0) (packN8 16 17 14 0 1 21 10 0))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_3_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_3 sfItw_7_3 sfC_7_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_7_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_3 (by decide))) := extend_tree_nz (by decide) sfHor_7 sfTw_7_3 sfTr_7_3_e sfTr_7_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_7_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_4_e : TreeLayerCert := { v0 := (.nd (packN8 0 10 4 3 9 14 7 13) (packN8 8 6 1 11 5 2 15 12)), v0Inv := (.nd (packN8 0 1 4 15 11 8 9 10) (packN8 5 2 3 14 12 13 6 7)), s0 := (.nd (packN8 8 9 1 0 3 6 14 2) (packN8 7 5 4 12 11 13 15 10)), v1 := (.nd (packN8 0 14 3 7 9 10 13 4) (packN8 1 12 5 6 15 11 8 2)), v1Inv := (.nd (packN8 0 7 14 9 15 10 13 8) (packN8 1 2 5 6 4 11 12 3)), s1 := (.nd (packN8 1 14 2 10 0 11 4 12) (packN8 9 15 13 8 5 7 6 3)), v2 := (.nd (packN8 0 9 10 13 7 14 4 3) (packN8 5 11 8 1 2 15 12 6)), v2Inv := (.nd (packN8 0 5 6 7 3 4 15 10) (packN8 13 8 1 12 14 9 2 11)), s2 := (.nd (packN8 5 4 12 9 10 8 0 15) (packN8 3 11 7 1 6 14 2 13)), d0 := (.lf true), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_4_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_4 sfItw_7_4 sfC_7_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_7_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 19 0 7 1 6 0) (packN8 3 13 23 0 10 17 8 0)) (.nd (packN8 5 12 22 0 15 9 14 0) (packN8 2 21 18 0 11 20 16 0))), v0Inv := (.nd (.nd (packN8 0 15 14 0 16 23 17 0) (packN8 3 11 6 0 12 9 13 0)) (.nd (packN8 20 22 21 0 1 19 18 0) (packN8 2 8 7 0 4 10 5 0))), s0 := (.nd (.nd (packN8 5 4 16 0 12 0 13 0) (packN8 7 6 11 0 14 23 8 0)) (.nd (packN8 9 20 17 0 3 1 21 0) (packN8 2 22 19 0 15 18 10 0))), v1 := (.nd (.nd (packN8 0 8 23 0 9 21 6 0) (packN8 3 18 19 0 14 22 5 0)) (.nd (packN8 1 10 17 0 12 20 4 0) (packN8 11 16 7 0 15 2 13 0))), v1Inv := (.nd (.nd (packN8 0 19 16 0 13 21 5 0) (packN8 23 18 17 0 12 22 6 0)) (.nd (packN8 1 9 4 0 14 20 15 0) (packN8 2 10 3 0 11 8 7 0))), s1 := (.nd (.nd (packN8 1 21 10 0 5 22 14 0) (packN8 0 16 18 0 4 2 15 0)) (.nd (packN8 3 19 12 0 13 20 8 0) (packN8 11 7 9 0 6 17 23 0))), v2 := (.nd (.nd (packN8 0 16 12 0 21 13 1 0) (packN8 3 14 2 0 18 9 5 0)) (.nd (packN8 6 22 10 0 19 15 7 0) (packN8 23 11 4 0 20 8 17 0))), v2Inv := (.nd (.nd (packN8 0 16 23 0 11 7 8 0) (packN8 10 6 9 0 1 17 18 0)) (.nd (packN8 12 15 22 0 14 4 20 0) (packN8 2 5 19 0 13 3 21 0))), s2 := (.nd (.nd (.nd (.nd (packN2 6 22) (.lf 0)) (packN4 1 12 10 0)) (packN8 4 20 2 0 3 14 11 0)) (.nd (packN8 7 16 8 0 17 19 15 0) (packN8 23 18 13 0 5 21 9 0))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_7_4_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_7 sfTw_7_4 sfItw_7_4 sfC_7_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_7_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 sfTw_7_4 (by decide))) := extend_tree_nz (by decide) sfHor_7 sfTw_7_4 sfTr_7_4_e sfTr_7_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_7_all (t : Fin 8) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_7) (twistFnT 8 (sfTwOf_7 t) (by decide))) := by
  have ht : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_7_0 m (by simpa using hm)
  · exact sfExt_7_1 m (by simpa using hm)
  · exact sfExt_7_2 m (by simpa using hm)
  · exact sfExt_7_3 m (by simpa using hm)
  · exact sfExt_7_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_7 sfTw_7_1 sfTw_7_5 (packN8 0 4 2 6 5 1 7 3) (packN8 0 4 2 6 5 1 7 3) rfl rfl rfl rfl (sfExt_7_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_7 sfTw_7_2 sfTw_7_6 (packN8 0 4 6 2 1 5 7 3) (packN8 0 4 6 2 1 5 7 3) rfl rfl rfl rfl (sfExt_7_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_7 sfTw_7_3 sfTw_7_7 (packN8 0 4 6 2 1 5 7 3) (packN8 0 4 6 2 1 5 7 3) rfl rfl rfl rfl (sfExt_7_3 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_17 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 8 5 1 0 10 7 3 0) (.nd (packN4 9 6 2 0) (.nd (.lf 0) (packN2 4 0))))) (.nd (.nd (packN8 3 0 7 0 5 2 9 0) (packN8 4 1 8 0 6 0 10 0)) (.nd (packN8 10 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 0 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 1 8 0) (packN8 3 0 7 0 5 0 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_3 : BTree Nat := (.nd (packN8 3 0 7 0 5 2 9 0) (packN8 4 1 8 0 6 0 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_4 : BTree Nat := (.nd (packN8 4 1 8 0 6 3 10 0) (.nd (packN4 5 2 9 0) (.nd (packN2 7 0) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_5 : BTree Nat := (.nd (.nd (packN4 5 2 9 0) (.nd (packN2 7 4) (.lf 0))) (packN8 6 3 10 0 8 0 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_6 : BTree Nat := (.nd (packN8 6 3 10 0 8 5 1 0) (.nd (.nd (packN2 7 4) (.lf 0)) (packN4 9 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_7 : BTree Nat := (.nd (.nd (.nd (packN2 7 4) (.lf 0)) (packN4 9 6 2 0)) (packN8 8 5 1 0 10 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_8 : BTree Nat := (.nd (packN8 8 5 1 0 10 7 3 0) (.nd (packN4 9 6 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_9 : BTree Nat := (.nd (packN8 9 6 2 0 0 8 4 0) (packN8 10 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_17_10 : BTree Nat := (.nd (packN8 10 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_17 (t : Fin 11) : BTree Nat :=
  match t.val with
  | 0 => sfTw_17_0
  | 1 => sfTw_17_1
  | 2 => sfTw_17_2
  | 3 => sfTw_17_3
  | 4 => sfTw_17_4
  | 5 => sfTw_17_5
  | 6 => sfTw_17_6
  | 7 => sfTw_17_7
  | 8 => sfTw_17_8
  | 9 => sfTw_17_9
  | _ => sfTw_17_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_17_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 39 33 0 4 17 23 0) (packN8 19 27 32 0 1 0 13 0)) (.nd (packN8 41 37 42 0 6 21 15 0) (packN8 14 29 25 0 35 0 5 0))) (.nd (.nd (packN8 8 40 43 0 7 20 12 0) (packN8 11 28 24 0 34 0 2 0)) (.nd (packN8 30 26 31 0 9 10 16 0) (packN8 3 18 22 0 36 0 38 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 20 27 0 1 33 21 0) (packN8 8 15 41 0 25 0 37 0)) (.nd (packN8 29 13 39 0 43 18 35 0) (packN8 10 31 23 0 6 0 3 0))) (.nd (.nd (packN8 12 16 40 0 11 2 22 0) (packN8 30 34 42 0 28 0 38 0)) (.nd (packN8 7 14 4 0 5 17 36 0) (packN8 9 32 24 0 26 0 19 0)))), s0 := (.nd (.nd (.nd (packN8 8 24 13 0 41 37 25 0) (packN8 7 33 21 0 15 0 29 0)) (.nd (packN8 5 35 17 0 0 31 27 0) (packN8 9 39 23 0 3 0 19 0))) (.nd (.nd (packN8 34 43 20 0 1 30 22 0) (packN8 38 26 10 0 2 0 18 0)) (.nd (packN8 4 36 11 0 14 42 28 0) (packN8 6 40 12 0 16 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 39 24 0 7 29 27 0) (packN8 22 15 9 0 19 0 3 0)) (.nd (packN8 12 37 34 0 5 41 35 0) (packN8 43 25 31 0 21 0 17 0))) (.nd (.nd (packN8 1 36 23 0 8 40 38 0) (packN8 32 14 20 0 18 0 6 0)) (.nd (packN8 11 4 42 0 16 33 2 0) (packN8 10 26 30 0 13 0 28 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 5 11 0 9 41 16 0) (packN8 35 33 21 0 2 0 31 0)) (.nd (packN8 27 18 13 0 7 19 39 0) (packN8 29 25 4 0 37 0 23 0))) (.nd (.nd (packN8 1 43 30 0 20 42 38 0) (packN8 10 34 14 0 15 0 40 0)) (.nd (packN8 28 26 12 0 3 6 24 0) (packN8 8 32 17 0 36 0 22 0)))), s1 := (.nd (.nd (.nd (packN8 1 43 19 0 5 41 23 0) (packN8 15 37 31 0 11 0 39 0)) (.nd (packN8 3 42 21 0 7 9 29 0) (packN8 17 35 32 0 25 0 27 0))) (.nd (.nd (packN8 12 0 28 0 20 33 26 0) (packN8 16 4 13 0 24 0 40 0)) (.nd (packN8 6 2 18 0 22 10 38 0) (packN8 8 36 34 0 14 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 42 16 0 15 29 9 0) (packN8 28 34 12 0 43 0 4 0)) (.nd (packN8 36 38 14 0 7 21 2 0) (packN8 23 22 19 0 24 0 6 0))) (.nd (.nd (packN8 3 41 17 0 18 32 10 0) (packN8 31 33 20 0 35 0 5 0)) (.nd (packN8 25 37 13 0 40 11 1 0) (packN8 26 30 8 0 27 0 39 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 41 16 0 23 11 14 0) (packN8 28 2 21 0 20 0 4 0)) (.nd (packN8 26 36 9 0 25 32 7 0) (packN8 30 34 38 0 18 0 39 0))) (.nd (.nd (packN8 27 37 17 0 24 33 3 0) (packN8 29 35 42 0 19 0 40 0)) (.nd (packN8 1 13 22 0 43 12 15 0) (packN8 10 31 6 0 8 0 5 0)))), s2 := (.nd (.nd (.nd (packN8 3 21 17 0 9 43 27 0) (packN8 5 25 19 0 20 0 31 0)) (.nd (packN8 1 33 7 0 2 41 15 0) (packN8 39 37 30 0 13 0 29 0))) (.nd (.nd (packN8 4 22 14 0 10 38 28 0) (packN8 6 34 11 0 12 0 32 0)) (.nd (packN8 36 24 8 0 0 35 16 0) (packN8 40 42 26 0 18 0 23 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_0_e : TransverseLayerDecomp 4 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_0 sfItw_17_0 sfC_17_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 22 17 0 14 0 20 0) (packN8 27 0 29 0 5 0 2 0)) (.nd (packN8 19 0 31 0 26 0 23 0) (packN8 25 0 10 0 7 0 21 0))) (.nd (.nd (packN8 8 0 28 0 15 0 12 0) (packN8 24 0 32 0 6 0 13 0)) (.nd (packN8 16 0 30 0 4 0 1 0) (packN8 3 0 9 0 18 0 11 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 21 3 0 1 0 5 0) (packN8 11 0 24 0 25 0 17 0)) (.nd (packN8 28 0 15 0 22 0 10 0) (packN8 13 0 32 0 8 0 19 0))) (.nd (.nd (packN8 27 0 16 0 23 0 6 0) (packN8 12 0 30 0 29 0 20 0)) (.nd (packN8 7 0 2 0 31 0 4 0) (packN8 14 0 26 0 9 0 18 0)))), s0 := (.nd (.nd (.nd (packN8 8 10 27 0 19 0 25 0) (packN8 5 0 12 0 23 0 31 0)) (.nd (packN8 13 0 17 0 9 0 4 0) (.nd (.nd (packN2 7 0) (.lf 0)) (packN4 15 0 29 0)))) (.nd (.nd (packN8 2 0 28 0 20 0 3 0) (packN8 6 0 11 0 21 0 32 0)) (.nd (packN8 14 0 16 0 22 0 24 0) (packN8 18 0 1 0 26 0 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 11 28 0 32 0 4 0) (packN8 27 0 20 0 15 0 30 0)) (.nd (packN8 2 0 18 0 13 0 9 0) (packN8 23 0 10 0 17 0 25 0))) (.nd (.nd (packN8 3 0 29 0 24 0 1 0) (packN8 26 0 21 0 16 0 22 0)) (.nd (packN8 5 0 19 0 12 0 8 0) (packN8 31 0 7 0 6 0 14 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 8 13 0 27 0 9 0) (packN8 24 0 20 0 11 0 16 0)) (.nd (packN8 2 0 18 0 22 0 5 0) (packN8 15 0 29 0 31 0 28 0))) (.nd (.nd (packN8 25 0 14 0 26 0 30 0) (packN8 3 0 21 0 10 0 17 0)) (.nd (packN8 1 0 19 0 32 0 4 0) (packN8 23 0 6 0 12 0 7 0)))), s1 := (.nd (.nd (.nd (packN8 3 24 17 0 30 0 13 0) (packN8 1 0 21 0 15 0 29 0)) (.nd (packN8 5 0 19 0 7 0 23 0) (packN8 28 0 25 0 11 0 22 0))) (.nd (.nd (packN8 9 0 6 0 8 0 14 0) (packN8 27 0 10 0 12 0 18 0)) (.nd (.nd (packN4 2 0 20 0) (.nd (.lf 0) (packN2 26 0))) (packN8 4 0 31 0 16 0 32 0)))), v2 := (.nd (.nd (.nd (packN8 0 10 14 0 25 0 15 0) (packN8 19 0 9 0 8 0 22 0)) (.nd (packN8 12 0 20 0 29 0 21 0) (packN8 27 0 3 0 16 0 24 0))) (.nd (.nd (packN8 1 0 17 0 26 0 18 0) (packN8 30 0 6 0 5 0 23 0)) (.nd (packN8 11 0 31 0 7 0 32 0) (packN8 28 0 4 0 13 0 2 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 27 14 0 12 0 30 0) (packN8 23 0 18 0 2 0 7 0)) (.nd (packN8 31 0 25 0 32 0 9 0) (packN8 21 0 28 0 16 0 5 0))) (.nd (.nd (packN8 1 0 17 0 20 0 8 0) (packN8 13 0 26 0 15 0 10 0)) (.nd (packN8 22 0 4 0 3 0 6 0) (packN8 11 0 29 0 24 0 19 0)))), s2 := (.nd (.nd (.nd (packN8 1 22 13 0 5 0 2 0) (packN8 15 0 31 0 11 0 25 0)) (.nd (.nd (packN4 10 0 21 0) (.nd (.lf 0) (packN2 29 0))) (packN8 3 0 23 0 17 0 27 0))) (.nd (.nd (packN8 12 0 20 0 6 0 26 0) (packN8 16 0 32 0 14 0 7 0)) (.nd (packN8 4 0 30 0 19 0 28 0) (packN8 8 0 24 0 18 0 9 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_0_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_0 sfItw_17_0 sfC_17_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_17_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_0 (by decide))) := extend_tree_zero (by decide) sfHor_17 sfTw_17_0 sfTr_17_0_e sfTr_17_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_17_1 : BTree Nat := (.nd (packN8 10 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 17 0 14 20 9 0) (packN8 4 11 18 0 5 0 2 0)) (.nd (packN8 1 19 7 0 15 21 10 0) (packN8 3 12 8 0 6 0 13 0))), v0Inv := (.nd (.nd (packN8 0 16 11 0 2 20 19 0) (packN8 14 10 13 0 7 0 4 0)) (.nd (packN8 1 8 12 0 6 21 15 0) (packN8 3 17 18 0 9 0 5 0))), s0 := (.nd (.nd (packN8 1 19 9 0 3 21 20 0) (packN8 13 8 2 0 17 0 15 0)) (.nd (packN8 4 7 10 0 6 0 16 0) (packN8 14 11 12 0 18 0 5 0))), v1 := (.nd (.nd (packN8 0 15 4 0 11 19 1 0) (packN8 13 17 2 0 10 0 6 0)) (.nd (packN8 3 18 5 0 21 8 9 0) (packN8 14 20 12 0 7 0 16 0))), v1Inv := (.nd (.nd (packN8 0 15 21 0 8 19 11 0) (packN8 10 17 6 0 14 0 3 0)) (.nd (packN8 12 18 13 0 9 5 2 0) (packN8 1 20 4 0 7 0 16 0))), s1 := (.nd (.nd (.nd (.nd (packN2 3 15) (.lf 0)) (packN4 5 19 1 0)) (packN8 12 17 7 0 16 0 11 0)) (.nd (packN8 9 20 6 0 2 10 14 0) (packN8 13 8 21 0 4 0 18 0))), v2 := (.nd (.nd (packN8 0 7 12 0 19 1 17 0) (packN8 20 3 4 0 21 0 5 0)) (.nd (packN8 10 6 15 0 18 11 16 0) (packN8 9 2 14 0 13 0 8 0))), v2Inv := (.nd (.nd (packN8 0 13 15 0 10 2 8 0) (packN8 19 5 1 0 17 0 11 0)) (.nd (packN8 20 12 3 0 14 6 7 0) (packN8 18 4 21 0 16 0 9 0))), s2 := (.nd (.nd (packN8 10 5 7 0 14 9 15 0) (packN8 1 21 20 0 3 0 17 0)) (.nd (packN8 11 16 19 0 8 13 12 0) (.nd (.nd (packN2 2 18) (.lf 0)) (packN4 6 0 4 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_1_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_1 sfItw_17_1 sfC_17_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 10 30 0 20 0 1 0) (packN8 28 0 11 0 16 0 27 0)) (.nd (packN8 6 0 25 0 18 0 23 0) (packN8 32 0 15 0 8 0 13 0))) (.nd (.nd (packN8 3 0 22 0 17 0 2 0) (packN8 29 0 12 0 5 0 24 0)) (.nd (packN8 7 0 14 0 19 0 26 0) (packN8 31 0 4 0 9 0 21 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 6 12 0 14 0 29 0) (packN8 23 0 8 0 21 0 4 0)) (.nd (packN8 25 0 10 0 32 0 27 0) (packN8 2 0 17 0 19 0 16 0))) (.nd (.nd (packN8 24 0 9 0 15 0 18 0) (packN8 13 0 31 0 30 0 5 0)) (.nd (packN8 1 0 11 0 20 0 28 0) (packN8 3 0 26 0 22 0 7 0)))), s0 := (.nd (.nd (.nd (packN8 3 31 5 0 9 0 13 0) (packN8 1 0 17 0 15 0 29 0)) (.nd (.nd (packN4 23 0 19 0) (.nd (.lf 0) (packN2 27 0))) (packN8 7 0 25 0 11 0 22 0))) (.nd (.nd (packN8 2 0 18 0 30 0 14 0) (packN8 8 0 10 0 21 0 32 0)) (.nd (packN8 6 0 16 0 12 0 24 0) (packN8 28 0 26 0 4 0 20 0)))), v1 := (.nd (.nd (.nd (packN8 0 32 6 0 2 0 28 0) (packN8 24 0 18 0 14 0 8 0)) (.nd (packN8 12 0 20 0 16 0 10 0) (packN8 4 0 30 0 26 0 11 0))) (.nd (.nd (packN8 1 0 9 0 13 0 31 0) (packN8 25 0 29 0 15 0 19 0)) (.nd (packN8 23 0 21 0 17 0 7 0) (packN8 3 0 27 0 5 0 22 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 32 10 0 28 0 4 0) (packN8 6 0 18 0 2 0 24 0)) (.nd (packN8 8 0 20 0 26 0 14 0) (packN8 16 0 31 0 12 0 22 0))) (.nd (.nd (packN8 1 0 11 0 17 0 5 0) (packN8 15 0 19 0 9 0 21 0)) (.nd (packN8 7 0 29 0 30 0 23 0) (packN8 27 0 3 0 13 0 25 0)))), s1 := (.nd (.nd (.nd (packN8 1 0 17 0 19 0 25 0) (packN8 3 0 21 0 23 0 31 0)) (.nd (packN8 13 0 29 0 7 0 5 0) (packN8 9 0 32 0 15 0 27 0))) (.nd (.nd (packN8 12 0 14 0 20 0 4 0) (packN8 6 0 18 0 16 0 30 0)) (.nd (packN8 2 0 11 0 22 0 28 0) (packN8 8 0 24 0 26 0 10 0)))), v2 := (.nd (.nd (.nd (packN8 0 11 10 0 27 0 20 0) (packN8 25 0 23 0 7 0 3 0)) (.nd (packN8 29 0 1 0 15 0 13 0) (packN8 17 0 30 0 5 0 32 0))) (.nd (.nd (packN8 8 0 9 0 16 0 12 0) (packN8 28 0 31 0 4 0 24 0)) (.nd (packN8 26 0 22 0 18 0 14 0) (packN8 6 0 19 0 2 0 21 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 30 9 0 1 0 29 0) (packN8 13 0 24 0 25 0 5 0)) (.nd (packN8 15 0 11 0 16 0 3 0) (packN8 7 0 19 0 27 0 22 0))) (.nd (.nd (packN8 18 0 6 0 17 0 4 0) (packN8 14 0 31 0 26 0 2 0)) (.nd (packN8 28 0 23 0 32 0 8 0) (packN8 12 0 20 0 10 0 21 0)))), s2 := (.nd (.nd (.nd (packN8 8 21 15 0 29 0 32 0) (packN8 5 0 12 0 13 0 17 0)) (.nd (packN8 10 0 7 0 9 0 25 0) (packN8 27 0 23 0 3 0 19 0))) (.nd (.nd (packN8 22 0 6 0 1 0 28 0) (packN8 2 0 11 0 14 0 26 0)) (.nd (.nd (packN4 24 0 20 0) (.nd (.lf 0) (packN2 16 0))) (packN8 4 0 31 0 18 0 30 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_1_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_1 sfItw_17_1 sfC_17_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_17_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_1 (by decide))) := extend_tree_nz (by decide) sfHor_17 sfTw_17_1 sfTr_17_1_e sfTr_17_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_17_2 : BTree Nat := (.nd (packN8 9 6 2 0 0 8 4 0) (packN8 10 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 2 0 18 21 17 0) (packN8 6 14 19 0 4 0 12 0)) (.nd (packN8 3 5 10 0 7 11 20 0) (packN8 9 13 8 0 1 0 15 0))), v0Inv := (.nd (.nd (packN8 0 16 11 0 6 13 14 0) (packN8 8 4 9 0 2 0 18 0)) (.nd (packN8 7 12 3 0 17 20 19 0) (packN8 1 10 21 0 5 0 15 0))), s0 := (.nd (.nd (packN8 3 5 17 0 1 12 15 0) (packN8 10 7 19 0 9 0 13 0)) (.nd (packN8 2 20 18 0 14 11 21 0) (.nd (.nd (packN2 6 8) (.lf 0)) (packN4 4 0 16 0)))), v1 := (.nd (.nd (packN8 0 21 11 0 5 19 15 0) (packN8 9 17 13 0 3 0 7 0)) (.nd (packN8 1 18 12 0 2 20 6 0) (packN8 8 16 4 0 14 0 10 0))), v1Inv := (.nd (.nd (packN8 0 19 3 0 11 21 9 0) (packN8 5 17 15 0 13 0 7 0)) (.nd (packN8 1 18 2 0 4 16 10 0) (packN8 6 20 8 0 14 0 12 0))), s1 := (.nd (.nd (packN8 1 19 5 0 15 0 13 0) (packN8 3 17 21 0 7 0 11 0)) (.nd (packN8 9 16 8 0 2 18 4 0) (packN8 14 20 12 0 10 0 6 0))), v2 := (.nd (.nd (packN8 0 12 18 0 13 9 6 0) (packN8 7 21 14 0 11 0 4 0)) (.nd (packN8 8 1 15 0 2 10 5 0) (packN8 16 20 17 0 19 0 3 0))), v2Inv := (.nd (.nd (packN8 0 3 1 0 14 19 16 0) (packN8 5 8 21 0 12 0 10 0)) (.nd (packN8 17 11 20 0 13 18 4 0) (packN8 15 7 6 0 2 0 9 0))), s2 := (.nd (.nd (packN8 8 13 7 0 3 9 1 0) (.nd (.nd (packN2 11 15) (.lf 0)) (packN4 5 0 17 0))) (.nd (packN8 21 6 10 0 4 20 2 0) (packN8 12 18 19 0 16 0 14 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_2_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_2 sfItw_17_2 sfC_17_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 3 5 0 16 0 24 0) (packN8 19 0 2 0 28 0 22 0)) (.nd (packN8 12 0 9 0 18 0 26 0) (packN8 14 0 21 0 7 0 31 0))) (.nd (.nd (packN8 1 0 6 0 15 0 27 0) (packN8 11 0 13 0 8 0 30 0)) (.nd (packN8 20 0 10 0 29 0 25 0) (packN8 17 0 32 0 4 0 23 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 23 8 0 13 0 24 0) (packN8 15 0 3 0 2 0 12 0)) (.nd (packN8 20 0 10 0 19 0 26 0) (packN8 17 0 28 0 6 0 29 0))) (.nd (.nd (packN8 1 0 7 0 18 0 27 0) (packN8 16 0 22 0 21 0 11 0)) (.nd (packN8 32 0 4 0 5 0 25 0) (packN8 14 0 31 0 9 0 30 0)))), s0 := (.nd (.nd (.nd (packN8 1 24 15 0 7 0 27 0) (packN8 5 0 19 0 20 0 8 0)) (.nd (packN8 13 0 29 0 2 0 25 0) (packN8 9 0 30 0 17 0 31 0))) (.nd (.nd (packN8 12 0 16 0 10 0 22 0) (packN8 6 0 32 0 21 0 28 0)) (.nd (.nd (.nd (.lf 0) (packN2 11 0)) (packN4 14 0 26 0)) (packN8 4 0 3 0 18 0 23 0)))), v1 := (.nd (.nd (.nd (packN8 0 11 15 0 1 0 18 0) (packN8 16 0 26 0 25 0 6 0)) (.nd (packN8 7 0 24 0 31 0 20 0) (packN8 8 0 30 0 13 0 2 0))) (.nd (.nd (packN8 10 0 4 0 32 0 21 0) (packN8 5 0 29 0 14 0 3 0)) (.nd (packN8 27 0 23 0 28 0 17 0) (packN8 9 0 19 0 12 0 22 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 9 4 0 6 0 18 0) (packN8 17 0 26 0 15 0 11 0)) (.nd (packN8 30 0 24 0 1 0 20 0) (packN8 28 0 31 0 13 0 22 0))) (.nd (.nd (packN8 8 0 27 0 7 0 12 0) (packN8 5 0 25 0 14 0 21 0)) (.nd (packN8 29 0 23 0 32 0 3 0) (packN8 2 0 19 0 16 0 10 0)))), s1 := (.nd (.nd (.nd (packN8 10 31 5 0 9 0 23 0) (packN8 24 0 17 0 15 0 25 0)) (.nd (packN8 22 0 21 0 7 0 29 0) (packN8 3 0 11 0 13 0 19 0))) (.nd (.nd (packN8 32 0 6 0 1 0 14 0) (packN8 8 0 20 0 12 0 30 0)) (.nd (.nd (packN4 2 0 18 0) (.nd (.lf 0) (packN2 16 0))) (packN8 27 0 26 0 4 0 28 0)))), v2 := (.nd (.nd (.nd (packN8 0 31 7 0 2 0 11 0) (packN8 13 0 27 0 14 0 32 0)) (.nd (packN8 19 0 17 0 4 0 23 0) (packN8 25 0 10 0 26 0 9 0))) (.nd (.nd (packN8 8 0 18 0 1 0 12 0) (packN8 24 0 30 0 15 0 29 0)) (.nd (packN8 16 0 28 0 3 0 22 0) (packN8 5 0 21 0 6 0 20 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 28 3 0 1 0 5 0) (packN8 10 0 31 0 25 0 19 0)) (.nd (packN8 8 0 17 0 22 0 14 0) (packN8 15 0 27 0 12 0 21 0))) (.nd (.nd (packN8 9 0 18 0 30 0 6 0) (packN8 7 0 23 0 4 0 29 0)) (.nd (packN8 11 0 2 0 24 0 20 0) (packN8 16 0 26 0 13 0 32 0)))), s2 := (.nd (.nd (.nd (packN8 8 29 13 0 19 0 25 0) (packN8 3 0 31 0 23 0 27 0)) (.nd (packN8 1 0 17 0 21 0 6 0) (packN8 7 0 32 0 15 0 10 0))) (.nd (.nd (packN8 4 0 28 0 20 0 5 0) (packN8 2 0 11 0 24 0 9 0)) (.nd (packN8 14 0 16 0 12 0 30 0) (.nd (packN4 18 0 22 0) (.nd (packN2 26 0) (.lf 0)))))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_2_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_2 sfItw_17_2 sfC_17_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_17_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_2 (by decide))) := extend_tree_nz (by decide) sfHor_17 sfTw_17_2 sfTr_17_2_e sfTr_17_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_17_3 : BTree Nat := (.nd (packN8 8 5 1 0 10 7 3 0) (.nd (packN4 9 6 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 17 15 0 12 8 11 0) (packN8 2 1 18 0 5 0 14 0)) (.nd (packN8 10 20 7 0 4 19 3 0) (packN8 13 9 21 0 16 0 6 0))), v0Inv := (.nd (.nd (packN8 0 7 20 0 5 17 4 0) (packN8 2 10 1 0 15 0 14 0)) (.nd (packN8 18 16 19 0 6 11 3 0) (packN8 13 21 12 0 9 0 8 0))), s0 := (.nd (.nd (packN8 10 15 19 0 5 1 4 0) (packN8 13 21 2 0 17 0 6 0)) (.nd (packN8 9 20 8 0 16 11 12 0) (packN8 14 0 3 0 18 0 7 0))), v1 := (.nd (.nd (packN8 0 8 13 0 6 19 20 0) (packN8 4 17 15 0 2 0 10 0)) (.nd (packN8 1 16 14 0 5 11 9 0) (packN8 3 18 12 0 21 0 7 0))), v1Inv := (.nd (.nd (packN8 0 17 16 0 2 12 11 0) (packN8 6 19 14 0 4 0 9 0)) (.nd (packN8 1 18 13 0 5 7 8 0) (packN8 3 20 21 0 15 0 10 0))), s1 := (.nd (.nd (packN8 1 17 16 0 3 9 20 0) (packN8 21 19 7 0 5 0 15 0)) (.nd (packN8 4 18 10 0 2 13 14 0) (.nd (.nd (packN2 6 11) (.lf 0)) (packN4 8 0 12 0)))), v2 := (.nd (.nd (packN8 0 20 9 0 12 5 15 0) (packN8 2 16 7 0 14 0 10 0)) (.nd (packN8 3 19 6 0 11 8 18 0) (packN8 1 13 4 0 17 0 21 0))), v2Inv := (.nd (.nd (packN8 0 18 21 0 11 16 4 0) (packN8 2 13 14 0 9 0 6 0)) (.nd (packN8 3 7 8 0 20 15 19 0) (packN8 1 17 5 0 10 0 12 0))), s2 := (.nd (.nd (.nd (.nd (packN2 3 13) (.lf 0)) (packN4 15 19 11 0)) (packN8 1 10 21 0 7 0 17 0)) (.nd (packN8 12 9 6 0 8 20 5 0) (packN8 2 16 14 0 4 0 18 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_3_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_3 sfItw_17_3 sfC_17_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_3_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 30 28 0 8 0 1 0) (packN8 2 0 10 0 20 0 15 0)) (.nd (packN8 22 0 26 0 18 0 3 0) (packN8 24 0 6 0 16 0 23 0))) (.nd (.nd (packN8 11 0 25 0 19 0 4 0) (packN8 13 0 7 0 17 0 12 0)) (.nd (packN8 32 0 29 0 21 0 14 0) (packN8 5 0 9 0 27 0 31 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 3 14 0 8 0 6 0) (packN8 25 0 12 0 29 0 16 0)) (.nd (packN8 4 0 10 0 20 0 18 0) (packN8 22 0 2 0 27 0 32 0))) (.nd (.nd (packN8 24 0 13 0 23 0 17 0) (packN8 7 0 11 0 5 0 19 0)) (.nd (packN8 26 0 9 0 1 0 15 0) (packN8 21 0 30 0 28 0 31 0)))), s0 := (.nd (.nd (.nd (packN8 11 2 27 0 19 0 5 0) (packN8 3 0 17 0 23 0 25 0)) (.nd (packN8 13 0 21 0 7 0 29 0) (.nd (packN4 9 0 32 0) (.nd (packN2 15 0) (.lf 0))))) (.nd (.nd (packN8 4 0 16 0 1 0 26 0) (packN8 8 0 20 0 24 0 10 0)) (.nd (packN8 14 0 18 0 22 0 28 0) (packN8 6 0 31 0 12 0 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 10 7 0 16 0 17 0) (packN8 4 0 32 0 31 0 30 0)) (.nd (packN8 2 0 27 0 12 0 25 0) (packN8 26 0 11 0 29 0 20 0))) (.nd (.nd (packN8 3 0 8 0 13 0 6 0) (packN8 23 0 21 0 28 0 19 0)) (.nd (packN8 5 0 24 0 1 0 22 0) (packN8 15 0 14 0 18 0 9 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 20 8 0 17 0 19 0) (packN8 4 0 30 0 10 0 13 0)) (.nd (packN8 2 0 15 0 32 0 6 0) (packN8 25 0 27 0 23 0 28 0))) (.nd (.nd (packN8 11 0 24 0 31 0 26 0) (packN8 3 0 21 0 9 0 14 0)) (.nd (packN8 1 0 29 0 22 0 18 0) (packN8 16 0 5 0 7 0 12 0)))), s1 := (.nd (.nd (.nd (packN8 3 21 13 0 27 0 32 0) (packN8 23 0 9 0 1 0 29 0)) (.nd (.nd (packN4 5 0 7 0) (.nd (.lf 0) (packN2 15 0))) (packN8 25 0 30 0 17 0 19 0))) (.nd (.nd (packN8 31 0 6 0 10 0 22 0) (packN8 4 0 11 0 12 0 18 0)) (.nd (packN8 2 0 20 0 14 0 24 0) (packN8 8 0 26 0 16 0 28 0)))), v2 := (.nd (.nd (.nd (packN8 0 8 11 0 24 0 26 0) (packN8 21 0 32 0 6 0 18 0)) (.nd (packN8 2 0 20 0 22 0 4 0) (packN8 14 0 30 0 16 0 28 0))) (.nd (.nd (packN8 1 0 12 0 23 0 7 0) (packN8 13 0 29 0 5 0 17 0)) (.nd (packN8 10 0 31 0 3 0 15 0) (packN8 25 0 27 0 19 0 9 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 20 14 0 32 0 8 0) (packN8 26 0 18 0 17 0 30 0)) (.nd (packN8 2 0 28 0 3 0 24 0) (packN8 12 0 10 0 6 0 22 0))) (.nd (.nd (packN8 1 0 29 0 31 0 7 0) (packN8 13 0 4 0 5 0 21 0)) (.nd (packN8 11 0 15 0 16 0 23 0) (packN8 25 0 9 0 27 0 19 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 1 29 19 0) (.nd (.lf 0) (packN2 23 0))) (packN8 15 0 31 0 20 0 9 0)) (.nd (packN8 10 0 17 0 21 0 7 0) (packN8 5 0 3 0 25 0 27 0))) (.nd (.nd (packN8 2 0 28 0 8 0 24 0) (packN8 16 0 13 0 14 0 30 0)) (.nd (packN8 6 0 11 0 12 0 26 0) (packN8 4 0 22 0 18 0 32 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_3_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_3 sfItw_17_3 sfC_17_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_17_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_3 (by decide))) := extend_tree_nz (by decide) sfHor_17 sfTw_17_3 sfTr_17_3_e sfTr_17_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_17_4 : BTree Nat := (.nd (.nd (.nd (packN2 7 4) (.lf 0)) (packN4 9 6 2 0)) (packN8 8 5 1 0 10 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 6 0 12 21 20 0) (packN8 19 16 14 0 8 0 10 0)) (.nd (packN8 11 5 3 0 15 18 2 0) (packN8 1 13 17 0 9 0 7 0))), v0Inv := (.nd (.nd (packN8 0 18 6 0 16 12 4 0) (packN8 13 21 14 0 8 0 10 0)) (.nd (packN8 3 11 7 0 17 20 19 0) (packN8 9 2 1 0 15 0 5 0))), s0 := (.nd (.nd (packN8 11 13 9 0 5 2 15 0) (packN8 10 0 7 0 3 0 17 0)) (.nd (packN8 12 20 6 0 16 18 21 0) (packN8 14 1 19 0 4 0 8 0))), v1 := (.nd (.nd (packN8 0 7 20 0 8 21 15 0) (packN8 2 17 11 0 16 0 13 0)) (.nd (packN8 1 18 12 0 19 3 14 0) (packN8 5 10 4 0 9 0 6 0))), v1Inv := (.nd (.nd (packN8 0 6 4 0 11 8 9 0) (packN8 2 17 19 0 15 0 13 0)) (.nd (packN8 1 18 7 0 3 20 14 0) (packN8 21 5 10 0 16 0 12 0))), s1 := (.nd (.nd (packN8 1 9 19 0 15 12 11 0) (packN8 5 17 21 0 7 0 13 0)) (.nd (packN8 2 10 20 0 8 3 6 0) (packN8 0 16 4 0 18 0 14 0))), v2 := (.nd (.nd (packN8 0 2 18 0 11 9 6 0) (packN8 7 4 16 0 20 0 12 0)) (.nd (packN8 8 3 15 0 21 10 5 0) (packN8 14 1 17 0 19 0 13 0))), v2Inv := (.nd (.nd (packN8 0 10 1 0 18 6 14 0) (packN8 16 8 21 0 12 0 3 0)) (.nd (packN8 19 11 20 0 13 5 15 0) (packN8 17 7 4 0 2 0 9 0))), s2 := (.nd (.nd (packN8 8 17 7 0 1 19 13 0) (.nd (.nd (packN2 3 15) (.lf 0)) (packN4 5 0 11 0))) (.nd (packN8 9 6 10 0 12 20 2 0) (packN8 4 18 21 0 14 0 16 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_4_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_4 sfItw_17_4 sfC_17_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 10 4 0 9 0 21 0) (packN8 14 0 19 0 27 0 22 0)) (.nd (packN8 2 0 26 0 17 0 29 0) (packN8 7 0 12 0 23 0 31 0))) (.nd (.nd (packN8 1 0 15 0 20 0 18 0) (packN8 25 0 11 0 24 0 30 0)) (.nd (packN8 3 0 8 0 16 0 32 0) (packN8 6 0 13 0 5 0 28 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 27 11 0 19 0 13 0) (packN8 16 0 9 0 22 0 31 0)) (.nd (packN8 2 0 25 0 32 0 18 0) (packN8 7 0 28 0 4 0 29 0))) (.nd (.nd (packN8 1 0 10 0 8 0 5 0) (packN8 15 0 24 0 23 0 26 0)) (.nd (packN8 3 0 20 0 21 0 12 0) (packN8 6 0 14 0 17 0 30 0)))), s0 := (.nd (.nd (.nd (packN8 1 22 27 0 19 0 23 0) (packN8 15 0 17 0 13 0 10 0)) (.nd (.nd (packN4 3 0 29 0) (.nd (.lf 0) (packN2 8 0))) (packN8 9 0 30 0 25 0 31 0))) (.nd (.nd (packN8 2 0 16 0 20 0 7 0) (packN8 4 0 18 0 21 0 32 0)) (.nd (packN8 14 0 11 0 12 0 24 0) (packN8 6 0 5 0 26 0 28 0)))), v1 := (.nd (.nd (.nd (packN8 0 11 6 0 31 0 5 0) (packN8 26 0 15 0 30 0 4 0)) (.nd (packN8 9 0 13 0 12 0 10 0) (packN8 22 0 19 0 28 0 32 0))) (.nd (.nd (packN8 8 0 24 0 20 0 2 0) (packN8 25 0 18 0 29 0 3 0)) (.nd (packN8 27 0 14 0 1 0 7 0) (packN8 23 0 16 0 17 0 21 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 30 23 0 1 0 17 0) (packN8 28 0 9 0 10 0 14 0)) (.nd (packN8 25 0 21 0 26 0 4 0) (packN8 16 0 6 0 19 0 12 0))) (.nd (.nd (packN8 11 0 15 0 2 0 5 0) (packN8 24 0 31 0 18 0 13 0)) (.nd (packN8 29 0 22 0 32 0 3 0) (packN8 27 0 7 0 20 0 8 0)))), s1 := (.nd (.nd (.nd (packN8 8 21 5 0 9 0 13 0) (packN8 3 0 12 0 1 0 17 0)) (.nd (packN8 10 0 19 0 7 0 25 0) (packN8 24 0 23 0 15 0 29 0))) (.nd (.nd (packN8 30 0 6 0 27 0 22 0) (packN8 2 0 11 0 14 0 28 0)) (.nd (.nd (packN4 32 0 16 0) (.nd (.lf 0) (packN2 26 0))) (packN8 4 0 31 0 18 0 20 0)))), v2 := (.nd (.nd (.nd (packN8 0 29 20 0 14 0 31 0) (packN8 8 0 28 0 1 0 15 0)) (.nd (packN8 6 0 30 0 22 0 13 0) (packN8 18 0 24 0 10 0 23 0))) (.nd (.nd (packN8 3 0 19 0 11 0 2 0) (packN8 7 0 25 0 9 0 12 0)) (.nd (packN8 5 0 27 0 4 0 16 0) (packN8 17 0 32 0 21 0 26 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 23 27 0 4 0 22 0) (packN8 11 0 16 0 29 0 20 0)) (.nd (packN8 25 0 6 0 14 0 31 0) (packN8 2 0 10 0 8 0 18 0))) (.nd (.nd (packN8 12 0 7 0 13 0 21 0) (packN8 3 0 15 0 26 0 32 0)) (.nd (packN8 1 0 17 0 9 0 19 0) (packN8 5 0 30 0 28 0 24 0)))), s2 := (.nd (.nd (.nd (packN8 3 31 15 0 7 0 32 0) (packN8 1 0 19 0 23 0 25 0)) (.nd (packN8 13 0 17 0 21 0 29 0) (packN8 5 0 4 0 11 0 27 0))) (.nd (.nd (packN8 9 0 14 0 10 0 24 0) (.nd (packN4 8 0 20 0) (.nd (packN2 16 0) (.lf 0)))) (.nd (packN8 6 0 30 0 22 0 28 0) (packN8 18 0 26 0 12 0 2 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_4_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_4 sfItw_17_4 sfC_17_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_17_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_4 (by decide))) := extend_tree_nz (by decide) sfHor_17 sfTw_17_4 sfTr_17_4_e sfTr_17_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_17_5 : BTree Nat := (.nd (packN8 6 3 10 0 8 5 1 0) (.nd (.nd (packN2 7 4) (.lf 0)) (packN4 9 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 1 0 18 21 19 0) (packN8 16 12 5 0 8 0 17 0)) (.nd (packN8 10 6 4 0 7 11 20 0) (packN8 15 13 2 0 9 0 14 0))), v0Inv := (.nd (.nd (packN8 0 2 6 0 9 13 18 0) (packN8 11 4 1 0 17 0 15 0)) (.nd (packN8 8 14 7 0 10 20 19 0) (packN8 16 12 21 0 5 0 3 0))), s0 := (.nd (.nd (packN8 10 15 9 0 5 17 13 0) (packN8 19 7 16 0 12 0 3 0)) (.nd (packN8 4 14 1 0 2 11 21 0) (.nd (.nd (packN2 6 20) (.lf 0)) (packN4 8 0 18 0)))), v1 := (.nd (.nd (packN8 0 7 18 0 3 6 8 0) (packN8 12 15 11 0 10 0 16 0)) (.nd (packN8 1 4 19 0 2 17 5 0) (packN8 20 9 14 0 21 0 13 0))), v1Inv := (.nd (.nd (packN8 0 14 12 0 17 3 2 0) (packN8 5 8 6 0 20 0 11 0)) (.nd (packN8 1 21 19 0 13 7 15 0) (packN8 4 9 10 0 16 0 18 0))), s1 := (.nd (.nd (packN8 1 13 5 0 15 3 20 0) (packN8 10 19 21 0 17 0 8 0)) (.nd (packN8 12 0 6 0 16 18 7 0) (packN8 2 11 14 0 4 0 9 0))), v2 := (.nd (.nd (packN8 0 1 6 0 20 19 15 0) (packN8 4 17 11 0 10 0 13 0)) (.nd (packN8 3 18 5 0 9 8 14 0) (packN8 21 16 12 0 7 0 2 0))), v2Inv := (.nd (.nd (packN8 0 19 21 0 2 4 11 0) (packN8 15 17 6 0 8 0 13 0)) (.nd (packN8 16 18 5 0 9 3 14 0) (packN8 1 20 10 0 7 0 12 0))), s2 := (.nd (.nd (.nd (.nd (packN2 3 19) (.lf 0)) (packN4 21 9 15 0)) (packN8 1 17 7 0 5 0 13 0)) (.nd (packN8 18 16 10 0 11 20 2 0) (packN8 4 8 12 0 6 0 14 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_5_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_5 sfItw_17_5 sfC_17_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_17_5_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 3 21 0 2 0 29 0) (packN8 10 0 19 0 22 0 15 0)) (.nd (packN8 4 0 12 0 31 0 25 0) (packN8 16 0 9 0 24 0 17 0))) (.nd (.nd (packN8 1 0 11 0 30 0 28 0) (packN8 27 0 8 0 23 0 18 0)) (.nd (packN8 7 0 20 0 32 0 14 0) (packN8 5 0 26 0 13 0 6 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 11 6 0 21 0 14 0) (packN8 2 0 19 0 18 0 25 0)) (.nd (packN8 8 0 29 0 4 0 23 0) (packN8 31 0 12 0 27 0 9 0))) (.nd (.nd (packN8 1 0 30 0 22 0 26 0) (packN8 7 0 16 0 15 0 24 0)) (.nd (packN8 32 0 20 0 17 0 5 0) (packN8 3 0 13 0 28 0 10 0)))), s0 := (.nd (.nd (.nd (packN8 1 22 5 0 9 0 13 0) (packN8 7 0 19 0 20 0 25 0)) (.nd (packN8 30 0 17 0 27 0 29 0) (packN8 3 0 23 0 15 0 31 0))) (.nd (.nd (packN8 4 0 6 0 26 0 14 0) (packN8 2 0 11 0 21 0 28 0)) (.nd (.nd (.nd (.lf 0) (packN2 8 0)) (packN4 12 0 16 0)) (packN8 10 0 24 0 18 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 28 1 0 11 0 5 0) (packN8 4 0 23 0 24 0 31 0)) (.nd (packN8 21 0 13 0 30 0 9 0) (packN8 16 0 25 0 18 0 14 0))) (.nd (.nd (packN8 10 0 2 0 22 0 6 0) (packN8 15 0 26 0 7 0 3 0)) (.nd (packN8 32 0 12 0 27 0 20 0) (packN8 19 0 8 0 29 0 17 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 3 6 0 23 0 12 0) (packN8 4 0 27 0 19 0 32 0)) (.nd (packN8 17 0 14 0 1 0 21 0) (packN8 25 0 9 0 30 0 10 0))) (.nd (.nd (packN8 16 0 31 0 26 0 22 0) (packN8 24 0 2 0 18 0 15 0)) (.nd (packN8 29 0 7 0 8 0 11 0) (packN8 13 0 20 0 5 0 28 0)))), s1 := (.nd (.nd (.nd (packN8 10 4 19 0 5 0 7 0) (.nd (packN4 15 0 31 0) (.nd (packN2 23 0) (.lf 0)))) (.nd (packN8 13 0 29 0 21 0 25 0) (packN8 9 0 30 0 17 0 27 0))) (.nd (.nd (packN8 2 0 28 0 20 0 8 0) (packN8 6 0 32 0 12 0 1 0)) (.nd (packN8 14 0 11 0 22 0 24 0) (packN8 18 0 26 0 16 0 3 0)))), v2 := (.nd (.nd (.nd (packN8 0 11 4 0 26 0 19 0) (packN8 23 0 24 0 9 0 17 0)) (.nd (packN8 7 0 22 0 12 0 21 0) (packN8 28 0 29 0 2 0 13 0))) (.nd (.nd (packN8 8 0 5 0 15 0 18 0) (packN8 31 0 32 0 10 0 16 0)) (.nd (packN8 6 0 25 0 1 0 20 0) (packN8 27 0 30 0 3 0 14 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 21 29 0 1 0 20 0) (packN8 16 0 27 0 10 0 6 0)) (.nd (packN8 14 0 25 0 13 0 8 0) (packN8 3 0 18 0 31 0 23 0))) (.nd (.nd (packN8 11 0 28 0 12 0 19 0) (packN8 17 0 26 0 30 0 22 0)) (.nd (packN8 15 0 24 0 32 0 7 0) (packN8 2 0 4 0 9 0 5 0)))), s2 := (.nd (.nd (.nd (packN8 8 29 13 0 7 0 32 0) (packN8 5 0 17 0 1 0 27 0)) (.nd (packN8 3 0 21 0 2 0 15 0) (packN8 23 0 25 0 11 0 19 0))) (.nd (.nd (packN8 9 0 16 0 10 0 24 0) (packN8 22 0 20 0 14 0 30 0)) (.nd (.nd (packN4 4 0 18 0) (.nd (.lf 0) (packN2 26 0))) (packN8 6 0 31 0 12 0 28 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_17_5_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_17 sfTw_17_5 sfItw_17_5 sfC_17_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_17_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 sfTw_17_5 (by decide))) := extend_tree_nz (by decide) sfHor_17 sfTw_17_5 sfTr_17_5_e sfTr_17_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_17_all (t : Fin 11) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_17) (twistFnT 11 (sfTwOf_17 t) (by decide))) := by
  have ht : ∀ x : Fin 11, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_17_0 m (by simpa using hm)
  · exact sfExt_17_1 m (by simpa using hm)
  · exact sfExt_17_2 m (by simpa using hm)
  · exact sfExt_17_3 m (by simpa using hm)
  · exact sfExt_17_4 m (by simpa using hm)
  · exact sfExt_17_5 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_17 sfTw_17_5 sfTw_17_6 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_17_5 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_17 sfTw_17_4 sfTw_17_7 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_17_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_17 sfTw_17_3 sfTw_17_8 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_17_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_17 sfTw_17_2 sfTw_17_9 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_17_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_17 sfTw_17_1 sfTw_17_10 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_17_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_21 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0)) (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))) (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_3 : BTree Nat := (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_4 : BTree Nat := (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_5 : BTree Nat := (.nd (packN8 5 1 9 0 7 3 11 0) (packN8 4 0 8 0 6 2 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_8 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_9 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_10 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_21_11 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_21 (t : Fin 12) : BTree Nat :=
  match t.val with
  | 0 => sfTw_21_0
  | 1 => sfTw_21_1
  | 2 => sfTw_21_2
  | 3 => sfTw_21_3
  | 4 => sfTw_21_4
  | 5 => sfTw_21_5
  | 6 => sfTw_21_6
  | 7 => sfTw_21_7
  | 8 => sfTw_21_8
  | 9 => sfTw_21_9
  | 10 => sfTw_21_10
  | _ => sfTw_21_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_21_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 13 45 0 40 47 18 0) (packN8 24 9 27 0 8 26 34 0)) (.nd (packN8 37 17 29 0 32 42 10 0) (packN8 16 7 23 0 38 2 31 0))) (.nd (.nd (packN8 1 21 41 0 28 43 22 0) (packN8 12 3 15 0 44 14 35 0)) (.nd (packN8 36 5 33 0 20 30 46 0) (packN8 4 11 19 0 39 6 25 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 10 6 0 12 8 4 0) (packN8 7 3 11 0 5 13 9 0)) (.nd (packN8 46 28 24 0 26 42 44 0) (packN8 47 14 25 0 45 27 43 0))) (.nd (.nd (packN8 1 19 34 0 36 17 31 0) (packN8 35 2 33 0 32 16 18 0)) (.nd (packN8 37 29 23 0 39 41 20 0) (packN8 38 15 22 0 21 40 30 0)))), s0 := (.nd (.nd (.nd (packN8 1 20 4 0 44 28 12 0) (packN8 40 24 8 0 16 38 32 0)) (.nd (packN8 6 35 22 0 46 30 14 0) (packN8 0 39 10 0 2 34 26 0))) (.nd (.nd (packN8 37 27 5 0 3 29 13 0) (packN8 9 36 17 0 21 41 33 0)) (.nd (packN8 7 31 18 0 47 42 15 0) (packN8 11 45 19 0 23 43 25 0)))), v1 := (.nd (.nd (.nd (packN8 0 18 12 0 29 37 3 0) (packN8 47 40 43 0 23 33 38 0)) (.nd (packN8 5 42 1 0 16 24 10 0) (packN8 27 44 19 0 14 9 34 0))) (.nd (.nd (packN8 4 6 13 0 28 25 11 0) (packN8 39 36 31 0 22 21 26 0)) (.nd (packN8 41 46 7 0 17 32 2 0) (packN8 35 45 15 0 20 8 30 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 43 10 0 47 36 42 0) (packN8 1 37 15 0 16 38 9 0)) (.nd (packN8 27 30 32 0 26 34 29 0) (packN8 33 28 13 0 14 35 31 0))) (.nd (.nd (packN8 18 44 11 0 46 3 41 0) (packN8 2 40 45 0 17 39 8 0)) (.nd (packN8 24 7 22 0 25 20 6 0) (packN8 19 5 12 0 23 4 21 0)))), s1 := (.nd (.nd (.nd (packN8 4 33 17 0 0 36 32 0) (packN8 5 44 12 0 13 45 16 0)) (.nd (packN8 38 30 6 0 2 46 34 0) (packN8 42 26 14 0 20 40 18 0))) (.nd (.nd (packN8 7 21 23 0 8 47 24 0) (packN8 41 25 9 0 1 37 28 0)) (.nd (packN8 11 29 15 0 10 31 35 0) (packN8 43 27 22 0 3 39 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 17 32 0 22 11 2 0) (packN8 15 45 37 0 30 46 6 0)) (.nd (packN8 18 25 40 0 28 35 4 0) (packN8 20 1 39 0 27 42 19 0))) (.nd (.nd (packN8 12 29 44 0 34 23 8 0) (packN8 21 9 43 0 31 38 7 0)) (.nd (packN8 14 33 41 0 24 47 10 0) (packN8 16 5 3 0 26 36 13 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 16 7 0 25 18 11 0) (packN8 26 47 6 0 1 17 10 0)) (.nd (packN8 24 9 2 0 27 46 15 0) (packN8 28 45 8 0 3 44 12 0))) (.nd (.nd (packN8 38 35 32 0 37 19 34 0) (packN8 39 20 5 0 31 36 33 0)) (.nd (packN8 23 42 30 0 40 21 14 0) (packN8 29 22 41 0 4 43 13 0)))), s2 := (.nd (.nd (.nd (packN8 12 44 22 0 4 41 30 0) (packN8 10 0 16 0 18 40 24 0)) (.nd (packN8 8 28 14 0 6 36 32 0) (packN8 7 42 34 0 15 38 31 0))) (.nd (.nd (packN8 5 45 29 0 1 37 33 0) (packN8 11 43 20 0 17 9 25 0)) (.nd (packN8 2 47 13 0 23 39 26 0) (packN8 19 3 35 0 21 46 27 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_0_e : TransverseLayerDecomp 4 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_0 sfItw_21_0 sfC_21_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 22 12 0 27 0 21 0) (packN8 29 0 8 0 15 0 9 0)) (.nd (packN8 16 30 28 0 7 0 25 0) (packN8 34 0 14 0 19 0 11 0))) (.nd (.nd (packN8 4 18 24 0 31 0 33 0) (packN8 35 0 2 0 23 0 5 0)) (.nd (packN8 17 6 32 0 3 0 1 0) (packN8 26 0 20 0 13 0 10 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 19 2 0 20 0 17 0) (packN8 1 0 23 0 16 0 18 0)) (.nd (packN8 21 6 33 0 31 0 7 0) (packN8 35 0 32 0 22 0 34 0))) (.nd (.nd (packN8 27 25 3 0 28 0 26 0) (packN8 29 0 24 0 15 0 4 0)) (.nd (packN8 11 5 14 0 30 0 8 0) (packN8 10 0 13 0 12 0 9 0)))), s0 := (.nd (.nd (.nd (packN8 4 8 17 0 2 0 28 0) (packN8 16 0 21 0 24 0 32 0)) (.nd (packN8 14 26 30 0 22 0 27 0) (.nd (.nd (.lf 0) (packN2 18 0)) (packN4 20 0 6 0)))) (.nd (.nd (packN8 9 25 29 0 5 0 1 0) (packN8 11 0 33 0 12 0 35 0)) (.nd (packN8 15 34 13 0 10 0 31 0) (packN8 3 0 19 0 23 0 7 0)))), v1 := (.nd (.nd (.nd (packN8 0 22 6 0 15 0 8 0) (packN8 29 0 35 0 16 0 2 0)) (.nd (packN8 13 30 19 0 18 0 32 0) (packN8 17 0 33 0 4 0 11 0))) (.nd (.nd (packN8 1 34 7 0 14 0 20 0) (packN8 5 0 27 0 28 0 3 0)) (.nd (packN8 25 24 31 0 12 0 26 0) (packN8 21 0 9 0 10 0 23 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 26 12 0 24 0 35 0) (packN8 14 0 25 0 11 0 13 0)) (.nd (packN8 28 33 10 0 15 0 27 0) (packN8 16 0 32 0 9 0 34 0))) (.nd (.nd (packN8 1 22 6 0 23 0 3 0) (packN8 5 0 7 0 2 0 4 0)) (.nd (packN8 29 20 18 0 30 0 21 0) (packN8 17 0 31 0 8 0 19 0)))), s1 := (.nd (.nd (.nd (.nd (packN4 1 26 28 0) (.nd (packN2 20 0) (.lf 0))) (packN8 10 0 32 0 16 0 4 0)) (.nd (packN8 3 30 12 0 6 0 2 0) (packN8 7 0 34 0 18 0 24 0))) (.nd (.nd (packN8 13 9 21 0 8 0 29 0) (packN8 17 0 15 0 25 0 5 0)) (.nd (packN8 11 27 31 0 23 0 33 0) (packN8 19 0 22 0 14 0 35 0)))), v2 := (.nd (.nd (.nd (packN8 0 22 19 0 23 0 33 0) (packN8 1 0 10 0 9 0 31 0)) (.nd (packN8 4 20 6 0 13 0 24 0) (packN8 11 0 28 0 27 0 26 0))) (.nd (.nd (packN8 8 16 18 0 17 0 32 0) (packN8 7 0 34 0 3 0 30 0)) (.nd (packN8 5 12 2 0 21 0 25 0) (packN8 35 0 29 0 15 0 14 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 25 33 0 1 0 26 0) (packN8 2 0 34 0 35 0 22 0)) (.nd (packN8 19 21 17 0 20 0 30 0) (packN8 18 0 32 0 31 0 29 0))) (.nd (.nd (packN8 4 24 9 0 12 0 27 0) (packN8 3 0 11 0 10 0 23 0)) (.nd (packN8 13 7 16 0 6 0 14 0) (packN8 5 0 8 0 15 0 28 0)))), s2 := (.nd (.nd (.nd (packN8 8 24 20 0 4 0 25 0) (.nd (packN4 5 0 12 0) (.nd (.lf 0) (packN2 29 0)))) (.nd (packN8 10 28 6 0 34 0 14 0) (packN8 2 0 16 0 22 0 26 0))) (.nd (.nd (packN8 7 32 13 0 3 0 31 0) (packN8 1 0 9 0 21 0 33 0)) (.nd (packN8 27 23 18 0 35 0 15 0) (packN8 11 0 17 0 19 0 30 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_0_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_0 sfItw_21_0 sfC_21_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_21_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_0 (by decide))) := extend_tree_zero (by decide) sfHor_21 sfTw_21_0 sfTr_21_0_e sfTr_21_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_21_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 7 0 23 1 14 0) (packN8 18 4 15 0 11 21 16 0)) (.nd (packN8 6 17 19 0 10 9 20 0) (packN8 22 5 2 0 3 8 12 0))), v0Inv := (.nd (.nd (packN8 0 14 23 0 18 13 15 0) (packN8 11 2 5 0 1 3 12 0)) (.nd (packN8 20 17 21 0 19 22 16 0) (packN8 7 9 6 0 8 4 10 0))), s0 := (.nd (.nd (.nd (.nd (packN2 6 12) (.lf 0)) (packN4 5 16 13 0)) (packN8 14 22 11 0 18 23 20 0)) (.nd (packN8 9 4 21 0 1 8 17 0) (packN8 7 15 3 0 19 10 2 0))), v1 := (.nd (.nd (packN8 0 22 17 0 8 18 3 0) (packN8 20 23 15 0 16 1 6 0)) (.nd (packN8 12 11 21 0 4 7 2 0) (packN8 9 19 14 0 5 13 10 0))), v1Inv := (.nd (.nd (packN8 0 6 4 0 5 2 1 0) (packN8 13 20 15 0 14 16 11 0)) (.nd (packN8 22 8 3 0 7 9 23 0) (packN8 12 19 17 0 21 18 10 0))), s1 := (.nd (.nd (packN8 12 5 4 0 16 9 20 0) (packN8 6 7 22 0 10 11 3 0)) (.nd (.nd (packN4 13 21 8 0) (.nd (packN2 17 15) (.lf 0))) (packN8 2 18 23 0 1 19 14 0))), v2 := (.nd (.nd (packN8 0 19 23 0 14 8 5 0) (packN8 12 21 3 0 16 10 7 0)) (.nd (packN8 1 13 15 0 22 2 11 0) (packN8 18 20 9 0 17 4 6 0))), v2Inv := (.nd (.nd (packN8 0 6 20 0 23 19 2 0) (packN8 21 3 22 0 15 5 4 0)) (.nd (packN8 1 7 11 0 12 18 17 0) (packN8 10 16 13 0 14 8 9 0))), s2 := (.nd (.nd (packN8 1 17 2 0 0 8 18 0) (packN8 10 14 4 0 19 16 22 0)) (.nd (packN8 12 23 5 0 11 20 21 0) (packN8 9 13 7 0 6 15 3 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_1_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_1 sfItw_21_1 sfC_21_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 22 27 0 3 0 32 0) (packN8 13 0 7 0 30 0 24 0)) (.nd (packN8 31 4 23 0 34 0 29 0) (packN8 21 0 5 0 14 0 20 0))) (.nd (.nd (packN8 6 10 35 0 11 0 33 0) (packN8 17 0 1 0 18 0 12 0)) (.nd (packN8 25 8 19 0 26 0 28 0) (packN8 15 0 9 0 2 0 16 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 24 31 0 35 0 28 0) (packN8 34 0 30 0 29 0 27 0)) (.nd (packN8 15 10 13 0 33 0 11 0) (packN8 1 0 32 0 14 0 12 0))) (.nd (.nd (packN8 21 25 5 0 23 0 3 0) (packN8 22 0 6 0 4 0 26 0)) (.nd (packN8 8 17 19 0 9 0 16 0) (packN8 20 0 18 0 7 0 2 0)))), s0 := (.nd (.nd (.nd (.nd (packN4 6 33 22 0) (.nd (.lf 0) (packN2 12 0))) (packN8 8 0 16 0 20 0 24 0)) (.nd (packN8 27 26 14 0 4 0 30 0) (packN8 31 0 10 0 2 0 18 0))) (.nd (.nd (packN8 5 29 21 0 32 0 13 0) (packN8 9 0 15 0 17 0 28 0)) (.nd (packN8 11 23 7 0 34 0 35 0) (packN8 1 0 19 0 3 0 25 0)))), v1 := (.nd (.nd (.nd (packN8 0 23 33 0 2 0 16 0) (packN8 15 0 7 0 24 0 10 0)) (.nd (packN8 13 29 31 0 20 0 34 0) (packN8 26 0 5 0 9 0 18 0))) (.nd (.nd (packN8 12 17 27 0 8 0 28 0) (packN8 14 0 11 0 1 0 6 0)) (.nd (packN8 19 25 30 0 32 0 35 0) (packN8 3 0 4 0 21 0 22 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 11 24 0 9 0 12 0) (packN8 23 0 10 0 1 0 25 0)) (.nd (packN8 8 26 30 0 28 0 6 0) (packN8 29 0 31 0 5 0 19 0))) (.nd (.nd (packN8 13 16 33 0 14 0 35 0) (packN8 22 0 15 0 2 0 34 0)) (.nd (packN8 7 27 3 0 21 0 17 0) (packN8 20 0 32 0 4 0 18 0)))), s1 := (.nd (.nd (.nd (packN8 12 24 28 0 20 0 1 0) (packN8 16 0 32 0 13 0 34 0)) (.nd (packN8 8 35 22 0 6 0 3 0) (packN8 18 0 23 0 26 0 7 0))) (.nd (.nd (.nd (packN4 9 27 29 0) (.nd (packN2 21 0) (.lf 0))) (packN8 4 0 33 0 19 0 25 0)) (.nd (packN8 2 10 15 0 5 0 31 0) (packN8 11 0 17 0 14 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 31 6 0 30 0 32 0) (packN8 20 0 23 0 8 0 16 0)) (.nd (packN8 13 29 10 0 25 0 5 0) (packN8 22 0 27 0 3 0 18 0))) (.nd (.nd (packN8 1 35 2 0 24 0 28 0) (packN8 14 0 15 0 9 0 12 0)) (.nd (packN8 21 4 11 0 33 0 17 0) (packN8 34 0 26 0 7 0 19 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 24 28 0 12 0 9 0) (packN8 35 0 4 0 29 0 25 0)) (.nd (packN8 17 7 30 0 18 0 23 0) (packN8 16 0 6 0 5 0 8 0))) (.nd (.nd (packN8 1 11 27 0 13 0 10 0) (packN8 26 0 3 0 2 0 34 0)) (.nd (packN8 14 33 31 0 19 0 22 0) (packN8 15 0 20 0 21 0 32 0)))), s2 := (.nd (.nd (.nd (packN8 1 28 12 0 9 0 25 0) (.nd (.nd (.lf 0) (packN2 14 0)) (packN4 18 0 5 0))) (.nd (packN8 10 30 19 0 11 0 32 0) (packN8 2 0 34 0 22 0 24 0))) (.nd (.nd (packN8 13 8 16 0 3 0 33 0) (packN8 17 0 20 0 21 0 4 0)) (.nd (packN8 7 29 31 0 23 0 26 0) (packN8 6 0 15 0 27 0 35 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_1_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_1 sfItw_21_1 sfC_21_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_21_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_1 (by decide))) := extend_tree_nz (by decide) sfHor_21 sfTw_21_1 sfTr_21_1_e sfTr_21_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_21_2 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 14 12 0 15 16 5 0) (packN8 9 8 3 0 19 7 10 0)) (.nd (packN8 1 18 2 0 23 17 4 0) (packN8 21 20 11 0 13 6 22 0))), v0Inv := (.nd (.nd (packN8 0 20 18 0 13 19 8 0) (packN8 9 17 14 0 23 15 16 0)) (.nd (packN8 1 21 2 0 12 3 7 0) (packN8 10 6 11 0 22 5 4 0))), s0 := (.nd (.nd (packN8 1 17 20 0 10 16 2 0) (packN8 3 8 22 0 0 14 18 0)) (.nd (packN8 9 7 21 0 4 15 12 0) (packN8 11 13 5 0 6 19 23 0))), v1 := (.nd (.nd (packN8 0 21 13 0 10 18 19 0) (packN8 8 23 5 0 7 16 14 0)) (.nd (packN8 4 17 1 0 11 6 15 0) (packN8 2 22 9 0 3 12 20 0))), v1Inv := (.nd (.nd (packN8 0 22 2 0 1 15 23 0) (packN8 3 20 4 0 21 19 14 0)) (.nd (packN8 9 17 11 0 10 16 8 0) (packN8 7 12 5 0 6 18 13 0))), s1 := (.nd (.nd (.nd (packN4 4 12 2 0) (.nd (packN2 8 21) (.lf 0))) (packN8 10 6 11 0 16 18 20 0)) (.nd (packN8 5 23 19 0 9 17 1 0) (packN8 13 15 7 0 3 22 14 0))), v2 := (.nd (.nd (packN8 0 20 21 0 15 14 7 0) (packN8 9 6 23 0 17 16 18 0)) (.nd (packN8 8 10 11 0 5 4 19 0) (packN8 3 2 1 0 13 22 12 0))), v2Inv := (.nd (.nd (packN8 0 22 1 0 21 16 15 0) (packN8 19 14 17 0 18 23 20 0)) (.nd (packN8 11 6 2 0 5 8 7 0) (packN8 3 13 9 0 12 10 4 0))), s2 := (.nd (.nd (packN8 8 22 9 0 16 10 20 0) (packN8 14 12 6 0 2 0 4 0)) (.nd (packN8 7 13 3 0 17 11 21 0) (packN8 15 18 23 0 19 1 5 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_2_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_2 sfItw_21_2 sfC_21_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 21 29 0 23 0 22 0) (packN8 30 0 31 0 25 0 2 0)) (.nd (packN8 28 16 5 0 7 0 4 0) (packN8 27 0 18 0 1 0 32 0))) (.nd (.nd (packN8 6 20 17 0 11 0 10 0) (packN8 26 0 19 0 13 0 24 0)) (.nd (packN8 34 12 9 0 3 0 8 0) (packN8 15 0 14 0 35 0 33 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 30 34 0 27 0 29 0) (packN8 26 0 33 0 35 0 2 0)) (.nd (packN8 28 3 22 0 25 0 5 0) (packN8 1 0 24 0 23 0 4 0))) (.nd (.nd (packN8 14 31 17 0 19 0 12 0) (packN8 18 0 32 0 13 0 16 0)) (.nd (packN8 11 15 21 0 9 0 6 0) (packN8 10 0 8 0 7 0 20 0)))), s0 := (.nd (.nd (.nd (packN8 6 33 12 0 2 0 32 0) (.nd (packN4 8 0 16 0) (.nd (.lf 0) (packN2 34 0)))) (.nd (packN8 24 30 14 0 4 0 27 0) (packN8 28 0 10 0 22 0 26 0))) (.nd (.nd (packN8 35 21 5 0 31 0 13 0) (packN8 9 0 20 0 1 0 17 0)) (.nd (packN8 25 29 18 0 7 0 15 0) (packN8 3 0 11 0 23 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 2 25 0 13 0 12 0) (packN8 7 0 3 0 23 0 28 0)) (.nd (packN8 5 26 33 0 16 0 30 0) (packN8 15 0 8 0 27 0 10 0))) (.nd (.nd (packN8 4 14 29 0 17 0 18 0) (packN8 19 0 9 0 35 0 32 0)) (.nd (packN8 1 34 11 0 22 0 24 0) (packN8 21 0 20 0 31 0 6 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 29 10 0 22 0 27 0) (packN8 1 0 23 0 24 0 28 0)) (.nd (packN8 32 35 25 0 30 0 34 0) (packN8 31 0 11 0 33 0 26 0))) (.nd (.nd (packN8 3 18 9 0 21 0 16 0) (packN8 2 0 7 0 8 0 17 0)) (.nd (packN8 20 13 5 0 19 0 14 0) (packN8 4 0 12 0 6 0 15 0)))), s1 := (.nd (.nd (.nd (packN8 4 10 22 0 20 0 28 0) (packN8 5 0 12 0 18 0 32 0)) (.nd (packN8 14 0 30 0 6 0 34 0) (packN8 2 0 23 0 26 0 24 0))) (.nd (.nd (packN8 7 11 16 0 8 0 29 0) (packN8 1 0 13 0 17 0 33 0)) (.nd (packN8 9 27 15 0 3 0 31 0) (packN8 19 0 35 0 21 0 25 0)))), v2 := (.nd (.nd (.nd (packN8 0 35 2 0 12 0 16 0) (packN8 17 0 20 0 27 0 6 0)) (.nd (packN8 9 30 15 0 25 0 29 0) (packN8 19 0 26 0 11 0 22 0))) (.nd (.nd (packN8 1 31 3 0 24 0 28 0) (packN8 23 0 32 0 5 0 18 0)) (.nd (packN8 21 8 14 0 33 0 7 0) (packN8 13 0 4 0 10 0 34 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 21 24 0 35 0 9 0) (packN8 23 0 20 0 8 0 25 0)) (.nd (packN8 16 31 29 0 15 0 22 0) (packN8 28 0 30 0 19 0 34 0))) (.nd (.nd (packN8 1 11 4 0 2 0 10 0) (packN8 13 0 3 0 7 0 26 0)) (.nd (packN8 17 32 6 0 14 0 12 0) (packN8 27 0 5 0 18 0 33 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 1 26 28 0) (.nd (.lf 0) (packN2 25 0))) (packN8 16 0 32 0 24 0 29 0)) (.nd (packN8 3 35 22 0 2 0 4 0) (packN8 18 0 34 0 20 0 8 0))) (.nd (.nd (packN8 9 27 23 0 21 0 33 0) (packN8 11 0 17 0 12 0 7 0)) (.nd (packN8 15 31 13 0 10 0 5 0) (packN8 6 0 19 0 14 0 30 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_2_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_2 sfItw_21_2 sfC_21_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_21_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_2 (by decide))) := extend_tree_nz (by decide) sfHor_21 sfTw_21_2 sfTr_21_2_e sfTr_21_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_21_3 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 1 0 2 7 12 0) (packN8 15 23 9 0 21 20 6 0)) (.nd (packN8 4 22 5 0 10 11 18 0) (packN8 14 19 3 0 13 8 17 0))), v0Inv := (.nd (.nd (packN8 0 16 23 0 1 22 12 0) (packN8 4 13 5 0 14 17 3 0)) (.nd (packN8 8 15 10 0 9 6 7 0) (packN8 11 19 21 0 20 18 2 0))), s0 := (.nd (.nd (.nd (.nd (packN2 4 22) (.lf 0)) (packN4 15 8 18 0)) (packN8 10 6 21 0 17 23 2 0)) (.nd (packN8 5 16 3 0 9 13 1 0) (packN8 12 7 20 0 11 19 14 0))), v1 := (.nd (.nd (packN8 0 7 14 0 8 15 22 0) (packN8 13 2 11 0 16 17 9 0)) (.nd (packN8 12 6 5 0 4 21 18 0) (packN8 19 3 10 0 20 23 1 0))), v1Inv := (.nd (.nd (packN8 0 6 4 0 5 7 1 0) (packN8 18 13 11 0 17 12 8 0)) (.nd (packN8 15 22 14 0 9 21 2 0) (packN8 19 3 10 0 16 23 20 0))), s1 := (.nd (.nd (packN8 12 20 4 0 16 14 13 0) (packN8 3 9 22 0 2 18 5 0)) (.nd (packN8 7 23 1 0 11 17 19 0) (packN8 15 8 10 0 6 0 21 0))), v2 := (.nd (.nd (packN8 0 8 11 0 18 5 12 0) (packN8 22 13 7 0 15 10 21 0)) (.nd (packN8 1 2 3 0 19 4 20 0) (packN8 14 17 16 0 23 6 9 0))), v2Inv := (.nd (.nd (packN8 0 11 16 0 21 13 12 0) (packN8 17 4 22 0 23 2 3 0)) (.nd (packN8 1 19 15 0 20 14 18 0) (packN8 9 5 8 0 10 7 6 0))), s2 := (.nd (.nd (packN8 1 12 2 0 10 21 20 0) (packN8 13 19 6 0 0 14 18 0)) (.nd (packN8 22 5 8 0 4 9 17 0) (packN8 7 15 3 0 16 11 23 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_3_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_3 sfItw_21_3 sfC_21_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_3_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 14 12 0 3 0 24 0) (packN8 10 0 19 0 35 0 34 0)) (.nd (packN8 5 8 17 0 6 0 31 0) (packN8 21 0 28 0 22 0 27 0))) (.nd (.nd (packN8 1 20 16 0 2 0 25 0) (packN8 33 0 7 0 23 0 26 0)) (.nd (packN8 11 4 13 0 29 0 30 0) (packN8 9 0 32 0 18 0 15 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 23 17 0 34 0 24 0) (packN8 35 0 33 0 16 0 22 0)) (.nd (packN8 9 28 15 0 4 0 29 0) (packN8 10 0 14 0 32 0 27 0))) (.nd (.nd (packN8 1 5 18 0 7 0 25 0) (packN8 2 0 6 0 19 0 11 0)) (.nd (packN8 8 12 20 0 3 0 30 0) (packN8 21 0 13 0 31 0 26 0)))), s0 := (.nd (.nd (.nd (packN8 1 24 17 0 4 0 25 0) (.nd (.nd (.lf 0) (packN2 8 0)) (packN4 16 0 32 0))) (.nd (packN8 6 26 12 0 33 0 27 0) (packN8 29 0 18 0 20 0 34 0))) (.nd (.nd (packN8 5 21 13 0 3 0 31 0) (packN8 11 0 9 0 19 0 35 0)) (.nd (packN8 2 23 7 0 10 0 15 0) (packN8 28 0 22 0 14 0 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 33 10 0 3 0 20 0) (packN8 26 0 34 0 31 0 9 0)) (.nd (packN8 18 2 16 0 23 0 24 0) (packN8 11 0 13 0 27 0 17 0))) (.nd (.nd (packN8 6 25 22 0 15 0 12 0) (packN8 32 0 1 0 35 0 5 0)) (.nd (packN8 14 8 28 0 19 0 30 0) (packN8 7 0 21 0 4 0 29 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 5 18 0 35 0 26 0) (packN8 15 0 24 0 25 0 19 0)) (.nd (packN8 34 20 2 0 16 0 4 0) (packN8 1 0 17 0 3 0 27 0))) (.nd (.nd (packN8 21 32 30 0 28 0 33 0) (packN8 29 0 23 0 22 0 31 0)) (.nd (packN8 8 13 11 0 6 0 14 0) (packN8 7 0 10 0 9 0 12 0)))), s1 := (.nd (.nd (.nd (.nd (packN4 6 11 28 0) (.nd (.lf 0) (packN2 30 0))) (packN8 10 0 12 0 24 0 34 0)) (.nd (packN8 8 1 14 0 22 0 32 0) (packN8 18 0 16 0 26 0 9 0))) (.nd (.nd (packN8 13 25 29 0 5 0 2 0) (packN8 17 0 20 0 21 0 33 0)) (.nd (packN8 15 27 31 0 7 0 4 0) (packN8 3 0 19 0 23 0 35 0)))), v2 := (.nd (.nd (.nd (packN8 0 14 26 0 11 0 31 0) (packN8 29 0 20 0 15 0 7 0)) (.nd (packN8 13 34 4 0 17 0 9 0) (packN8 24 0 33 0 18 0 10 0))) (.nd (.nd (packN8 12 22 5 0 23 0 8 0) (packN8 28 0 32 0 19 0 6 0)) (.nd (packN8 25 35 16 0 21 0 1 0) (packN8 3 0 27 0 30 0 2 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 21 19 0 25 0 6 0) (packN8 18 0 20 0 1 0 5 0)) (.nd (packN8 31 34 14 0 30 0 16 0) (packN8 29 0 33 0 32 0 15 0))) (.nd (.nd (packN8 27 22 10 0 26 0 3 0) (packN8 17 0 11 0 2 0 4 0)) (.nd (packN8 7 35 13 0 8 0 23 0) (packN8 28 0 9 0 12 0 24 0)))), s2 := (.nd (.nd (.nd (packN8 12 33 20 0 9 0 3 0) (packN8 16 0 32 0 13 0 24 0)) (.nd (packN8 14 35 30 0 2 0 5 0) (packN8 10 0 34 0 22 0 26 0))) (.nd (.nd (packN8 7 27 21 0 1 0 29 0) (packN8 4 0 15 0 25 0 28 0)) (.nd (packN8 11 0 18 0 23 0 31 0) (packN8 6 0 17 0 19 0 8 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_3_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_3 sfItw_21_3 sfC_21_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_21_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_3 (by decide))) := extend_tree_nz (by decide) sfHor_21 sfTw_21_3 sfTr_21_3_e sfTr_21_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_21_4 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 19 0 22 12 3 0) (packN8 10 5 11 0 14 20 17 0)) (.nd (packN8 6 1 23 0 18 16 9 0) (packN8 2 4 7 0 15 8 21 0))), v0Inv := (.nd (.nd (packN8 0 21 23 0 19 22 20 0) (packN8 3 5 2 0 1 4 6 0)) (.nd (packN8 17 14 13 0 18 15 16 0) (packN8 12 8 10 0 11 9 7 0))), s0 := (.nd (.nd (.nd (.nd (packN2 6 20) (.lf 0)) (packN4 12 8 16 0)) (packN8 22 14 2 0 10 18 15 0)) (.nd (packN8 5 21 17 0 4 13 1 0) (packN8 9 23 7 0 3 11 19 0))), v1 := (.nd (.nd (packN8 0 11 1 0 2 3 13 0) (packN8 16 22 5 0 6 21 18 0)) (.nd (packN8 4 10 9 0 14 15 12 0) (packN8 8 23 17 0 7 20 19 0))), v1Inv := (.nd (.nd (packN8 0 2 3 0 1 23 13 0) (packN8 4 14 17 0 6 18 5 0)) (.nd (packN8 8 11 9 0 10 22 12 0) (packN8 20 15 16 0 7 19 21 0))), s1 := (.nd (.nd (packN8 4 8 2 0 16 0 18 0) (packN8 14 19 22 0 7 23 6 0)) (.nd (packN8 9 13 5 0 17 20 12 0) (packN8 15 11 10 0 1 3 21 0))), v2 := (.nd (.nd (packN8 0 15 6 0 8 22 5 0) (packN8 21 17 3 0 10 20 19 0)) (.nd (packN8 1 23 2 0 4 14 13 0) (packN8 9 16 11 0 18 12 7 0))), v2Inv := (.nd (.nd (packN8 0 19 4 0 5 22 23 0) (packN8 9 7 6 0 8 20 21 0)) (.nd (packN8 1 18 3 0 12 2 13 0) (packN8 10 14 11 0 15 17 16 0))), s2 := (.nd (.nd (.nd (packN4 1 22 4 0) (.nd (packN2 10 12) (.lf 0))) (packN8 3 6 18 0 2 14 20 0)) (.nd (packN8 21 16 8 0 13 9 19 0) (packN8 11 7 5 0 15 17 23 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_4_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_4 sfItw_21_4 sfC_21_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 17 31 0 19 0 6 0) (packN8 20 0 34 0 7 0 27 0)) (.nd (packN8 24 9 29 0 11 0 30 0) (packN8 12 0 14 0 33 0 21 0))) (.nd (.nd (packN8 4 5 35 0 23 0 10 0) (packN8 16 0 22 0 1 0 15 0)) (.nd (packN8 32 8 28 0 3 0 26 0) (packN8 18 0 2 0 25 0 13 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 3 5 0 35 0 2 0) (packN8 1 0 4 0 6 0 19 0)) (.nd (packN8 23 20 7 0 25 0 27 0) (packN8 24 0 21 0 22 0 26 0))) (.nd (.nd (packN8 13 14 32 0 34 0 15 0) (packN8 33 0 30 0 31 0 18 0)) (.nd (packN8 11 17 8 0 10 0 28 0) (packN8 12 0 9 0 29 0 16 0)))), s0 := (.nd (.nd (.nd (.nd (packN4 4 20 12 0) (.nd (.lf 0) (packN2 32 0))) (packN8 24 0 16 0 18 0 34 0)) (.nd (packN8 6 22 19 0 30 0 27 0) (packN8 10 0 14 0 2 0 26 0))) (.nd (.nd (packN8 33 25 5 0 8 0 31 0) (packN8 9 0 13 0 17 0 28 0)) (.nd (packN8 7 29 23 0 3 0 15 0) (packN8 1 0 11 0 21 0 35 0)))), v1 := (.nd (.nd (.nd (packN8 0 31 14 0 2 0 29 0) (packN8 13 0 32 0 22 0 10 0)) (.nd (packN8 5 24 8 0 35 0 16 0) (packN8 15 0 21 0 6 0 7 0))) (.nd (.nd (packN8 1 30 20 0 34 0 17 0) (packN8 19 0 33 0 18 0 11 0)) (.nd (packN8 25 12 28 0 23 0 4 0) (packN8 3 0 9 0 26 0 27 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 20 26 0 18 0 34 0) (packN8 27 0 17 0 35 0 19 0)) (.nd (packN8 8 9 13 0 28 0 15 0) (packN8 14 0 12 0 16 0 33 0))) (.nd (.nd (packN8 1 21 25 0 23 0 3 0) (packN8 2 0 22 0 4 0 24 0)) (.nd (packN8 7 10 5 0 29 0 31 0) (packN8 30 0 11 0 6 0 32 0)))), s1 := (.nd (.nd (.nd (packN8 1 33 4 0 28 0 12 0) (.nd (packN4 10 0 8 0) (.nd (.lf 0) (packN2 32 0)))) (.nd (packN8 34 35 6 0 11 0 14 0) (packN8 26 0 18 0 20 0 24 0))) (.nd (.nd (packN8 5 21 16 0 29 0 13 0) (packN8 25 0 9 0 19 0 17 0)) (.nd (packN8 2 23 15 0 7 0 31 0) (packN8 27 0 22 0 3 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 30 29 0 8 0 12 0) (packN8 31 0 3 0 16 0 23 0)) (.nd (packN8 7 26 27 0 10 0 21 0) (packN8 5 0 1 0 24 0 14 0))) (.nd (.nd (packN8 6 34 33 0 2 0 20 0) (packN8 11 0 9 0 28 0 15 0)) (.nd (packN8 19 32 35 0 22 0 17 0) (packN8 4 0 13 0 25 0 18 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 35 12 0 8 0 14 0) (packN8 7 0 25 0 24 0 13 0)) (.nd (packN8 9 33 31 0 10 0 34 0) (packN8 1 0 11 0 30 0 32 0))) (.nd (.nd (packN8 22 17 27 0 21 0 15 0) (packN8 6 0 26 0 23 0 16 0)) (.nd (packN8 20 19 3 0 5 0 18 0) (packN8 2 0 28 0 29 0 4 0)))), s2 := (.nd (.nd (.nd (packN8 6 0 28 0 2 0 25 0) (packN8 8 0 21 0 20 0 24 0)) (.nd (packN8 10 26 30 0 22 0 32 0) (packN8 7 0 16 0 18 0 34 0))) (.nd (.nd (packN8 13 27 23 0 1 0 29 0) (packN8 4 0 17 0 12 0 33 0)) (.nd (packN8 9 3 31 0 5 0 35 0) (packN8 19 0 15 0 14 0 11 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_4_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_4 sfItw_21_4 sfC_21_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_21_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_4 (by decide))) := extend_tree_nz (by decide) sfHor_21 sfTw_21_4 sfTr_21_4_e sfTr_21_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_21_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_7_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 22 0 11 2 15 0) (packN8 4 9 20 0 17 7 18 0)) (.nd (packN8 8 1 16 0 10 3 19 0) (packN8 23 14 21 0 5 12 6 0))), v0Inv := (.nd (.nd (packN8 0 9 1 0 2 10 23 0) (packN8 20 14 5 0 15 8 19 0)) (.nd (packN8 17 6 18 0 7 11 16 0) (packN8 21 13 4 0 22 3 12 0))), s0 := (.nd (.nd (.nd (packN4 8 20 4 0) (.nd (packN2 23 21) (.lf 0))) (packN8 3 6 17 0 13 16 2 0)) (.nd (packN8 9 5 14 0 22 15 1 0) (packN8 7 18 10 0 12 11 19 0))), v1 := (.nd (.nd (packN8 0 5 12 0 3 10 22 0) (packN8 16 21 17 0 8 7 18 0)) (.nd (packN8 4 9 13 0 15 6 14 0) (packN8 11 2 23 0 20 19 1 0))), v1Inv := (.nd (.nd (packN8 0 2 6 0 1 7 8 0) (packN8 19 14 20 0 21 12 13 0)) (.nd (packN8 15 10 17 0 16 18 9 0) (packN8 4 23 3 0 22 11 5 0))), s1 := (.nd (.nd (packN8 4 11 20 0 16 12 13 0) (packN8 10 1 6 0 7 14 18 0)) (.nd (packN8 5 23 21 0 9 2 17 0) (packN8 15 0 3 0 19 22 8 0))), v2 := (.nd (.nd (packN8 0 15 18 0 5 9 21 0) (packN8 7 20 16 0 10 2 19 0)) (.nd (packN8 1 14 12 0 4 8 13 0) (packN8 11 3 17 0 22 6 23 0))), v2Inv := (.nd (.nd (packN8 0 10 21 0 5 18 9 0) (packN8 22 8 6 0 23 7 17 0)) (.nd (packN8 1 11 20 0 4 12 13 0) (packN8 19 14 3 0 2 15 16 0))), s2 := (.nd (.nd (packN8 1 17 2 0 10 3 16 0) (packN8 6 12 22 0 0 18 20 0)) (.nd (packN8 7 21 8 0 4 13 19 0) (packN8 9 23 5 0 11 15 14 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_7_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_7 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_7 sfItw_21_7 sfC_21_7_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_21_7_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 19 9 0 16 0 10 0) (packN8 27 0 14 0 25 0 13 0)) (.nd (packN8 4 24 32 0 18 0 33 0) (packN8 34 0 23 0 17 0 30 0))) (.nd (.nd (packN8 8 7 3 0 22 0 2 0) (packN8 26 0 15 0 29 0 1 0)) (.nd (packN8 35 12 20 0 6 0 21 0) (packN8 28 0 11 0 5 0 31 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 18 8 0 1 0 34 0) (packN8 2 0 19 0 35 0 7 0)) (.nd (packN8 25 6 10 0 24 0 5 0) (packN8 11 0 9 0 20 0 30 0))) (.nd (.nd (packN8 29 26 14 0 16 0 12 0) (packN8 15 0 27 0 28 0 13 0)) (.nd (packN8 17 3 32 0 23 0 4 0) (packN8 33 0 22 0 21 0 31 0)))), s0 := (.nd (.nd (.nd (packN8 8 20 22 0 4 0 12 0) (.nd (packN4 35 0 14 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 33 28 6 0 2 0 34 0) (packN8 25 0 18 0 15 0 31 0))) (.nd (.nd (packN8 30 21 5 0 3 0 29 0) (packN8 9 0 13 0 1 0 17 0)) (.nd (packN8 32 27 7 0 10 0 26 0) (packN8 24 0 11 0 23 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 9 12 0 30 0 18 0) (packN8 28 0 17 0 27 0 7 0)) (.nd (packN8 10 2 20 0 35 0 15 0) (packN8 32 0 22 0 25 0 5 0))) (.nd (.nd (packN8 4 8 16 0 34 0 19 0) (packN8 24 0 23 0 33 0 11 0)) (.nd (packN8 29 6 21 0 31 0 3 0) (packN8 26 0 14 0 13 0 1 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 6 17 0 33 0 5 0) (packN8 1 0 18 0 16 0 4 0)) (.nd (packN8 34 9 24 0 2 0 7 0) (packN8 35 0 22 0 23 0 8 0))) (.nd (.nd (packN8 31 13 20 0 32 0 14 0) (packN8 30 0 19 0 15 0 3 0)) (.nd (packN8 27 10 25 0 29 0 12 0) (packN8 28 0 21 0 26 0 11 0)))), s1 := (.nd (.nd (.nd (packN8 4 26 20 0 2 0 32 0) (packN8 10 0 21 0 16 0 24 0)) (.nd (packN8 6 35 19 0 29 0 30 0) (.nd (.nd (.lf 0) (packN2 14 0)) (packN4 18 0 34 0)))) (.nd (.nd (packN8 9 25 23 0 8 0 13 0) (packN8 1 0 17 0 12 0 28 0)) (.nd (packN8 7 31 15 0 5 0 33 0) (packN8 11 0 22 0 3 0 27 0)))), v2 := (.nd (.nd (.nd (packN8 0 30 33 0 4 0 9 0) (packN8 10 0 3 0 19 0 8 0)) (.nd (packN8 7 25 28 0 17 0 15 0) (packN8 34 0 14 0 35 0 12 0))) (.nd (.nd (packN8 1 24 32 0 16 0 21 0) (packN8 22 0 2 0 23 0 20 0)) (.nd (packN8 6 31 11 0 13 0 27 0) (packN8 5 0 26 0 29 0 18 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 17 9 0 28 0 33 0) (packN8 8 0 29 0 30 0 18 0)) (.nd (packN8 21 6 31 0 4 0 23 0) (packN8 3 0 5 0 22 0 32 0))) (.nd (.nd (packN8 1 16 10 0 24 0 34 0) (packN8 7 0 25 0 11 0 15 0)) (.nd (packN8 20 14 12 0 19 0 27 0) (packN8 2 0 13 0 26 0 35 0)))), s2 := (.nd (.nd (.nd (packN8 1 28 17 0 20 0 25 0) (packN8 16 0 12 0 18 0 11 0)) (.nd (packN8 14 5 30 0 22 0 9 0) (packN8 10 0 34 0 26 0 24 0))) (.nd (.nd (packN8 7 32 13 0 21 0 31 0) (packN8 4 0 15 0 19 0 33 0)) (.nd (packN8 2 29 23 0 3 0 8 0) (.nd (packN4 6 0 35 0) (.nd (packN2 27 0) (.lf 0)))))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_21_7_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_7 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_21 sfTw_21_7 sfItw_21_7 sfC_21_7_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_21_7 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 sfTw_21_7 (by decide))) := extend_tree_nz (by decide) sfHor_21 sfTw_21_7 sfTr_21_7_e sfTr_21_7_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_21_all (t : Fin 12) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_21) (twistFnT 12 (sfTwOf_21 t) (by decide))) := by
  have ht : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_21_0 m (by simpa using hm)
  · exact sfExt_21_1 m (by simpa using hm)
  · exact sfExt_21_2 m (by simpa using hm)
  · exact sfExt_21_3 m (by simpa using hm)
  · exact sfExt_21_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_21 sfTw_21_2 sfTw_21_5 (.nd (packN8 0 4 8 0 5 9 1 0) (packN8 6 10 2 0 11 3 7 0)) (.nd (packN8 0 4 8 0 5 9 1 0) (packN8 6 10 2 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_21_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_21 sfTw_21_1 sfTw_21_6 (.nd (packN8 0 4 8 0 5 9 1 0) (packN8 6 10 2 0 11 3 7 0)) (.nd (packN8 0 4 8 0 5 9 1 0) (packN8 6 10 2 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_21_1 m (by simpa using hm))
  · exact sfExt_21_7 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_21 sfTw_21_4 sfTw_21_8 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_21_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_21 sfTw_21_2 sfTw_21_9 (.nd (packN8 0 8 4 0 9 5 1 0) (packN8 6 2 10 0 3 11 7 0)) (.nd (packN8 0 8 4 0 9 5 1 0) (packN8 6 2 10 0 3 11 7 0)) rfl rfl rfl rfl (sfExt_21_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_21 sfTw_21_2 sfTw_21_10 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_21_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_21 sfTw_21_3 sfTw_21_11 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_21_3 m (by simpa using hm))

end AlspachSixReg
