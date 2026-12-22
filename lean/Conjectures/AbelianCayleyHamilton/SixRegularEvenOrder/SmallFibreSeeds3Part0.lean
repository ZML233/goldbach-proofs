import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreHelper

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_6 : BTree Nat := (.nd (.nd (packN8 1 5 3 7 0 4 2 6) (packN8 4 0 6 2 5 1 7 3)) (.nd (packN8 2 6 4 0 3 7 5 1) (packN8 6 2 0 4 7 3 1 5)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_6_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_6_1 : BTree Nat := (packN8 1 5 3 7 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_6_2 : BTree Nat := (packN8 2 6 4 0 3 7 5 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_6_3 : BTree Nat := (packN8 3 7 5 1 2 6 4 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_6_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_6_5 : BTree Nat := (packN8 5 1 7 3 4 0 6 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_6_6 : BTree Nat := (packN8 6 2 0 4 7 3 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_6_7 : BTree Nat := (packN8 7 3 1 5 6 2 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_6 (t : Fin 8) : BTree Nat :=
  match t.val with
  | 0 => sfTw_6_0
  | 1 => sfTw_6_1
  | 2 => sfTw_6_2
  | 3 => sfTw_6_3
  | 4 => sfTw_6_4
  | 5 => sfTw_6_5
  | 6 => sfTw_6_6
  | _ => sfTw_6_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_6_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_0_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 14 23 26 5 16 1 25) (packN8 6 12 27 30 21 20 11 28)) (.nd (packN8 2 10 19 24 13 22 9 29) (packN8 7 8 3 31 17 18 15 4))), v0Inv := (.nd (.nd (packN8 0 20 19 25 31 22 18 30) (packN8 1 23 17 24 2 21 16 26)) (.nd (packN8 12 7 13 28 4 6 5 29) (packN8 11 9 14 10 3 8 15 27))), s0 := (.nd (.nd (packN8 2 22 16 30 0 18 8 4) (packN8 6 26 12 24 7 20 10 31)) (.nd (packN8 9 23 11 29 13 17 21 28) (packN8 1 27 15 3 5 19 14 25))), v1 := (.nd (.nd (packN8 0 17 5 12 18 30 11 31) (packN8 14 20 7 15 21 2 8 25)) (.nd (packN8 6 16 1 13 19 26 10 27) (packN8 22 28 3 23 29 4 9 24))), v1Inv := (.nd (.nd (packN8 0 17 14 31 23 18 24 19) (packN8 22 4 13 21 1 3 2 20)) (.nd (packN8 9 16 15 30 8 6 25 7) (packN8 11 5 12 29 10 27 26 28))), s1 := (.nd (.nd (packN8 6 20 9 0 12 28 13 30) (packN8 4 19 8 2 14 18 22 26)) (.nd (packN8 7 16 17 24 1 29 15 5) (packN8 11 21 10 25 3 31 23 27))), v2 := (.nd (.nd (packN8 0 16 15 30 19 3 27 20) (packN8 25 10 31 23 13 4 28 14)) (.nd (packN8 1 18 7 22 11 5 26 12) (packN8 17 2 29 21 9 6 24 8))), v2Inv := (.nd (.nd (packN8 0 16 31 15 22 28 29 14) (packN8 19 17 18 13 23 25 30 24)) (.nd (packN8 1 3 7 2 21 27 6 11) (packN8 20 4 5 12 9 26 8 10))), s2 := (.nd (.nd (packN8 1 18 0 16 6 12 14 24) (packN8 3 10 2 28 30 23 8 22)) (.nd (packN8 25 19 15 17 4 20 9 27) (packN8 5 11 13 26 31 21 7 29))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_0_e : TransverseLayerDecomp 4 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_0 sfItw_6_0 sfC_6_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 18 1 0 12 15 10 0) (packN8 6 3 13 0 21 17 14 0)) (.nd (packN8 2 19 9 0 20 23 8 0) (packN8 4 7 11 0 5 16 22 0))), v0Inv := (.nd (.nd (packN8 0 23 13 0 3 5 4 0) (packN8 1 16 12 0 2 15 14 0)) (.nd (packN8 8 22 9 0 7 6 10 0) (packN8 18 17 11 0 19 21 20 0))), s0 := (.nd (.nd (packN8 2 0 14 0 12 21 20 0) (packN8 6 19 8 0 4 18 22 0)) (.nd (packN8 9 16 13 0 1 5 11 0) (packN8 7 3 10 0 15 17 23 0))), v1 := (.nd (.nd (packN8 0 18 14 0 17 19 3 0) (packN8 7 22 10 0 13 9 4 0)) (.nd (packN8 6 16 12 0 21 11 5 0) (packN8 1 23 2 0 15 8 20 0))), v1Inv := (.nd (.nd (packN8 0 17 23 0 14 15 9 0) (packN8 11 16 10 0 1 18 8 0)) (.nd (packN8 3 4 22 0 13 5 6 0) (packN8 12 20 21 0 2 19 7 0))), s1 := (.nd (.nd (.nd (.nd (packN2 6 22) (.lf 0)) (packN4 20 18 10 0)) (packN8 3 16 2 0 7 23 12 0)) (.nd (packN8 17 21 8 0 4 13 15 0) (packN8 5 11 9 0 1 19 14 0))), v2 := (.nd (.nd (packN8 0 20 21 0 15 10 13 0) (packN8 3 6 7 0 17 2 8 0)) (.nd (packN8 1 22 23 0 9 18 12 0) (packN8 11 14 5 0 19 4 16 0))), v2Inv := (.nd (.nd (packN8 0 15 14 0 23 16 13 0) (packN8 22 21 20 0 18 17 19 0)) (.nd (packN8 1 6 5 0 11 8 12 0) (packN8 2 7 3 0 10 9 4 0))), s2 := (.nd (.nd (packN8 1 20 16 0 0 22 8 0) (packN8 4 2 18 0 14 6 10 0)) (.nd (packN8 3 19 17 0 13 23 12 0) (packN8 11 21 15 0 5 7 9 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_0_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_0 sfItw_6_0 sfC_6_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_6_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_0 (by decide))) := extend_tree_zero (by decide) sfHor_6 sfTw_6_0 sfTr_6_0_e sfTr_6_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_6_1 : BTree Nat := (packN8 1 5 3 7 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_1_e : TreeLayerCert := { v0 := (.nd (packN8 0 7 13 10 3 6 12 1) (packN8 2 15 4 8 11 14 5 9)), v0Inv := (.nd (packN8 0 13 5 6 1 12 10 11) (packN8 14 15 7 4 2 3 8 9)), s0 := (.nd (packN8 2 1 12 5 3 8 14 10) (packN8 9 0 7 4 11 13 15 6)), v1 := (.nd (packN8 0 10 13 7 3 15 8 2) (packN8 1 11 9 6 5 14 12 4)), v1Inv := (.nd (packN8 0 6 15 7 14 8 13 11) (packN8 1 5 3 4 2 9 12 10)), s1 := (.nd (packN8 1 12 0 10 4 11 2 7) (packN8 3 8 13 9 5 15 6 14)), v2 := (.nd (packN8 0 2 1 13 4 9 3 14) (packN8 6 11 7 12 5 15 10 8)), v2Inv := (.nd (packN8 0 15 2 13 8 7 1 14) (packN8 4 10 3 12 6 9 5 11)), s2 := (.nd (packN8 6 0 5 14 11 2 4 8) (packN8 7 15 1 12 10 9 3 13)), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_1_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_1 sfItw_6_1 sfC_6_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 8 22 0 13 20 19 0) (packN8 3 18 17 0 15 7 4 0)) (.nd (packN8 1 10 23 0 9 5 2 0) (packN8 11 16 21 0 14 6 12 0))), v0Inv := (.nd (.nd (packN8 0 19 16 0 14 20 15 0) (packN8 13 18 17 0 23 8 7 0)) (.nd (packN8 1 10 5 0 21 11 4 0) (packN8 2 12 3 0 22 9 6 0))), s0 := (.nd (.nd (packN8 1 20 10 0 12 5 8 0) (packN8 4 16 18 0 0 23 22 0)) (.nd (packN8 3 21 15 0 7 19 9 0) (packN8 11 2 13 0 6 17 14 0))), v1 := (.nd (.nd (packN8 0 10 11 0 4 19 22 0) (packN8 3 6 1 0 13 16 20 0)) (.nd (packN8 2 14 9 0 21 17 18 0) (packN8 5 23 7 0 15 8 12 0))), v1Inv := (.nd (.nd (packN8 0 22 23 0 4 14 15 0) (packN8 1 13 16 0 18 12 17 0)) (.nd (packN8 10 21 9 0 3 5 6 0) (packN8 2 20 8 0 11 19 7 0))), s1 := (.nd (.nd (.nd (.nd (packN2 2 8) (.lf 0)) (packN4 21 12 10 0)) (packN8 3 20 14 0 23 18 6 0)) (.nd (packN8 7 16 1 0 4 13 15 0) (packN8 5 17 9 0 22 19 11 0))), v2 := (.nd (.nd (packN8 0 1 3 0 10 14 21 0) (packN8 6 13 15 0 19 9 22 0)) (.nd (packN8 4 5 7 0 11 8 20 0) (packN8 2 12 23 0 18 17 16 0))), v2Inv := (.nd (.nd (packN8 0 15 21 0 1 13 19 0) (packN8 3 7 4 0 2 14 20 0)) (.nd (packN8 16 23 22 0 17 12 18 0) (packN8 8 6 5 0 9 11 10 0))), s2 := (.nd (.nd (packN8 4 1 9 0 6 22 14 0) (packN8 10 3 11 0 2 16 8 0)) (.nd (packN8 5 0 17 0 13 20 12 0) (packN8 7 18 19 0 15 21 23 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_1_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_1 sfItw_6_1 sfC_6_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_6_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_1 (by decide))) := extend_tree_nz (by decide) sfHor_6 sfTw_6_1 sfTr_6_1_e sfTr_6_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_6_2 : BTree Nat := (packN8 6 2 0 4 7 3 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_2_e : TreeLayerCert := { v0 := (.nd (packN8 0 1 3 10 4 15 13 12) (packN8 2 9 11 8 5 14 7 6)), v0Inv := (.nd (packN8 0 13 2 14 1 12 15 11) (packN8 8 9 3 6 4 5 7 10)), s0 := (.nd (packN8 2 12 5 6 4 8 0 10) (packN8 9 15 3 7 11 13 1 14)), v1 := (.nd (packN8 0 2 9 11 15 7 14 12) (packN8 1 3 8 10 13 5 6 4)), v1Inv := (.nd (packN8 0 5 15 14 8 13 7 6) (packN8 1 4 11 3 9 12 10 2)), s1 := (.nd (packN8 1 14 0 4 3 12 2 6) (packN8 15 8 11 9 7 10 5 13)), v2 := (.nd (packN8 0 11 4 5 2 3 7 12) (packN8 8 9 6 13 10 1 15 14)), v2Inv := (.nd (packN8 0 1 4 14 2 3 5 15) (packN8 11 9 12 13 10 8 6 7)), s2 := (.nd (packN8 8 2 6 14 10 4 7 0) (packN8 5 3 13 12 1 9 15 11)), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_2_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_2 sfItw_6_2 sfC_6_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 22 9 0 16 4 12 0) (packN8 10 19 15 0 3 7 21 0)) (.nd (packN8 2 23 11 0 17 5 13 0) (packN8 8 18 14 0 1 6 20 0))), v0Inv := (.nd (.nd (packN8 0 4 3 0 20 15 12 0) (packN8 1 19 2 0 23 16 11 0)) (.nd (packN8 7 5 8 0 21 14 13 0) (packN8 6 18 9 0 22 17 10 0))), s0 := (.nd (.nd (packN8 2 17 16 0 5 22 13 0) (packN8 10 4 8 0 0 23 12 0)) (.nd (packN8 9 3 11 0 7 20 21 0) (packN8 1 18 15 0 6 19 14 0))), v1 := (.nd (.nd (packN8 0 12 15 0 21 20 5 0) (packN8 9 18 11 0 1 14 2 0)) (.nd (packN8 8 10 13 0 23 6 3 0) (packN8 17 16 19 0 7 22 4 0))), v1Inv := (.nd (.nd (packN8 0 19 1 0 15 20 16 0) (packN8 14 18 17 0 21 23 22 0)) (.nd (packN8 6 3 2 0 12 4 9 0) (packN8 13 11 10 0 7 5 8 0))), s1 := (.nd (.nd (packN8 8 20 9 0 12 6 10 0) (packN8 4 16 18 0 14 0 22 0)) (.nd (packN8 7 21 17 0 3 23 11 0) (packN8 2 5 19 0 15 1 13 0))), v2 := (.nd (.nd (packN8 0 12 19 0 9 16 11 0) (packN8 5 18 7 0 23 6 14 0)) (.nd (packN8 1 20 21 0 15 2 10 0) (packN8 13 22 3 0 17 4 8 0))), v2Inv := (.nd (.nd (packN8 0 20 15 0 23 17 16 0) (packN8 21 18 13 0 22 19 14 0)) (.nd (packN8 1 7 4 0 2 9 3 0) (packN8 11 8 12 0 10 6 5 0))), s2 := (.nd (.nd (packN8 1 2 12 0 0 18 20 0) (packN8 6 22 14 0 4 16 8 0)) (.nd (packN8 5 19 15 0 13 7 9 0) (packN8 11 21 10 0 3 17 23 0))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_2_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_2 sfItw_6_2 sfC_6_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_6_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_2 (by decide))) := extend_tree_nz (by decide) sfHor_6 sfTw_6_2 sfTr_6_2_e sfTr_6_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_6_3 : BTree Nat := (packN8 7 3 1 5 6 2 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_3_e : TreeLayerCert := { v0 := (.nd (packN8 0 2 8 7 12 5 11 13) (packN8 4 10 3 15 14 1 9 6)), v0Inv := (.nd (packN8 0 4 1 2 8 9 15 3) (packN8 11 7 10 14 5 6 12 13)), s0 := (.nd (packN8 4 3 12 14 10 5 0 8) (packN8 7 2 1 6 11 9 15 13)), v1 := (.nd (packN8 0 11 3 7 4 8 9 14) (packN8 2 10 1 6 5 12 13 15)), v1Inv := (.nd (packN8 0 10 2 11 1 9 13 14) (packN8 5 6 3 7 4 8 12 15)), s1 := (.nd (packN8 2 12 5 7 4 8 14 15) (packN8 9 13 3 11 1 10 6 0)), v2 := (.nd (packN8 0 3 12 11 14 6 5 9) (packN8 1 2 13 15 10 4 7 8)), v2Inv := (.nd (packN8 0 15 11 4 9 3 10 2) (packN8 1 14 6 5 8 12 7 13)), s2 := (.nd (packN8 1 0 11 13 6 12 4 10) (packN8 14 8 7 5 2 15 3 9)), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_3_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_3 sfItw_6_3 sfC_6_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 17 23 0 7 10 9 0) (packN8 2 20 13 0 4 12 22 0)) (.nd (packN8 6 21 15 0 5 14 1 0) (packN8 3 18 11 0 19 8 16 0))), v0Inv := (.nd (.nd (packN8 0 15 23 0 6 18 22 0) (packN8 2 19 20 0 1 14 21 0)) (.nd (packN8 13 16 12 0 5 17 10 0) (packN8 3 7 11 0 4 8 9 0))), s0 := (.nd (.nd (.nd (.nd (packN2 6 17) (.lf 0)) (packN4 19 18 8 0)) (packN8 3 10 14 0 2 16 12 0)) (.nd (packN8 22 21 1 0 4 20 11 0) (packN8 7 23 9 0 5 15 13 0))), v1 := (.nd (.nd (packN8 0 8 18 0 7 5 10 0) (packN8 12 3 17 0 14 21 15 0)) (.nd (packN8 4 16 19 0 6 13 11 0) (packN8 20 1 2 0 22 23 9 0))), v1Inv := (.nd (.nd (packN8 0 17 16 0 1 3 2 0) (packN8 11 8 12 0 5 7 6 0)) (.nd (packN8 19 10 15 0 20 22 21 0) (packN8 18 9 13 0 4 23 14 0))), s1 := (.nd (.nd (packN8 4 3 16 0 12 7 20 0) (packN8 10 19 11 0 14 18 22 0)) (.nd (packN8 5 2 8 0 13 23 21 0) (packN8 1 17 15 0 6 0 9 0))), v2 := (.nd (.nd (packN8 0 5 13 0 14 21 22 0) (packN8 7 11 17 0 10 4 16 0)) (.nd (packN8 1 3 9 0 8 6 20 0) (packN8 15 19 23 0 12 2 18 0))), v2Inv := (.nd (.nd (packN8 0 14 5 0 22 13 7 0) (packN8 23 15 6 0 21 12 4 0)) (.nd (packN8 1 10 9 0 16 20 8 0) (packN8 17 19 18 0 2 11 3 0))), s2 := (.nd (.nd (packN8 1 18 10 0 2 16 13 0) (packN8 0 5 12 0 4 20 8 0)) (.nd (packN8 7 23 17 0 3 6 9 0) (packN8 11 21 19 0 15 22 14 0))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_3_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_3 sfItw_6_3 sfC_6_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_6_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_3 (by decide))) := extend_tree_nz (by decide) sfHor_6 sfTw_6_3 sfTr_6_3_e sfTr_6_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_6_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_4_e : TreeLayerCert := { v0 := (.nd (packN8 0 7 3 14 4 10 13 9) (packN8 6 11 1 15 2 12 5 8)), v0Inv := (.nd (packN8 0 15 2 11 3 10 1 12) (packN8 5 14 7 6 4 9 8 13)), s0 := (.nd (packN8 6 0 2 14 3 12 4 15) (packN8 13 8 7 5 1 10 11 9)), v1 := (.nd (packN8 0 7 13 10 5 2 3 12) (packN8 1 6 11 8 9 14 15 4)), v1Inv := (.nd (packN8 0 13 15 14 10 12 9 11) (packN8 1 3 2 4 6 5 8 7)), s1 := (.nd (packN8 1 12 0 4 14 8 2 10) (packN8 5 13 9 11 15 3 6 7)), v2 := (.nd (packN8 0 3 14 11 10 1 4 13) (packN8 2 7 8 15 6 9 5 12)), v2Inv := (.nd (packN8 0 5 6 15 1 2 3 4) (packN8 10 11 7 14 8 12 9 13)), s2 := (.nd (packN8 2 4 5 0 10 6 14 8) (packN8 9 11 3 12 7 15 1 13)), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_4_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_4 sfItw_6_4 sfC_6_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 1 11 0 3 8 16 0) (packN8 4 15 18 0 13 12 23 0)) (.nd (packN8 6 7 19 0 5 10 17 0) (packN8 2 14 22 0 9 20 21 0))), v0Inv := (.nd (.nd (packN8 0 12 20 0 2 23 22 0) (packN8 3 10 21 0 1 11 19 0)) (.nd (packN8 16 13 7 0 5 15 6 0) (packN8 4 9 8 0 17 14 18 0))), s0 := (.nd (.nd (packN8 6 17 10 0 2 0 20 0) (packN8 3 22 12 0 4 16 8 0)) (.nd (packN8 7 23 11 0 13 1 9 0) (packN8 5 18 19 0 15 21 14 0))), v1 := (.nd (.nd (packN8 0 6 2 0 13 9 20 0) (packN8 3 12 18 0 23 5 19 0)) (.nd (packN8 1 14 10 0 15 17 21 0) (packN8 11 8 16 0 22 4 7 0))), v1Inv := (.nd (.nd (packN8 0 11 19 0 23 12 18 0) (packN8 8 10 9 0 16 7 17 0)) (.nd (packN8 1 21 20 0 22 13 4 0) (packN8 2 14 3 0 15 6 5 0))), s1 := (.nd (.nd (packN8 1 20 9 0 0 21 8 0) (packN8 10 16 18 0 14 2 12 0)) (.nd (packN8 3 5 17 0 4 19 15 0) (packN8 11 7 13 0 6 22 23 0))), v2 := (.nd (.nd (packN8 0 19 11 0 20 12 5 0) (packN8 6 21 9 0 14 16 3 0)) (.nd (packN8 2 17 15 0 22 4 7 0) (packN8 18 13 1 0 10 8 23 0))), v2Inv := (.nd (.nd (packN8 0 22 23 0 21 4 20 0) (packN8 1 3 7 0 2 5 6 0)) (.nd (packN8 11 17 10 0 12 18 19 0) (packN8 14 16 8 0 13 15 9 0))), s2 := (.nd (.nd (.nd (.nd (packN2 2 8) (.lf 0)) (packN4 16 22 4 0)) (packN8 6 20 11 0 18 14 10 0)) (.nd (packN8 5 21 1 0 7 13 12 0) (packN8 23 17 15 0 3 19 9 0))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_4_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_4 sfItw_6_4 sfC_6_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_6_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_4 (by decide))) := extend_tree_nz (by decide) sfHor_6 sfTw_6_4 sfTr_6_4_e sfTr_6_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_6_5 : BTree Nat := (packN8 5 1 7 3 4 0 6 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_5_e : TreeLayerCert := { v0 := (.nd (packN8 0 12 15 3 6 9 10 5) (packN8 4 13 7 1 2 11 14 8)), v0Inv := (.nd (packN8 0 15 1 8 3 6 2 7) (packN8 13 10 14 9 12 11 5 4)), s0 := (.nd (packN8 4 0 6 13 15 14 2 12) (packN8 5 11 8 9 1 3 10 7)), v1 := (.nd (packN8 0 12 5 14 7 9 2 11) (packN8 6 1 4 15 3 8 10 13)), v1Inv := (.nd (packN8 0 11 5 8 6 7 1 12) (packN8 9 10 4 15 3 14 2 13)), s1 := (.nd (packN8 6 14 2 1 10 12 7 15) (packN8 9 8 4 0 5 13 3 11)), v2 := (.nd (packN8 0 12 13 6 7 10 9 3) (packN8 1 8 15 14 5 11 4 2)), v2Inv := (.nd (packN8 0 9 7 8 15 10 12 13) (packN8 1 6 3 4 14 11 2 5)), s2 := (.nd (packN8 1 10 12 8 0 11 14 3) (packN8 7 4 13 15 2 6 5 9)), d0 := (.lf false), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_5_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_5 sfItw_6_5 sfC_6_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_6_5_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 7 8 0 12 11 22 0) (packN8 5 2 20 0 15 17 19 0)) (.nd (packN8 1 3 16 0 13 9 23 0) (packN8 4 10 18 0 14 21 6 0))), v0Inv := (.nd (.nd (packN8 0 9 8 0 3 10 4 0) (packN8 18 11 19 0 15 12 7 0)) (.nd (packN8 1 22 21 0 2 23 5 0) (packN8 17 14 20 0 16 13 6 0))), s0 := (.nd (.nd (packN8 1 20 16 0 12 18 13 0) (packN8 10 22 11 0 7 23 8 0)) (.nd (packN8 5 21 17 0 4 0 15 0) (packN8 2 6 9 0 3 19 14 0))), v1 := (.nd (.nd (packN8 0 9 13 0 16 22 20 0) (packN8 23 11 7 0 19 6 10 0)) (.nd (packN8 2 15 5 0 18 14 12 0) (packN8 17 3 1 0 21 4 8 0))), v1Inv := (.nd (.nd (packN8 0 4 15 0 23 12 13 0) (packN8 1 5 14 0 22 20 21 0)) (.nd (packN8 11 3 16 0 9 7 8 0) (packN8 19 6 18 0 10 2 17 0))), s1 := (.nd (.nd (packN8 2 18 9 0 0 12 10 0) (packN8 23 19 8 0 4 14 6 0)) (.nd (packN8 20 16 15 0 7 13 5 0) (packN8 22 21 3 0 1 17 11 0))), v2 := (.nd (.nd (packN8 0 23 9 0 17 10 16 0) (packN8 2 7 3 0 11 12 20 0)) (.nd (packN8 6 15 1 0 19 14 22 0) (packN8 4 18 5 0 13 8 21 0))), v2Inv := (.nd (.nd (packN8 0 12 23 0 3 14 22 0) (packN8 2 19 20 0 1 13 21 0)) (.nd (packN8 9 4 8 0 11 15 7 0) (packN8 10 5 6 0 18 16 17 0))), s2 := (.nd (.nd (.nd (.nd (packN2 6 22) (.lf 0)) (packN4 17 21 8 0)) (packN8 4 10 14 0 2 20 12 0)) (.nd (packN8 3 19 1 0 16 23 9 0) (packN8 5 11 13 0 18 15 7 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_6_5_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_6 sfTw_6_5 sfItw_6_5 sfC_6_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_6_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 sfTw_6_5 (by decide))) := extend_tree_nz (by decide) sfHor_6 sfTw_6_5 sfTr_6_5_e sfTr_6_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_6_all (t : Fin 8) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_6) (twistFnT 8 (sfTwOf_6 t) (by decide))) := by
  have ht : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_6_0 m (by simpa using hm)
  · exact sfExt_6_1 m (by simpa using hm)
  · exact sfExt_6_2 m (by simpa using hm)
  · exact sfExt_6_3 m (by simpa using hm)
  · exact sfExt_6_4 m (by simpa using hm)
  · exact sfExt_6_5 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_6 sfTw_6_2 sfTw_6_6 (packN8 0 4 6 2 1 5 7 3) (packN8 0 4 6 2 1 5 7 3) rfl rfl rfl rfl (sfExt_6_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_6 sfTw_6_3 sfTw_6_7 (packN8 0 4 6 2 1 5 7 3) (packN8 0 4 6 2 1 5 7 3) rfl rfl rfl rfl (sfExt_6_3 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_20 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0)) (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))) (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_3 : BTree Nat := (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_4 : BTree Nat := (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_5 : BTree Nat := (.nd (packN8 5 1 9 0 7 3 11 0) (packN8 4 0 8 0 6 2 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_8 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_9 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_10 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_20_11 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_20 (t : Fin 12) : BTree Nat :=
  match t.val with
  | 0 => sfTw_20_0
  | 1 => sfTw_20_1
  | 2 => sfTw_20_2
  | 3 => sfTw_20_3
  | 4 => sfTw_20_4
  | 5 => sfTw_20_5
  | 6 => sfTw_20_6
  | 7 => sfTw_20_7
  | 8 => sfTw_20_8
  | 9 => sfTw_20_9
  | 10 => sfTw_20_10
  | _ => sfTw_20_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_20_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 7 43 0 35 14 29 0) (packN8 16 20 3 0 22 33 40 0)) (.nd (packN8 5 2 45 0 46 18 38 0) (packN8 31 12 27 0 25 24 42 0))) (.nd (.nd (packN8 11 1 44 0 47 17 26 0) (packN8 19 23 15 0 34 30 41 0)) (.nd (packN8 4 8 9 0 10 21 39 0) (packN8 32 13 28 0 37 36 6 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 7 4 0 35 28 46 0) (packN8 3 47 36 0 38 17 23 0)) (.nd (packN8 34 13 42 0 11 30 25 0) (packN8 31 26 12 0 40 10 45 0))) (.nd (.nd (packN8 33 44 41 0 19 29 14 0) (packN8 2 15 43 0 39 18 24 0)) (.nd (packN8 20 8 5 0 1 16 22 0) (packN8 32 27 37 0 21 9 6 0)))), s0 := (.nd (.nd (.nd (packN8 11 35 19 0 20 41 36 0) (packN8 16 0 23 0 13 45 29 0)) (.nd (packN8 8 25 21 0 22 6 38 0) (packN8 7 39 34 0 17 10 24 0))) (.nd (.nd (packN8 2 30 18 0 3 42 37 0) (packN8 4 43 33 0 14 9 26 0)) (.nd (packN8 15 47 31 0 5 44 28 0) (packN8 1 40 12 0 27 46 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 11 14 0 13 2 46 0) (packN8 33 30 4 0 8 17 28 0)) (.nd (packN8 39 36 19 0 21 41 43 0) (packN8 24 6 1 0 32 15 35 0))) (.nd (.nd (packN8 3 47 20 0 22 38 40 0) (packN8 27 18 10 0 44 16 34 0)) (.nd (packN8 45 42 7 0 9 29 31 0) (packN8 25 5 37 0 26 12 23 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 14 45 0 12 25 6 0) (packN8 20 34 17 0 47 13 28 0)) (.nd (packN8 40 29 37 0 21 35 15 0) (packN8 38 41 9 0 16 24 36 0))) (.nd (.nd (packN8 22 4 44 0 11 42 7 0) (packN8 39 23 10 0 8 3 43 0)) (.nd (packN8 1 30 18 0 32 26 5 0) (packN8 19 2 31 0 46 33 27 0)))), s1 := (.nd (.nd (.nd (packN8 3 26 15 0 44 43 25 0) (packN8 10 42 19 0 0 32 34 0)) (.nd (packN8 38 35 6 0 1 30 14 0) (packN8 5 41 21 0 20 40 18 0))) (.nd (.nd (packN8 37 27 16 0 8 29 13 0) (packN8 2 46 9 0 22 33 17 0)) (.nd (packN8 39 23 7 0 47 31 24 0) (packN8 4 45 11 0 12 36 28 0)))), v2 := (.nd (.nd (.nd (packN8 0 15 37 0 29 42 22 0) (packN8 18 33 41 0 26 11 4 0)) (.nd (packN8 13 20 44 0 31 7 28 0) (packN8 24 46 17 0 39 9 2 0))) (.nd (.nd (packN8 1 21 38 0 30 43 16 0) (packN8 12 34 5 0 27 10 3 0)) (.nd (packN8 19 32 47 0 25 8 40 0) (packN8 35 45 23 0 36 6 14 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 35 25 0 43 27 6 0) (packN8 28 15 34 0 5 18 26 0)) (.nd (packN8 30 37 4 0 45 40 12 0) (packN8 47 17 24 0 31 38 9 0))) (.nd (.nd (packN8 1 36 22 0 46 20 11 0) (packN8 21 16 33 0 2 39 8 0)) (.nd (packN8 29 7 3 0 44 41 13 0) (packN8 42 14 23 0 32 19 10 0)))), s2 := (.nd (.nd (.nd (packN8 1 33 28 0 11 4 35 0) (packN8 3 37 32 0 24 47 40 0)) (.nd (packN8 14 46 12 0 9 43 27 0) (packN8 0 44 16 0 15 45 31 0))) (.nd (.nd (packN8 13 34 23 0 6 5 26 0) (packN8 17 38 20 0 19 42 30 0)) (.nd (packN8 2 29 18 0 10 7 39 0) (packN8 8 36 22 0 21 41 25 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_0_e : TransverseLayerDecomp 4 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_0 sfItw_20_0 sfC_20_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 29 33 0 9 0 12 0) (packN8 28 0 13 0 30 0 26 0)) (.nd (packN8 25 23 20 0 7 0 3 0) (packN8 4 0 21 0 35 0 2 0))) (.nd (.nd (packN8 1 17 32 0 8 0 15 0) (packN8 16 0 22 0 24 0 14 0)) (.nd (packN8 31 11 19 0 6 0 27 0) (packN8 10 0 18 0 34 0 5 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 17 5 0 9 0 13 0) (packN8 6 0 18 0 24 0 4 0)) (.nd (packN8 30 15 23 0 7 0 28 0) (packN8 11 0 21 0 29 0 12 0))) (.nd (.nd (packN8 1 16 33 0 8 0 2 0) (packN8 31 0 22 0 20 0 32 0)) (.nd (packN8 26 14 19 0 35 0 27 0) (packN8 10 0 34 0 25 0 3 0)))), s0 := (.nd (.nd (.nd (packN8 1 20 4 0 7 0 35 0) (packN8 10 0 19 0 15 0 16 0)) (.nd (packN8 5 33 12 0 9 0 14 0) (packN8 30 0 21 0 2 0 24 0))) (.nd (.nd (packN8 25 32 23 0 8 0 31 0) (packN8 29 0 18 0 22 0 17 0)) (.nd (.nd (packN4 27 34 13 0) (.nd (.lf 0) (packN2 26 0))) (packN8 6 0 11 0 3 0 28 0)))), v1 := (.nd (.nd (.nd (packN8 0 7 9 0 26 0 8 0) (packN8 10 0 34 0 13 0 18 0)) (.nd (packN8 2 5 27 0 24 0 31 0) (packN8 35 0 23 0 15 0 16 0))) (.nd (.nd (packN8 3 4 33 0 25 0 32 0) (packN8 11 0 22 0 14 0 17 0)) (.nd (packN8 1 6 28 0 12 0 30 0) (packN8 29 0 20 0 21 0 19 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 25 30 0 24 0 10 0) (packN8 33 0 23 0 11 0 19 0)) (.nd (packN8 2 20 28 0 4 0 8 0) (packN8 35 0 21 0 13 0 27 0))) (.nd (.nd (packN8 3 17 29 0 16 0 9 0) (packN8 34 0 15 0 12 0 7 0)) (.nd (packN8 1 6 31 0 5 0 18 0) (packN8 32 0 22 0 14 0 26 0)))), s1 := (.nd (.nd (.nd (packN8 3 31 19 0 32 0 12 0) (packN8 5 0 8 0 13 0 34 0)) (.nd (packN8 1 22 17 0 11 0 25 0) (.nd (.nd (.lf 0) (packN2 23 0)) (packN4 15 0 18 0)))) (.nd (.nd (packN8 10 27 16 0 33 0 24 0) (packN8 6 0 9 0 14 0 26 0)) (.nd (packN8 2 29 7 0 35 0 28 0) (packN8 4 0 20 0 21 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 16 29 0 11 0 31 0) (packN8 32 0 9 0 20 0 25 0)) (.nd (packN8 23 27 4 0 17 0 1 0) (packN8 2 0 18 0 33 0 10 0))) (.nd (.nd (packN8 12 15 28 0 5 0 7 0) (packN8 26 0 6 0 21 0 34 0)) (.nd (packN8 35 24 3 0 14 0 13 0) (packN8 8 0 19 0 30 0 22 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 4 32 0 7 0 35 0) (packN8 18 0 12 0 1 0 17 0)) (.nd (packN8 6 29 22 0 30 0 5 0) (packN8 21 0 31 0 11 0 15 0))) (.nd (.nd (packN8 26 14 10 0 20 0 28 0) (packN8 9 0 13 0 27 0 16 0)) (.nd (packN8 19 3 23 0 8 0 34 0) (packN8 25 0 2 0 33 0 24 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 12 26 15 0) (.nd (packN2 11 0) (.lf 0))) (packN8 3 0 21 0 23 0 4 0)) (.nd (packN8 8 10 19 0 22 0 2 0) (packN8 18 0 16 0 20 0 29 0))) (.nd (.nd (packN8 13 30 14 0 6 0 34 0) (packN8 17 0 33 0 25 0 28 0)) (.nd (packN8 9 32 31 0 5 0 24 0) (packN8 1 0 35 0 27 0 7 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_0_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_0 sfItw_20_0 sfC_20_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_20_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_0 (by decide))) := extend_tree_zero (by decide) sfHor_20 sfTw_20_0 sfTr_20_0_e sfTr_20_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_20_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 22 19 0 6 1 16 0) (packN8 4 8 12 0 21 14 23 0)) (.nd (packN8 3 11 18 0 9 2 17 0) (packN8 5 7 15 0 20 13 10 0))), v0Inv := (.nd (.nd (packN8 0 12 18 0 2 7 10 0) (packN8 21 9 15 0 4 16 22 0)) (.nd (packN8 20 13 5 0 3 6 23 0) (packN8 1 8 17 0 19 14 11 0))), s0 := (.nd (.nd (packN8 3 17 7 0 5 19 15 0) (packN8 14 12 22 0 9 11 13 0)) (.nd (.nd (packN4 2 23 21 0) (.nd (packN2 6 20) (.lf 0))) (packN8 4 18 8 0 1 10 16 0))), v1 := (.nd (.nd (packN8 0 14 17 0 23 20 6 0) (packN8 13 2 7 0 16 10 21 0)) (.nd (packN8 1 3 4 0 22 9 18 0) (packN8 12 8 19 0 5 11 15 0))), v1Inv := (.nd (.nd (packN8 0 6 19 0 9 20 3 0) (packN8 18 13 22 0 12 5 16 0)) (.nd (packN8 1 8 21 0 7 14 2 0) (packN8 17 11 23 0 10 4 15 0))), s1 := (.nd (.nd (packN8 1 5 20 0 7 9 23 0) (packN8 8 21 11 0 18 16 3 0)) (.nd (packN8 13 4 10 0 17 15 12 0) (.nd (.nd (packN2 2 6) (.lf 0)) (packN4 19 22 14 0)))), v2 := (.nd (.nd (packN8 0 22 11 0 17 4 3 0) (packN8 7 19 2 0 20 1 8 0)) (.nd (packN8 6 13 5 0 14 10 9 0) (packN8 18 16 15 0 23 12 21 0))), v2Inv := (.nd (.nd (packN8 0 19 14 0 20 6 23 0) (packN8 10 3 21 0 1 16 5 0)) (.nd (packN8 22 4 13 0 9 15 17 0) (packN8 12 18 8 0 2 7 11 0))), s2 := (.nd (.nd (.nd (packN4 6 4 21 0) (.nd (packN2 10 23) (.lf 0))) (packN8 15 17 1 0 7 13 20 0)) (.nd (packN8 12 14 8 0 2 22 19 0) (packN8 9 16 5 0 18 11 3 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_1_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_1 sfItw_20_1 sfC_20_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 26 19 0 8 0 24 0) (packN8 17 0 5 0 35 0 15 0)) (.nd (packN8 4 13 23 0 1 0 33 0) (packN8 6 0 31 0 22 0 9 0))) (.nd (.nd (packN8 3 14 20 0 2 0 30 0) (packN8 18 0 28 0 34 0 21 0)) (.nd (packN8 29 12 11 0 10 0 27 0) (packN8 7 0 25 0 16 0 32 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 31 15 0 8 0 24 0) (packN8 2 0 17 0 35 0 21 0)) (.nd (packN8 9 13 5 0 11 0 32 0) (packN8 6 0 14 0 33 0 25 0))) (.nd (.nd (packN8 10 26 4 0 30 0 23 0) (packN8 20 0 29 0 34 0 3 0)) (.nd (packN8 1 12 16 0 19 0 27 0) (packN8 7 0 18 0 28 0 22 0)))), s0 := (.nd (.nd (.nd (packN8 3 26 19 0 2 0 30 0) (.nd (packN4 29 0 23 0) (.nd (.lf 0) (packN2 31 0)))) (.nd (packN8 1 22 6 0 35 0 14 0) (packN8 7 0 16 0 13 0 33 0))) (.nd (.nd (packN8 10 27 18 0 32 0 24 0) (packN8 28 0 9 0 12 0 17 0)) (.nd (packN8 4 34 20 0 5 0 15 0) (packN8 8 0 11 0 21 0 25 0)))), v1 := (.nd (.nd (.nd (packN8 0 34 7 0 28 0 26 0) (packN8 4 0 22 0 20 0 24 0)) (.nd (packN8 9 8 18 0 2 0 15 0) (packN8 17 0 35 0 31 0 13 0))) (.nd (.nd (packN8 6 33 19 0 27 0 3 0) (packN8 5 0 23 0 32 0 1 0)) (.nd (packN8 10 11 21 0 14 0 12 0) (packN8 16 0 29 0 30 0 25 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 13 7 0 34 0 28 0) (packN8 4 0 12 0 27 0 8 0)) (.nd (packN8 10 32 18 0 3 0 24 0) (packN8 1 0 20 0 11 0 15 0))) (.nd (.nd (packN8 29 33 6 0 2 0 31 0) (packN8 5 0 19 0 30 0 23 0)) (.nd (packN8 25 22 17 0 35 0 9 0) (packN8 16 0 21 0 26 0 14 0)))), s1 := (.nd (.nd (.nd (packN8 6 31 28 0 11 0 1 0) (packN8 5 0 32 0 24 0 27 0)) (.nd (packN8 14 33 21 0 4 0 3 0) (packN8 9 0 23 0 20 0 7 0))) (.nd (.nd (packN8 13 8 16 0 10 0 34 0) (packN8 17 0 22 0 25 0 26 0)) (.nd (.nd (packN4 15 29 18 0) (.nd (.lf 0) (packN2 2 0))) (packN8 19 0 35 0 12 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 24 10 0 23 0 3 0) (packN8 16 0 31 0 29 0 21 0)) (.nd (packN8 7 26 13 0 18 0 8 0) (packN8 14 0 5 0 34 0 32 0))) (.nd (.nd (packN8 1 27 22 0 12 0 9 0) (packN8 15 0 6 0 28 0 33 0)) (.nd (packN8 4 25 19 0 30 0 20 0) (packN8 17 0 2 0 11 0 35 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 30 4 0 26 0 32 0) (packN8 3 0 27 0 9 0 13 0)) (.nd (packN8 23 14 10 0 16 0 34 0) (packN8 21 0 17 0 6 0 11 0))) (.nd (.nd (packN8 1 29 7 0 25 0 35 0) (packN8 22 0 28 0 18 0 12 0)) (.nd (packN8 24 31 19 0 15 0 33 0) (packN8 2 0 8 0 5 0 20 0)))), s2 := (.nd (.nd (.nd (packN8 1 35 15 0 20 0 27 0) (packN8 16 0 21 0 18 0 34 0)) (.nd (packN8 3 11 30 0 22 0 25 0) (packN8 5 0 13 0 17 0 29 0))) (.nd (.nd (.nd (packN4 7 32 23 0) (.nd (packN2 8 0) (.lf 0))) (packN8 2 0 33 0 19 0 28 0)) (.nd (packN8 9 24 31 0 10 0 26 0) (packN8 4 0 12 0 14 0 6 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_1_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_1 sfItw_20_1 sfC_20_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_20_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_1 (by decide))) := extend_tree_nz (by decide) sfHor_20 sfTw_20_1 sfTr_20_1_e sfTr_20_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_20_2 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 6 23 0 20 3 17 0) (packN8 7 10 2 0 13 21 19 0)) (.nd (packN8 1 9 12 0 14 15 18 0) (packN8 8 4 5 0 22 11 16 0))), v0Inv := (.nd (.nd (packN8 0 15 3 0 19 4 9 0) (packN8 10 13 18 0 16 7 5 0)) (.nd (packN8 1 12 17 0 11 22 6 0) (packN8 20 14 23 0 2 8 21 0))), s0 := (.nd (.nd (packN8 1 6 20 0 3 14 2 0) (packN8 5 19 4 0 9 23 13 0)) (.nd (packN8 7 18 10 0 17 11 22 0) (.nd (.nd (packN2 15 16) (.lf 0)) (packN4 8 12 21 0)))), v1 := (.nd (.nd (packN8 0 20 7 0 16 12 2 0) (packN8 5 1 9 0 14 21 11 0)) (.nd (packN8 6 10 19 0 15 18 8 0) (packN8 4 13 3 0 17 22 23 0))), v1Inv := (.nd (.nd (packN8 0 4 13 0 3 16 20 0) (packN8 12 21 17 0 1 23 6 0)) (.nd (packN8 18 7 10 0 2 22 19 0) (packN8 11 9 14 0 8 15 5 0))), s1 := (.nd (.nd (packN8 6 15 11 0 16 10 18 0) (packN8 8 21 1 0 5 0 17 0)) (.nd (packN8 13 7 3 0 4 22 12 0) (packN8 2 9 23 0 19 20 14 0))), v2 := (.nd (.nd (packN8 0 17 18 0 20 11 14 0) (packN8 13 22 7 0 9 15 1 0)) (.nd (packN8 3 16 6 0 21 5 2 0) (packN8 19 10 4 0 8 12 23 0))), v2Inv := (.nd (.nd (packN8 0 17 7 0 11 4 23 0) (packN8 13 8 19 0 9 18 12 0)) (.nd (packN8 14 16 6 0 21 5 2 0) (packN8 1 3 20 0 10 15 22 0))), s2 := (.nd (.nd (.nd (packN4 3 22 18 0) (.nd (packN2 14 21) (.lf 0))) (packN8 1 6 11 0 7 10 2 0)) (.nd (packN8 23 16 8 0 15 9 19 0) (packN8 13 20 5 0 4 17 12 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_2_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_2 sfItw_20_2 sfC_20_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 7 12 0 17 0 24 0) (packN8 28 0 4 0 21 0 33 0)) (.nd (packN8 9 10 22 0 27 0 31 0) (packN8 35 0 14 0 19 0 20 0))) (.nd (.nd (packN8 3 1 23 0 5 0 25 0) (packN8 34 0 26 0 18 0 32 0)) (.nd (packN8 6 11 16 0 15 0 30 0) (packN8 29 0 2 0 13 0 8 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 29 19 0 31 0 24 0) (packN8 20 0 30 0 16 0 4 0)) (.nd (packN8 23 5 13 0 34 0 21 0) (packN8 3 0 18 0 22 0 27 0))) (.nd (.nd (packN8 33 28 8 0 2 0 25 0) (packN8 9 0 12 0 15 0 7 0)) (.nd (packN8 1 6 14 0 35 0 10 0) (packN8 32 0 17 0 11 0 26 0)))), s0 := (.nd (.nd (.nd (packN8 3 20 4 0 7 0 25 0) (packN8 26 0 8 0 23 0 34 0)) (.nd (packN8 24 35 19 0 11 0 14 0) (packN8 28 0 16 0 2 0 33 0))) (.nd (.nd (packN8 10 32 5 0 6 0 31 0) (packN8 27 0 18 0 12 0 17 0)) (.nd (.nd (packN4 9 29 13 0) (.nd (.lf 0) (packN2 15 0))) (packN8 1 0 22 0 21 0 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 19 9 0 26 0 25 0) (packN8 27 0 6 0 17 0 22 0)) (.nd (packN8 35 15 4 0 30 0 33 0) (packN8 31 0 2 0 11 0 14 0))) (.nd (.nd (packN8 1 16 10 0 29 0 34 0) (packN8 28 0 5 0 23 0 13 0)) (.nd (packN8 24 12 7 0 18 0 21 0) (packN8 32 0 3 0 8 0 20 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 7 33 0 15 0 3 0) (packN8 18 0 31 0 35 0 5 0)) (.nd (packN8 22 25 11 0 17 0 8 0) (packN8 20 0 28 0 30 0 10 0))) (.nd (.nd (packN8 1 26 12 0 16 0 24 0) (packN8 21 0 27 0 29 0 9 0)) (.nd (packN8 23 2 32 0 14 0 4 0) (packN8 19 0 13 0 34 0 6 0)))), s1 := (.nd (.nd (.nd (packN8 1 26 15 0 9 0 27 0) (.nd (packN4 7 0 19 0) (.nd (.lf 0) (packN2 31 0)))) (.nd (packN8 3 33 17 0 4 0 29 0) (packN8 5 0 13 0 20 0 18 0))) (.nd (.nd (packN8 35 21 23 0 10 0 34 0) (packN8 2 0 22 0 14 0 30 0)) (.nd (packN8 25 24 16 0 8 0 28 0) (packN8 6 0 11 0 12 0 32 0)))), v2 := (.nd (.nd (.nd (packN8 0 32 4 0 1 0 7 0) (packN8 24 0 17 0 27 0 21 0)) (.nd (packN8 18 22 15 0 25 0 31 0) (packN8 8 0 28 0 11 0 23 0))) (.nd (.nd (packN8 6 10 3 0 13 0 19 0) (packN8 30 0 16 0 33 0 20 0)) (.nd (packN8 12 34 14 0 26 0 9 0) (packN8 2 0 29 0 5 0 35 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 32 21 0 6 0 4 0) (packN8 16 0 29 0 3 0 22 0)) (.nd (packN8 7 35 2 0 33 0 11 0) (packN8 1 0 34 0 19 0 5 0))) (.nd (.nd (packN8 8 13 20 0 27 0 10 0) (packN8 15 0 28 0 9 0 23 0)) (.nd (packN8 17 31 25 0 14 0 12 0) (packN8 24 0 30 0 18 0 26 0)))), s2 := (.nd (.nd (.nd (packN8 6 10 28 0 2 0 30 0) (packN8 3 0 23 0 24 0 29 0)) (.nd (packN8 1 0 12 0 22 0 27 0) (packN8 18 0 34 0 17 0 8 0))) (.nd (.nd (packN8 13 11 16 0 21 0 26 0) (packN8 4 0 20 0 25 0 7 0)) (.nd (packN8 15 32 31 0 5 0 33 0) (packN8 19 0 35 0 14 0 9 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_2_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_2 sfItw_20_2 sfC_20_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_20_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_2 (by decide))) := extend_tree_nz (by decide) sfHor_20 sfTw_20_2 sfTr_20_2_e sfTr_20_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_20_3 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 22 0 15 19 5 0) (packN8 18 8 13 0 20 17 10 0)) (.nd (packN8 6 9 1 0 14 16 11 0) (packN8 12 7 2 0 21 23 4 0))), v0Inv := (.nd (.nd (packN8 0 21 18 0 15 6 3 0) (packN8 11 2 14 0 1 8 5 0)) (.nd (packN8 9 22 17 0 12 7 10 0) (packN8 16 20 13 0 19 23 4 0))), s0 := (.nd (.nd (packN8 6 17 7 0 3 21 15 0) (packN8 5 12 4 0 18 1 20 0)) (.nd (packN8 13 23 8 0 11 22 2 0) (packN8 9 16 10 0 19 0 14 0))), v1 := (.nd (.nd (packN8 0 8 15 0 9 5 12 0) (packN8 10 18 22 0 7 2 11 0)) (.nd (packN8 1 19 16 0 6 14 23 0) (packN8 21 17 13 0 4 3 20 0))), v1Inv := (.nd (.nd (packN8 0 9 16 0 7 15 12 0) (packN8 22 18 2 0 5 10 21 0)) (.nd (packN8 1 19 4 0 20 3 11 0) (packN8 23 17 14 0 6 13 8 0))), s1 := (.nd (.nd (packN8 1 22 19 0 15 8 23 0) (packN8 3 17 21 0 7 13 2 0)) (.nd (packN8 10 5 6 0 14 9 12 0) (packN8 0 18 20 0 4 11 16 0))), v2 := (.nd (.nd (packN8 0 22 5 0 1 21 13 0) (packN8 8 9 17 0 16 3 20 0)) (.nd (packN8 11 10 6 0 7 15 19 0) (packN8 2 18 14 0 4 12 23 0))), v2Inv := (.nd (.nd (packN8 0 6 2 0 7 14 23 0) (packN8 3 19 17 0 9 16 11 0)) (.nd (packN8 4 10 18 0 8 20 12 0) (packN8 22 13 1 0 5 15 21 0))), s2 := (.nd (.nd (.nd (packN4 11 4 2 0) (.nd (packN2 5 23) (.lf 0))) (packN8 1 21 9 0 17 10 13 0)) (.nd (packN8 7 14 18 0 6 15 19 0) (packN8 12 20 8 0 16 22 3 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_3_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_3 sfItw_20_3 sfC_20_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_3_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 24 22 0 8 0 33 0) (packN8 27 0 26 0 14 0 9 0)) (.nd (packN8 7 23 17 0 19 0 18 0) (packN8 21 0 35 0 25 0 4 0))) (.nd (.nd (packN8 1 12 16 0 31 0 30 0) (packN8 15 0 29 0 2 0 10 0)) (.nd (packN8 28 11 5 0 13 0 6 0) (packN8 20 0 32 0 34 0 3 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 23 17 0 8 0 32 0) (packN8 30 0 7 0 33 0 3 0)) (.nd (packN8 13 15 26 0 29 0 20 0) (packN8 27 0 16 0 12 0 25 0))) (.nd (.nd (packN8 1 24 18 0 28 0 14 0) (packN8 19 0 6 0 11 0 21 0)) (.nd (packN8 31 22 10 0 35 0 4 0) (packN8 2 0 34 0 5 0 9 0)))), s0 := (.nd (.nd (.nd (packN8 1 33 17 0 31 0 12 0) (packN8 3 0 8 0 23 0 27 0)) (.nd (packN8 25 22 6 0 4 0 29 0) (packN8 9 0 16 0 2 0 18 0))) (.nd (.nd (packN8 7 30 5 0 10 0 34 0) (packN8 26 0 20 0 14 0 35 0)) (.nd (.nd (packN4 24 32 13 0) (.nd (.lf 0) (packN2 15 0))) (packN8 28 0 11 0 21 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 19 25 0 4 0 33 0) (packN8 10 0 9 0 28 0 20 0)) (.nd (packN8 2 15 22 0 6 0 35 0) (packN8 8 0 24 0 32 0 17 0))) (.nd (.nd (packN8 3 16 13 0 5 0 34 0) (packN8 11 0 30 0 31 0 14 0)) (.nd (packN8 1 12 21 0 29 0 23 0) (packN8 7 0 27 0 26 0 18 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 14 33 0 6 0 22 0) (packN8 8 0 28 0 35 0 12 0)) (.nd (packN8 2 25 31 0 4 0 15 0) (packN8 10 0 18 0 29 0 21 0))) (.nd (.nd (packN8 3 24 30 0 20 0 16 0) (packN8 9 0 19 0 17 0 11 0)) (.nd (packN8 1 26 32 0 5 0 23 0) (packN8 7 0 27 0 34 0 13 0)))), s1 := (.nd (.nd (.nd (packN8 3 26 15 0 7 0 27 0) (.nd (packN4 5 0 14 0) (.nd (.lf 0) (packN2 31 0)))) (.nd (packN8 1 35 19 0 11 0 25 0) (packN8 29 0 21 0 17 0 24 0))) (.nd (.nd (packN8 10 34 18 0 30 0 13 0) (packN8 6 0 9 0 22 0 28 0)) (.nd (packN8 2 23 16 0 8 0 33 0) (packN8 4 0 20 0 12 0 32 0)))), v2 := (.nd (.nd (.nd (packN8 0 31 4 0 2 0 21 0) (packN8 20 0 1 0 15 0 23 0)) (.nd (packN8 7 24 28 0 9 0 10 0) (packN8 11 0 12 0 26 0 29 0))) (.nd (.nd (packN8 6 25 16 0 8 0 33 0) (packN8 32 0 13 0 14 0 17 0)) (.nd (packN8 19 35 34 0 3 0 22 0) (packN8 5 0 18 0 27 0 30 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 5 17 0 9 0 34 0) (packN8 16 0 4 0 22 0 18 0)) (.nd (packN8 8 19 23 0 26 0 14 0) (packN8 1 0 27 0 13 0 31 0))) (.nd (.nd (packN8 20 25 29 0 10 0 33 0) (packN8 7 0 24 0 21 0 30 0)) (.nd (packN8 11 35 3 0 6 0 15 0) (packN8 2 0 28 0 12 0 32 0)))), s2 := (.nd (.nd (.nd (packN8 6 11 28 0 9 0 35 0) (packN8 16 0 32 0 18 0 34 0)) (.nd (packN8 8 1 21 0 22 0 27 0) (packN8 7 0 23 0 26 0 31 0))) (.nd (.nd (packN8 13 10 29 0 3 0 24 0) (packN8 2 0 33 0 12 0 30 0)) (.nd (packN8 15 0 20 0 5 0 4 0) (packN8 19 0 17 0 14 0 25 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_3_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_3 sfItw_20_3 sfC_20_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_20_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_3 (by decide))) := extend_tree_nz (by decide) sfHor_20 sfTw_20_3 sfTr_20_3_e sfTr_20_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_20_4 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 19 2 0 8 9 5 0) (packN8 14 1 10 0 15 23 12 0)) (.nd (packN8 6 7 22 0 16 17 13 0) (packN8 20 21 4 0 3 11 18 0))), v0Inv := (.nd (.nd (packN8 0 5 4 0 11 3 14 0) (packN8 8 15 10 0 1 9 2 0)) (.nd (packN8 18 21 20 0 12 19 13 0) (packN8 7 16 23 0 17 22 6 0))), s0 := (.nd (.nd (packN8 6 15 16 0 5 8 18 0) (packN8 22 19 4 0 14 10 20 0)) (.nd (packN8 21 23 17 0 13 9 12 0) (.nd (.nd (packN2 2 7) (.lf 0)) (packN4 1 11 3 0)))), v1 := (.nd (.nd (packN8 0 21 8 0 17 15 4 0) (packN8 2 13 6 0 10 23 19 0)) (.nd (packN8 1 22 9 0 18 12 16 0) (packN8 5 14 7 0 11 3 20 0))), v1Inv := (.nd (.nd (packN8 0 13 8 0 12 15 21 0) (packN8 2 5 6 0 10 17 19 0)) (.nd (packN8 1 4 9 0 3 16 18 0) (packN8 23 14 7 0 11 22 20 0))), s1 := (.nd (.nd (packN8 1 19 9 0 16 21 23 0) (packN8 5 10 11 0 7 13 15 0)) (.nd (packN8 2 18 6 0 17 22 14 0) (packN8 0 20 8 0 4 3 12 0))), v2 := (.nd (.nd (packN8 0 8 19 0 9 16 18 0) (packN8 4 14 5 0 1 23 15 0)) (.nd (packN8 12 2 11 0 10 22 21 0) (packN8 3 17 6 0 13 20 7 0))), v2Inv := (.nd (.nd (packN8 0 20 16 0 2 23 1 0) (packN8 17 12 5 0 11 21 18 0)) (.nd (packN8 6 19 4 0 10 13 7 0) (packN8 3 8 9 0 15 22 14 0))), s2 := (.nd (.nd (packN8 12 22 2 0 3 0 4 0) (packN8 14 21 1 0 18 23 17 0)) (.nd (packN8 13 16 10 0 6 15 19 0) (packN8 9 11 5 0 8 20 7 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_4_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_4 sfItw_20_4 sfC_20_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 18 11 0 35 0 27 0) (packN8 20 0 14 0 19 0 24 0)) (.nd (packN8 33 5 25 0 22 0 29 0) (packN8 9 0 34 0 4 0 15 0))) (.nd (.nd (packN8 1 17 31 0 23 0 26 0) (packN8 8 0 2 0 7 0 12 0)) (.nd (packN8 32 6 13 0 16 0 30 0) (packN8 3 0 28 0 10 0 21 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 3 11 0 5 0 28 0) (packN8 14 0 4 0 29 0 23 0)) (.nd (packN8 21 22 32 0 15 0 25 0) (packN8 35 0 10 0 20 0 27 0))) (.nd (.nd (packN8 1 2 33 0 6 0 18 0) (packN8 34 0 31 0 19 0 26 0)) (.nd (packN8 7 8 12 0 16 0 24 0) (packN8 13 0 9 0 30 0 17 0)))), s0 := (.nd (.nd (.nd (packN8 1 20 19 0 9 0 12 0) (packN8 10 0 8 0 15 0 27 0)) (.nd (packN8 34 28 17 0 11 0 29 0) (.nd (.nd (.lf 0) (packN2 16 0)) (packN4 2 0 24 0)))) (.nd (.nd (packN8 33 32 5 0 3 0 13 0) (packN8 6 0 18 0 14 0 30 0)) (.nd (packN8 35 23 7 0 31 0 26 0) (packN8 4 0 22 0 21 0 25 0)))), v1 := (.nd (.nd (.nd (packN8 0 27 19 0 34 0 20 0) (packN8 2 0 17 0 32 0 28 0)) (.nd (packN8 4 8 12 0 24 0 15 0) (packN8 10 0 9 0 6 0 30 0))) (.nd (.nd (packN8 3 7 13 0 25 0 14 0) (packN8 1 0 29 0 26 0 31 0)) (.nd (packN8 5 11 23 0 35 0 16 0) (packN8 22 0 21 0 18 0 33 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 12 27 0 34 0 10 0) (packN8 2 0 24 0 18 0 28 0)) (.nd (packN8 4 8 15 0 6 0 13 0) (packN8 14 0 7 0 25 0 30 0))) (.nd (.nd (packN8 5 31 20 0 22 0 9 0) (packN8 3 0 23 0 17 0 21 0)) (.nd (packN8 1 11 16 0 35 0 32 0) (packN8 33 0 19 0 26 0 29 0)))), s1 := (.nd (.nd (.nd (packN8 3 26 28 0 11 0 35 0) (packN8 5 0 14 0 23 0 31 0)) (.nd (packN8 1 25 19 0 22 0 6 0) (packN8 18 0 34 0 15 0 33 0))) (.nd (.nd (packN8 10 27 29 0 21 0 24 0) (packN8 2 0 20 0 12 0 9 0)) (.nd (.nd (packN4 4 32 13 0) (.nd (.lf 0) (packN2 7 0))) (packN8 8 0 17 0 16 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 20 28 0 1 0 16 0) (packN8 10 0 15 0 33 0 25 0)) (.nd (packN8 18 31 2 0 22 0 14 0) (packN8 6 0 24 0 35 0 11 0))) (.nd (.nd (packN8 12 19 8 0 13 0 17 0) (packN8 9 0 27 0 34 0 5 0)) (.nd (packN8 30 32 3 0 21 0 26 0) (packN8 7 0 4 0 29 0 23 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 35 24 0 17 0 22 0) (packN8 23 0 32 0 1 0 16 0)) (.nd (packN8 18 13 2 0 4 0 27 0) (packN8 6 0 10 0 26 0 3 0))) (.nd (.nd (packN8 8 12 25 0 5 0 28 0) (packN8 29 0 11 0 9 0 15 0)) (.nd (packN8 19 14 33 0 30 0 21 0) (packN8 7 0 31 0 20 0 34 0)))), s2 := (.nd (.nd (.nd (packN8 12 0 17 0 2 0 4 0) (packN8 16 0 19 0 18 0 8 0)) (.nd (packN8 3 35 30 0 9 0 25 0) (packN8 7 0 21 0 26 0 10 0))) (.nd (.nd (packN8 13 34 14 0 6 0 5 0) (packN8 11 0 33 0 22 0 28 0)) (.nd (packN8 15 29 31 0 23 0 24 0) (packN8 1 0 20 0 27 0 32 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_4_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_4 sfItw_20_4 sfC_20_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_20_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_4 (by decide))) := extend_tree_nz (by decide) sfHor_20 sfTw_20_4 sfTr_20_4_e sfTr_20_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_20_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_7_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 7 2 0 9 5 15 0) (packN8 4 18 11 0 13 23 20 0)) (.nd (packN8 3 1 8 0 6 22 21 0) (packN8 10 17 16 0 14 12 19 0))), v0Inv := (.nd (.nd (packN8 0 11 9 0 2 14 23 0) (packN8 8 18 3 0 5 21 7 0)) (.nd (packN8 17 19 4 0 20 13 6 0) (packN8 1 15 10 0 16 22 12 0))), s0 := (.nd (.nd (.nd (packN4 3 15 11 0) (.nd (packN2 10 19) (.lf 0))) (packN8 8 17 9 0 13 23 2 0)) (.nd (packN8 18 5 6 0 22 20 14 0) (packN8 4 7 16 0 1 12 21 0))), v1 := (.nd (.nd (packN8 0 5 21 0 23 16 8 0) (packN8 10 7 12 0 14 13 3 0)) (.nd (packN8 1 6 18 0 17 22 20 0) (packN8 11 4 15 0 9 19 2 0))), v1Inv := (.nd (.nd (packN8 0 20 12 0 19 13 10 0) (packN8 15 9 2 0 17 21 6 0)) (.nd (packN8 1 5 7 0 16 8 22 0) (packN8 14 23 3 0 18 4 11 0))), s1 := (.nd (.nd (packN8 1 22 20 0 16 3 15 0) (packN8 5 12 11 0 7 13 9 0)) (.nd (packN8 10 14 21 0 6 18 19 0) (packN8 2 0 23 0 4 17 8 0))), v2 := (.nd (.nd (packN8 0 3 21 0 16 23 12 0) (packN8 18 14 1 0 10 5 8 0)) (.nd (packN8 6 15 2 0 17 4 7 0) (packN8 19 20 13 0 22 11 9 0))), v2Inv := (.nd (.nd (packN8 0 4 14 0 21 19 12 0) (packN8 9 2 6 0 1 7 18 0)) (.nd (packN8 10 5 15 0 22 8 11 0) (packN8 16 3 23 0 13 20 17 0))), s2 := (.nd (.nd (packN8 6 17 9 0 5 23 7 0) (packN8 1 19 22 0 18 21 20 0)) (.nd (packN8 13 10 3 0 11 2 12 0) (.nd (.nd (packN2 15 16) (.lf 0)) (packN4 8 4 14 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_7_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_7 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_7 sfItw_20_7 sfC_20_7_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_20_7_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 4 33 0 15 0 19 0) (packN8 30 0 35 0 9 0 20 0)) (.nd (packN8 10 24 26 0 2 0 22 0) (packN8 28 0 17 0 25 0 11 0))) (.nd (.nd (packN8 1 7 27 0 14 0 13 0) (packN8 31 0 23 0 6 0 8 0)) (.nd (packN8 29 12 32 0 3 0 21 0) (packN8 16 0 18 0 34 0 5 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 19 7 0 29 0 34 0) (packN8 32 0 28 0 35 0 6 0)) (.nd (packN8 10 15 23 0 2 0 18 0) (packN8 13 0 26 0 9 0 4 0))) (.nd (.nd (packN8 1 16 22 0 12 0 14 0) (packN8 31 0 27 0 25 0 3 0)) (.nd (packN8 11 20 24 0 30 0 17 0) (packN8 33 0 21 0 8 0 5 0)))), s0 := (.nd (.nd (.nd (packN8 1 35 15 0 11 0 12 0) (.nd (packN4 7 0 8 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 3 33 19 0 29 0 32 0) (packN8 25 0 21 0 2 0 31 0))) (.nd (.nd (packN8 10 27 18 0 6 0 34 0) (packN8 4 0 20 0 22 0 30 0)) (.nd (packN8 9 23 13 0 5 0 26 0) (packN8 24 0 17 0 14 0 28 0)))), v1 := (.nd (.nd (.nd (packN8 0 26 21 0 32 0 35 0) (packN8 1 0 17 0 22 0 7 0)) (.nd (packN8 18 10 2 0 4 0 27 0) (packN8 14 0 28 0 12 0 31 0))) (.nd (.nd (packN8 6 9 33 0 3 0 24 0) (packN8 13 0 29 0 23 0 19 0)) (.nd (packN8 30 11 5 0 16 0 8 0) (packN8 20 0 34 0 15 0 25 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 8 11 0 27 0 25 0) (packN8 10 0 7 0 14 0 22 0)) (.nd (packN8 18 23 2 0 34 0 32 0) (packN8 1 0 12 0 6 0 3 0))) (.nd (.nd (packN8 4 17 20 0 33 0 31 0) (packN8 19 0 16 0 5 0 21 0)) (.nd (packN8 9 24 29 0 35 0 26 0) (packN8 28 0 13 0 15 0 30 0)))), s1 := (.nd (.nd (.nd (packN8 6 3 22 0 7 0 27 0) (packN8 16 0 32 0 15 0 34 0)) (.nd (packN8 5 35 30 0 11 0 9 0) (packN8 18 0 23 0 20 0 1 0))) (.nd (.nd (packN8 13 2 29 0 10 0 26 0) (packN8 17 0 33 0 14 0 28 0)) (.nd (.nd (packN4 4 24 31 0) (.nd (.lf 0) (packN2 8 0))) (packN8 19 0 12 0 21 0 25 0)))), v2 := (.nd (.nd (.nd (packN8 0 30 10 0 19 0 8 0) (packN8 28 0 6 0 26 0 12 0)) (.nd (packN8 15 32 34 0 17 0 21 0) (packN8 23 0 1 0 35 0 25 0))) (.nd (.nd (packN8 3 33 22 0 16 0 9 0) (packN8 11 0 7 0 29 0 13 0)) (.nd (packN8 27 31 5 0 14 0 18 0) (packN8 20 0 2 0 4 0 24 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 34 9 0 24 0 31 0) (packN8 15 0 7 0 28 0 4 0)) (.nd (packN8 23 18 27 0 16 0 12 0) (packN8 20 0 17 0 11 0 32 0))) (.nd (.nd (packN8 22 33 10 0 25 0 30 0) (packN8 19 0 26 0 29 0 13 0)) (.nd (packN8 1 14 8 0 5 0 3 0) (packN8 21 0 6 0 2 0 35 0)))), s2 := (.nd (.nd (.nd (packN8 3 31 17 0 9 0 30 0) (packN8 10 0 19 0 13 0 11 0)) (.nd (packN8 8 5 12 0 22 0 29 0) (packN8 7 0 34 0 26 0 33 0))) (.nd (.nd (packN8 2 32 14 0 21 0 24 0) (packN8 6 0 18 0 25 0 35 0)) (.nd (packN8 15 4 16 0 23 0 28 0) (.nd (packN4 1 0 20 0) (.nd (packN2 27 0) (.lf 0)))))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_20_7_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_7 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_20 sfTw_20_7 sfItw_20_7 sfC_20_7_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_20_7 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 sfTw_20_7 (by decide))) := extend_tree_nz (by decide) sfHor_20 sfTw_20_7 sfTr_20_7_e sfTr_20_7_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_20_all (t : Fin 12) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_20) (twistFnT 12 (sfTwOf_20 t) (by decide))) := by
  have ht : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_20_0 m (by simpa using hm)
  · exact sfExt_20_1 m (by simpa using hm)
  · exact sfExt_20_2 m (by simpa using hm)
  · exact sfExt_20_3 m (by simpa using hm)
  · exact sfExt_20_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_20 sfTw_20_2 sfTw_20_5 (.nd (packN8 0 4 8 0 5 9 1 0) (packN8 6 10 2 0 11 3 7 0)) (.nd (packN8 0 4 8 0 5 9 1 0) (packN8 6 10 2 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_20_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_20 sfTw_20_1 sfTw_20_6 (.nd (packN8 0 4 8 0 5 9 1 0) (packN8 6 10 2 0 11 3 7 0)) (.nd (packN8 0 4 8 0 5 9 1 0) (packN8 6 10 2 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_20_1 m (by simpa using hm))
  · exact sfExt_20_7 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_20 sfTw_20_4 sfTw_20_8 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_20_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_20 sfTw_20_2 sfTw_20_9 (.nd (packN8 0 8 4 0 9 5 1 0) (packN8 6 2 10 0 3 11 7 0)) (.nd (packN8 0 8 4 0 9 5 1 0) (packN8 6 2 10 0 3 11 7 0)) rfl rfl rfl rfl (sfExt_20_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_20 sfTw_20_2 sfTw_20_10 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_20_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_20 sfTw_20_3 sfTw_20_11 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_20_3 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_27 : BTree Nat := (.nd (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0)) (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))) (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_3 : BTree Nat := (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_4 : BTree Nat := (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_5 : BTree Nat := (.nd (packN8 5 1 9 0 7 3 11 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_8 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_9 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_10 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_27_11 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_27 (t : Fin 12) : BTree Nat :=
  match t.val with
  | 0 => sfTw_27_0
  | 1 => sfTw_27_1
  | 2 => sfTw_27_2
  | 3 => sfTw_27_3
  | 4 => sfTw_27_4
  | 5 => sfTw_27_5
  | 6 => sfTw_27_6
  | 7 => sfTw_27_7
  | 8 => sfTw_27_8
  | 9 => sfTw_27_9
  | 10 => sfTw_27_10
  | _ => sfTw_27_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_27_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 29 12 0 22 6 31 0) (packN8 7 46 26 0 20 25 44 0)) (.nd (packN8 11 45 32 0 14 21 39 0) (packN8 1 38 30 0 19 40 5 0))) (.nd (.nd (packN8 8 33 24 0 18 9 43 0) (packN8 4 42 34 0 16 28 41 0)) (.nd (packN8 3 37 35 0 23 13 47 0) (packN8 10 2 27 0 15 36 17 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 18 13 0 1 46 17 0) (packN8 5 47 12 0 16 28 45 0)) (.nd (packN8 39 21 9 0 7 37 20 0) (packN8 40 38 8 0 10 36 22 0))) (.nd (.nd (packN8 6 33 31 0 41 29 44 0) (packN8 30 35 42 0 43 34 32 0)) (.nd (packN8 3 19 14 0 2 25 23 0) (packN8 4 26 11 0 15 27 24 0)))), s0 := (.nd (.nd (.nd (packN8 8 35 19 0 11 36 32 0) (packN8 1 0 16 0 24 41 40 0)) (.nd (packN8 6 30 14 0 22 38 34 0) (packN8 9 2 18 0 23 42 27 0))) (.nd (.nd (packN8 10 45 29 0 21 5 28 0) (packN8 17 46 13 0 25 37 33 0)) (.nd (packN8 7 26 15 0 3 39 31 0) (packN8 4 47 20 0 12 44 43 0)))), v1 := (.nd (.nd (.nd (packN8 0 35 45 0 21 29 37 0) (packN8 39 10 20 0 13 24 19 0)) (.nd (packN8 6 11 44 0 14 30 34 0) (packN8 15 38 4 0 5 16 43 0))) (.nd (.nd (packN8 3 23 36 0 17 26 25 0) (packN8 27 46 8 0 1 28 7 0)) (.nd (packN8 42 2 32 0 22 33 31 0) (packN8 18 41 40 0 9 12 47 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 19 46 0 21 23 44 0) (packN8 22 17 20 0 47 18 45 0)) (.nd (packN8 35 26 7 0 36 3 41 0) (packN8 2 38 11 0 10 37 42 0))) (.nd (.nd (packN8 13 43 9 0 15 39 25 0) (packN8 14 24 8 0 12 16 40 0)) (.nd (packN8 1 32 28 0 34 30 5 0) (packN8 29 4 33 0 6 31 27 0)))), s1 := (.nd (.nd (.nd (packN8 3 20 12 0 4 37 28 0) (packN8 40 44 8 0 0 32 16 0)) (.nd (packN8 10 31 21 0 46 39 30 0) (packN8 42 41 13 0 22 38 33 0))) (.nd (.nd (packN8 5 24 14 0 45 29 34 0) (packN8 9 25 17 0 1 36 26 0)) (.nd (packN8 6 23 7 0 2 47 15 0) (packN8 43 27 11 0 18 35 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 14 24 0 33 18 34 0) (packN8 17 11 15 0 28 41 44 0)) (.nd (packN8 16 38 39 0 29 42 43 0) (packN8 12 10 19 0 35 1 5 0))) (.nd (.nd (packN8 4 26 36 0 25 30 46 0) (packN8 20 7 23 0 31 37 8 0)) (.nd (packN8 13 47 3 0 32 45 40 0) (packN8 21 6 22 0 27 9 2 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 11 2 0 29 27 16 0) (packN8 1 17 5 0 6 28 12 0)) (.nd (packN8 31 24 40 0 38 42 33 0) (packN8 39 34 23 0 32 25 41 0))) (.nd (.nd (packN8 46 8 4 0 47 44 9 0) (packN8 30 45 7 0 3 43 10 0)) (.nd (packN8 19 14 22 0 36 26 15 0) (packN8 37 18 21 0 20 35 13 0)))), s2 := (.nd (.nd (.nd (packN8 4 28 13 0 5 44 36 0) (packN8 16 39 12 0 21 8 31 0)) (.nd (packN8 14 46 30 0 6 45 38 0) (packN8 18 47 34 0 26 43 42 0))) (.nd (.nd (packN8 9 25 20 0 0 37 29 0) (packN8 2 1 33 0 17 41 32 0)) (.nd (packN8 15 27 22 0 7 40 24 0) (packN8 10 3 19 0 23 11 35 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_0_e : TransverseLayerDecomp 4 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_0 sfItw_27_0 sfC_27_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 23 9 0 4 0 35 0) (packN8 30 0 34 0 13 0 8 0)) (.nd (packN8 15 12 18 0 19 0 2 0) (packN8 10 0 28 0 29 0 17 0))) (.nd (.nd (packN8 3 20 21 0 7 0 26 0) (packN8 6 0 31 0 25 0 5 0)) (.nd (packN8 27 24 22 0 16 0 11 0) (packN8 1 0 32 0 33 0 14 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 23 11 0 28 0 35 0) (packN8 8 0 33 0 34 0 22 0)) (.nd (packN8 26 20 18 0 6 0 25 0) (packN8 5 0 19 0 31 0 4 0))) (.nd (.nd (packN8 7 15 30 0 16 0 13 0) (packN8 29 0 17 0 12 0 14 0)) (.nd (packN8 1 24 10 0 27 0 3 0) (packN8 9 0 32 0 2 0 21 0)))), s0 := (.nd (.nd (.nd (.nd (packN4 3 35 13 0) (.nd (packN2 5 0) (.lf 0))) (packN8 7 0 12 0 24 0 32 0)) (.nd (packN8 11 31 22 0 1 0 2 0) (packN8 10 0 34 0 23 0 6 0))) (.nd (.nd (packN8 4 9 14 0 21 0 29 0) (packN8 17 0 18 0 25 0 33 0)) (.nd (packN8 15 26 16 0 8 0 30 0) (packN8 19 0 20 0 27 0 28 0)))), v1 := (.nd (.nd (.nd (packN8 0 30 7 0 19 0 28 0) (packN8 29 0 11 0 9 0 13 0)) (.nd (packN8 8 21 35 0 18 0 20 0) (packN8 14 0 27 0 2 0 25 0))) (.nd (.nd (packN8 4 33 31 0 15 0 16 0) (packN8 26 0 3 0 5 0 1 0)) (.nd (packN8 32 12 23 0 6 0 17 0) (packN8 22 0 24 0 10 0 34 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 3 25 0 2 0 23 0) (packN8 1 0 26 0 35 0 24 0)) (.nd (packN8 14 31 10 0 15 0 5 0) (packN8 11 0 7 0 6 0 32 0))) (.nd (.nd (packN8 29 33 27 0 12 0 30 0) (packN8 13 0 34 0 28 0 4 0)) (.nd (packN8 21 18 8 0 20 0 22 0) (packN8 16 0 19 0 9 0 17 0)))), s1 := (.nd (.nd (.nd (packN8 4 29 20 0 32 0 28 0) (.nd (packN4 8 0 17 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 10 30 6 0 7 0 14 0) (packN8 9 0 19 0 22 0 33 0))) (.nd (.nd (packN8 25 21 13 0 5 0 34 0) (packN8 2 0 12 0 1 0 26 0)) (.nd (packN8 27 23 15 0 3 0 24 0) (packN8 31 0 11 0 18 0 35 0)))), v2 := (.nd (.nd (.nd (packN8 0 29 35 0 4 0 30 0) (packN8 24 0 6 0 23 0 22 0)) (.nd (packN8 20 1 7 0 12 0 34 0) (packN8 25 0 14 0 31 0 21 0))) (.nd (.nd (packN8 8 5 11 0 16 0 26 0) (packN8 33 0 2 0 19 0 13 0)) (.nd (packN8 32 9 3 0 15 0 10 0) (packN8 28 0 18 0 27 0 17 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 3 9 0 1 0 4 0) (packN8 8 0 2 0 10 0 7 0)) (.nd (packN8 21 26 23 0 27 0 25 0) (packN8 20 0 28 0 22 0 24 0))) (.nd (.nd (packN8 34 5 31 0 35 0 6 0) (packN8 33 0 30 0 29 0 32 0)) (.nd (packN8 19 16 13 0 17 0 15 0) (packN8 18 0 12 0 11 0 14 0)))), s2 := (.nd (.nd (.nd (packN8 8 24 12 0 20 0 33 0) (packN8 16 0 32 0 15 0 4 0)) (.nd (packN8 14 10 30 0 22 0 34 0) (packN8 2 0 13 0 18 0 26 0))) (.nd (.nd (.nd (packN4 9 25 29 0) (.nd (.lf 0) (packN2 28 0))) (packN8 1 0 17 0 21 0 5 0)) (.nd (packN8 6 11 31 0 7 0 35 0) (packN8 3 0 19 0 23 0 27 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_0_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_0 sfItw_27_0 sfC_27_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_27_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_0 (by decide))) := extend_tree_zero (by decide) sfHor_27 sfTw_27_0 sfTr_27_0_e sfTr_27_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_27_1 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 20 21 0 18 7 17 0) (packN8 14 15 16 0 2 8 1 0)) (.nd (packN8 3 23 12 0 6 11 5 0) (packN8 22 19 13 0 10 4 9 0))), v0Inv := (.nd (.nd (packN8 0 10 22 0 23 16 9 0) (packN8 6 4 7 0 5 3 2 0)) (.nd (packN8 14 12 15 0 13 8 11 0) (packN8 1 19 21 0 20 17 18 0))), s0 := (.nd (.nd (packN8 3 13 4 0 0 23 16 0) (packN8 10 6 21 0 2 18 22 0)) (.nd (packN8 9 5 20 0 1 12 17 0) (packN8 14 7 8 0 11 15 19 0))), v1 := (.nd (.nd (packN8 0 10 2 0 15 19 17 0) (packN8 20 11 18 0 1 5 3 0)) (.nd (packN8 8 22 14 0 4 16 6 0) (packN8 12 23 21 0 13 9 7 0))), v1Inv := (.nd (.nd (packN8 0 21 1 0 5 2 3 0) (packN8 8 10 16 0 13 17 9 0)) (.nd (packN8 6 12 23 0 22 11 7 0) (packN8 14 20 18 0 15 19 4 0))), s1 := (.nd (.nd (packN8 8 5 20 0 1 12 15 0) (packN8 14 21 22 0 3 11 18 0)) (.nd (.nd (.nd (packN2 13 6) (.lf 0)) (packN4 9 17 2 0)) (packN8 7 16 23 0 10 19 4 0))), v2 := (.nd (.nd (packN8 0 18 22 0 6 20 2 0) (packN8 1 4 8 0 21 14 3 0)) (.nd (packN8 12 7 19 0 9 17 11 0) (packN8 10 16 5 0 13 23 15 0))), v2Inv := (.nd (.nd (packN8 0 19 10 0 18 20 1 0) (packN8 12 16 3 0 4 8 22 0)) (.nd (packN8 2 21 5 0 11 6 7 0) (packN8 14 9 13 0 17 23 15 0))), s2 := (.nd (.nd (packN8 12 20 5 0 16 17 1 0) (packN8 11 7 6 0 9 19 23 0)) (.nd (packN8 10 14 21 0 2 13 22 0) (packN8 15 8 3 0 4 0 18 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_1_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_1 sfItw_27_1 sfC_27_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 31 11 0 33 0 23 0) (packN8 5 0 26 0 18 0 7 0)) (.nd (packN8 4 16 25 0 13 0 15 0) (packN8 32 0 17 0 10 0 27 0))) (.nd (.nd (packN8 8 28 34 0 21 0 19 0) (packN8 9 0 14 0 6 0 30 0)) (.nd (packN8 1 12 29 0 22 0 3 0) (packN8 24 0 20 0 2 0 35 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 6 34 0 1 0 7 0) (packN8 2 0 23 0 35 0 33 0)) (.nd (packN8 15 17 12 0 14 0 20 0) (packN8 13 0 11 0 21 0 29 0))) (.nd (.nd (packN8 3 8 22 0 5 0 18 0) (packN8 4 0 9 0 10 0 19 0)) (.nd (packN8 27 31 25 0 16 0 30 0) (packN8 28 0 24 0 26 0 32 0)))), s0 := (.nd (.nd (.nd (packN8 8 24 12 0 4 0 33 0) (.nd (packN4 1 0 23 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 11 25 6 0 2 0 14 0) (packN8 10 0 18 0 17 0 27 0))) (.nd (.nd (packN8 5 21 20 0 32 0 29 0) (packN8 9 0 13 0 22 0 26 0)) (.nd (packN8 7 31 15 0 34 0 35 0) (packN8 30 0 19 0 3 0 28 0)))), v1 := (.nd (.nd (.nd (packN8 0 7 25 0 3 0 20 0) (packN8 22 0 15 0 12 0 17 0)) (.nd (packN8 16 23 14 0 9 0 28 0) (packN8 30 0 31 0 1 0 33 0))) (.nd (.nd (packN8 4 11 2 0 6 0 32 0) (packN8 34 0 27 0 24 0 29 0)) (.nd (packN8 19 35 18 0 21 0 5 0) (packN8 26 0 8 0 13 0 10 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 25 2 0 23 0 13 0) (packN8 1 0 24 0 12 0 26 0)) (.nd (packN8 17 5 19 0 31 0 7 0) (packN8 9 0 4 0 18 0 6 0))) (.nd (.nd (packN8 14 30 28 0 10 0 16 0) (packN8 27 0 11 0 15 0 29 0)) (.nd (packN8 8 35 3 0 33 0 21 0) (packN8 32 0 34 0 20 0 22 0)))), s1 := (.nd (.nd (.nd (packN8 4 28 19 0 20 0 1 0) (packN8 16 0 32 0 24 0 5 0)) (.nd (packN8 14 30 15 0 7 0 3 0) (packN8 9 0 34 0 18 0 26 0))) (.nd (.nd (packN8 13 10 29 0 21 0 2 0) (packN8 17 0 12 0 25 0 33 0)) (.nd (packN8 6 0 22 0 23 0 31 0) (packN8 11 0 35 0 27 0 8 0)))), v2 := (.nd (.nd (.nd (packN8 0 22 27 0 32 0 17 0) (packN8 5 0 33 0 31 0 12 0)) (.nd (packN8 11 1 28 0 26 0 16 0) (packN8 6 0 18 0 7 0 23 0))) (.nd (.nd (packN8 3 10 24 0 35 0 13 0) (packN8 2 0 30 0 19 0 15 0)) (.nd (packN8 8 9 25 0 34 0 20 0) (packN8 29 0 21 0 4 0 14 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 8 26 0 3 0 17 0) (packN8 15 0 27 0 28 0 18 0)) (.nd (packN8 5 11 22 0 33 0 10 0) (packN8 6 0 32 0 31 0 21 0))) (.nd (.nd (packN8 34 20 24 0 35 0 19 0) (packN8 4 0 23 0 25 0 7 0)) (.nd (packN8 1 9 13 0 2 0 16 0) (packN8 14 0 30 0 29 0 12 0)))), s2 := (.nd (.nd (.nd (packN8 3 35 20 0 5 0 28 0) (packN8 27 0 12 0 15 0 25 0)) (.nd (packN8 6 31 21 0 1 0 34 0) (packN8 29 0 10 0 22 0 18 0))) (.nd (.nd (.nd (packN4 9 30 13 0) (.nd (.lf 0) (packN2 33 0))) (packN8 2 0 17 0 16 0 32 0)) (.nd (packN8 11 26 7 0 8 0 24 0) (packN8 4 0 14 0 23 0 19 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_1_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_1 sfItw_27_1 sfC_27_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_27_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_1 (by decide))) := extend_tree_nz (by decide) sfHor_27 sfTw_27_1 sfTr_27_1_e sfTr_27_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_27_2 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 19 14 0 21 10 20 0) (packN8 8 3 12 0 15 5 13 0)) (.nd (packN8 4 7 2 0 18 1 17 0) (packN8 11 6 16 0 23 9 22 0))), v0Inv := (.nd (.nd (packN8 0 11 2 0 1 12 10 0) (packN8 9 5 20 0 19 15 8 0)) (.nd (packN8 21 13 23 0 22 4 14 0) (packN8 18 16 3 0 17 7 6 0))), s0 := (.nd (.nd (packN8 4 20 11 0 8 17 16 0) (packN8 12 15 1 0 10 19 2 0)) (.nd (.nd (.nd (packN2 5 13) (.lf 0)) (packN4 9 18 22 0)) (packN8 6 7 21 0 3 14 23 0))), v1 := (.nd (.nd (packN8 0 16 8 0 5 4 15 0) (packN8 11 9 23 0 14 10 21 0)) (.nd (packN8 3 6 20 0 17 7 12 0) (packN8 2 1 19 0 18 22 13 0))), v1Inv := (.nd (.nd (packN8 0 16 8 0 20 9 13 0) (packN8 3 7 22 0 17 23 6 0)) (.nd (packN8 19 5 18 0 4 14 15 0) (packN8 1 11 2 0 21 10 12 0))), s1 := (.nd (.nd (packN8 3 6 20 0 7 23 21 0) (packN8 5 8 22 0 9 0 18 0)) (.nd (packN8 4 14 1 0 17 13 16 0) (packN8 11 15 2 0 10 19 12 0))), v2 := (.nd (.nd (packN8 0 14 11 0 3 2 9 0) (packN8 5 18 17 0 1 20 16 0)) (.nd (packN8 8 22 7 0 13 10 19 0) (packN8 15 6 21 0 23 12 4 0))), v2Inv := (.nd (.nd (packN8 0 14 1 0 15 22 23 0) (packN8 20 18 21 0 19 17 16 0)) (.nd (packN8 6 10 12 0 2 11 5 0) (packN8 4 13 8 0 9 7 3 0))), s2 := (.nd (.nd (.nd (packN4 8 4 5 0) (.nd (packN2 14 12) (.lf 0))) (packN8 10 6 20 0 2 18 22 0)) (.nd (packN8 23 21 19 0 15 9 1 0) (packN8 13 16 7 0 17 11 3 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_2_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_2 sfItw_27_2 sfC_27_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 4 34 0 28 0 21 0) (packN8 31 0 17 0 11 0 25 0)) (.nd (packN8 15 5 8 0 10 0 16 0) (packN8 24 0 22 0 35 0 29 0))) (.nd (.nd (packN8 3 1 30 0 6 0 12 0) (packN8 27 0 14 0 23 0 33 0)) (.nd (packN8 19 9 20 0 2 0 13 0) (packN8 32 0 18 0 26 0 7 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 7 26 0 18 0 6 0) (packN8 32 0 19 0 25 0 8 0)) (.nd (packN8 11 16 23 0 10 0 15 0) (packN8 9 0 22 0 21 0 17 0))) (.nd (.nd (packN8 33 29 20 0 35 0 28 0) (packN8 34 0 24 0 27 0 30 0)) (.nd (packN8 1 14 3 0 12 0 5 0) (packN8 31 0 13 0 2 0 4 0)))), s0 := (.nd (.nd (.nd (packN8 3 28 13 0 20 0 32 0) (packN8 1 0 17 0 16 0 6 0)) (.nd (packN8 11 30 21 0 2 0 34 0) (packN8 10 0 18 0 22 0 8 0))) (.nd (.nd (.nd (packN4 5 29 14 0) (.nd (.lf 0) (packN2 33 0))) (packN8 9 0 12 0 25 0 7 0)) (.nd (packN8 15 26 31 0 23 0 24 0) (packN8 4 0 35 0 19 0 27 0)))), v1 := (.nd (.nd (.nd (packN8 0 14 25 0 19 0 17 0) (packN8 33 0 1 0 5 0 35 0)) (.nd (packN8 26 20 22 0 11 0 9 0) (packN8 28 0 32 0 6 0 15 0))) (.nd (.nd (packN8 4 23 34 0 7 0 21 0) (packN8 24 0 10 0 2 0 27 0)) (.nd (packN8 30 12 13 0 8 0 31 0) (packN8 16 0 29 0 3 0 18 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 22 7 0 11 0 5 0) (packN8 1 0 34 0 35 0 6 0)) (.nd (packN8 13 17 31 0 21 0 2 0) (packN8 14 0 18 0 32 0 3 0))) (.nd (.nd (packN8 20 4 24 0 26 0 16 0) (packN8 12 0 25 0 19 0 23 0)) (.nd (packN8 15 28 8 0 10 0 29 0) (packN8 9 0 33 0 30 0 27 0)))), s1 := (.nd (.nd (.nd (packN8 4 29 19 0 5 0 28 0) (.nd (packN4 26 0 12 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 6 22 14 0 32 0 30 0) (packN8 3 0 13 0 23 0 33 0))) (.nd (.nd (packN8 10 24 21 0 31 0 34 0) (packN8 2 0 9 0 1 0 17 0)) (.nd (packN8 25 27 7 0 8 0 15 0) (packN8 11 0 20 0 18 0 35 0)))), v2 := (.nd (.nd (.nd (packN8 0 25 21 0 9 0 23 0) (packN8 20 0 7 0 27 0 2 0)) (.nd (packN8 4 31 11 0 18 0 12 0) (packN8 35 0 22 0 17 0 26 0))) (.nd (.nd (packN8 8 28 33 0 6 0 15 0) (packN8 32 0 10 0 5 0 14 0)) (.nd (packN8 16 34 3 0 30 0 24 0) (packN8 1 0 19 0 13 0 29 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 5 3 0 1 0 27 0) (packN8 2 0 4 0 26 0 33 0)) (.nd (packN8 28 35 10 0 21 0 30 0) (packN8 9 0 22 0 29 0 11 0))) (.nd (.nd (packN8 7 17 14 0 8 0 32 0) (packN8 13 0 16 0 15 0 31 0)) (.nd (packN8 19 6 23 0 18 0 12 0) (packN8 20 0 24 0 25 0 34 0)))), s2 := (.nd (.nd (.nd (packN8 8 35 20 0 4 0 2 0) (packN8 16 0 32 0 24 0 31 0)) (.nd (packN8 14 0 30 0 22 0 29 0) (packN8 18 0 19 0 26 0 27 0))) (.nd (.nd (packN8 9 11 13 0 6 0 28 0) (packN8 17 0 33 0 21 0 25 0)) (.nd (packN8 7 1 23 0 3 0 5 0) (packN8 10 0 15 0 12 0 34 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_2_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_2 sfItw_27_2 sfC_27_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_27_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_2 (by decide))) := extend_tree_nz (by decide) sfHor_27 sfTw_27_2 sfTr_27_2_e sfTr_27_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_27_3 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 6 10 0 8 23 4 0) (packN8 5 7 1 0 11 18 12 0)) (.nd (packN8 9 3 22 0 20 14 16 0) (packN8 17 19 13 0 2 21 15 0))), v0Inv := (.nd (.nd (packN8 0 13 4 0 12 5 14 0) (packN8 7 22 8 0 16 9 21 0)) (.nd (packN8 10 3 1 0 2 23 11 0) (packN8 17 19 6 0 18 20 15 0))), s0 := (.nd (.nd (packN8 9 12 20 0 16 11 15 0) (packN8 10 21 22 0 3 1 18 0)) (.nd (packN8 13 8 5 0 17 0 4 0) (packN8 7 23 2 0 19 14 6 0))), v1 := (.nd (.nd (packN8 0 2 9 0 4 22 16 0) (packN8 11 15 10 0 5 21 17 0)) (.nd (packN8 3 23 6 0 8 13 20 0) (packN8 7 18 19 0 1 12 14 0))), v1Inv := (.nd (.nd (packN8 0 12 5 0 4 13 23 0) (packN8 16 19 10 0 9 20 15 0)) (.nd (packN8 7 14 8 0 6 22 21 0) (packN8 1 11 2 0 3 17 18 0))), s1 := (.nd (.nd (.nd (packN4 3 20 5 0) (.nd (packN2 8 17) (.lf 0))) (packN8 23 22 19 0 10 13 2 0)) (.nd (packN8 9 14 6 0 1 12 21 0) (packN8 11 16 7 0 4 15 18 0))), v2 := (.nd (.nd (packN8 0 19 21 0 7 20 2 0) (packN8 1 3 18 0 13 11 14 0)) (.nd (packN8 4 15 9 0 16 23 5 0) (packN8 10 12 6 0 17 8 22 0))), v2Inv := (.nd (.nd (packN8 0 5 23 0 1 20 19 0) (packN8 12 10 3 0 11 15 14 0)) (.nd (packN8 2 7 9 0 13 8 6 0) (packN8 18 16 22 0 4 21 17 0))), s2 := (.nd (.nd (.nd (.nd (packN2 4 13) (.lf 0)) (packN4 1 23 20 0)) (packN8 5 6 7 0 2 19 22 0)) (.nd (packN8 10 21 18 0 14 9 17 0) (packN8 12 15 8 0 16 11 3 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_3_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_3 sfItw_27_3 sfC_27_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_3_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 2 32 0 21 0 15 0) (packN8 35 0 25 0 26 0 17 0)) (.nd (packN8 11 1 31 0 22 0 16 0) (packN8 6 0 7 0 33 0 8 0))) (.nd (.nd (packN8 3 10 28 0 13 0 12 0) (packN8 27 0 4 0 30 0 29 0)) (.nd (packN8 23 9 34 0 14 0 20 0) (packN8 18 0 19 0 24 0 5 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 16 26 0 30 0 15 0) (packN8 21 0 27 0 25 0 17 0)) (.nd (packN8 32 19 7 0 33 0 12 0) (packN8 6 0 10 0 11 0 13 0))) (.nd (.nd (packN8 34 14 28 0 35 0 20 0) (packN8 31 0 8 0 9 0 29 0)) (.nd (packN8 1 4 23 0 2 0 5 0) (packN8 22 0 3 0 24 0 18 0)))), s0 := (.nd (.nd (.nd (packN8 3 28 20 0 5 0 32 0) (packN8 7 0 17 0 16 0 31 0)) (.nd (packN8 10 25 21 0 1 0 30 0) (packN8 18 0 14 0 26 0 33 0))) (.nd (.nd (.nd (packN4 9 24 29 0) (.nd (.lf 0) (packN2 4 0))) (packN8 2 0 13 0 22 0 8 0)) (.nd (packN8 11 27 15 0 23 0 6 0) (packN8 19 0 35 0 12 0 34 0)))), v1 := (.nd (.nd (.nd (packN8 0 6 14 0 17 0 8 0) (packN8 25 0 30 0 31 0 2 0)) (.nd (packN8 24 21 15 0 16 0 32 0) (packN8 26 0 1 0 22 0 7 0))) (.nd (.nd (packN8 12 9 23 0 13 0 20 0) (packN8 29 0 34 0 10 0 11 0)) (.nd (packN8 28 33 27 0 19 0 35 0) (packN8 5 0 4 0 18 0 3 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 26 10 0 24 0 2 0) (packN8 23 0 25 0 1 0 3 0)) (.nd (packN8 28 21 15 0 13 0 6 0) (packN8 32 0 14 0 16 0 20 0))) (.nd (.nd (packN8 22 35 8 0 33 0 4 0) (packN8 7 0 34 0 9 0 5 0)) (.nd (packN8 31 27 11 0 29 0 19 0) (packN8 30 0 17 0 18 0 12 0)))), s1 := (.nd (.nd (.nd (packN8 12 35 19 0 20 0 28 0) (packN8 8 0 32 0 24 0 25 0)) (.nd (packN8 11 1 14 0 22 0 5 0) (packN8 9 0 18 0 23 0 34 0))) (.nd (.nd (packN8 4 0 13 0 21 0 29 0) (packN8 17 0 33 0 16 0 26 0)) (.nd (packN8 6 2 31 0 7 0 30 0) (packN8 3 0 15 0 27 0 10 0)))), v2 := (.nd (.nd (.nd (packN8 0 29 34 0 14 0 18 0) (packN8 7 0 27 0 20 0 1 0)) (.nd (packN8 16 11 35 0 21 0 9 0) (packN8 6 0 3 0 19 0 25 0))) (.nd (.nd (packN8 4 32 26 0 17 0 30 0) (packN8 10 0 24 0 23 0 13 0)) (.nd (packN8 28 8 31 0 12 0 5 0) (packN8 2 0 15 0 22 0 33 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 33 2 0 35 0 21 0) (packN8 1 0 12 0 11 0 3 0)) (.nd (packN8 7 16 24 0 5 0 17 0) (packN8 6 0 15 0 8 0 25 0))) (.nd (.nd (packN8 28 31 9 0 26 0 30 0) (packN8 27 0 10 0 29 0 32 0)) (.nd (packN8 22 18 14 0 34 0 20 0) (packN8 4 0 13 0 23 0 19 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 4 11 28 0) (.nd (.lf 0) (packN2 3 0))) (packN8 16 0 23 0 20 0 7 0)) (.nd (packN8 14 26 30 0 6 0 35 0) (packN8 2 0 34 0 17 0 9 0))) (.nd (.nd (packN8 13 29 21 0 5 0 33 0) (packN8 1 0 12 0 25 0 32 0)) (.nd (packN8 15 31 22 0 8 0 24 0) (packN8 10 0 19 0 18 0 27 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_3_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_3 sfItw_27_3 sfC_27_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_27_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_3 (by decide))) := extend_tree_nz (by decide) sfHor_27 sfTw_27_3 sfTr_27_3_e sfTr_27_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_27_4 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 1 0 12 11 21 0) (packN8 8 7 22 0 13 6 14 0)) (.nd (packN8 4 15 10 0 16 2 17 0) (packN8 20 19 18 0 5 9 23 0))), v0Inv := (.nd (.nd (packN8 0 5 2 0 1 3 4 0) (packN8 21 11 9 0 22 10 14 0)) (.nd (packN8 8 13 23 0 7 12 6 0) (packN8 16 19 20 0 18 15 17 0))), s0 := (.nd (.nd (packN8 4 13 20 0 8 12 16 0) (packN8 6 21 22 0 9 18 23 0)) (.nd (.nd (.nd (packN2 10 14) (.lf 0)) (packN4 1 17 5 0)) (packN8 15 11 2 0 19 3 7 0))), v1 := (.nd (.nd (packN8 0 11 22 0 9 12 18 0) (packN8 5 19 14 0 1 16 7 0)) (.nd (packN8 8 23 2 0 21 4 10 0) (packN8 17 15 6 0 13 20 3 0))), v1Inv := (.nd (.nd (packN8 0 22 1 0 21 23 20 0) (packN8 9 12 13 0 11 8 10 0)) (.nd (packN8 6 3 4 0 2 5 7 0) (packN8 15 18 16 0 14 17 19 0))), s1 := (.nd (.nd (packN8 8 20 5 0 16 0 4 0) (packN8 14 10 7 0 18 2 6 0)) (.nd (packN8 13 9 21 0 17 1 22 0) (packN8 11 15 23 0 3 19 12 0))), v2 := (.nd (.nd (packN8 0 18 4 0 2 17 16 0) (packN8 6 23 11 0 9 21 22 0)) (.nd (packN8 3 15 7 0 5 13 19 0) (packN8 10 20 8 0 1 12 14 0))), v2Inv := (.nd (.nd (packN8 0 12 11 0 8 19 23 0) (packN8 4 16 3 0 2 14 15 0)) (.nd (packN8 7 20 6 0 5 22 21 0) (packN8 1 13 10 0 9 18 17 0))), s2 := (.nd (.nd (.nd (packN4 3 19 16 0) (.nd (packN2 7 17) (.lf 0))) (packN8 5 15 2 0 10 14 18 0)) (.nd (packN8 4 13 1 0 9 12 21 0) (packN8 6 22 8 0 11 20 23 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_4_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_4 sfItw_27_4 sfC_27_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 28 34 0 33 0 31 0) (packN8 2 0 4 0 1 0 14 0)) (.nd (packN8 7 20 13 0 17 0 15 0) (packN8 26 0 27 0 29 0 11 0))) (.nd (.nd (packN8 3 32 22 0 21 0 19 0) (packN8 6 0 24 0 9 0 23 0)) (.nd (packN8 10 12 16 0 5 0 18 0) (packN8 30 0 35 0 25 0 8 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 33 19 0 31 0 21 0) (packN8 20 0 34 0 35 0 32 0)) (.nd (packN8 4 16 27 0 3 0 6 0) (packN8 5 0 17 0 28 0 7 0))) (.nd (.nd (packN8 12 8 10 0 13 0 15 0) (packN8 11 0 9 0 18 0 14 0)) (.nd (packN8 1 23 25 0 30 0 22 0) (packN8 2 0 29 0 26 0 24 0)))), s0 := (.nd (.nd (.nd (packN8 3 20 4 0 28 0 27 0) (.nd (packN4 24 0 12 0) (.nd (.lf 0) (packN2 32 0)))) (.nd (packN8 6 22 14 0 2 0 30 0) (packN8 26 0 13 0 23 0 33 0))) (.nd (.nd (packN8 9 21 5 0 29 0 34 0) (packN8 1 0 17 0 16 0 25 0)) (.nd (packN8 7 31 15 0 8 0 35 0) (packN8 10 0 11 0 18 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 22 10 0 35 0 25 0) (packN8 34 0 3 0 19 0 21 0)) (.nd (packN8 5 6 27 0 20 0 24 0) (packN8 29 0 31 0 4 0 17 0))) (.nd (.nd (packN8 8 18 30 0 23 0 33 0) (packN8 26 0 11 0 7 0 13 0)) (.nd (packN8 2 9 15 0 16 0 12 0) (packN8 32 0 28 0 1 0 14 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 7 11 0 1 0 26 0) (packN8 14 0 10 0 27 0 23 0)) (.nd (packN8 3 4 33 0 16 0 5 0) (packN8 34 0 32 0 31 0 17 0))) (.nd (.nd (packN8 15 25 30 0 35 0 24 0) (packN8 2 0 28 0 29 0 6 0)) (.nd (packN8 20 8 12 0 21 0 18 0) (packN8 13 0 9 0 19 0 22 0)))), s1 := (.nd (.nd (.nd (packN8 8 35 19 0 5 0 12 0) (packN8 1 0 16 0 21 0 25 0)) (.nd (packN8 34 26 6 0 30 0 29 0) (packN8 9 0 18 0 22 0 27 0))) (.nd (.nd (.nd (packN4 10 24 14 0) (.nd (.lf 0) (packN2 33 0))) (packN8 2 0 13 0 17 0 32 0)) (.nd (packN8 11 23 7 0 31 0 15 0) (packN8 4 0 20 0 3 0 28 0)))), v2 := (.nd (.nd (.nd (packN8 0 16 31 0 13 0 3 0) (packN8 17 0 2 0 21 0 19 0)) (.nd (packN8 8 24 7 0 5 0 10 0) (packN8 33 0 26 0 30 0 15 0))) (.nd (.nd (packN8 4 28 27 0 25 0 6 0) (packN8 29 0 14 0 18 0 23 0)) (.nd (packN8 20 32 11 0 9 0 22 0) (packN8 1 0 35 0 34 0 12 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 35 32 0 2 0 34 0) (packN8 1 0 3 0 31 0 33 0)) (.nd (packN8 20 15 13 0 26 0 22 0) (packN8 25 0 27 0 21 0 14 0))) (.nd (.nd (packN8 7 6 4 0 11 0 9 0) (packN8 10 0 12 0 8 0 5 0)) (.nd (packN8 24 23 28 0 19 0 17 0) (packN8 18 0 29 0 30 0 16 0)))), s2 := (.nd (.nd (.nd (packN8 4 0 28 0 20 0 32 0) (packN8 8 0 17 0 16 0 24 0)) (.nd (packN8 14 31 30 0 22 0 35 0) (packN8 10 0 19 0 26 0 34 0))) (.nd (.nd (packN8 13 1 29 0 21 0 5 0) (packN8 9 0 18 0 25 0 33 0)) (.nd (packN8 6 3 23 0 2 0 7 0) (packN8 11 0 15 0 12 0 27 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_4_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_4 sfItw_27_4 sfC_27_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_27_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_4 (by decide))) := extend_tree_nz (by decide) sfHor_27 sfTw_27_4 sfTr_27_4_e sfTr_27_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_27_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_6_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 14 19 0 16 21 4 0) (packN8 7 11 13 0 12 6 5 0)) (.nd (packN8 3 2 22 0 20 18 8 0) (packN8 10 17 1 0 15 9 23 0))), v0Inv := (.nd (.nd (packN8 0 4 13 0 12 5 6 0) (packN8 17 21 3 0 22 9 16 0)) (.nd (packN8 11 19 23 0 14 20 10 0) (packN8 1 8 18 0 2 15 7 0))), s0 := (.nd (.nd (packN8 3 20 5 0 8 12 15 0) (packN8 11 6 16 0 9 13 2 0)) (.nd (.nd (.nd (packN2 4 21) (.lf 0)) (packN4 23 18 1 0)) (packN8 7 22 17 0 10 14 19 0))), v1 := (.nd (.nd (packN8 0 23 1 0 15 22 17 0) (packN8 14 7 16 0 21 6 2 0)) (.nd (packN8 8 11 19 0 3 10 5 0) (packN8 18 4 13 0 9 12 20 0))), v1Inv := (.nd (.nd (packN8 0 10 1 0 19 15 23 0) (packN8 14 3 21 0 22 20 2 0)) (.nd (packN8 8 12 7 0 13 6 11 0) (packN8 5 9 17 0 18 16 4 0))), s1 := (.nd (.nd (.nd (packN4 8 13 14 0) (.nd (packN2 22 23) (.lf 0))) (packN8 20 15 6 0 12 10 18 0)) (.nd (packN8 19 5 1 0 2 9 17 0) (packN8 21 16 7 0 4 11 3 0))), v2 := (.nd (.nd (packN8 0 3 23 0 21 17 1 0) (packN8 16 8 9 0 7 22 2 0)) (.nd (packN8 4 11 15 0 13 14 10 0) (packN8 12 20 5 0 19 18 6 0))), v2Inv := (.nd (.nd (packN8 0 2 18 0 1 19 3 0) (packN8 14 23 13 0 15 22 21 0)) (.nd (packN8 12 20 10 0 11 4 5 0) (packN8 16 7 17 0 6 8 9 0))), s2 := (.nd (.nd (packN8 4 12 20 0 16 17 21 0) (packN8 6 0 2 0 3 18 22 0)) (.nd (packN8 10 14 5 0 1 13 7 0) (packN8 11 23 8 0 19 15 9 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_6_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_6 sfItw_27_6 sfC_27_6_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_27_6_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 28 32 0 13 0 11 0) (packN8 26 0 31 0 21 0 5 0)) (.nd (packN8 33 20 27 0 14 0 4 0) (packN8 34 0 15 0 6 0 1 0))) (.nd (.nd (packN8 3 16 24 0 22 0 7 0) (packN8 30 0 19 0 18 0 9 0)) (.nd (packN8 29 12 35 0 17 0 8 0) (packN8 25 0 23 0 2 0 10 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 16 33 0 27 0 17 0) (packN8 26 0 34 0 35 0 32 0)) (.nd (packN8 15 6 13 0 31 0 4 0) (packN8 14 0 9 0 10 0 5 0))) (.nd (.nd (packN8 30 2 11 0 29 0 7 0) (packN8 28 0 12 0 8 0 3 0)) (.nd (packN8 1 19 21 0 24 0 18 0) (packN8 25 0 23 0 22 0 20 0)))), s0 := (.nd (.nd (.nd (packN8 3 24 20 0 5 0 27 0) (.nd (packN4 8 0 12 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 32 25 6 0 28 0 30 0) (packN8 2 0 14 0 17 0 34 0))) (.nd (.nd (packN8 10 29 21 0 1 0 13 0) (packN8 9 0 18 0 22 0 26 0)) (.nd (packN8 33 31 15 0 7 0 35 0) (packN8 4 0 11 0 23 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 19 28 0 11 0 31 0) (packN8 16 0 6 0 14 0 5 0)) (.nd (packN8 21 18 33 0 20 0 4 0) (packN8 17 0 15 0 35 0 10 0))) (.nd (.nd (packN8 9 22 25 0 8 0 34 0) (packN8 13 0 3 0 26 0 2 0)) (.nd (packN8 12 30 24 0 23 0 1 0) (packN8 29 0 27 0 32 0 7 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 15 4 0 9 0 19 0) (packN8 26 0 10 0 3 0 16 0)) (.nd (packN8 29 25 34 0 30 0 13 0) (packN8 20 0 33 0 12 0 35 0))) (.nd (.nd (packN8 27 18 6 0 1 0 17 0) (packN8 28 0 2 0 5 0 7 0)) (.nd (packN8 21 14 32 0 8 0 23 0) (packN8 31 0 11 0 22 0 24 0)))), s1 := (.nd (.nd (.nd (packN8 9 28 13 0 20 0 6 0) (packN8 1 0 23 0 16 0 25 0)) (.nd (packN8 10 4 30 0 7 0 35 0) (.nd (packN4 3 0 18 0) (.nd (packN2 26 0) (.lf 0))))) (.nd (.nd (packN8 5 24 29 0 21 0 33 0) (packN8 2 0 12 0 17 0 11 0)) (.nd (packN8 15 32 22 0 8 0 31 0) (packN8 19 0 14 0 27 0 34 0)))), v2 := (.nd (.nd (.nd (packN8 0 22 14 0 20 0 13 0) (packN8 23 0 24 0 7 0 27 0)) (.nd (packN8 16 26 15 0 29 0 33 0) (packN8 5 0 31 0 11 0 6 0))) (.nd (.nd (packN8 4 34 18 0 32 0 21 0) (packN8 35 0 28 0 3 0 9 0)) (.nd (packN8 19 8 12 0 25 0 30 0) (packN8 17 0 1 0 2 0 10 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 9 2 0 35 0 20 0) (packN8 1 0 8 0 19 0 21 0)) (.nd (packN8 15 33 17 0 31 0 34 0) (packN8 30 0 32 0 16 0 27 0))) (.nd (.nd (packN8 23 26 7 0 29 0 11 0) (packN8 6 0 25 0 24 0 10 0)) (.nd (packN8 13 5 3 0 14 0 28 0) (packN8 12 0 4 0 18 0 22 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 4 29 19 0) (.nd (.lf 0) (packN2 28 0))) (packN8 16 0 32 0 24 0 31 0)) (.nd (packN8 14 26 15 0 22 0 8 0) (packN8 10 0 34 0 18 0 27 0))) (.nd (.nd (packN8 13 30 20 0 6 0 7 0) (packN8 17 0 33 0 21 0 25 0)) (.nd (packN8 11 5 23 0 2 0 9 0) (packN8 3 0 35 0 12 0 1 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_27_6_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_27 sfTw_27_6 sfItw_27_6 sfC_27_6_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_27_6 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 sfTw_27_6 (by decide))) := extend_tree_nz (by decide) sfHor_27 sfTw_27_6 sfTr_27_6_e sfTr_27_6_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_27_all (t : Fin 12) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_27) (twistFnT 12 (sfTwOf_27 t) (by decide))) := by
  have ht : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_27_0 m (by simpa using hm)
  · exact sfExt_27_1 m (by simpa using hm)
  · exact sfExt_27_2 m (by simpa using hm)
  · exact sfExt_27_3 m (by simpa using hm)
  · exact sfExt_27_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_27 sfTw_27_1 sfTw_27_5 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) rfl rfl rfl rfl (sfExt_27_1 m (by simpa using hm))
  · exact sfExt_27_6 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_27 sfTw_27_1 sfTw_27_7 (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 7 3 11 0 9 5 1 0)) (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 7 3 11 0 9 5 1 0)) rfl rfl rfl rfl (sfExt_27_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_27 sfTw_27_4 sfTw_27_8 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) rfl rfl rfl rfl (sfExt_27_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_27 sfTw_27_3 sfTw_27_9 (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 7 3 11 0 9 5 1 0)) (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 7 3 11 0 9 5 1 0)) rfl rfl rfl rfl (sfExt_27_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_27 sfTw_27_2 sfTw_27_10 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) rfl rfl rfl rfl (sfExt_27_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_27 sfTw_27_1 sfTw_27_11 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_27_1 m (by simpa using hm))

end AlspachSixReg
