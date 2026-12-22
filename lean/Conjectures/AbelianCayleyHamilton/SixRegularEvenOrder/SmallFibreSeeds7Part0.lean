import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreHelper

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_3 : BTree Nat := (.nd (.nd (packN8 1 5 3 7 0 4 2 6) (packN8 3 7 1 5 2 6 0 4)) (.nd (packN8 2 6 0 4 3 7 1 5) (packN8 4 0 6 2 5 1 7 3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_3_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_3_1 : BTree Nat := (packN8 1 5 3 7 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_3_2 : BTree Nat := (packN8 2 6 0 4 3 7 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_3_3 : BTree Nat := (packN8 3 7 1 5 2 6 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_3_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_3_5 : BTree Nat := (packN8 5 1 7 3 4 0 6 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_3_6 : BTree Nat := (packN8 6 2 4 0 7 3 5 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_3_7 : BTree Nat := (packN8 7 3 5 1 6 2 4 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_3 (t : Fin 8) : BTree Nat :=
  match t.val with
  | 0 => sfTw_3_0
  | 1 => sfTw_3_1
  | 2 => sfTw_3_2
  | 3 => sfTw_3_3
  | 4 => sfTw_3_4
  | 5 => sfTw_3_5
  | 6 => sfTw_3_6
  | _ => sfTw_3_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_3_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_3_0_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 30 5 23 9 8 19 18) (packN8 2 4 15 16 21 14 31 25)) (.nd (packN8 3 6 7 20 13 10 27 26) (packN8 1 12 11 17 29 22 28 24))), v0Inv := (.nd (.nd (packN8 0 26 20 31 18 25 19 15) (packN8 2 28 21 29 17 23 22 16)) (.nd (packN8 3 27 4 30 8 6 5 7) (packN8 1 12 11 13 9 24 10 14))), s0 := (.nd (.nd (packN8 3 17 10 0 12 16 8 30) (packN8 1 26 14 25 4 23 22 6)) (.nd (packN8 9 18 13 24 7 29 21 5) (packN8 2 27 19 31 15 20 11 28))), v1 := (.nd (.nd (packN8 0 1 31 17 27 28 12 10) (packN8 26 7 15 16 29 22 6 9)) (.nd (packN8 2 3 23 19 25 20 14 11) (packN8 24 4 13 18 30 21 5 8))), v1Inv := (.nd (.nd (packN8 0 26 31 3 19 21 12 20) (packN8 1 27 28 2 14 22 13 7)) (.nd (packN8 16 24 30 5 15 23 11 6) (packN8 17 25 29 4 18 9 10 8))), s1 := (.nd (.nd (packN8 2 18 0 27 28 22 14 20) (packN8 26 10 11 24 5 21 6 31)) (.nd (packN8 3 19 8 29 1 17 12 30) (packN8 7 16 9 25 4 15 13 23))), v2 := (.nd (.nd (packN8 0 3 7 21 9 22 24 14) (packN8 25 26 29 12 2 19 8 5)) (.nd (packN8 1 27 31 20 10 18 16 13) (packN8 17 30 28 15 6 23 11 4))), v2Inv := (.nd (.nd (packN8 0 13 14 12 31 25 26 11) (packN8 6 21 5 18 7 20 28 19)) (.nd (packN8 1 3 4 2 30 24 29 10) (packN8 16 22 15 17 8 23 27 9))), s2 := (.nd (.nd (packN8 1 8 11 16 0 12 15 24) (packN8 6 19 2 30 7 18 13 22)) (.nd (packN8 25 9 10 17 4 20 5 28) (packN8 27 23 3 26 31 21 14 29))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_3_0_e : TransverseLayerDecomp 4 8 (by decide) (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_3 sfTw_3_0 sfItw_3_0 sfC_3_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_3_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 20 3 0 19 13 12 0) (packN8 10 21 6 0 17 8 14 0)) (.nd (packN8 2 23 7 0 18 9 15 0) (packN8 11 5 4 0 1 16 22 0))), v0Inv := (.nd (.nd (packN8 0 23 22 0 11 16 12 0) (packN8 1 5 2 0 10 15 14 0)) (.nd (packN8 7 6 21 0 19 18 20 0) (packN8 8 4 3 0 9 17 13 0))), s0 := (.nd (.nd (packN8 2 0 16 0 12 23 15 0) (packN8 10 17 11 0 4 20 22 0)) (.nd (packN8 3 1 8 0 13 5 9 0) (packN8 7 18 19 0 6 21 14 0))), v1 := (.nd (.nd (packN8 0 9 22 0 2 4 21 0) (packN8 5 15 16 0 19 12 14 0)) (.nd (packN8 1 11 18 0 3 20 13 0) (packN8 6 7 17 0 23 8 10 0))), v1Inv := (.nd (.nd (packN8 0 10 23 0 20 21 22 0) (packN8 4 9 15 0 3 8 14 0)) (.nd (packN8 1 11 16 0 2 12 13 0) (packN8 5 6 17 0 19 7 18 0))), s1 := (.nd (.nd (.nd (.nd (packN2 1 17) (.lf 0)) (packN4 20 12 8 0)) (packN8 3 16 9 0 2 18 10 0)) (.nd (packN8 5 21 11 0 6 13 14 0) (packN8 19 23 15 0 4 22 7 0))), v2 := (.nd (.nd (packN8 0 14 9 0 10 23 20 0) (packN8 11 13 19 0 2 5 22 0)) (.nd (packN8 3 12 17 0 18 7 21 0) (packN8 8 15 16 0 1 4 6 0))), v2Inv := (.nd (.nd (packN8 0 11 3 0 23 12 17 0) (packN8 6 5 4 0 15 14 16 0)) (.nd (packN8 7 9 8 0 22 13 18 0) (packN8 1 10 2 0 21 20 19 0))), s2 := (.nd (.nd (packN8 3 20 10 0 0 21 13 0) (packN8 1 2 18 0 14 6 12 0)) (.nd (packN8 9 19 17 0 4 22 15 0) (packN8 11 16 8 0 5 7 23 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_3_0_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_3 sfTw_3_0 sfItw_3_0 sfC_3_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_3_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_0 (by decide))) := extend_tree_zero (by decide) sfHor_3 sfTw_3_0 sfTr_3_0_e sfTr_3_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_3_1 : BTree Nat := (packN8 1 5 3 7 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_3_1_e : TreeLayerCert := { v0 := (.nd (packN8 0 8 6 12 1 13 11 7) (packN8 3 9 2 15 5 14 10 4)), v0Inv := (.nd (packN8 0 8 15 12 5 7 4 11) (packN8 2 9 3 10 1 6 14 13)), s0 := (.nd (packN8 3 9 0 15 11 8 2 12) (packN8 5 13 6 14 1 10 4 7)), v1 := (.nd (packN8 0 12 7 10 2 15 4 11) (packN8 1 13 6 9 3 14 5 8)), v1Inv := (.nd (packN8 0 15 6 8 2 12 5 11) (packN8 1 13 7 9 3 14 4 10)), s1 := (.nd (packN8 1 0 5 13 3 9 4 10) (packN8 2 11 12 15 7 8 6 14)), v2 := (.nd (packN8 0 7 11 12 10 13 6 1) (packN8 2 5 15 8 3 4 14 9)), v2Inv := (.nd (packN8 0 13 11 12 1 2 6 7) (packN8 14 15 9 10 3 4 8 5)), s2 := (.nd (packN8 2 1 12 8 10 3 14 7) (packN8 9 0 13 4 11 15 5 6)), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_3_1_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_3 sfTw_3_1 sfItw_3_1 sfC_3_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_3_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 18 7 0 21 2 14 0) (packN8 5 9 23 0 12 16 11 0)) (.nd (packN8 4 17 6 0 13 19 10 0) (packN8 20 1 22 0 15 8 3 0))), v0Inv := (.nd (.nd (packN8 0 22 23 0 1 3 6 0) (packN8 20 16 13 0 9 11 12 0)) (.nd (packN8 19 17 18 0 2 4 5 0) (packN8 15 21 14 0 8 10 7 0))), s0 := (.nd (.nd (.nd (.nd (packN2 4 8) (.lf 0)) (packN4 5 21 15 0)) (packN8 19 17 11 0 23 14 10 0)) (.nd (packN8 2 9 1 0 20 13 12 0) (packN8 18 16 3 0 6 22 7 0))), v1 := (.nd (.nd (packN8 0 6 19 0 9 22 7 0) (packN8 10 12 21 0 15 16 1 0)) (.nd (packN8 2 14 23 0 13 18 3 0) (packN8 8 20 4 0 11 17 5 0))), v1Inv := (.nd (.nd (packN8 0 22 3 0 11 19 18 0) (packN8 1 21 2 0 16 20 17 0)) (.nd (packN8 14 23 4 0 15 10 5 0) (packN8 13 8 7 0 12 9 6 0))), s1 := (.nd (.nd (packN8 2 17 9 0 7 22 20 0) (packN8 10 16 8 0 14 18 12 0)) (.nd (packN8 5 0 13 0 6 4 15 0) (packN8 1 23 19 0 3 21 11 0))), v2 := (.nd (.nd (packN8 0 9 5 0 23 4 17 0) (packN8 16 8 22 0 14 2 18 0)) (.nd (packN8 1 11 7 0 15 6 19 0) (packN8 20 12 21 0 13 3 10 0))), v2Inv := (.nd (.nd (packN8 0 2 18 0 20 3 19 0) (packN8 22 14 15 0 21 10 6 0)) (.nd (packN8 1 12 16 0 8 11 7 0) (packN8 23 13 17 0 9 4 5 0))), s2 := (.nd (.nd (packN8 1 20 12 0 6 23 4 0) (packN8 3 10 9 0 2 21 13 0)) (.nd (packN8 16 19 11 0 7 17 5 0) (packN8 0 18 8 0 22 15 14 0))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_3_1_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_3 sfTw_3_1 sfItw_3_1 sfC_3_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_3_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_1 (by decide))) := extend_tree_nz (by decide) sfHor_3 sfTw_3_1 sfTr_3_1_e sfTr_3_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_3_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_3_4_e : TreeLayerCert := { v0 := (.nd (packN8 0 10 5 9 2 14 15 4) (packN8 3 6 7 8 1 13 11 12)), v0Inv := (.nd (packN8 0 13 14 15 2 8 9 10) (packN8 3 12 4 11 1 7 5 6)), s0 := (.nd (packN8 3 4 12 0 1 6 14 13) (packN8 5 8 7 9 2 10 15 11)), v1 := (.nd (packN8 0 7 13 2 3 9 6 12) (packN8 1 11 5 14 15 10 4 8)), v1Inv := (.nd (packN8 0 15 7 14 12 11 6 13) (packN8 1 10 5 4 2 9 8 3)), s1 := (.nd (packN8 1 0 7 8 14 2 4 12) (packN8 3 10 6 5 15 9 11 13)), v2 := (.nd (packN8 0 14 3 1 6 12 8 5) (packN8 2 15 11 9 7 13 10 4)), v2Inv := (.nd (packN8 0 6 15 10 1 7 2 8) (packN8 12 13 14 11 4 5 3 9)), s2 := (.nd (packN8 2 10 0 13 6 14 7 15) (packN8 9 5 4 1 11 8 3 12)), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_3_4_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_3 sfTw_3_4 sfItw_3_4 sfC_3_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_3_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 14 1 0 18 21 19 0) (packN8 2 12 8 0 17 23 4 0)) (.nd (packN8 3 15 9 0 16 22 7 0) (packN8 10 13 11 0 5 20 6 0))), v0Inv := (.nd (.nd (packN8 0 5 10 0 14 23 18 0) (packN8 2 4 3 0 15 21 16 0)) (.nd (packN8 8 6 9 0 7 20 19 0) (packN8 1 12 11 0 13 22 17 0))), s0 := (.nd (.nd (packN8 3 17 11 0 6 0 13 0) (packN8 10 16 18 0 14 23 15 0)) (.nd (packN8 9 5 8 0 1 22 21 0) (packN8 2 7 19 0 4 20 12 0))), v1 := (.nd (.nd (packN8 0 13 6 0 12 23 17 0) (packN8 21 11 22 0 5 16 10 0)) (.nd (packN8 1 15 2 0 4 19 9 0) (packN8 20 3 18 0 7 8 14 0))), v1Inv := (.nd (.nd (packN8 0 22 23 0 5 3 4 0) (packN8 9 11 14 0 8 10 15 0)) (.nd (packN8 1 12 13 0 6 2 16 0) (packN8 19 21 18 0 7 20 17 0))), s1 := (.nd (.nd (.nd (.nd (packN2 1 8) (.lf 0)) (packN4 5 12 4 0)) (packN8 22 17 14 0 2 18 13 0)) (.nd (packN8 21 9 10 0 7 20 15 0) (packN8 23 16 3 0 6 19 11 0))), v2 := (.nd (.nd (packN8 0 10 17 0 7 22 5 0) (packN8 1 12 18 0 23 16 9 0)) (.nd (packN8 2 8 19 0 15 20 13 0) (packN8 3 14 6 0 21 4 11 0))), v2Inv := (.nd (.nd (packN8 0 22 17 0 23 21 18 0) (packN8 1 10 16 0 11 20 19 0)) (.nd (packN8 2 8 14 0 12 7 13 0) (packN8 3 9 15 0 4 6 5 0))), s2 := (.nd (.nd (packN8 2 4 12 0 0 16 14 0) (packN8 1 6 8 0 5 20 22 0)) (.nd (packN8 3 19 11 0 13 17 9 0) (packN8 7 18 10 0 15 21 23 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_3_4_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_3 sfTw_3_4 sfItw_3_4 sfC_3_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_3_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_4 (by decide))) := extend_tree_nz (by decide) sfHor_3 sfTw_3_4 sfTr_3_4_e sfTr_3_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_3_5 : BTree Nat := (packN8 5 1 7 3 4 0 6 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_3_5_e : TreeLayerCert := { v0 := (.nd (packN8 0 6 9 3 12 15 8 5) (packN8 4 14 10 7 1 2 11 13)), v0Inv := (.nd (packN8 0 6 1 2 11 5 8 9) (packN8 3 4 14 15 12 7 13 10)), s0 := (.nd (packN8 4 11 12 1 3 8 14 15) (packN8 9 10 13 0 7 6 5 2)), v1 := (.nd (packN8 0 13 15 4 3 10 8 6) (packN8 1 14 12 5 11 7 9 2)), v1Inv := (.nd (packN8 0 6 12 5 15 10 14 9) (packN8 1 7 13 8 2 3 11 4)), s1 := (.nd (packN8 1 9 5 8 0 7 2 10) (packN8 3 13 6 14 11 15 4 12)), v2 := (.nd (packN8 0 4 13 2 14 11 7 5) (packN8 3 9 15 1 12 10 6 8)), v2Inv := (.nd (packN8 0 15 8 3 12 11 7 2) (packN8 13 9 14 4 1 10 6 5)), s2 := (.nd (packN8 3 0 9 13 1 2 4 12) (packN8 5 11 8 15 14 10 6 7)), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_3_5_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_3 sfTw_3_5 sfItw_3_5 sfC_3_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_3_5_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 10 18 0 23 6 11 0) (packN8 1 13 17 0 20 7 12 0)) (.nd (packN8 3 9 16 0 21 5 15 0) (packN8 2 14 19 0 22 4 8 0))), v0Inv := (.nd (.nd (packN8 0 9 15 0 23 6 14 0) (packN8 3 8 16 0 20 7 19 0)) (.nd (packN8 2 10 17 0 21 5 18 0) (packN8 1 11 12 0 22 4 13 0))), s0 := (.nd (.nd (packN8 3 17 10 0 0 22 8 0) (packN8 23 16 9 0 5 18 6 0)) (.nd (packN8 2 19 13 0 7 20 14 0) (packN8 1 11 15 0 4 21 12 0))), v1 := (.nd (.nd (packN8 0 17 19 0 13 15 11 0) (packN8 20 22 8 0 4 10 7 0)) (.nd (packN8 1 21 16 0 5 14 3 0) (packN8 12 23 9 0 6 2 18 0))), v1Inv := (.nd (.nd (packN8 0 9 10 0 6 2 3 0) (packN8 23 15 22 0 7 18 21 0)) (.nd (packN8 1 16 11 0 5 17 4 0) (packN8 13 8 12 0 14 19 20 0))), s1 := (.nd (.nd (packN8 1 8 9 0 6 12 13 0) (packN8 0 17 2 0 19 23 10 0)) (.nd (packN8 20 21 11 0 4 22 5 0) (packN8 7 16 3 0 18 15 14 0))), v2 := (.nd (.nd (packN8 0 22 16 0 18 7 17 0) (packN8 11 2 1 0 23 13 12 0)) (.nd (packN8 8 3 5 0 19 15 4 0) (packN8 10 6 9 0 20 21 14 0))), v2Inv := (.nd (.nd (packN8 0 8 1 0 13 7 14 0) (packN8 18 4 3 0 19 16 15 0)) (.nd (packN8 10 12 11 0 9 23 22 0) (packN8 17 5 2 0 20 6 21 0))), s2 := (.nd (.nd (packN8 8 5 11 0 12 16 14 0) (packN8 6 19 18 0 7 3 22 0)) (.nd (packN8 9 4 17 0 1 0 21 0) (packN8 2 23 10 0 15 20 13 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_3_5_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_3 sfTw_3_5 sfItw_3_5 sfC_3_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_3_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 sfTw_3_5 (by decide))) := extend_tree_nz (by decide) sfHor_3 sfTw_3_5 sfTr_3_5_e sfTr_3_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_3_all (t : Fin 8) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_3) (twistFnT 8 (sfTwOf_3 t) (by decide))) := by
  have ht : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_3_0 m (by simpa using hm)
  · exact sfExt_3_1 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_3 sfTw_3_1 sfTw_3_2 (packN8 0 4 1 5 2 6 3 7) (packN8 0 4 1 5 2 6 3 7) rfl rfl rfl rfl (sfExt_3_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_3 sfTw_3_1 sfTw_3_3 (packN8 0 4 1 5 3 7 2 6) (packN8 0 4 3 7 2 6 1 5) rfl rfl rfl rfl (sfExt_3_1 m (by simpa using hm))
  · exact sfExt_3_4 m (by simpa using hm)
  · exact sfExt_3_5 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_3 sfTw_3_5 sfTw_3_6 (packN8 0 4 1 5 2 6 3 7) (packN8 0 4 1 5 2 6 3 7) rfl rfl rfl rfl (sfExt_3_5 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_3 sfTw_3_5 sfTw_3_7 (packN8 0 4 1 5 3 7 2 6) (packN8 0 4 3 7 2 6 1 5) rfl rfl rfl rfl (sfExt_3_5 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_8 : BTree Nat := (.nd (.nd (packN8 1 5 3 7 2 6 4 0) (packN8 6 2 0 4 7 3 1 5)) (.nd (packN8 2 6 4 0 3 7 5 1) (packN8 7 3 1 5 0 4 2 6)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_8_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_8_1 : BTree Nat := (packN8 1 5 3 7 2 6 4 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_8_2 : BTree Nat := (packN8 2 6 4 0 3 7 5 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_8_3 : BTree Nat := (packN8 3 7 5 1 4 0 6 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_8_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_8_5 : BTree Nat := (packN8 5 1 7 3 6 2 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_8_6 : BTree Nat := (packN8 6 2 0 4 7 3 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_8_7 : BTree Nat := (packN8 7 3 1 5 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_8 (t : Fin 8) : BTree Nat :=
  match t.val with
  | 0 => sfTw_8_0
  | 1 => sfTw_8_1
  | 2 => sfTw_8_2
  | 3 => sfTw_8_3
  | 4 => sfTw_8_4
  | 5 => sfTw_8_5
  | 6 => sfTw_8_6
  | _ => sfTw_8_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_8_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_0_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 14 29 7 19 10 30) (packN8 3 17 13 26 4 22 9 25)) (.nd (packN8 2 23 15 27 5 20 11 31) (packN8 1 18 12 28 6 21 8 24))), v0Inv := (.nd (.nd (packN8 0 16 15 31 6 21 11 27) (packN8 1 19 12 26 7 22 8 28)) (.nd (packN8 3 18 14 30 5 23 10 24) (packN8 2 20 13 25 4 17 9 29))), s0 := (.nd (.nd (packN8 2 23 16 0 6 22 10 30) (packN8 3 19 11 28 14 21 15 31)) (.nd (packN8 7 18 8 24 4 29 12 27) (packN8 1 20 9 26 5 17 13 25))), v1 := (.nd (.nd (packN8 0 19 1 24 22 13 27 16) (packN8 6 12 4 25 15 29 20 10)) (.nd (packN8 7 11 2 26 23 5 28 18) (packN8 30 14 3 17 9 31 21 8))), v1Inv := (.nd (.nd (packN8 0 28 31 24 10 14 18 13) (packN8 9 29 30 25 2 4 19 3)) (.nd (packN8 8 27 7 26 21 15 20 22) (packN8 11 16 17 12 1 5 6 23))), s1 := (.nd (.nd (packN8 7 18 0 26 3 21 14 20) (packN8 4 10 8 25 30 23 13 22)) (.nd (packN8 2 16 1 17 29 19 5 31) (packN8 27 11 12 28 6 15 9 24))), v2 := (.nd (.nd (packN8 0 30 2 31 19 14 12 11) (packN8 25 16 18 21 9 15 28 5)) (.nd (packN8 1 24 26 23 17 8 4 3) (packN8 27 22 20 13 10 7 29 6))), v2Inv := (.nd (.nd (packN8 0 18 21 17 13 11 12 14) (packN8 8 10 7 9 31 19 20 16)) (.nd (packN8 1 5 6 2 30 26 27 15) (packN8 29 4 28 3 23 25 22 24))), s2 := (.nd (.nd (packN8 1 22 15 16 28 12 4 29) (packN8 26 20 2 18 0 14 8 24)) (.nd (packN8 25 9 10 27 6 13 11 30) (packN8 5 17 3 19 31 21 7 23))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_0_e : TransverseLayerDecomp 4 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_0 sfItw_8_0 sfC_8_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 6 14 0 10 21 23 0) (packN8 3 5 20 0 15 18 1 0)) (.nd (packN8 2 4 12 0 9 19 17 0) (packN8 11 13 22 0 8 16 7 0))), v0Inv := (.nd (.nd (packN8 0 23 7 0 17 10 9 0) (packN8 1 22 4 0 16 11 8 0)) (.nd (packN8 14 13 5 0 18 20 19 0) (packN8 2 21 3 0 15 12 6 0))), s0 := (.nd (.nd (packN8 2 0 14 0 5 22 20 0) (packN8 3 16 9 0 4 23 12 0)) (.nd (packN8 7 1 15 0 13 19 21 0) (packN8 11 18 10 0 6 17 8 0))), v1 := (.nd (.nd (packN8 0 23 12 0 19 6 2 0) (packN8 5 13 9 0 18 16 20 0)) (.nd (packN8 7 15 11 0 17 22 4 0) (packN8 3 14 1 0 10 8 21 0))), v1Inv := (.nd (.nd (packN8 0 22 23 0 13 14 8 0) (packN8 12 6 7 0 20 21 19 0)) (.nd (packN8 11 5 10 0 2 15 18 0) (packN8 3 4 9 0 1 16 17 0))), s1 := (.nd (.nd (.nd (.nd (packN2 7 8) (.lf 0)) (packN4 20 21 11 0)) (packN8 4 10 12 0 22 16 6 0)) (.nd (packN8 2 18 1 0 3 23 14 0) (packN8 19 17 9 0 5 15 13 0))), v2 := (.nd (.nd (packN8 0 23 20 0 12 22 8 0) (packN8 3 15 2 0 11 5 17 0)) (.nd (packN8 1 7 18 0 13 21 9 0) (packN8 4 14 10 0 19 6 16 0))), v2Inv := (.nd (.nd (packN8 0 15 12 0 3 8 4 0) (packN8 10 9 11 0 23 20 19 0)) (.nd (packN8 1 14 13 0 22 21 5 0) (packN8 2 7 6 0 17 16 18 0))), s2 := (.nd (.nd (packN8 1 23 9 0 12 18 13 0) (packN8 10 2 8 0 0 21 22 0)) (.nd (packN8 3 16 17 0 6 5 11 0) (packN8 4 20 19 0 15 7 14 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_0_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_0 sfItw_8_0 sfC_8_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_8_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_0 (by decide))) := extend_tree_zero (by decide) sfHor_8 sfTw_8_0 sfTr_8_0_e sfTr_8_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_8_1 : BTree Nat := (packN8 7 3 1 5 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_1_e : TreeLayerCert := { v0 := (.nd (packN8 0 11 3 13 1 10 6 15) (packN8 7 9 5 14 2 12 4 8)), v0Inv := (.nd (packN8 0 15 7 11 3 10 6 13) (packN8 2 9 5 12 4 8 1 14)), s0 := (.nd (packN8 7 0 11 13 3 12 4 15) (packN8 2 10 6 14 5 9 1 8)), v1 := (.nd (packN8 0 6 4 3 9 8 5 13) (packN8 1 14 12 11 2 10 7 15)), v1Inv := (.nd (packN8 0 10 4 5 3 11 8 9) (packN8 1 2 6 14 12 13 7 15)), s1 := (.nd (packN8 1 10 12 5 4 3 14 8) (packN8 9 2 7 15 11 13 6 0)), v2 := (.nd (packN8 0 9 12 4 10 1 7 13) (packN8 2 8 14 5 11 3 15 6)), v2Inv := (.nd (packN8 0 9 12 4 1 2 15 5) (packN8 10 8 13 14 11 3 6 7)), s2 := (.nd (packN8 2 1 5 14 10 11 0 7) (packN8 3 8 13 6 4 12 15 9)), d0 := (.lf false), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_1_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_1 sfItw_8_1 sfC_8_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 17 16 0 12 6 4 0) (packN8 2 20 21 0 15 22 11 0)) (.nd (packN8 1 18 23 0 13 14 3 0) (packN8 10 5 19 0 8 7 9 0))), v0Inv := (.nd (.nd (packN8 0 8 7 0 12 18 4 0) (packN8 2 17 3 0 20 22 21 0)) (.nd (packN8 1 16 15 0 19 10 5 0) (packN8 13 11 14 0 23 9 6 0))), s0 := (.nd (.nd (packN8 1 23 16 0 3 5 13 0) (packN8 10 20 12 0 14 7 22 0)) (.nd (packN8 2 18 17 0 6 19 15 0) (packN8 11 4 9 0 0 21 8 0))), v1 := (.nd (.nd (packN8 0 5 4 0 11 18 22 0) (packN8 17 1 21 0 14 9 15 0)) (.nd (packN8 2 3 6 0 13 10 23 0) (packN8 19 16 20 0 12 8 7 0))), v1Inv := (.nd (.nd (packN8 0 19 23 0 8 11 7 0) (packN8 1 20 21 0 9 12 6 0)) (.nd (packN8 18 2 22 0 16 10 5 0) (packN8 17 3 4 0 15 13 14 0))), s1 := (.nd (.nd (.nd (.nd (packN2 2 18) (.lf 0)) (packN4 6 22 4 0)) (packN8 17 10 9 0 21 23 12 0)) (.nd (packN8 16 19 8 0 3 20 14 0) (packN8 1 11 13 0 5 15 7 0))), v2 := (.nd (.nd (packN8 0 4 10 0 9 22 19 0) (packN8 7 13 12 0 14 17 3 0)) (.nd (packN8 6 5 11 0 15 16 18 0) (packN8 1 21 20 0 8 23 2 0))), v2Inv := (.nd (.nd (packN8 0 21 7 0 16 11 10 0) (packN8 15 13 8 0 1 20 6 0)) (.nd (packN8 3 22 4 0 17 19 18 0) (packN8 14 12 9 0 2 23 5 0))), s2 := (.nd (.nd (packN8 6 17 10 0 5 19 20 0) (packN8 4 3 11 0 7 16 8 0)) (.nd (packN8 9 23 15 0 13 22 21 0) (packN8 2 18 12 0 1 0 14 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_1_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_1 sfItw_8_1 sfC_8_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_8_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_1 (by decide))) := extend_tree_nz (by decide) sfHor_8 sfTw_8_1 sfTr_8_1_e sfTr_8_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_8_2 : BTree Nat := (packN8 6 2 0 4 7 3 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_2_e : TreeLayerCert := { v0 := (.nd (packN8 0 14 3 11 7 4 15 2) (packN8 6 12 9 10 1 5 13 8)), v0Inv := (.nd (packN8 0 15 10 9 14 13 1 8) (packN8 3 5 11 7 4 12 2 6)), s0 := (.nd (packN8 6 0 5 4 8 2 7 12) (packN8 3 15 11 14 9 10 1 13)), v1 := (.nd (packN8 0 9 6 13 2 10 3 15) (packN8 1 8 5 7 4 12 11 14)), v1Inv := (.nd (packN8 0 9 3 11 2 10 4 15) (packN8 1 8 5 12 6 7 13 14)), s1 := (.nd (packN8 1 10 6 13 4 12 5 0) (packN8 2 8 3 7 11 9 15 14)), v2 := (.nd (packN8 0 8 10 11 3 6 1 5) (packN8 2 14 9 13 4 12 15 7)), v2Inv := (.nd (packN8 0 8 3 11 1 4 10 9) (packN8 6 5 14 13 2 12 15 7)), s2 := (.nd (packN8 2 14 10 11 3 9 12 6) (packN8 15 1 7 5 4 13 0 8)), d0 := (.lf false), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_2_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_2 sfItw_8_2 sfC_8_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 12 22 0 18 15 11 0) (packN8 9 21 17 0 6 16 5 0)) (.nd (packN8 1 13 23 0 20 8 19 0) (packN8 10 7 3 0 14 2 4 0))), v0Inv := (.nd (.nd (packN8 0 22 21 0 15 5 16 0) (packN8 23 4 3 0 6 8 7 0)) (.nd (packN8 1 10 2 0 14 18 17 0) (packN8 11 13 12 0 19 9 20 0))), s0 := (.nd (.nd (packN8 1 2 16 0 12 6 13 0) (packN8 0 20 18 0 14 23 22 0)) (.nd (packN8 9 3 10 0 4 7 21 0) (packN8 11 5 19 0 15 17 8 0))), v1 := (.nd (.nd (packN8 0 12 3 0 13 17 11 0) (packN8 7 21 2 0 23 16 8 0)) (.nd (packN8 6 20 4 0 15 18 9 0) (packN8 5 19 10 0 1 22 14 0))), v1Inv := (.nd (.nd (packN8 0 22 14 0 9 17 16 0) (packN8 10 21 11 0 1 23 15 0)) (.nd (packN8 7 20 13 0 3 18 4 0) (packN8 8 19 12 0 2 6 5 0))), s1 := (.nd (.nd (packN8 6 22 14 0 2 21 20 0) (packN8 10 16 11 0 7 0 12 0)) (.nd (packN8 3 18 8 0 13 19 15 0) (packN8 4 17 9 0 5 1 23 0))), v2 := (.nd (.nd (packN8 0 9 18 0 3 11 21 0) (packN8 1 14 20 0 6 10 16 0)) (.nd (packN8 7 15 19 0 5 12 23 0) (packN8 2 13 22 0 4 8 17 0))), v2Inv := (.nd (.nd (packN8 0 14 23 0 7 10 21 0) (packN8 3 8 22 0 6 11 18 0)) (.nd (packN8 2 15 16 0 5 12 19 0) (packN8 4 9 20 0 1 13 17 0))), s2 := (.nd (.nd (.nd (.nd (packN2 7 17) (.lf 0)) (packN4 18 22 10 0)) (packN8 3 19 8 0 4 21 13 0)) (.nd (packN8 2 9 15 0 6 23 11 0) (packN8 5 20 12 0 1 16 14 0))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_2_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_2 sfItw_8_2 sfC_8_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_8_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_2 (by decide))) := extend_tree_nz (by decide) sfHor_8 sfTw_8_2 sfTr_8_2_e sfTr_8_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_8_3 : BTree Nat := (packN8 5 1 7 3 6 2 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_3_e : TreeLayerCert := { v0 := (.nd (packN8 0 8 11 7 2 10 15 4) (packN8 1 9 13 5 3 12 14 6)), v0Inv := (.nd (packN8 0 8 14 11 2 10 15 7) (packN8 1 9 13 5 3 4 12 6)), s0 := (.nd (packN8 1 9 6 7 3 12 0 8) (packN8 2 10 4 15 11 13 5 14)), v1 := (.nd (packN8 0 6 9 4 3 15 10 14) (packN8 8 7 11 12 1 2 5 13)), v1Inv := (.nd (packN8 0 1 12 13 11 6 8 14) (packN8 3 4 7 15 2 5 9 10)), s1 := (.nd (packN8 8 3 12 14 4 5 7 13) (packN8 9 11 6 0 1 10 15 2)), v2 := (.nd (packN8 0 5 15 6 10 12 4 1) (packN8 2 13 9 14 8 11 3 7)), v2Inv := (.nd (packN8 0 3 6 10 1 2 12 13) (packN8 14 5 8 9 7 11 15 4)), s2 := (.nd (packN8 2 15 3 11 10 8 14 1) (packN8 7 4 13 12 5 6 0 9)), d0 := (.lf true), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_3_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_3 sfItw_8_3 sfC_8_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 18 0 22 8 13 0) (packN8 2 17 19 0 6 15 10 0)) (.nd (packN8 1 4 20 0 14 9 12 0) (packN8 23 16 21 0 5 7 11 0))), v0Inv := (.nd (.nd (packN8 0 19 20 0 17 9 13 0) (packN8 2 8 14 0 6 4 5 0)) (.nd (packN8 1 18 21 0 7 11 12 0) (packN8 16 10 15 0 23 3 22 0))), s0 := (.nd (.nd (packN8 1 8 9 0 17 19 10 0) (packN8 23 20 11 0 5 14 6 0)) (.nd (packN8 2 16 15 0 18 13 12 0) (packN8 4 21 3 0 0 22 7 0))), v1 := (.nd (.nd (packN8 0 22 10 0 23 4 13 0) (packN8 3 20 15 0 19 7 9 0)) (.nd (packN8 2 21 8 0 17 5 11 0) (packN8 16 12 14 0 18 6 1 0))), v1Inv := (.nd (.nd (packN8 0 3 9 0 20 18 19 0) (packN8 1 7 8 0 23 16 11 0)) (.nd (packN8 15 5 14 0 21 17 12 0) (packN8 2 6 13 0 22 4 10 0))), s1 := (.nd (.nd (packN8 2 23 15 0 5 12 4 0) (packN8 3 10 8 0 0 21 13 0)) (.nd (packN8 22 19 1 0 7 20 11 0) (packN8 16 18 9 0 6 17 14 0))), v2 := (.nd (.nd (packN8 0 7 2 0 11 13 18 0) (packN8 14 3 9 0 6 23 22 0)) (.nd (packN8 8 1 10 0 19 15 16 0) (packN8 12 5 17 0 4 21 20 0))), v2Inv := (.nd (.nd (packN8 0 13 1 0 7 15 3 0) (packN8 8 12 9 0 6 14 2 0)) (.nd (packN8 17 11 10 0 19 23 20 0) (packN8 18 5 4 0 16 22 21 0))), s2 := (.nd (.nd (packN8 8 22 14 0 2 7 11 0) (packN8 10 16 9 0 4 20 12 0)) (.nd (packN8 3 18 17 0 13 0 15 0) (packN8 5 6 19 0 1 21 23 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_3_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_3 sfItw_8_3 sfC_8_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_8_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_3 (by decide))) := extend_tree_nz (by decide) sfHor_8 sfTw_8_3 sfTr_8_3_e sfTr_8_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_8_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_4_e : TreeLayerCert := { v0 := (.nd (packN8 0 11 5 8 4 12 1 14) (packN8 2 13 9 15 3 10 7 6)), v0Inv := (.nd (packN8 0 12 2 10 1 11 15 14) (packN8 6 5 4 9 3 8 7 13)), s0 := (.nd (packN8 2 15 3 10 4 8 0 6) (packN8 7 1 9 12 5 13 11 14)), v1 := (.nd (packN8 0 2 12 6 13 15 9 4) (packN8 1 3 11 5 14 7 10 8)), v1Inv := (.nd (packN8 0 15 14 4 8 7 12 3) (packN8 1 6 13 2 9 5 11 10)), s1 := (.nd (packN8 1 0 8 11 3 2 5 12) (packN8 13 10 4 14 15 9 6 7)), v2 := (.nd (packN8 0 2 15 10 5 3 8 4) (packN8 7 1 9 6 13 11 14 12)), v2Inv := (.nd (packN8 0 6 14 15 8 12 13 7) (packN8 9 5 2 3 10 11 1 4)), s2 := (.nd (packN8 7 14 12 0 1 6 4 2) (packN8 3 8 13 15 11 10 5 9)), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_4_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_4 sfItw_8_4 sfC_8_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_8_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 22 14 0 17 11 8 0) (packN8 21 15 4 0 20 5 10 0)) (.nd (packN8 1 23 6 0 18 3 9 0) (packN8 19 13 16 0 12 7 2 0))), v0Inv := (.nd (.nd (packN8 0 11 12 0 10 6 7 0) (packN8 15 5 14 0 9 16 8 0)) (.nd (packN8 1 4 13 0 22 2 19 0) (packN8 21 3 20 0 23 17 18 0))), s0 := (.nd (.nd (packN8 1 8 9 0 16 12 14 0) (packN8 22 20 2 0 4 23 6 0)) (.nd (packN8 21 18 10 0 7 19 11 0) (packN8 5 17 3 0 0 15 13 0))), v1 := (.nd (.nd (packN8 0 14 17 0 11 13 5 0) (packN8 1 10 3 0 18 22 7 0)) (.nd (packN8 2 8 23 0 19 21 6 0) (packN8 9 12 4 0 16 20 15 0))), v1Inv := (.nd (.nd (packN8 0 7 17 0 11 23 19 0) (packN8 1 6 18 0 13 22 16 0)) (.nd (packN8 2 8 3 0 12 21 20 0) (packN8 10 5 4 0 14 9 15 0))), s1 := (.nd (.nd (packN8 2 17 10 0 5 0 13 0) (packN8 1 16 12 0 7 20 8 0)) (.nd (packN8 9 23 11 0 6 22 21 0) (packN8 4 18 19 0 15 3 14 0))), v2 := (.nd (.nd (packN8 0 22 3 0 11 17 20 0) (packN8 18 13 7 0 4 15 23 0)) (.nd (packN8 6 14 1 0 12 9 21 0) (packN8 10 5 19 0 2 8 16 0))), v2Inv := (.nd (.nd (packN8 0 15 23 0 6 12 5 0) (packN8 7 2 3 0 1 16 17 0)) (.nd (packN8 9 20 21 0 19 13 18 0) (packN8 8 11 4 0 10 14 22 0))), s2 := (.nd (.nd (.nd (.nd (packN2 6 22) (.lf 0)) (packN4 2 21 4 0)) (packN8 3 10 11 0 18 14 13 0)) (.nd (packN8 7 9 15 0 17 23 5 0) (packN8 1 20 12 0 19 16 8 0))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_8_4_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_8 sfTw_8_4 sfItw_8_4 sfC_8_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_8_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 sfTw_8_4 (by decide))) := extend_tree_nz (by decide) sfHor_8 sfTw_8_4 sfTr_8_4_e sfTr_8_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_8_all (t : Fin 8) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_8) (twistFnT 8 (sfTwOf_8 t) (by decide))) := by
  have ht : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_8_0 m (by simpa using hm)
  · exact sfExt_8_1 m (by simpa using hm)
  · exact sfExt_8_2 m (by simpa using hm)
  · exact sfExt_8_3 m (by simpa using hm)
  · exact sfExt_8_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_8 sfTw_8_3 sfTw_8_5 (packN8 0 4 6 2 7 3 5 1) (packN8 0 4 6 2 7 3 5 1) rfl rfl rfl rfl (sfExt_8_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_8 sfTw_8_2 sfTw_8_6 (packN8 0 4 6 2 7 3 5 1) (packN8 0 4 6 2 7 3 5 1) rfl rfl rfl rfl (sfExt_8_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_8 sfTw_8_1 sfTw_8_7 (packN8 0 4 6 2 7 3 5 1) (packN8 0 4 6 2 7 3 5 1) rfl rfl rfl rfl (sfExt_8_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_18 : BTree Nat := (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_3 : BTree Nat := (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_4 : BTree Nat := (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_5 : BTree Nat := (.nd (packN8 5 1 9 0 7 3 11 0) (packN8 4 0 8 0 6 2 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_8 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_9 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_10 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_18_11 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_18 (t : Fin 12) : BTree Nat :=
  match t.val with
  | 0 => sfTw_18_0
  | 1 => sfTw_18_1
  | 2 => sfTw_18_2
  | 3 => sfTw_18_3
  | 4 => sfTw_18_4
  | 5 => sfTw_18_5
  | 6 => sfTw_18_6
  | 7 => sfTw_18_7
  | 8 => sfTw_18_8
  | 9 => sfTw_18_9
  | 10 => sfTw_18_10
  | _ => sfTw_18_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_18_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 32 22 0 24 18 29 0) (packN8 8 39 14 0 47 9 43 0)) (.nd (packN8 1 25 15 0 38 33 42 0) (packN8 23 5 28 0 46 4 19 0))) (.nd (.nd (packN8 2 34 13 0 36 21 30 0) (packN8 20 41 16 0 44 6 7 0)) (.nd (packN8 11 27 12 0 37 45 40 0) (packN8 35 17 26 0 10 3 31 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 32 21 0 4 27 8 0) (packN8 46 9 5 0 19 13 22 0)) (.nd (packN8 1 33 40 0 15 26 23 0) (packN8 45 10 16 0 20 14 25 0))) (.nd (.nd (packN8 2 42 39 0 44 37 34 0) (packN8 38 11 41 0 17 43 24 0)) (.nd (packN8 47 7 30 0 3 28 35 0) (packN8 29 36 6 0 18 12 31 0)))), s0 := (.nd (.nd (.nd (packN8 2 34 28 0 20 43 36 0) (packN8 3 38 23 0 14 46 26 0)) (.nd (packN8 1 25 21 0 22 40 29 0) (packN8 4 37 13 0 16 10 42 0))) (.nd (.nd (packN8 11 45 18 0 6 5 27 0) (packN8 17 47 33 0 15 9 30 0)) (.nd (packN8 0 24 31 0 8 7 39 0) (packN8 19 41 35 0 12 44 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 8 18 0 33 15 4 0) (packN8 25 23 24 0 39 43 29 0)) (.nd (packN8 1 9 22 0 46 28 14 0) (packN8 32 19 38 0 5 47 42 0))) (.nd (.nd (packN8 10 7 20 0 34 27 2 0) (packN8 35 21 26 0 3 45 41 0)) (.nd (packN8 13 11 12 0 37 31 17 0) (packN8 30 16 40 0 6 36 44 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 6 39 0 32 23 20 0) (packN8 24 47 17 0 19 31 42 0)) (.nd (packN8 25 9 16 0 1 30 21 0) (packN8 15 22 18 0 26 10 7 0))) (.nd (.nd (packN8 2 8 27 0 34 29 4 0) (packN8 14 11 37 0 3 45 28 0)) (.nd (packN8 13 5 38 0 35 44 41 0) (packN8 33 12 36 0 40 46 43 0)))), s1 := (.nd (.nd (.nd (packN8 10 30 15 0 7 4 26 0) (packN8 2 0 22 0 24 8 31 0)) (.nd (packN8 14 46 20 0 1 44 38 0) (packN8 18 40 12 0 17 37 33 0))) (.nd (.nd (packN8 13 34 29 0 11 42 35 0) (packN8 6 39 19 0 25 47 41 0)) (.nd (packN8 5 32 16 0 23 45 28 0) (packN8 9 3 21 0 27 36 43 0)))), v2 := (.nd (.nd (.nd (packN8 0 43 42 0 24 1 18 0) (packN8 33 19 39 0 9 14 5 0)) (.nd (packN8 47 32 46 0 22 25 4 0) (packN8 29 15 28 0 8 23 38 0))) (.nd (.nd (packN8 11 44 45 0 34 37 16 0) (packN8 31 17 40 0 10 13 2 0)) (.nd (packN8 35 20 36 0 21 26 7 0) (packN8 27 3 30 0 6 12 41 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 34 25 0 14 21 8 0) (packN8 26 19 35 0 47 33 22 0)) (.nd (packN8 29 9 24 0 13 16 43 0) (packN8 15 30 10 0 44 18 23 0))) (.nd (.nd (packN8 40 4 37 0 12 31 42 0) (packN8 28 41 11 0 45 17 6 0)) (.nd (packN8 39 3 36 0 1 32 7 0) (packN8 27 20 46 0 38 2 5 0)))), s2 := (.nd (.nd (.nd (packN8 11 20 4 0 6 28 34 0) (packN8 7 39 19 0 0 32 30 0)) (.nd (packN8 38 22 16 0 8 45 14 0) (packN8 42 41 21 0 13 36 18 0))) (.nd (.nd (packN8 37 31 15 0 10 43 26 0) (packN8 2 25 9 0 23 46 27 0)) (.nd (packN8 1 33 17 0 47 44 24 0) (packN8 5 40 12 0 3 35 29 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_0_e : TransverseLayerDecomp 4 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_0 sfItw_18_0 sfC_18_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 27 32 0 19 0 6 0) (packN8 23 0 2 0 14 0 31 0)) (.nd (packN8 8 1 28 0 22 0 17 0) (packN8 15 0 7 0 25 0 35 0))) (.nd (.nd (packN8 10 3 30 0 21 0 18 0) (packN8 12 0 5 0 26 0 33 0)) (.nd (packN8 20 11 4 0 13 0 29 0) (packN8 16 0 9 0 34 0 24 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 16 7 0 2 0 31 0) (packN8 19 0 3 0 5 0 18 0)) (.nd (packN8 20 15 25 0 1 0 13 0) (packN8 24 0 10 0 12 0 17 0))) (.nd (.nd (packN8 34 29 26 0 23 0 14 0) (packN8 21 0 9 0 11 0 27 0)) (.nd (packN8 33 30 8 0 35 0 32 0) (packN8 22 0 4 0 6 0 28 0)))), s0 := (.nd (.nd (.nd (packN8 10 30 19 0 20 0 27 0) (packN8 2 0 23 0 15 0 4 0)) (.nd (packN8 5 32 17 0 8 0 25 0) (packN8 18 0 13 0 26 0 28 0))) (.nd (.nd (packN8 11 35 29 0 6 0 34 0) (packN8 7 0 22 0 14 0 31 0)) (.nd (.nd (packN4 1 24 21 0) (.nd (.lf 0) (packN2 3 0))) (packN8 9 0 12 0 16 0 33 0)))), v1 := (.nd (.nd (.nd (packN8 0 12 33 0 18 0 31 0) (packN8 8 0 13 0 15 0 28 0)) (.nd (packN8 5 34 10 0 19 0 4 0) (packN8 23 0 35 0 29 0 2 0))) (.nd (.nd (packN8 3 22 9 0 20 0 7 0) (packN8 11 0 25 0 27 0 26 0)) (.nd (packN8 6 24 1 0 17 0 16 0) (packN8 21 0 32 0 30 0 14 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 23 27 0 4 0 35 0) (packN8 26 0 9 0 32 0 28 0)) (.nd (packN8 30 34 8 0 18 0 29 0) (packN8 3 0 33 0 31 0 15 0))) (.nd (.nd (packN8 19 16 11 0 17 0 21 0) (packN8 2 0 7 0 20 0 14 0)) (.nd (packN8 1 22 10 0 5 0 13 0) (packN8 25 0 6 0 12 0 24 0)))), s1 := (.nd (.nd (.nd (.nd (packN4 3 31 28 0) (.nd (packN2 11 0) (.lf 0))) (packN8 16 0 19 0 22 0 26 0)) (.nd (packN8 14 24 20 0 1 0 2 0) (packN8 8 0 34 0 12 0 33 0))) (.nd (.nd (packN8 13 9 15 0 10 0 35 0) (packN8 6 0 18 0 25 0 30 0)) (.nd (packN8 5 32 17 0 23 0 29 0) (packN8 4 0 21 0 27 0 7 0)))), v2 := (.nd (.nd (.nd (packN8 0 29 21 0 7 0 4 0) (packN8 27 0 23 0 22 0 16 0)) (.nd (packN8 1 24 11 0 32 0 30 0) (packN8 31 0 15 0 34 0 17 0))) (.nd (.nd (packN8 2 26 9 0 8 0 6 0) (packN8 28 0 13 0 10 0 14 0)) (.nd (packN8 25 12 35 0 20 0 18 0) (packN8 19 0 3 0 33 0 5 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 10 28 0 9 0 34 0) (packN8 24 0 11 0 35 0 5 0)) (.nd (packN8 1 14 27 0 13 0 33 0) (packN8 25 0 12 0 29 0 26 0))) (.nd (.nd (packN8 2 15 30 0 17 0 3 0) (packN8 31 0 16 0 21 0 32 0)) (.nd (packN8 23 19 7 0 18 0 4 0) (packN8 8 0 20 0 22 0 6 0)))), s2 := (.nd (.nd (.nd (packN8 2 20 14 0 32 0 12 0) (.nd (packN4 6 0 22 0) (.nd (.lf 0) (packN2 31 0)))) (.nd (packN8 1 33 16 0 34 0 24 0) (packN8 30 0 10 0 17 0 18 0))) (.nd (.nd (packN8 25 21 5 0 11 0 27 0) (packN8 29 0 9 0 15 0 26 0)) (.nd (packN8 4 23 7 0 35 0 28 0) (packN8 8 0 13 0 3 0 19 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_0_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_0 sfItw_18_0 sfC_18_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_18_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_0 (by decide))) := extend_tree_zero (by decide) sfHor_18 sfTw_18_0 sfTr_18_0_e sfTr_18_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_18_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 18 14 0 5 22 19 0) (packN8 1 9 15 0 4 23 8 0)) (.nd (packN8 12 7 17 0 6 11 21 0) (packN8 3 10 16 0 2 13 20 0))), v0Inv := (.nd (.nd (packN8 0 11 14 0 6 15 1 0) (packN8 7 16 19 0 5 20 8 0)) (.nd (packN8 2 9 18 0 4 13 23 0) (packN8 3 12 21 0 17 22 10 0))), s0 := (.nd (.nd (packN8 12 19 20 0 2 18 1 0) (packN8 14 7 22 0 4 11 17 0)) (.nd (.nd (packN4 3 15 10 0) (.nd (packN2 6 8) (.lf 0))) (packN8 5 21 23 0 9 13 16 0))), v1 := (.nd (.nd (packN8 0 9 15 0 4 19 1 0) (packN8 5 18 23 0 14 8 22 0)) (.nd (packN8 2 21 12 0 16 6 13 0) (packN8 7 17 10 0 3 11 20 0))), v1Inv := (.nd (.nd (packN8 0 5 22 0 4 15 9 0) (packN8 1 18 11 0 21 14 6 0)) (.nd (packN8 12 19 16 0 2 17 13 0) (packN8 7 20 23 0 3 10 8 0))), s1 := (.nd (.nd (packN8 2 14 11 0 16 9 23 0) (packN8 5 17 1 0 8 20 3 0)) (.nd (packN8 13 19 21 0 7 18 22 0) (.nd (.nd (packN2 15 6) (.lf 0)) (packN4 4 10 12 0)))), v2 := (.nd (.nd (packN8 0 22 9 0 5 19 15 0) (packN8 4 23 1 0 18 8 14 0)) (.nd (packN8 3 21 11 0 16 7 13 0) (packN8 17 20 2 0 6 10 12 0))), v2Inv := (.nd (.nd (packN8 0 5 22 0 2 19 15 0) (packN8 11 6 23 0 7 16 14 0)) (.nd (packN8 10 3 8 0 4 17 13 0) (packN8 1 20 9 0 21 18 12 0))), s2 := (.nd (.nd (packN8 3 18 10 0 17 19 22 0) (.nd (.nd (packN2 15 6) (.lf 0)) (packN4 9 21 12 0))) (.nd (packN8 2 5 11 0 16 23 14 0) (packN8 4 7 1 0 8 20 13 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_1_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_1 sfItw_18_1 sfC_18_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 18 34 0 17 0 32 0) (packN8 31 0 11 0 25 0 21 0)) (.nd (packN8 4 15 12 0 28 0 8 0) (packN8 26 0 10 0 1 0 7 0))) (.nd (.nd (packN8 2 16 22 0 5 0 20 0) (packN8 29 0 9 0 13 0 19 0)) (.nd (packN8 6 3 23 0 27 0 33 0) (packN8 14 0 35 0 24 0 30 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 24 33 0 26 0 15 0) (packN8 2 0 25 0 18 0 10 0)) (.nd (packN8 1 16 32 0 22 0 6 0) (packN8 3 0 17 0 7 0 31 0))) (.nd (.nd (packN8 14 27 8 0 21 0 12 0) (packN8 9 0 28 0 13 0 5 0)) (.nd (packN8 35 23 29 0 20 0 11 0) (packN8 30 0 19 0 34 0 4 0)))), s0 := (.nd (.nd (.nd (packN8 2 20 15 0 33 0 34 0) (packN8 6 0 8 0 23 0 27 0)) (.nd (packN8 4 22 16 0 35 0 14 0) (packN8 31 0 12 0 17 0 18 0))) (.nd (.nd (packN8 24 21 5 0 10 0 13 0) (packN8 28 0 19 0 1 0 26 0)) (.nd (packN8 0 32 7 0 9 0 25 0) (packN8 30 0 11 0 3 0 29 0)))), v1 := (.nd (.nd (.nd (packN8 0 30 33 0 31 0 3 0) (packN8 2 0 6 0 18 0 13 0)) (.nd (packN8 24 26 11 0 9 0 10 0) (packN8 16 0 7 0 23 0 17 0))) (.nd (.nd (packN8 12 28 34 0 32 0 1 0) (packN8 14 0 5 0 20 0 15 0)) (.nd (packN8 27 25 8 0 21 0 22 0) (packN8 19 0 4 0 35 0 29 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 9 6 0 19 0 2 0) (packN8 23 0 13 0 1 0 33 0)) (.nd (packN8 4 17 12 0 26 0 34 0) (packN8 20 0 27 0 5 0 32 0))) (.nd (.nd (packN8 25 16 30 0 10 0 35 0) (packN8 21 0 11 0 28 0 31 0)) (.nd (packN8 24 15 7 0 18 0 3 0) (packN8 22 0 14 0 29 0 8 0)))), s1 := (.nd (.nd (.nd (packN8 12 9 19 0 6 0 27 0) (packN8 3 0 23 0 24 0 26 0)) (.nd (packN8 14 11 20 0 22 0 25 0) (packN8 5 0 13 0 16 0 28 0))) (.nd (.nd (.nd (packN4 10 34 29 0) (.nd (packN2 21 0) (.lf 0))) (packN8 7 0 18 0 15 0 30 0)) (.nd (packN8 1 33 31 0 8 0 2 0) (packN8 4 0 35 0 17 0 32 0)))), v2 := (.nd (.nd (.nd (packN8 0 5 15 0 19 0 30 0) (packN8 9 0 16 0 23 0 35 0)) (.nd (packN8 8 1 29 0 22 0 34 0) (packN8 18 0 31 0 14 0 26 0))) (.nd (.nd (packN8 10 2 27 0 20 0 32 0) (packN8 6 0 28 0 13 0 24 0)) (.nd (packN8 7 11 4 0 21 0 25 0) (packN8 17 0 33 0 12 0 3 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 25 20 0 2 0 29 0) (packN8 19 0 9 0 15 0 21 0)) (.nd (packN8 33 26 6 0 1 0 30 0) (packN8 5 0 10 0 14 0 24 0))) (.nd (.nd (packN8 34 23 7 0 4 0 27 0) (packN8 32 0 11 0 13 0 18 0)) (.nd (packN8 31 28 8 0 35 0 17 0) (packN8 3 0 12 0 16 0 22 0)))), s2 := (.nd (.nd (.nd (packN8 10 34 28 0 7 0 26 0) (packN8 16 0 22 0 15 0 31 0)) (.nd (packN8 1 25 17 0 8 0 3 0) (packN8 18 0 21 0 12 0 32 0))) (.nd (.nd (packN8 11 30 19 0 6 0 35 0) (packN8 2 0 23 0 14 0 4 0)) (.nd (.nd (packN4 5 24 20 0) (.nd (.lf 0) (packN2 29 0))) (packN8 9 0 13 0 27 0 33 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_1_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_1 sfItw_18_1 sfC_18_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_18_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_1 (by decide))) := extend_tree_nz (by decide) sfHor_18 sfTw_18_1 sfTr_18_1_e sfTr_18_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_18_2 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 17 22 0 5 1 12 0) (packN8 4 21 3 0 8 9 16 0)) (.nd (packN8 2 18 13 0 6 10 14 0) (packN8 7 23 15 0 20 11 19 0))), v0Inv := (.nd (.nd (packN8 0 14 6 0 2 7 12 0) (packN8 1 17 21 0 5 8 13 0)) (.nd (packN8 20 16 22 0 4 18 9 0) (packN8 10 15 23 0 3 19 11 0))), s0 := (.nd (.nd (packN8 2 19 20 0 7 22 14 0) (packN8 4 21 9 0 8 13 16 0)) (.nd (packN8 10 18 11 0 6 23 3 0) (.nd (.nd (packN2 15 17) (.lf 0)) (packN4 5 1 12 0)))), v1 := (.nd (.nd (packN8 0 16 19 0 15 11 12 0) (packN8 1 18 21 0 17 20 14 0)) (.nd (packN8 3 6 9 0 5 23 2 0) (packN8 13 8 22 0 7 10 4 0))), v1Inv := (.nd (.nd (packN8 0 16 19 0 15 22 12 0) (packN8 13 18 23 0 17 11 14 0)) (.nd (packN8 2 6 9 0 5 10 3 0) (packN8 1 8 20 0 7 21 4 0))), s1 := (.nd (.nd (packN8 3 6 11 0 16 10 2 0) (.nd (.nd (packN2 14 8) (.lf 0)) (packN4 18 12 4 0))) (.nd (packN8 13 7 21 0 17 22 15 0) (packN8 1 9 23 0 19 20 5 0))), v2 := (.nd (.nd (packN8 0 3 18 0 14 7 11 0) (packN8 23 6 19 0 15 10 2 0)) (.nd (packN8 12 4 20 0 17 8 1 0) (packN8 13 9 21 0 16 22 5 0))), v2Inv := (.nd (.nd (packN8 0 7 21 0 17 9 1 0) (packN8 14 8 22 0 18 23 4 0)) (.nd (packN8 13 5 19 0 15 11 3 0) (packN8 16 10 12 0 20 2 6 0))), s2 := (.nd (.nd (packN8 12 18 10 0 6 19 23 0) (packN8 5 20 22 0 9 0 17 0)) (.nd (packN8 2 15 7 0 3 11 14 0) (packN8 4 21 1 0 8 13 16 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_2_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_2 sfItw_18_2 sfC_18_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 18 25 0 19 0 9 0) (packN8 4 0 29 0 22 0 14 0)) (.nd (packN8 24 33 5 0 32 0 1 0) (packN8 8 0 28 0 23 0 15 0))) (.nd (.nd (packN8 12 30 3 0 20 0 11 0) (packN8 6 0 27 0 21 0 13 0)) (.nd (packN8 26 34 17 0 10 0 2 0) (packN8 7 0 31 0 35 0 16 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 10 31 0 6 0 2 0) (packN8 4 0 9 0 1 0 22 0)) (.nd (packN8 27 35 32 0 11 0 3 0) (packN8 5 0 12 0 28 0 33 0))) (.nd (.nd (packN8 26 34 19 0 24 0 16 0) (packN8 18 0 13 0 29 0 20 0)) (.nd (packN8 17 15 8 0 25 0 21 0) (packN8 7 0 14 0 30 0 23 0)))), s0 := (.nd (.nd (.nd (packN8 12 10 18 0 7 0 26 0) (packN8 6 0 32 0 24 0 31 0)) (.nd (packN8 14 0 30 0 22 0 4 0) (packN8 8 0 21 0 13 0 33 0))) (.nd (.nd (packN8 2 34 29 0 11 0 3 0) (packN8 17 0 23 0 15 0 27 0)) (.nd (packN8 5 25 20 0 1 0 28 0) (packN8 19 0 35 0 16 0 9 0)))), v1 := (.nd (.nd (.nd (packN8 0 8 25 0 18 0 29 0) (packN8 14 0 9 0 22 0 24 0)) (.nd (packN8 4 1 5 0 15 0 32 0) (packN8 28 0 19 0 23 0 33 0))) (.nd (.nd (packN8 2 10 27 0 17 0 30 0) (packN8 26 0 21 0 20 0 35 0)) (.nd (packN8 16 3 7 0 12 0 34 0) (packN8 6 0 31 0 13 0 11 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 26 3 0 32 0 28 0) (packN8 2 0 13 0 11 0 6 0)) (.nd (packN8 1 27 8 0 33 0 5 0) (packN8 7 0 12 0 4 0 25 0))) (.nd (.nd (packN8 34 30 9 0 20 0 16 0) (packN8 18 0 21 0 15 0 24 0)) (.nd (packN8 35 29 22 0 31 0 17 0) (packN8 19 0 14 0 10 0 23 0)))), s1 := (.nd (.nd (.nd (packN8 2 34 14 0 10 0 35 0) (packN8 16 0 23 0 22 0 6 0)) (.nd (packN8 4 24 17 0 1 0 28 0) (packN8 18 0 20 0 26 0 32 0))) (.nd (.nd (packN8 3 11 15 0 21 0 27 0) (packN8 7 0 19 0 25 0 30 0)) (.nd (packN8 0 33 31 0 8 0 5 0) (packN8 9 0 13 0 12 0 29 0)))), v2 := (.nd (.nd (.nd (packN8 0 14 22 0 15 0 18 0) (packN8 5 0 32 0 29 0 28 0)) (.nd (packN8 9 23 1 0 4 0 8 0) (packN8 24 0 33 0 25 0 19 0))) (.nd (.nd (packN8 10 12 13 0 3 0 20 0) (packN8 2 0 31 0 26 0 16 0)) (.nd (packN8 6 11 35 0 7 0 30 0) (packN8 27 0 21 0 34 0 17 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 20 29 0 26 0 6 0) (packN8 10 0 25 0 33 0 28 0)) (.nd (packN8 5 15 24 0 1 0 13 0) (packN8 3 0 16 0 32 0 27 0))) (.nd (.nd (packN8 18 22 31 0 2 0 14 0) (packN8 4 0 23 0 17 0 12 0)) (.nd (packN8 9 19 30 0 35 0 7 0) (packN8 11 0 34 0 8 0 21 0)))), s2 := (.nd (.nd (.nd (packN8 10 31 19 0 30 0 27 0) (packN8 7 0 8 0 23 0 16 0)) (.nd (packN8 24 22 20 0 9 0 25 0) (packN8 5 0 13 0 12 0 28 0))) (.nd (.nd (packN8 35 21 14 0 6 0 34 0) (packN8 2 0 18 0 1 0 26 0)) (.nd (.nd (packN4 4 32 17 0) (.nd (.lf 0) (packN2 15 0))) (packN8 29 0 11 0 3 0 33 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_2_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_2 sfItw_18_2 sfC_18_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_18_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_2 (by decide))) := extend_tree_nz (by decide) sfHor_18 sfTw_18_2 sfTr_18_2_e sfTr_18_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_18_4 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 22 0 19 9 1 0) (packN8 23 5 14 0 18 15 8 0)) (.nd (packN8 3 6 13 0 20 17 10 0) (packN8 11 7 2 0 21 12 16 0))), v0Inv := (.nd (.nd (packN8 0 15 14 0 16 5 23 0) (packN8 11 6 13 0 17 8 10 0)) (.nd (packN8 12 21 20 0 18 7 9 0) (packN8 1 4 3 0 19 2 22 0))), s0 := (.nd (.nd (.nd (packN4 3 4 16 0) (.nd (packN2 6 18) (.lf 0))) (packN8 1 21 8 0 5 13 2 0)) (.nd (packN8 10 15 17 0 7 22 14 0) (packN8 23 20 19 0 9 11 12 0))), v1 := (.nd (.nd (packN8 0 15 9 0 5 4 14 0) (packN8 22 23 19 0 1 8 18 0)) (.nd (packN8 10 13 21 0 3 7 6 0) (packN8 2 12 17 0 11 20 16 0))), v1Inv := (.nd (.nd (packN8 0 15 22 0 20 23 19 0) (packN8 3 14 1 0 13 2 12 0)) (.nd (packN8 6 11 8 0 4 9 17 0) (packN8 5 10 7 0 21 18 16 0))), s1 := (.nd (.nd (packN8 10 15 20 0 7 0 4 0) (packN8 5 16 22 0 18 2 6 0)) (.nd (packN8 11 14 21 0 3 19 23 0) (packN8 1 17 9 0 8 12 13 0))), v2 := (.nd (.nd (packN8 0 5 14 0 15 9 23 0) (packN8 4 18 22 0 19 8 1 0)) (.nd (packN8 2 17 12 0 7 6 21 0) (packN8 3 10 20 0 16 11 13 0))), v2Inv := (.nd (.nd (packN8 0 7 22 0 2 11 9 0) (packN8 1 18 19 0 21 10 8 0)) (.nd (packN8 14 17 20 0 16 13 15 0) (packN8 3 6 23 0 5 12 4 0))), s2 := (.nd (.nd (packN8 2 14 11 0 3 23 22 0) (packN8 4 10 9 0 8 20 12 0)) (.nd (packN8 13 18 6 0 17 1 5 0) (.nd (.nd (packN2 15 16) (.lf 0)) (packN4 19 21 7 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_4_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_4 sfItw_18_4 sfC_18_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 21 27 0 32 0 14 0) (packN8 23 0 5 0 24 0 10 0)) (.nd (packN8 1 31 26 0 33 0 28 0) (packN8 22 0 18 0 3 0 7 0))) (.nd (.nd (packN8 2 19 29 0 34 0 16 0) (packN8 12 0 6 0 4 0 8 0)) (.nd (packN8 13 11 25 0 35 0 30 0) (packN8 20 0 17 0 15 0 9 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 8 25 0 29 0 12 0) (packN8 13 0 7 0 5 0 26 0)) (.nd (packN8 1 9 22 0 28 0 18 0) (packN8 21 0 6 0 24 0 27 0))) (.nd (.nd (packN8 2 10 23 0 31 0 19 0) (packN8 20 0 32 0 3 0 17 0)) (.nd (packN8 14 11 33 0 35 0 16 0) (packN8 30 0 4 0 15 0 34 0)))), s0 := (.nd (.nd (.nd (packN8 2 34 28 0 7 0 4 0) (packN8 3 0 32 0 22 0 30 0)) (.nd (packN8 1 33 17 0 8 0 25 0) (packN8 18 0 20 0 16 0 10 0))) (.nd (.nd (packN8 13 35 14 0 21 0 5 0) (packN8 6 0 19 0 23 0 26 0)) (.nd (.nd (packN4 15 24 31 0) (.nd (.lf 0) (packN2 29 0))) (packN8 9 0 12 0 27 0 11 0)))), v1 := (.nd (.nd (.nd (packN8 0 25 22 0 20 0 17 0) (packN8 31 0 8 0 28 0 2 0)) (.nd (packN8 1 24 23 0 7 0 16 0) (packN8 30 0 9 0 14 0 3 0))) (.nd (.nd (packN8 10 34 21 0 19 0 15 0) (packN8 32 0 6 0 26 0 5 0)) (.nd (packN8 33 12 11 0 27 0 4 0) (packN8 18 0 29 0 13 0 35 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 5 26 0 20 0 34 0) (packN8 27 0 8 0 35 0 12 0)) (.nd (packN8 28 33 7 0 1 0 13 0) (packN8 21 0 16 0 14 0 6 0))) (.nd (.nd (packN8 2 3 24 0 22 0 32 0) (packN8 29 0 17 0 15 0 23 0)) (.nd (packN8 30 31 9 0 19 0 11 0) (packN8 10 0 18 0 25 0 4 0)))), s1 := (.nd (.nd (.nd (packN8 10 30 4 0 6 0 12 0) (.nd (packN4 2 0 19 0) (.nd (.lf 0) (packN2 26 0)))) (.nd (packN8 5 24 20 0 1 0 14 0) (packN8 9 0 21 0 13 0 18 0))) (.nd (.nd (packN8 33 31 15 0 29 0 34 0) (packN8 3 0 23 0 22 0 17 0)) (.nd (packN8 35 25 7 0 8 0 28 0) (packN8 27 0 11 0 16 0 32 0)))), v2 := (.nd (.nd (.nd (packN8 0 20 26 0 2 0 18 0) (packN8 9 0 5 0 13 0 29 0)) (.nd (packN8 1 35 4 0 12 0 33 0) (packN8 22 0 19 0 27 0 28 0))) (.nd (.nd (packN8 3 23 6 0 14 0 21 0) (packN8 10 0 17 0 25 0 31 0)) (.nd (packN8 11 32 7 0 15 0 30 0) (packN8 34 0 16 0 24 0 8 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 35 23 0 31 0 15 0) (packN8 18 0 32 0 10 0 30 0)) (.nd (packN8 8 7 24 0 5 0 16 0) (packN8 17 0 6 0 9 0 27 0))) (.nd (.nd (packN8 2 26 21 0 4 0 13 0) (packN8 20 0 25 0 12 0 28 0)) (.nd (packN8 1 34 22 0 3 0 14 0) (packN8 19 0 33 0 11 0 29 0)))), s2 := (.nd (.nd (.nd (packN8 3 0 18 0 20 0 26 0) (packN8 7 0 23 0 15 0 8 0)) (.nd (packN8 14 2 21 0 22 0 6 0) (packN8 4 0 34 0 12 0 29 0))) (.nd (.nd (packN8 11 30 19 0 10 0 27 0) (packN8 17 0 33 0 25 0 31 0)) (.nd (packN8 1 32 16 0 9 0 24 0) (packN8 5 0 35 0 13 0 28 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_4_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_4 sfItw_18_4 sfC_18_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_18_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_4 (by decide))) := extend_tree_nz (by decide) sfHor_18 sfTw_18_4 sfTr_18_4_e sfTr_18_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_18_5 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 22 0 9 15 19 0) (packN8 1 14 18 0 23 5 8 0)) (.nd (packN8 2 16 21 0 11 6 17 0) (packN8 10 12 20 0 13 3 7 0))), v0Inv := (.nd (.nd (packN8 0 17 14 0 16 11 19 0) (packN8 1 10 3 0 21 8 18 0)) (.nd (packN8 2 13 4 0 22 9 7 0) (packN8 23 12 5 0 15 6 20 0))), s0 := (.nd (.nd (packN8 2 14 7 0 16 19 15 0) (packN8 1 20 9 0 5 21 12 0)) (.nd (packN8 10 8 11 0 3 18 22 0) (packN8 0 17 23 0 4 13 6 0))), v1 := (.nd (.nd (packN8 0 15 14 0 8 1 23 0) (packN8 18 4 5 0 19 22 9 0)) (.nd (packN8 11 3 17 0 10 20 21 0) (packN8 6 13 2 0 7 12 16 0))), v1Inv := (.nd (.nd (packN8 0 15 4 0 18 21 23 0) (packN8 11 2 5 0 3 22 8 0)) (.nd (packN8 20 9 14 0 10 13 19 0) (packN8 17 6 1 0 7 12 16 0))), s1 := (.nd (.nd (.nd (packN4 11 15 10 0) (.nd (packN2 13 22) (.lf 0))) (packN8 23 6 19 0 8 12 17 0)) (.nd (packN8 20 5 16 0 2 9 1 0) (packN8 4 7 18 0 14 21 3 0))), v2 := (.nd (.nd (packN8 0 14 23 0 1 18 9 0) (packN8 22 15 5 0 8 19 4 0)) (.nd (packN8 10 13 12 0 11 16 6 0) (packN8 3 17 7 0 20 21 2 0))), v2Inv := (.nd (.nd (packN8 0 21 6 0 14 7 9 0) (packN8 15 20 1 0 13 2 16 0)) (.nd (packN8 4 19 12 0 10 23 17 0) (packN8 3 22 5 0 11 8 18 0))), s2 := (.nd (.nd (packN8 10 19 20 0 2 23 5 0) (packN8 14 16 22 0 4 3 13 0)) (.nd (packN8 11 18 6 0 7 0 15 0) (packN8 1 21 8 0 9 12 17 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_5_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_5 sfItw_18_5 sfC_18_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_5_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 4 17 0 2 0 21 0) (packN8 34 0 20 0 1 0 15 0)) (.nd (packN8 31 8 16 0 25 0 28 0) (packN8 26 0 12 0 30 0 5 0))) (.nd (.nd (packN8 10 7 19 0 35 0 9 0) (packN8 24 0 22 0 32 0 3 0)) (.nd (packN8 33 11 18 0 13 0 27 0) (packN8 14 0 23 0 29 0 6 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 13 18 0 34 0 5 0) (packN8 32 0 20 0 22 0 26 0)) (.nd (packN8 8 4 19 0 1 0 6 0) (packN8 31 0 21 0 7 0 14 0))) (.nd (.nd (packN8 12 3 16 0 25 0 10 0) (packN8 30 0 24 0 11 0 15 0)) (.nd (packN8 29 9 17 0 35 0 27 0) (packN8 33 0 23 0 28 0 2 0)))), s0 := (.nd (.nd (.nd (packN8 10 30 18 0 11 0 26 0) (packN8 7 0 22 0 23 0 27 0)) (.nd (packN8 35 24 20 0 31 0 14 0) (packN8 4 0 12 0 2 0 29 0))) (.nd (.nd (packN8 32 34 19 0 28 0 13 0) (packN8 6 0 9 0 1 0 17 0)) (.nd (.nd (packN4 5 25 16 0) (.nd (.lf 0) (packN2 15 0))) (packN8 8 0 21 0 3 0 33 0)))), v1 := (.nd (.nd (.nd (packN8 0 28 19 0 6 0 4 0) (packN8 30 0 14 0 24 0 10 0)) (.nd (packN8 1 15 23 0 29 0 34 0) (packN8 21 0 5 0 32 0 7 0))) (.nd (.nd (packN8 3 16 20 0 8 0 25 0) (packN8 33 0 17 0 35 0 9 0)) (.nd (packN8 11 12 13 0 27 0 22 0) (packN8 18 0 2 0 31 0 26 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 14 33 0 9 0 12 0) (packN8 24 0 17 0 35 0 32 0)) (.nd (packN8 23 26 7 0 28 0 31 0) (packN8 8 0 27 0 20 0 4 0))) (.nd (.nd (packN8 2 5 21 0 29 0 25 0) (packN8 22 0 6 0 19 0 10 0)) (.nd (packN8 1 13 16 0 3 0 11 0) (packN8 30 0 18 0 34 0 15 0)))), s1 := (.nd (.nd (.nd (packN8 3 31 15 0 29 0 35 0) (.nd (packN4 25 0 23 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 4 22 6 0 9 0 28 0) (packN8 8 0 10 0 17 0 33 0))) (.nd (.nd (packN8 11 21 5 0 7 0 34 0) (packN8 2 0 18 0 14 0 27 0)) (.nd (packN8 1 32 20 0 30 0 24 0) (packN8 26 0 13 0 12 0 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 11 19 0 3 0 28 0) (packN8 8 0 15 0 12 0 25 0)) (.nd (packN8 1 35 22 0 16 0 29 0) (packN8 32 0 18 0 5 0 6 0))) (.nd (.nd (packN8 2 23 21 0 4 0 31 0) (packN8 20 0 17 0 24 0 27 0)) (.nd (packN8 10 33 13 0 14 0 26 0) (packN8 34 0 30 0 7 0 9 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 6 10 0 4 0 13 0) (packN8 9 0 5 0 12 0 24 0)) (.nd (packN8 1 7 22 0 3 0 27 0) (packN8 30 0 18 0 11 0 23 0))) (.nd (.nd (packN8 2 35 21 0 31 0 28 0) (packN8 14 0 17 0 19 0 26 0)) (.nd (packN8 8 34 16 0 32 0 29 0) (packN8 15 0 33 0 20 0 25 0)))), s2 := (.nd (.nd (.nd (packN8 2 34 14 0 20 0 5 0) (packN8 16 0 32 0 24 0 31 0)) (.nd (packN8 1 3 30 0 8 0 25 0) (packN8 9 0 13 0 12 0 28 0))) (.nd (.nd (packN8 10 0 18 0 11 0 27 0) (packN8 7 0 22 0 15 0 26 0)) (.nd (packN8 4 33 21 0 23 0 6 0) (packN8 19 0 35 0 17 0 29 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_5_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_5 sfItw_18_5 sfC_18_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_18_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_5 (by decide))) := extend_tree_nz (by decide) sfHor_18 sfTw_18_5 sfTr_18_5_e sfTr_18_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_18_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_6_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 7 20 0 3 16 15 0) (packN8 22 21 14 0 6 1 23 0)) (.nd (packN8 10 9 2 0 5 19 12 0) (packN8 4 18 17 0 8 11 13 0))), v0Inv := (.nd (.nd (packN8 0 20 7 0 3 8 13 0) (packN8 9 19 1 0 6 2 10 0)) (.nd (packN8 22 11 17 0 5 18 15 0) (packN8 4 21 23 0 16 14 12 0))), s0 := (.nd (.nd (packN8 10 19 20 0 3 2 23 0) (packN8 14 16 22 0 8 4 17 0)) (.nd (packN8 11 15 21 0 6 18 7 0) (.nd (.nd (packN2 5 1) (.lf 0)) (packN4 9 13 12 0)))), v1 := (.nd (.nd (packN8 0 4 15 0 11 7 13 0) (packN8 5 14 10 0 21 20 12 0)) (.nd (packN8 2 16 9 0 23 19 22 0) (packN8 17 8 1 0 3 18 6 0))), v1Inv := (.nd (.nd (packN8 0 17 19 0 16 22 14 0) (packN8 1 23 10 0 15 13 18 0)) (.nd (packN8 11 3 9 0 2 6 12 0) (packN8 7 21 4 0 20 5 8 0))), s1 := (.nd (.nd (packN8 2 14 7 0 16 18 6 0) (packN8 5 0 1 0 4 12 8 0)) (.nd (packN8 13 11 10 0 17 3 22 0) (packN8 15 20 23 0 19 21 9 0))), v2 := (.nd (.nd (packN8 0 11 20 0 4 15 17 0) (packN8 1 10 21 0 5 14 6 0)) (.nd (packN8 3 8 22 0 7 13 18 0) (packN8 2 16 19 0 23 12 9 0))), v2Inv := (.nd (.nd (packN8 0 19 17 0 4 8 23 0) (packN8 3 13 18 0 14 9 22 0)) (.nd (packN8 2 12 15 0 6 10 21 0) (packN8 1 11 16 0 5 7 20 0))), s2 := (.nd (.nd (.nd (packN4 3 15 10 0) (.nd (packN2 7 22) (.lf 0))) (packN8 4 6 16 0 9 21 12 0)) (.nd (packN8 2 18 11 0 23 19 14 0) (packN8 1 17 8 0 5 20 13 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_6_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_6 sfItw_18_6 sfC_18_6_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_18_6_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 22 14 0 29 0 25 0) (packN8 23 0 24 0 4 0 9 0)) (.nd (packN8 1 33 15 0 32 0 8 0) (packN8 5 0 28 0 18 0 19 0))) (.nd (.nd (packN8 3 34 13 0 31 0 7 0) (packN8 35 0 26 0 6 0 21 0)) (.nd (packN8 11 30 12 0 2 0 10 0) (packN8 17 0 27 0 16 0 20 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 10 15 0 26 0 20 0) (packN8 12 0 31 0 19 0 22 0)) (.nd (packN8 11 33 14 0 27 0 21 0) (packN8 13 0 32 0 16 0 35 0))) (.nd (.nd (packN8 2 34 7 0 28 0 24 0) (packN8 6 0 29 0 17 0 8 0)) (.nd (packN8 1 5 30 0 3 0 23 0) (packN8 25 0 4 0 18 0 9 0)))), s0 := (.nd (.nd (.nd (packN8 3 2 14 0 10 0 26 0) (packN8 6 0 22 0 24 0 27 0)) (.nd (packN8 4 33 16 0 9 0 28 0) (.nd (packN4 18 0 34 0) (.nd (packN2 13 0) (.lf 0))))) (.nd (.nd (packN8 11 30 29 0 21 0 7 0) (packN8 17 0 19 0 15 0 31 0)) (.nd (packN8 1 5 20 0 23 0 25 0) (packN8 8 0 35 0 12 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 33 22 0 19 0 32 0) (packN8 29 0 15 0 24 0 14 0)) (.nd (packN8 9 23 28 0 5 0 8 0) (packN8 18 0 4 0 25 0 1 0))) (.nd (.nd (packN8 11 21 10 0 7 0 20 0) (packN8 30 0 3 0 35 0 2 0)) (.nd (packN8 27 12 16 0 6 0 26 0) (packN8 17 0 34 0 13 0 31 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 24 19 0 26 0 12 0) (packN8 22 0 25 0 35 0 18 0)) (.nd (packN8 29 23 6 0 17 0 27 0) (packN8 11 0 16 0 28 0 5 0))) (.nd (.nd (packN8 30 32 7 0 2 0 14 0) (packN8 10 0 33 0 15 0 4 0)) (.nd (packN8 21 13 8 0 1 0 3 0) (packN8 9 0 34 0 20 0 31 0)))), s1 := (.nd (.nd (.nd (packN8 11 20 15 0 26 0 35 0) (.nd (packN4 34 0 8 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 1 32 17 0 28 0 14 0) (packN8 24 0 10 0 2 0 18 0))) (.nd (.nd (packN8 31 21 19 0 27 0 13 0) (packN8 6 0 23 0 22 0 30 0)) (.nd (packN8 4 25 7 0 9 0 29 0) (packN8 5 0 12 0 3 0 33 0)))), v2 := (.nd (.nd (.nd (packN8 0 23 8 0 28 0 15 0) (packN8 33 0 25 0 4 0 22 0)) (.nd (packN8 5 1 29 0 19 0 14 0) (packN8 32 0 24 0 9 0 18 0))) (.nd (.nd (packN8 2 13 11 0 31 0 17 0) (packN8 35 0 34 0 7 0 21 0)) (.nd (packN8 3 10 26 0 16 0 12 0) (packN8 30 0 27 0 6 0 20 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 6 11 0 16 0 22 0) (packN8 12 0 31 0 27 0 8 0)) (.nd (packN8 1 21 30 0 35 0 19 0) (packN8 15 0 28 0 26 0 7 0))) (.nd (.nd (packN8 34 4 25 0 14 0 20 0) (packN8 2 0 29 0 33 0 18 0)) (.nd (packN8 3 5 10 0 17 0 23 0) (packN8 13 0 32 0 24 0 9 0)))), s2 := (.nd (.nd (.nd (packN8 2 30 4 0 11 0 27 0) (packN8 7 0 23 0 22 0 31 0)) (.nd (.nd (packN4 5 24 20 0) (.nd (.lf 0) (packN2 25 0))) (packN8 8 0 21 0 12 0 28 0))) (.nd (.nd (packN8 10 35 14 0 6 0 34 0) (packN8 3 0 18 0 1 0 26 0)) (.nd (packN8 33 32 16 0 29 0 15 0) (packN8 9 0 13 0 17 0 19 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_18_6_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_18 sfTw_18_6 sfItw_18_6 sfC_18_6_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_18_6 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 sfTw_18_6 (by decide))) := extend_tree_nz (by decide) sfHor_18 sfTw_18_6 sfTr_18_6_e sfTr_18_6_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_18_all (t : Fin 12) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_18) (twistFnT 12 (sfTwOf_18 t) (by decide))) := by
  have ht : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_18_0 m (by simpa using hm)
  · exact sfExt_18_1 m (by simpa using hm)
  · exact sfExt_18_2 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_18 sfTw_18_2 sfTw_18_3 (.nd (packN8 0 8 4 0 3 11 7 0) (packN8 1 9 5 0 2 10 6 0)) (.nd (packN8 0 8 4 0 3 11 7 0) (packN8 1 9 5 0 2 10 6 0)) rfl rfl rfl rfl (sfExt_18_2 m (by simpa using hm))
  · exact sfExt_18_4 m (by simpa using hm)
  · exact sfExt_18_5 m (by simpa using hm)
  · exact sfExt_18_6 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_18 sfTw_18_6 sfTw_18_7 (.nd (packN8 0 8 4 0 3 11 7 0) (packN8 1 9 5 0 2 10 6 0)) (.nd (packN8 0 8 4 0 3 11 7 0) (packN8 1 9 5 0 2 10 6 0)) rfl rfl rfl rfl (sfExt_18_6 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_18 sfTw_18_4 sfTw_18_8 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_18_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_18 sfTw_18_5 sfTw_18_9 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_18_5 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_18 sfTw_18_2 sfTw_18_10 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 1 5 9 0 11 3 7 0)) rfl rfl rfl rfl (sfExt_18_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_18 sfTw_18_2 sfTw_18_11 (.nd (packN8 0 4 8 0 11 3 7 0) (packN8 1 5 9 0 10 2 6 0)) (.nd (packN8 0 4 8 0 11 3 7 0) (packN8 1 5 9 0 10 2 6 0)) rfl rfl rfl rfl (sfExt_18_2 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_25 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))) (.nd (.nd (packN8 5 1 9 0 7 3 11 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0)))) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_3 : BTree Nat := (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_4 : BTree Nat := (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_5 : BTree Nat := (.nd (packN8 5 1 9 0 7 3 11 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_8 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_9 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_10 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_25_11 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_25 (t : Fin 12) : BTree Nat :=
  match t.val with
  | 0 => sfTw_25_0
  | 1 => sfTw_25_1
  | 2 => sfTw_25_2
  | 3 => sfTw_25_3
  | 4 => sfTw_25_4
  | 5 => sfTw_25_5
  | 6 => sfTw_25_6
  | 7 => sfTw_25_7
  | 8 => sfTw_25_8
  | 9 => sfTw_25_9
  | 10 => sfTw_25_10
  | _ => sfTw_25_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_25_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 41 23 0 30 4 28 0) (packN8 15 2 10 0 8 26 32 0)) (.nd (packN8 17 39 47 0 37 21 24 0) (packN8 19 6 34 0 13 43 45 0))) (.nd (.nd (packN8 12 40 35 0 42 9 29 0) (packN8 14 7 22 0 20 38 44 0)) (.nd (packN8 16 3 11 0 1 33 25 0) (packN8 31 5 27 0 18 36 46 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 28 3 0 12 33 26 0) (packN8 40 47 13 0 1 29 24 0)) (.nd (packN8 36 22 15 0 20 9 44 0) (packN8 38 45 21 0 5 31 8 0))) (.nd (.nd (packN8 11 43 2 0 41 32 27 0) (packN8 39 10 42 0 14 30 25 0)) (.nd (packN8 35 17 6 0 19 46 23 0) (packN8 37 34 16 0 4 18 7 0)))), s0 := (.nd (.nd (.nd (packN8 12 44 15 0 20 39 25 0) (packN8 9 0 13 0 17 45 29 0)) (.nd (packN8 7 27 23 0 22 37 38 0) (packN8 5 43 34 0 19 41 42 0))) (.nd (.nd (packN8 8 26 16 0 21 40 32 0) (packN8 4 1 33 0 18 46 24 0)) (.nd (packN8 2 47 31 0 10 36 28 0) (packN8 6 3 35 0 14 11 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 15 2 0 24 43 47 0) (packN8 34 4 39 0 21 17 30 0)) (.nd (packN8 10 23 45 0 19 41 28 0) (packN8 32 8 37 0 13 6 26 0))) (.nd (.nd (packN8 5 22 9 0 12 42 40 0) (packN8 33 3 44 0 14 18 25 0)) (.nd (packN8 46 16 38 0 20 29 35 0) (packN8 31 7 36 0 1 11 27 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 6 35 0 38 25 8 0) (packN8 36 23 11 0 9 21 26 0)) (.nd (packN8 16 4 45 0 2 41 30 0) (packN8 46 19 33 0 13 3 28 0))) (.nd (.nd (packN8 15 5 44 0 17 42 29 0) (packN8 1 22 12 0 14 18 43 0)) (.nd (packN8 37 27 10 0 47 40 31 0) (packN8 39 20 34 0 32 24 7 0)))), s1 := (.nd (.nd (.nd (packN8 5 31 4 0 7 28 12 0) (packN8 3 47 21 0 19 37 35 0)) (.nd (packN8 9 33 6 0 46 41 27 0) (packN8 11 39 23 0 13 34 25 0))) (.nd (.nd (packN8 2 32 18 0 45 29 26 0) (packN8 10 36 14 0 1 38 17 0)) (.nd (packN8 8 30 20 0 0 42 15 0) (packN8 43 44 16 0 22 40 24 0)))), v2 := (.nd (.nd (.nd (packN8 0 28 43 0 32 24 13 0) (packN8 47 17 2 0 10 30 4 0)) (.nd (packN8 6 21 26 0 15 34 23 0) (packN8 39 41 37 0 8 19 45 0))) (.nd (.nd (packN8 1 16 31 0 20 35 12 0) (packN8 46 5 38 0 9 18 40 0)) (.nd (packN8 42 22 14 0 3 29 11 0) (packN8 27 36 25 0 44 7 33 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 8 33 0 14 29 40 0) (packN8 28 39 9 0 25 15 32 0)) (.nd (packN8 20 42 45 0 12 3 18 0) (packN8 2 21 35 0 19 5 44 0))) (.nd (.nd (packN8 1 31 36 0 13 38 23 0) (packN8 37 22 34 0 24 30 43 0)) (.nd (packN8 11 41 46 0 27 16 7 0) (packN8 47 6 26 0 10 4 17 0)))), s2 := (.nd (.nd (.nd (packN8 1 20 21 0 44 45 35 0) (packN8 40 24 15 0 23 43 16 0)) (.nd (packN8 38 29 19 0 9 47 14 0) (packN8 42 37 17 0 2 39 18 0))) (.nd (.nd (packN8 6 28 5 0 8 36 13 0) (packN8 41 25 22 0 12 33 30 0)) (.nd (packN8 10 34 7 0 4 31 32 0) (packN8 0 27 11 0 3 46 26 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_0_e : TransverseLayerDecomp 4 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_0 sfItw_25_0 sfC_25_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 22 26 0 13 0 6 0) (packN8 4 0 16 0 24 0 21 0)) (.nd (packN8 8 35 3 0 19 0 2 0) (packN8 17 0 29 0 32 0 34 0))) (.nd (.nd (packN8 1 23 27 0 20 0 7 0) (packN8 5 0 28 0 25 0 33 0)) (.nd (packN8 9 11 15 0 12 0 14 0) (packN8 18 0 30 0 31 0 10 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 14 20 0 2 0 12 0) (packN8 4 0 9 0 11 0 21 0)) (.nd (packN8 26 30 7 0 31 0 16 0) (packN8 24 0 32 0 27 0 23 0))) (.nd (.nd (packN8 1 29 6 0 3 0 13 0) (packN8 5 0 28 0 8 0 22 0)) (.nd (packN8 18 34 10 0 35 0 17 0) (packN8 25 0 33 0 19 0 15 0)))), s0 := (.nd (.nd (.nd (packN8 1 31 28 0 9 0 25 0) (packN8 5 0 19 0 24 0 29 0)) (.nd (packN8 14 10 13 0 22 0 27 0) (packN8 7 0 23 0 21 0 6 0))) (.nd (.nd (packN8 8 34 18 0 4 0 32 0) (packN8 17 0 33 0 20 0 30 0)) (.nd (.nd (packN4 15 11 12 0) (.nd (.lf 0) (packN2 3 0))) (packN8 2 0 35 0 16 0 26 0)))), v1 := (.nd (.nd (.nd (packN8 0 1 32 0 35 0 19 0) (packN8 2 0 21 0 16 0 18 0)) (.nd (packN8 10 13 34 0 29 0 31 0) (packN8 33 0 15 0 3 0 11 0))) (.nd (.nd (packN8 5 25 27 0 24 0 7 0) (packN8 26 0 20 0 4 0 23 0)) (.nd (packN8 9 12 22 0 17 0 30 0) (packN8 28 0 14 0 8 0 6 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 16 12 0 15 0 9 0) (packN8 13 0 21 0 35 0 7 0)) (.nd (packN8 4 18 28 0 2 0 5 0) (packN8 31 0 19 0 23 0 27 0))) (.nd (.nd (packN8 32 6 11 0 3 0 33 0) (packN8 1 0 20 0 34 0 10 0)) (.nd (packN8 14 8 24 0 30 0 17 0) (packN8 25 0 29 0 22 0 26 0)))), s1 := (.nd (.nd (.nd (packN8 5 27 4 0 32 0 29 0) (.nd (packN4 3 0 15 0) (.nd (.lf 0) (packN2 35 0)))) (.nd (packN8 26 22 23 0 9 0 33 0) (packN8 1 0 21 0 19 0 18 0))) (.nd (.nd (packN8 25 28 16 0 2 0 13 0) (packN8 10 0 20 0 12 0 17 0)) (.nd (packN8 8 24 7 0 6 0 34 0) (packN8 31 0 11 0 14 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 18 4 0 16 0 26 0) (packN8 32 0 2 0 22 0 34 0)) (.nd (packN8 8 31 10 0 12 0 30 0) (packN8 9 0 13 0 27 0 5 0))) (.nd (.nd (packN8 7 19 11 0 23 0 25 0) (packN8 33 0 1 0 15 0 29 0)) (.nd (packN8 20 24 3 0 17 0 35 0) (packN8 21 0 14 0 28 0 6 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 4 8 0 2 0 35 0) (packN8 16 0 3 0 10 0 15 0)) (.nd (packN8 20 28 32 0 18 0 24 0) (packN8 31 0 12 0 23 0 26 0))) (.nd (.nd (packN8 21 5 11 0 6 0 25 0) (packN8 30 0 7 0 22 0 29 0)) (.nd (packN8 19 27 33 0 17 0 14 0) (packN8 1 0 9 0 13 0 34 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 7 33 23 0) (.nd (packN2 20 0) (.lf 0))) (packN8 11 0 32 0 17 0 4 0)) (.nd (packN8 1 29 19 0 3 0 25 0) (packN8 18 0 15 0 26 0 35 0))) (.nd (.nd (packN8 13 9 22 0 21 0 30 0) (packN8 6 0 16 0 14 0 5 0)) (.nd (packN8 2 34 31 0 10 0 28 0) (packN8 8 0 12 0 27 0 24 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_0_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_0 sfItw_25_0 sfC_25_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_25_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_0 (by decide))) := extend_tree_zero (by decide) sfHor_25 sfTw_25_0 sfTr_25_0_e sfTr_25_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_25_1 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 15 0 18 17 9 0) (packN8 1 10 13 0 19 11 3 0)) (.nd (packN8 12 21 14 0 7 22 8 0) (packN8 6 5 2 0 20 23 4 0))), v0Inv := (.nd (.nd (packN8 0 16 13 0 15 7 1 0) (packN8 11 4 18 0 3 21 9 0)) (.nd (packN8 2 20 12 0 19 17 10 0) (packN8 14 6 22 0 5 23 8 0))), s0 := (.nd (.nd (packN8 12 21 3 0 16 15 1 0) (packN8 9 7 5 0 18 11 13 0)) (.nd (packN8 6 22 8 0 17 10 2 0) (packN8 4 20 23 0 19 0 14 0))), v1 := (.nd (.nd (packN8 0 23 21 0 4 13 20 0) (packN8 6 17 10 0 3 2 19 0)) (.nd (packN8 5 16 22 0 15 1 8 0) (packN8 11 12 9 0 14 7 18 0))), v1Inv := (.nd (.nd (packN8 0 17 13 0 4 12 19 0) (packN8 22 15 10 0 2 9 7 0)) (.nd (packN8 21 18 11 0 1 8 20 0) (packN8 6 14 3 0 23 16 5 0))), s1 := (.nd (.nd (packN8 5 17 19 0 15 8 13 0) (packN8 7 23 9 0 11 10 21 0)) (.nd (packN8 2 12 20 0 6 22 1 0) (packN8 14 18 4 0 0 16 3 0))), v2 := (.nd (.nd (packN8 0 23 20 0 6 2 5 0) (packN8 8 19 9 0 18 10 15 0)) (.nd (packN8 1 12 21 0 17 3 16 0) (packN8 7 14 4 0 13 11 22 0))), v2Inv := (.nd (.nd (packN8 0 13 2 0 11 8 17 0) (packN8 20 6 22 0 4 15 19 0)) (.nd (packN8 1 5 10 0 12 9 7 0) (packN8 21 18 23 0 3 16 14 0))), s2 := (.nd (.nd (packN8 1 15 7 0 5 21 19 0) (packN8 3 13 11 0 17 23 2 0)) (.nd (packN8 8 18 4 0 16 9 20 0) (.nd (.nd (packN2 10 14) (.lf 0)) (packN4 6 12 22 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_1_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_1 sfItw_25_1 sfC_25_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 10 28 0 2 0 21 0) (packN8 13 0 8 0 17 0 24 0)) (.nd (packN8 19 23 26 0 15 0 32 0) (packN8 30 0 4 0 34 0 6 0))) (.nd (.nd (packN8 12 11 33 0 14 0 20 0) (packN8 25 0 9 0 29 0 1 0)) (.nd (packN8 18 35 3 0 22 0 31 0) (packN8 7 0 16 0 27 0 5 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 26 23 0 20 0 28 0) (packN8 22 0 25 0 1 0 16 0)) (.nd (packN8 8 14 3 0 32 0 18 0) (packN8 30 0 11 0 9 0 6 0))) (.nd (.nd (packN8 29 17 12 0 21 0 5 0) (packN8 31 0 24 0 4 0 13 0)) (.nd (packN8 19 35 2 0 33 0 15 0) (packN8 7 0 34 0 10 0 27 0)))), s0 := (.nd (.nd (.nd (packN8 12 31 21 0 9 0 1 0) (packN8 16 0 32 0 19 0 33 0)) (.nd (packN8 14 27 13 0 11 0 3 0) (packN8 5 0 17 0 15 0 7 0))) (.nd (.nd (packN8 6 26 29 0 4 0 30 0) (packN8 10 0 20 0 25 0 34 0)) (.nd (packN8 8 0 18 0 23 0 28 0) (packN8 2 0 35 0 22 0 24 0)))), v1 := (.nd (.nd (.nd (packN8 0 19 4 0 34 0 30 0) (packN8 10 0 24 0 13 0 15 0)) (.nd (packN8 2 6 26 0 21 0 23 0) (packN8 32 0 28 0 17 0 8 0))) (.nd (.nd (packN8 1 7 27 0 22 0 18 0) (packN8 9 0 35 0 12 0 20 0)) (.nd (packN8 3 11 25 0 14 0 16 0) (packN8 33 0 29 0 5 0 31 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 6 27 0 30 0 20 0) (packN8 16 0 29 0 13 0 22 0)) (.nd (packN8 2 8 25 0 4 0 18 0) (packN8 34 0 9 0 11 0 24 0))) (.nd (.nd (packN8 1 7 14 0 5 0 19 0) (packN8 15 0 10 0 12 0 23 0)) (.nd (packN8 3 21 32 0 35 0 17 0) (packN8 33 0 26 0 28 0 31 0)))), s1 := (.nd (.nd (.nd (packN8 1 33 15 0 31 0 35 0) (packN8 27 0 8 0 17 0 29 0)) (.nd (packN8 3 22 23 0 9 0 25 0) (packN8 11 0 21 0 13 0 18 0))) (.nd (.nd (packN8 2 34 5 0 32 0 24 0) (packN8 4 0 14 0 12 0 30 0)) (.nd (.nd (packN4 10 28 7 0) (.nd (.lf 0) (packN2 26 0))) (packN8 6 0 16 0 20 0 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 13 2 0 24 0 34 0) (packN8 17 0 15 0 10 0 26 0)) (.nd (packN8 28 8 32 0 23 0 30 0) (packN8 6 0 4 0 21 0 19 0))) (.nd (.nd (packN8 5 1 25 0 12 0 35 0) (packN8 18 0 3 0 33 0 14 0)) (.nd (packN8 16 7 27 0 22 0 31 0) (packN8 29 0 11 0 9 0 20 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 18 3 0 34 0 8 0) (packN8 22 0 31 0 9 0 2 0)) (.nd (packN8 16 24 5 0 12 0 28 0) (packN8 6 0 11 0 29 0 26 0))) (.nd (.nd (packN8 33 13 4 0 15 0 17 0) (packN8 1 0 14 0 32 0 7 0)) (.nd (packN8 21 25 30 0 23 0 19 0) (packN8 35 0 10 0 20 0 27 0)))), s2 := (.nd (.nd (.nd (packN8 5 27 17 0 7 0 12 0) (packN8 11 0 13 0 23 0 16 0)) (.nd (packN8 25 35 6 0 33 0 14 0) (packN8 29 0 10 0 19 0 31 0))) (.nd (.nd (packN8 8 21 18 0 2 0 32 0) (packN8 28 0 9 0 1 0 24 0)) (.nd (packN8 4 30 20 0 34 0 15 0) (.nd (.nd (.lf 0) (packN2 22 0)) (packN4 3 0 26 0))))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_1_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_1 sfItw_25_1 sfC_25_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_25_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_1 (by decide))) := extend_tree_nz (by decide) sfHor_25 sfTw_25_1 sfTr_25_1_e sfTr_25_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_25_2 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 8 19 0 17 4 15 0) (packN8 23 2 21 0 13 6 10 0)) (.nd (packN8 1 7 14 0 18 5 22 0) (packN8 16 3 20 0 12 11 9 0))), v0Inv := (.nd (.nd (packN8 0 3 16 0 20 11 7 0) (packN8 18 5 14 0 22 13 9 0)) (.nd (packN8 1 4 15 0 21 10 6 0) (packN8 19 8 23 0 17 2 12 0))), s0 := (.nd (.nd (packN8 1 17 7 0 5 15 19 0) (packN8 3 13 9 0 11 10 21 0)) (.nd (packN8 23 18 8 0 6 20 12 0) (.nd (.nd (packN2 4 14) (.lf 0)) (packN4 2 16 22 0)))), v1 := (.nd (.nd (packN8 0 19 15 0 4 8 17 0) (packN8 10 13 21 0 2 6 23 0)) (.nd (packN8 5 20 16 0 9 1 12 0) (packN8 11 3 22 0 14 7 18 0))), v1Inv := (.nd (.nd (packN8 0 9 20 0 4 17 13 0) (packN8 6 15 2 0 22 11 7 0)) (.nd (packN8 21 12 5 0 1 10 18 0) (packN8 19 16 3 0 23 14 8 0))), s1 := (.nd (.nd (packN8 5 21 1 0 9 13 23 0) (packN8 14 19 11 0 7 17 15 0)) (.nd (packN8 6 12 2 0 10 22 3 0) (packN8 8 20 4 0 0 18 16 0))), v2 := (.nd (.nd (packN8 0 17 6 0 13 21 10 0) (packN8 2 19 8 0 4 23 15 0)) (.nd (packN8 12 7 18 0 14 11 3 0) (packN8 1 9 20 0 16 22 5 0))), v2Inv := (.nd (.nd (packN8 0 7 10 0 6 11 1 0) (packN8 2 9 12 0 8 23 5 0)) (.nd (packN8 3 16 19 0 15 20 4 0) (packN8 13 18 21 0 17 22 14 0))), s2 := (.nd (.nd (packN8 12 6 20 0 16 10 2 0) (packN8 1 8 3 0 18 0 4 0)) (.nd (packN8 13 7 21 0 17 11 14 0) (packN8 15 9 23 0 19 22 5 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_2_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_2 sfItw_25_2 sfC_25_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 13 24 0 9 0 16 0) (packN8 27 0 29 0 3 0 28 0)) (.nd (packN8 10 23 19 0 1 0 5 0) (packN8 20 0 22 0 30 0 26 0))) (.nd (.nd (packN8 11 18 31 0 8 0 4 0) (packN8 15 0 34 0 25 0 33 0)) (.nd (packN8 32 12 7 0 2 0 6 0) (packN8 21 0 17 0 35 0 14 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 3 24 0 9 0 16 0) (packN8 25 0 6 0 35 0 28 0)) (.nd (packN8 11 21 33 0 2 0 30 0) (packN8 27 0 22 0 31 0 14 0))) (.nd (.nd (packN8 10 29 23 0 8 0 13 0) (packN8 26 0 7 0 32 0 20 0)) (.nd (packN8 12 15 18 0 1 0 4 0) (packN8 19 0 34 0 5 0 17 0)))), s0 := (.nd (.nd (.nd (packN8 11 27 4 0 1 0 31 0) (.nd (packN4 5 0 21 0) (.nd (.lf 0) (packN2 33 0)))) (.nd (packN8 3 22 23 0 32 0 14 0) (packN8 28 0 17 0 13 0 35 0))) (.nd (.nd (packN8 2 26 16 0 8 0 30 0) (packN8 6 0 9 0 18 0 34 0)) (.nd (packN8 25 24 7 0 10 0 15 0) (packN8 29 0 12 0 20 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 35 31 0 7 0 19 0) (packN8 17 0 10 0 16 0 32 0)) (.nd (packN8 6 27 4 0 3 0 13 0) (packN8 24 0 21 0 29 0 11 0))) (.nd (.nd (packN8 1 34 26 0 8 0 20 0) (packN8 12 0 22 0 28 0 33 0)) (.nd (packN8 18 5 9 0 15 0 25 0) (packN8 2 0 14 0 30 0 23 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 28 12 0 9 0 6 0) (packN8 18 0 25 0 5 0 13 0)) (.nd (packN8 7 33 3 0 20 0 17 0) (packN8 2 0 21 0 23 0 15 0))) (.nd (.nd (packN8 1 29 4 0 19 0 27 0) (packN8 35 0 22 0 26 0 14 0)) (.nd (packN8 10 32 24 0 30 0 34 0) (packN8 8 0 31 0 11 0 16 0)))), s1 := (.nd (.nd (.nd (packN8 1 33 28 0 3 0 2 0) (packN8 9 0 13 0 24 0 29 0)) (.nd (packN8 7 27 17 0 22 0 4 0) (packN8 18 0 21 0 19 0 31 0))) (.nd (.nd (packN8 6 11 12 0 10 0 32 0) (.nd (.nd (.lf 0) (packN2 14 0)) (packN4 25 0 30 0))) (.nd (packN8 15 34 20 0 23 0 5 0) (packN8 8 0 35 0 16 0 26 0)))), v2 := (.nd (.nd (.nd (packN8 0 16 1 0 17 0 32 0) (packN8 4 0 18 0 26 0 14 0)) (.nd (packN8 6 33 12 0 24 0 9 0) (packN8 10 0 8 0 28 0 22 0))) (.nd (.nd (packN8 7 21 13 0 29 0 31 0) (packN8 3 0 30 0 27 0 15 0)) (.nd (packN8 11 34 19 0 25 0 2 0) (packN8 5 0 20 0 35 0 23 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 24 32 0 22 0 10 0) (packN8 4 0 23 0 18 0 14 0)) (.nd (packN8 27 35 20 0 6 0 12 0) (packN8 2 0 30 0 28 0 21 0))) (.nd (.nd (packN8 16 34 8 0 26 0 11 0) (packN8 7 0 33 0 17 0 9 0)) (.nd (packN8 5 15 19 0 3 0 13 0) (packN8 1 0 31 0 29 0 25 0)))), s2 := (.nd (.nd (.nd (packN8 7 31 21 0 20 0 25 0) (packN8 3 0 32 0 19 0 35 0)) (.nd (packN8 14 0 30 0 5 0 27 0) (packN8 11 0 23 0 15 0 8 0))) (.nd (.nd (packN8 13 34 29 0 2 0 26 0) (packN8 17 0 33 0 12 0 24 0)) (.nd (packN8 10 1 18 0 4 0 28 0) (packN8 6 0 16 0 22 0 9 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_2_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_2 sfItw_25_2 sfC_25_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_25_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_2 (by decide))) := extend_tree_nz (by decide) sfHor_25 sfTw_25_2 sfTr_25_2_e sfTr_25_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_25_3 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 17 0 9 19 6 0) (packN8 20 5 23 0 7 13 22 0)) (.nd (packN8 11 4 16 0 2 14 1 0) (packN8 21 10 18 0 8 12 15 0))), v0Inv := (.nd (.nd (packN8 0 9 7 0 17 2 23 0) (packN8 5 11 19 0 12 14 21 0)) (.nd (packN8 13 8 4 0 18 3 22 0) (packN8 16 20 1 0 6 10 15 0))), s0 := (.nd (.nd (.nd (packN4 11 23 17 0) (.nd (packN2 5 21) (.lf 0))) (packN8 7 6 19 0 1 15 13 0)) (.nd (packN8 22 16 2 0 10 9 12 0) (packN8 4 14 20 0 8 18 3 0))), v1 := (.nd (.nd (packN8 0 22 8 0 10 20 7 0) (packN8 6 18 4 0 2 14 12 0)) (.nd (packN8 5 17 9 0 3 15 19 0) (packN8 11 13 16 0 1 21 23 0))), v1Inv := (.nd (.nd (packN8 0 11 8 0 10 20 14 0) (packN8 6 18 4 0 2 16 22 0)) (.nd (packN8 7 17 9 0 1 23 19 0) (packN8 5 13 3 0 12 15 21 0))), s1 := (.nd (.nd (packN8 5 7 9 0 16 15 23 0) (packN8 1 13 3 0 11 17 21 0)) (.nd (packN8 8 18 4 0 6 0 20 0) (packN8 2 12 10 0 19 22 14 0))), v2 := (.nd (.nd (packN8 0 9 5 0 11 16 8 0) (packN8 13 22 12 0 2 6 19 0)) (.nd (packN8 1 10 17 0 23 15 20 0) (packN8 4 21 3 0 14 7 18 0))), v2Inv := (.nd (.nd (packN8 0 20 12 0 3 13 10 0) (packN8 6 15 17 0 22 18 7 0)) (.nd (packN8 1 9 16 0 8 19 2 0) (packN8 11 14 4 0 23 5 21 0))), s2 := (.nd (.nd (packN8 1 15 20 0 11 19 3 0) (packN8 14 9 22 0 7 21 5 0)) (.nd (packN8 13 12 10 0 17 16 4 0) (packN8 8 18 23 0 0 2 6 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_3_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_3 sfItw_25_3 sfC_25_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_3_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 21 24 0 23 0 4 0) (packN8 34 0 13 0 2 0 19 0)) (.nd (packN8 26 17 30 0 6 0 32 0) (packN8 28 0 8 0 10 0 15 0))) (.nd (.nd (packN8 5 22 29 0 11 0 25 0) (packN8 27 0 1 0 9 0 14 0)) (.nd (packN8 33 12 18 0 7 0 20 0) (packN8 35 0 3 0 31 0 16 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 26 31 0 22 0 16 0) (packN8 24 0 27 0 35 0 6 0)) (.nd (packN8 12 4 19 0 14 0 2 0) (packN8 10 0 33 0 29 0 18 0))) (.nd (.nd (packN8 21 3 34 0 13 0 25 0) (packN8 1 0 32 0 20 0 17 0)) (.nd (packN8 23 7 28 0 9 0 5 0) (packN8 11 0 8 0 30 0 15 0)))), s0 := (.nd (.nd (.nd (packN8 5 20 21 0 3 0 29 0) (.nd (packN4 25 0 19 0) (.nd (.lf 0) (packN2 35 0)))) (.nd (packN8 9 27 13 0 31 0 33 0) (packN8 7 0 17 0 15 0 18 0))) (.nd (.nd (packN8 8 34 12 0 10 0 32 0) (packN8 26 0 22 0 1 0 30 0)) (.nd (packN8 4 23 14 0 6 0 28 0) (packN8 2 0 11 0 16 0 24 0)))), v1 := (.nd (.nd (.nd (packN8 0 30 8 0 26 0 2 0) (packN8 4 0 23 0 17 0 13 0)) (.nd (packN8 10 32 19 0 6 0 15 0) (packN8 21 0 34 0 28 0 24 0))) (.nd (.nd (packN8 11 31 7 0 27 0 3 0) (packN8 9 0 22 0 16 0 25 0)) (.nd (packN8 5 33 12 0 18 0 20 0) (packN8 14 0 1 0 29 0 35 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 34 13 0 16 0 30 0) (packN8 4 0 27 0 19 0 14 0)) (.nd (packN8 24 22 11 0 2 0 8 0) (packN8 10 0 21 0 7 0 32 0))) (.nd (.nd (packN8 23 35 12 0 5 0 29 0) (packN8 3 0 6 0 28 0 15 0)) (.nd (packN8 25 31 18 0 1 0 9 0) (packN8 17 0 20 0 26 0 33 0)))), s1 := (.nd (.nd (.nd (packN8 11 33 28 0 7 0 35 0) (packN8 9 0 13 0 23 0 29 0)) (.nd (packN8 3 1 17 0 5 0 27 0) (packN8 18 0 34 0 26 0 31 0))) (.nd (.nd (packN8 2 0 16 0 21 0 24 0) (packN8 4 0 14 0 25 0 8 0)) (.nd (packN8 15 30 12 0 10 0 6 0) (packN8 19 0 22 0 20 0 32 0)))), v2 := (.nd (.nd (.nd (packN8 0 21 15 0 2 0 19 0) (packN8 17 0 4 0 24 0 30 0)) (.nd (packN8 6 28 32 0 13 0 26 0) (packN8 34 0 23 0 10 0 8 0))) (.nd (.nd (packN8 1 33 27 0 14 0 31 0) (packN8 29 0 16 0 3 0 9 0)) (.nd (packN8 5 7 11 0 12 0 25 0) (packN8 35 0 18 0 22 0 20 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 18 21 0 30 0 12 0) (packN8 20 0 31 0 11 0 34 0)) (.nd (packN8 8 6 23 0 14 0 26 0) (packN8 2 0 15 0 9 0 28 0))) (.nd (.nd (packN8 1 33 4 0 29 0 27 0) (packN8 3 0 32 0 10 0 5 0)) (.nd (packN8 13 7 24 0 19 0 17 0) (packN8 35 0 22 0 16 0 25 0)))), s2 := (.nd (.nd (.nd (packN8 1 11 23 0 20 0 3 0) (packN8 16 0 21 0 24 0 7 0)) (.nd (packN8 14 35 19 0 22 0 25 0) (packN8 5 0 15 0 13 0 9 0))) (.nd (.nd (packN8 6 28 29 0 8 0 30 0) (packN8 17 0 33 0 12 0 34 0)) (.nd (packN8 10 2 31 0 4 0 32 0) (.nd (.nd (.lf 0) (packN2 18 0)) (packN4 27 0 26 0))))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_3_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_3 sfItw_25_3 sfC_25_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_25_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_3 (by decide))) := extend_tree_nz (by decide) sfHor_25 sfTw_25_3 sfTr_25_3_e sfTr_25_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_25_4 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 6 21 0 23 13 4 0) (packN8 2 10 8 0 15 19 17 0)) (.nd (packN8 1 11 9 0 16 20 12 0) (packN8 22 18 3 0 14 7 5 0))), v0Inv := (.nd (.nd (packN8 0 5 10 0 12 21 13 0) (packN8 2 19 18 0 16 3 7 0)) (.nd (packN8 1 14 9 0 15 8 20 0) (packN8 11 22 17 0 23 4 6 0))), s0 := (.nd (.nd (packN8 1 15 3 0 12 19 17 0) (packN8 22 13 18 0 11 23 21 0)) (.nd (packN8 2 5 8 0 6 9 20 0) (packN8 4 7 10 0 0 16 14 0))), v1 := (.nd (.nd (packN8 0 4 6 0 15 21 13 0) (packN8 23 17 19 0 2 8 10 0)) (.nd (packN8 11 16 18 0 7 1 5 0) (packN8 3 22 12 0 14 20 9 0))), v1Inv := (.nd (.nd (packN8 0 17 22 0 16 23 11 0) (packN8 6 9 14 0 8 19 7 0)) (.nd (packN8 21 18 15 0 13 20 12 0) (packN8 3 10 1 0 5 2 4 0))), s1 := (.nd (.nd (packN8 11 17 20 0 16 0 13 0) (packN8 14 19 9 0 18 21 6 0)) (.nd (packN8 8 22 4 0 10 1 5 0) (packN8 15 12 23 0 2 3 7 0))), v2 := (.nd (.nd (packN8 0 10 6 0 19 17 21 0) (packN8 4 2 8 0 13 23 15 0)) (.nd (packN8 5 3 7 0 14 18 20 0) (packN8 11 9 16 0 1 12 22 0))), v2Inv := (.nd (.nd (packN8 0 11 10 0 2 13 23 0) (packN8 18 21 16 0 8 15 5 0)) (.nd (packN8 7 20 19 0 1 12 6 0) (packN8 17 4 3 0 9 22 14 0))), s2 := (.nd (.nd (.nd (packN4 5 21 16 0) (.nd (packN2 11 15) (.lf 0))) (packN8 9 23 3 0 7 10 13 0)) (.nd (packN8 6 18 17 0 4 20 1 0) (packN8 2 14 19 0 8 12 22 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_4_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_4 sfItw_25_4 sfC_25_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 23 17 0 7 0 33 0) (packN8 31 0 2 0 24 0 22 0)) (.nd (packN8 6 4 13 0 9 0 14 0) (packN8 20 0 27 0 30 0 3 0))) (.nd (.nd (packN8 5 16 12 0 8 0 21 0) (packN8 32 0 34 0 25 0 10 0)) (.nd (packN8 26 11 1 0 29 0 15 0) (packN8 19 0 28 0 18 0 35 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 5 33 0 9 0 12 0) (packN8 34 0 6 0 17 0 23 0)) (.nd (packN8 20 21 15 0 29 0 3 0) (packN8 2 0 28 0 26 0 14 0))) (.nd (.nd (packN8 19 24 16 0 10 0 13 0) (packN8 1 0 25 0 18 0 11 0)) (.nd (packN8 30 31 7 0 35 0 22 0) (packN8 8 0 32 0 27 0 4 0)))), s0 := (.nd (.nd (.nd (packN8 5 20 4 0 9 0 25 0) (packN8 11 0 19 0 13 0 33 0)) (.nd (packN8 34 27 17 0 3 0 31 0) (packN8 26 0 10 0 15 0 18 0))) (.nd (.nd (packN8 2 21 12 0 29 0 30 0) (packN8 6 0 14 0 1 0 24 0)) (.nd (.nd (packN4 35 23 7 0) (.nd (.lf 0) (packN2 28 0))) (packN8 8 0 16 0 22 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 3 12 0 24 0 8 0) (packN8 21 0 29 0 11 0 26 0)) (.nd (packN8 2 27 22 0 30 0 13 0) (packN8 28 0 33 0 18 0 5 0))) (.nd (.nd (packN8 7 15 23 0 31 0 20 0) (packN8 16 0 34 0 6 0 25 0)) (.nd (packN8 9 32 17 0 10 0 14 0) (packN8 35 0 1 0 19 0 4 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 35 5 0 24 0 8 0) (packN8 31 0 25 0 16 0 6 0)) (.nd (packN8 2 21 14 0 11 0 28 0) (packN8 13 0 18 0 27 0 10 0))) (.nd (.nd (packN8 23 22 19 0 3 0 29 0) (packN8 30 0 4 0 26 0 20 0)) (.nd (packN8 32 7 15 0 12 0 34 0) (packN8 1 0 17 0 33 0 9 0)))), s1 := (.nd (.nd (.nd (packN8 7 0 28 0 20 0 31 0) (packN8 3 0 13 0 23 0 35 0)) (.nd (packN8 9 33 19 0 11 0 25 0) (packN8 18 0 17 0 26 0 10 0))) (.nd (.nd (packN8 8 1 29 0 21 0 5 0) (packN8 4 0 16 0 14 0 34 0)) (.nd (packN8 15 24 12 0 6 0 32 0) (packN8 2 0 22 0 27 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 9 2 0 25 0 22 0) (packN8 27 0 29 0 11 0 16 0)) (.nd (packN8 6 24 8 0 18 0 20 0) (packN8 33 0 35 0 19 0 5 0))) (.nd (.nd (packN8 1 4 3 0 13 0 21 0) (packN8 26 0 30 0 31 0 17 0)) (.nd (packN8 7 12 28 0 23 0 15 0) (packN8 32 0 34 0 14 0 10 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 7 28 0 18 0 34 0) (packN8 33 0 26 0 35 0 19 0)) (.nd (packN8 16 23 10 0 31 0 5 0) (packN8 2 0 24 0 15 0 21 0))) (.nd (.nd (packN8 1 6 29 0 32 0 8 0) (packN8 30 0 25 0 9 0 20 0)) (.nd (packN8 17 22 14 0 12 0 4 0) (packN8 3 0 11 0 27 0 13 0)))), s2 := (.nd (.nd (.nd (packN8 1 25 17 0 28 0 12 0) (.nd (packN4 24 0 15 0) (.nd (.lf 0) (packN2 29 0)))) (.nd (packN8 3 22 23 0 9 0 33 0) (packN8 7 0 21 0 2 0 35 0))) (.nd (.nd (packN8 6 32 5 0 4 0 13 0) (packN8 10 0 20 0 18 0 30 0)) (.nd (packN8 8 34 14 0 31 0 26 0) (packN8 27 0 11 0 16 0 19 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_4_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_4 sfItw_25_4 sfC_25_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_25_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_4 (by decide))) := extend_tree_nz (by decide) sfHor_25 sfTw_25_4 sfTr_25_4_e sfTr_25_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_25_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_6_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 21 8 0 6 4 19 0) (packN8 17 15 2 0 10 23 13 0)) (.nd (packN8 5 3 20 0 11 16 1 0) (packN8 12 22 7 0 9 18 14 0))), v0Inv := (.nd (.nd (packN8 0 21 8 0 20 9 3 0) (packN8 10 23 6 0 4 19 15 0)) (.nd (packN8 13 2 7 0 1 16 14 0) (packN8 17 12 5 0 11 22 18 0))), s0 := (.nd (.nd (packN8 5 23 20 0 16 2 6 0) (packN8 7 0 9 0 11 4 21 0)) (.nd (packN8 13 12 8 0 17 3 14 0) (packN8 15 1 10 0 19 18 22 0))), v1 := (.nd (.nd (packN8 0 17 10 0 8 19 4 0) (packN8 6 21 23 0 2 13 15 0)) (.nd (packN8 7 22 5 0 14 18 9 0) (packN8 1 20 11 0 3 12 16 0))), v1Inv := (.nd (.nd (packN8 0 15 4 0 12 19 23 0) (packN8 6 21 8 0 2 17 5 0)) (.nd (packN8 3 16 13 0 9 18 22 0) (packN8 7 20 11 0 1 10 14 0))), s1 := (.nd (.nd (.nd (packN4 7 17 14 0) (.nd (packN2 9 19) (.lf 0))) (packN8 3 13 5 0 1 21 2 0)) (.nd (packN8 8 22 15 0 23 20 12 0) (packN8 10 18 4 0 6 11 16 0))), v2 := (.nd (.nd (packN8 0 8 23 0 21 6 15 0) (packN8 2 4 19 0 10 17 13 0)) (.nd (packN8 1 3 12 0 16 18 20 0) (packN8 9 5 14 0 22 11 7 0))), v2Inv := (.nd (.nd (packN8 0 5 16 0 18 13 9 0) (packN8 2 21 6 0 20 7 11 0)) (.nd (packN8 1 22 3 0 19 4 14 0) (packN8 17 10 23 0 15 8 12 0))), s2 := (.nd (.nd (packN8 1 10 3 0 5 13 19 0) (packN8 9 17 22 0 18 23 15 0)) (.nd (packN8 2 11 21 0 6 16 7 0) (.nd (.nd (packN2 4 14) (.lf 0)) (packN4 8 12 20 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_6_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_6 sfItw_25_6 sfC_25_6_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_25_6_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 20 25 0 9 0 15 0) (packN8 28 0 2 0 12 0 32 0)) (.nd (packN8 17 18 6 0 11 0 21 0) (packN8 34 0 10 0 14 0 1 0))) (.nd (.nd (packN8 5 13 24 0 4 0 16 0) (packN8 35 0 3 0 19 0 31 0)) (.nd (packN8 29 30 7 0 23 0 33 0) (packN8 27 0 22 0 26 0 8 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 28 25 0 31 0 17 0) (packN8 9 0 32 0 12 0 4 0)) (.nd (packN8 20 6 34 0 22 0 15 0) (packN8 18 0 23 0 14 0 35 0))) (.nd (.nd (packN8 30 27 2 0 8 0 16 0) (packN8 1 0 26 0 33 0 3 0)) (.nd (packN8 21 5 13 0 10 0 7 0) (packN8 19 0 11 0 24 0 29 0)))), s0 := (.nd (.nd (.nd (packN8 5 31 21 0 20 0 6 0) (packN8 11 0 13 0 19 0 35 0)) (.nd (packN8 3 27 30 0 22 0 25 0) (.nd (packN4 7 0 15 0) (.nd (packN2 26 0) (.lf 0))))) (.nd (.nd (packN8 8 32 29 0 4 0 24 0) (packN8 17 0 33 0 18 0 28 0)) (.nd (packN8 10 34 14 0 23 0 9 0) (packN8 2 0 12 0 16 0 1 0)))), v1 := (.nd (.nd (.nd (packN8 0 23 1 0 14 0 8 0) (packN8 35 0 26 0 9 0 16 0)) (.nd (packN8 29 17 32 0 20 0 33 0) (packN8 25 0 19 0 5 0 34 0))) (.nd (.nd (packN8 11 18 2 0 15 0 3 0) (packN8 30 0 31 0 10 0 4 0)) (.nd (packN8 24 12 27 0 21 0 28 0) (packN8 13 0 7 0 6 0 22 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 18 28 0 24 0 3 0) (packN8 29 0 10 0 35 0 27 0)) (.nd (packN8 17 30 33 0 13 0 20 0) (packN8 15 0 31 0 8 0 5 0))) (.nd (.nd (packN8 16 26 34 0 12 0 6 0) (packN8 14 0 11 0 7 0 2 0)) (.nd (packN8 25 4 22 0 1 0 19 0) (packN8 23 0 32 0 9 0 21 0)))), s1 := (.nd (.nd (.nd (packN8 11 27 4 0 3 0 35 0) (.nd (packN4 34 0 21 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 32 22 17 0 5 0 31 0) (packN8 1 0 23 0 15 0 25 0))) (.nd (.nd (packN8 2 28 12 0 10 0 13 0) (packN8 6 0 9 0 14 0 24 0)) (.nd (packN8 33 30 7 0 29 0 26 0) (packN8 8 0 18 0 20 0 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 20 22 0 34 0 15 0) (packN8 24 0 35 0 9 0 11 0)) (.nd (packN8 13 25 16 0 26 0 28 0) (packN8 30 0 4 0 14 0 18 0))) (.nd (.nd (packN8 1 32 17 0 33 0 27 0) (packN8 31 0 5 0 2 0 6 0)) (.nd (packN8 12 7 23 0 8 0 10 0) (packN8 29 0 3 0 21 0 19 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 33 18 0 11 0 4 0) (packN8 22 0 32 0 3 0 26 0)) (.nd (packN8 13 8 30 0 27 0 10 0) (packN8 29 0 16 0 14 0 6 0))) (.nd (.nd (packN8 1 9 17 0 12 0 34 0) (packN8 21 0 15 0 2 0 7 0)) (.nd (packN8 23 20 31 0 28 0 25 0) (packN8 35 0 19 0 24 0 5 0)))), s2 := (.nd (.nd (.nd (packN8 1 25 23 0 9 0 31 0) (packN8 3 0 32 0 24 0 10 0)) (.nd (packN8 14 33 19 0 11 0 8 0) (packN8 18 0 17 0 21 0 29 0))) (.nd (.nd (packN8 13 26 16 0 2 0 7 0) (packN8 4 0 22 0 12 0 34 0)) (.nd (packN8 15 5 20 0 6 0 28 0) (.nd (.nd (.lf 0) (packN2 35 0)) (packN4 27 0 30 0))))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_25_6_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_25 sfTw_25_6 sfItw_25_6 sfC_25_6_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_25_6 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 sfTw_25_6 (by decide))) := extend_tree_nz (by decide) sfHor_25 sfTw_25_6 sfTr_25_6_e sfTr_25_6_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_25_all (t : Fin 12) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_25) (twistFnT 12 (sfTwOf_25 t) (by decide))) := by
  have ht : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_25_0 m (by simpa using hm)
  · exact sfExt_25_1 m (by simpa using hm)
  · exact sfExt_25_2 m (by simpa using hm)
  · exact sfExt_25_3 m (by simpa using hm)
  · exact sfExt_25_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_25 sfTw_25_1 sfTw_25_5 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) rfl rfl rfl rfl (sfExt_25_1 m (by simpa using hm))
  · exact sfExt_25_6 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_25 sfTw_25_1 sfTw_25_7 (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 7 3 11 0 9 5 1 0)) (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 7 3 11 0 9 5 1 0)) rfl rfl rfl rfl (sfExt_25_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_25 sfTw_25_4 sfTw_25_8 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) rfl rfl rfl rfl (sfExt_25_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_25 sfTw_25_3 sfTw_25_9 (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 7 3 11 0 9 5 1 0)) (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 7 3 11 0 9 5 1 0)) rfl rfl rfl rfl (sfExt_25_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_25 sfTw_25_2 sfTw_25_10 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 5 9 1 0 3 7 11 0)) rfl rfl rfl rfl (sfExt_25_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_25 sfTw_25_1 sfTw_25_11 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_25_1 m (by simpa using hm))

end AlspachSixReg
