import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreHelper

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_9 : BTree Nat := (.nd (.nd (packN8 1 5 3 7 2 6 4 0) (packN8 5 1 7 3 6 2 0 4)) (.nd (packN8 3 7 5 1 4 0 6 2) (packN8 7 3 1 5 0 4 2 6)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_9_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_9_1 : BTree Nat := (packN8 1 5 3 7 2 6 4 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_9_2 : BTree Nat := (packN8 2 6 4 0 3 7 5 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_9_3 : BTree Nat := (packN8 3 7 5 1 4 0 6 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_9_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_9_5 : BTree Nat := (packN8 5 1 7 3 6 2 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_9_6 : BTree Nat := (packN8 6 2 0 4 7 3 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_9_7 : BTree Nat := (packN8 7 3 1 5 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_9 (t : Fin 8) : BTree Nat :=
  match t.val with
  | 0 => sfTw_9_0
  | 1 => sfTw_9_1
  | 2 => sfTw_9_2
  | 3 => sfTw_9_3
  | 4 => sfTw_9_4
  | 5 => sfTw_9_5
  | 6 => sfTw_9_6
  | _ => sfTw_9_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_9_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_9_0_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 25 16 13 29 18 6 9) (packN8 27 22 15 11 31 20 2 4)) (.nd (packN8 3 17 23 8 28 19 7 1) (packN8 30 21 14 10 24 12 26 5))), v0Inv := (.nd (.nd (packN8 0 8 25 7 30 22 23 5) (packN8 14 20 27 15 12 18 11 3)) (.nd (packN8 29 17 28 16 31 19 24 4) (packN8 1 21 26 2 13 9 10 6))), s0 := (.nd (.nd (packN8 3 23 11 16 5 12 13 31) (packN8 26 19 9 25 7 21 6 29)) (.nd (packN8 4 22 1 17 0 18 8 28) (packN8 27 20 10 30 2 15 14 24))), v1 := (.nd (.nd (packN8 0 6 18 25 27 11 9 20) (packN8 4 22 15 29 31 2 13 16)) (.nd (packN8 7 30 10 24 26 3 14 17) (packN8 28 19 12 21 23 1 5 8))), v1Inv := (.nd (.nd (packN8 0 30 31 25 2 28 11 3) (packN8 22 8 9 5 16 18 13 17)) (.nd (packN8 23 29 12 24 15 27 14 26) (packN8 21 19 20 4 1 7 10 6))), s1 := (.nd (.nd (packN8 7 8 0 29 28 17 9 27) (packN8 1 10 15 31 30 19 13 22)) (.nd (packN8 25 16 14 24 6 20 5 21) (packN8 2 11 3 26 4 18 12 23))), v2 := (.nd (.nd (packN8 0 15 22 2 4 18 25 16) (packN8 6 9 20 13 11 29 31 27)) (.nd (packN8 1 8 23 10 12 26 30 19) (packN8 3 17 28 21 14 5 7 24))), v2Inv := (.nd (.nd (packN8 0 28 17 31 4 10 5 11) (packN8 24 20 25 21 2 8 7 13)) (.nd (packN8 1 19 18 12 23 27 26 22) (packN8 3 29 6 30 15 9 16 14))), s2 := (.nd (.nd (packN8 1 19 9 0 12 28 11 25) (packN8 10 26 13 29 3 23 22 31)) (.nd (packN8 6 18 17 30 2 16 21 5) (packN8 4 27 14 24 15 20 8 7))), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_9_0_e : TransverseLayerDecomp 4 8 (by decide) (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_9 sfTw_9_0 sfItw_9_0 sfC_9_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_9_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 10 22 0 15 8 20 0) (packN8 6 14 18 0 13 19 5 0)) (.nd (packN8 1 9 23 0 12 16 4 0) (packN8 7 11 17 0 21 3 2 0))), v0Inv := (.nd (.nd (packN8 0 21 20 0 13 12 5 0) (packN8 15 10 16 0 2 8 18 0)) (.nd (packN8 1 11 17 0 14 7 6 0) (packN8 23 22 19 0 3 9 4 0))), s0 := (.nd (.nd (packN8 1 19 16 0 5 4 13 0) (packN8 10 17 9 0 7 23 11 0)) (.nd (packN8 6 20 14 0 2 22 21 0) (packN8 0 3 8 0 15 18 12 0))), v1 := (.nd (.nd (packN8 0 23 22 0 19 1 13 0) (packN8 2 12 15 0 3 9 21 0)) (.nd (packN8 7 20 14 0 11 17 5 0) (packN8 18 4 10 0 6 8 16 0))), v1Inv := (.nd (.nd (packN8 0 15 23 0 19 17 18 0) (packN8 2 3 11 0 7 8 9 0)) (.nd (packN8 20 21 22 0 13 14 12 0) (packN8 6 4 5 0 1 16 10 0))), s1 := (.nd (.nd (.nd (.nd (packN2 7 23) (.lf 0)) (packN4 1 12 4 0)) (packN8 18 19 13 0 22 14 15 0)) (.nd (packN8 17 9 8 0 21 16 5 0) (packN8 6 11 3 0 2 20 10 0))), v2 := (.nd (.nd (packN8 0 10 7 0 13 19 1 0) (packN8 6 21 3 0 15 17 12 0)) (.nd (packN8 5 18 4 0 8 22 9 0) (packN8 14 20 2 0 23 16 11 0))), v2Inv := (.nd (.nd (packN8 0 23 5 0 9 19 14 0) (packN8 11 17 16 0 2 21 3 0)) (.nd (packN8 12 22 13 0 1 18 4 0) (packN8 10 20 15 0 8 7 6 0))), s2 := (.nd (.nd (packN8 5 0 15 0 3 19 11 0) (packN8 1 21 18 0 14 17 13 0)) (.nd (packN8 9 16 12 0 6 20 8 0) (packN8 2 22 10 0 4 7 23 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_9_0_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_9 sfTw_9_0 sfItw_9_0 sfC_9_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_9_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_0 (by decide))) := extend_tree_zero (by decide) sfHor_9 sfTw_9_0 sfTr_9_0_e sfTr_9_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_9_1 : BTree Nat := (packN8 7 3 1 5 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_9_1_e : TreeLayerCert := { v0 := (.nd (packN8 0 12 13 2 6 8 3 4) (packN8 1 15 10 7 14 9 11 5)), v0Inv := (.nd (packN8 0 10 14 8 12 5 2 3) (packN8 1 11 15 4 6 7 13 9)), s0 := (.nd (packN8 1 9 5 15 7 3 14 13) (packN8 6 2 0 10 11 12 4 8)), v1 := (.nd (packN8 0 12 2 7 4 10 6 11) (packN8 3 9 5 14 1 15 13 8)), v1Inv := (.nd (packN8 0 15 2 8 4 10 6 13) (packN8 3 9 5 7 1 14 12 11)), s1 := (.nd (packN8 3 0 1 9 5 15 13 11) (packN8 2 10 6 12 4 8 14 7)), v2 := (.nd (packN8 0 12 2 1 6 13 11 14) (packN8 7 5 10 9 3 8 4 15)), v2Inv := (.nd (packN8 0 11 7 8 4 5 2 14) (packN8 12 13 9 10 3 6 1 15)), s2 := (.nd (packN8 7 1 12 5 10 11 3 15) (packN8 9 14 13 8 2 4 6 0)), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_9_1_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_9 sfTw_9_1 sfItw_9_1 sfC_9_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_9_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 6 0 22 4 18 0) (packN8 20 15 2 0 13 11 9 0)) (.nd (packN8 5 23 7 0 21 19 10 0) (packN8 17 12 3 0 14 8 1 0))), v0Inv := (.nd (.nd (packN8 0 16 23 0 20 2 19 0) (packN8 10 12 13 0 8 4 7 0)) (.nd (packN8 15 3 14 0 1 5 6 0) (packN8 11 21 22 0 9 17 18 0))), s0 := (.nd (.nd (.nd (.nd (packN2 5 23) (.lf 0)) (packN4 19 17 4 0)) (packN8 3 10 9 0 7 21 6 0)) (.nd (packN8 16 22 1 0 20 13 14 0) (packN8 18 11 8 0 2 15 12 0))), v1 := (.nd (.nd (packN8 0 13 2 0 11 20 22 0) (packN8 6 16 15 0 9 18 4 0)) (.nd (packN8 1 8 10 0 12 21 7 0) (packN8 3 19 14 0 17 23 5 0))), v1Inv := (.nd (.nd (packN8 0 18 17 0 14 20 5 0) (packN8 8 22 9 0 2 12 11 0)) (.nd (packN8 1 7 6 0 15 21 16 0) (packN8 3 19 4 0 13 23 10 0))), s1 := (.nd (.nd (packN8 1 19 16 0 5 21 9 0) (packN8 10 23 15 0 3 7 22 0)) (.nd (packN8 6 2 17 0 13 18 8 0) (packN8 11 20 12 0 4 0 14 0))), v2 := (.nd (.nd (packN8 0 13 16 0 2 9 22 0) (packN8 4 11 18 0 6 15 20 0)) (.nd (packN8 3 10 17 0 5 8 23 0) (packN8 1 14 19 0 21 7 12 0))), v2Inv := (.nd (.nd (packN8 0 8 21 0 2 14 15 0) (packN8 4 10 17 0 6 12 19 0)) (.nd (packN8 3 9 20 0 5 7 16 0) (packN8 1 11 18 0 23 13 22 0))), s2 := (.nd (.nd (packN8 3 17 15 0 1 12 13 0) (packN8 5 19 11 0 21 23 9 0)) (.nd (packN8 2 18 8 0 6 16 10 0) (packN8 4 22 14 0 0 20 7 0))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_9_1_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_9 sfTw_9_1 sfItw_9_1 sfC_9_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_9_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_1 (by decide))) := extend_tree_nz (by decide) sfHor_9 sfTw_9_1 sfTr_9_1_e sfTr_9_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_9_2 : BTree Nat := (packN8 6 2 0 4 7 3 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_9_2_e : TreeLayerCert := { v0 := (.nd (packN8 0 15 4 13 9 11 6 2) (packN8 1 14 12 8 3 10 7 5)), v0Inv := (.nd (packN8 0 13 4 5 14 11 6 9) (packN8 1 2 15 12 3 10 7 8)), s0 := (.nd (packN8 1 2 12 6 5 13 7 11) (packN8 9 3 0 8 4 10 15 14)), v1 := (.nd (packN8 0 2 15 4 9 11 13 6) (packN8 8 3 12 1 10 5 7 14)), v1Inv := (.nd (packN8 0 1 12 5 8 3 14 15) (packN8 13 2 11 6 9 10 7 4)), s1 := (.nd (packN8 8 9 1 13 3 15 14 0) (packN8 6 10 4 7 11 5 2 12)), v2 := (.nd (packN8 0 11 13 2 6 15 9 4) (packN8 3 8 14 10 5 1 12 7)), v2Inv := (.nd (packN8 0 9 14 7 12 13 2 5) (packN8 11 6 3 4 1 8 15 10)), s2 := (.nd (packN8 3 15 7 11 10 4 5 9) (packN8 2 12 13 14 6 8 0 1)), d0 := (.lf true), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_9_2_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_9 sfTw_9_2 sfItw_9_2 sfC_9_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_9_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 7 11 0 6 10 20 0) (packN8 2 8 16 0 4 14 18 0)) (.nd (packN8 3 15 19 0 5 9 17 0) (packN8 1 13 23 0 12 22 21 0))), v0Inv := (.nd (.nd (packN8 0 10 18 0 6 12 7 0) (packN8 2 14 20 0 4 23 22 0)) (.nd (packN8 3 13 21 0 5 15 19 0) (packN8 1 9 8 0 16 11 17 0))), s0 := (.nd (.nd (packN8 3 23 13 0 12 17 11 0) (packN8 1 21 9 0 5 0 22 0)) (.nd (packN8 6 18 14 0 4 7 10 0) (packN8 2 16 19 0 15 20 8 0))), v1 := (.nd (.nd (packN8 0 7 16 0 11 12 18 0) (packN8 9 10 22 0 13 19 3 0)) (.nd (packN8 1 2 17 0 14 20 4 0) (packN8 8 15 23 0 21 5 6 0))), v1Inv := (.nd (.nd (packN8 0 8 3 0 13 21 20 0) (packN8 17 12 18 0 15 10 5 0)) (.nd (packN8 1 9 2 0 23 7 6 0) (packN8 14 22 4 0 16 11 19 0))), s1 := (.nd (.nd (packN8 1 17 11 0 3 19 20 0) (packN8 10 4 15 0 7 23 13 0)) (.nd (packN8 9 22 8 0 0 16 21 0) (packN8 6 5 14 0 2 18 12 0))), v2 := (.nd (.nd (packN8 0 17 20 0 23 5 18 0) (packN8 4 12 22 0 14 16 11 0)) (.nd (packN8 7 9 21 0 15 2 10 0) (packN8 1 13 19 0 6 8 3 0))), v2Inv := (.nd (.nd (packN8 0 22 23 0 2 8 18 0) (packN8 21 12 13 0 7 10 6 0)) (.nd (packN8 3 16 17 0 20 9 19 0) (packN8 15 11 14 0 1 4 5 0))), s2 := (.nd (.nd (.nd (.nd (packN2 7 8) (.lf 0)) (packN4 1 21 13 0)) (packN8 16 10 11 0 20 19 6 0)) (.nd (packN8 23 9 12 0 2 22 5 0) (packN8 17 18 3 0 4 15 14 0))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_9_2_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_9 sfTw_9_2 sfItw_9_2 sfC_9_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_9_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_2 (by decide))) := extend_tree_nz (by decide) sfHor_9 sfTw_9_2 sfTr_9_2_e sfTr_9_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_9_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_9_4_e : TreeLayerCert := { v0 := (.nd (packN8 0 2 13 15 9 11 4 6) (packN8 1 10 8 3 12 14 7 5)), v0Inv := (.nd (packN8 0 5 6 3 8 9 14 11) (packN8 1 2 15 4 13 10 7 12)), s0 := (.nd (packN8 1 4 7 13 10 11 5 15) (packN8 9 12 0 8 6 14 2 3)), v1 := (.nd (packN8 0 2 9 6 11 4 13 15) (packN8 3 5 10 7 8 1 14 12)), v1Inv := (.nd (packN8 0 3 10 15 8 5 12 7) (packN8 11 4 9 6 1 2 13 14)), s1 := (.nd (packN8 3 9 1 0 5 13 7 2) (packN8 6 10 4 14 11 8 15 12)), v2 := (.nd (packN8 0 13 4 6 11 9 2 15) (packN8 7 5 3 10 12 14 1 8)), v2Inv := (.nd (packN8 0 15 4 3 6 13 12 11) (packN8 7 10 9 8 5 2 1 14)), s2 := (.nd (packN8 7 0 3 4 1 15 10 6) (packN8 13 14 9 5 2 12 11 8)), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_9_4_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_9 sfTw_9_4 sfItw_9_4 sfC_9_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_9_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 7 10 0 15 5 23 0) (packN8 9 1 17 0 22 21 11 0)) (.nd (packN8 8 6 18 0 14 13 3 0) (packN8 12 4 16 0 2 20 19 0))), v0Inv := (.nd (.nd (packN8 0 11 1 0 19 23 3 0) (packN8 7 9 8 0 17 6 5 0)) (.nd (packN8 18 10 2 0 20 22 21 0) (packN8 13 15 14 0 16 12 4 0))), s0 := (.nd (.nd (packN8 8 23 9 0 5 0 15 0) (packN8 10 17 18 0 1 2 22 0)) (.nd (packN8 4 16 12 0 13 20 21 0) (packN8 11 7 19 0 6 3 14 0))), v1 := (.nd (.nd (packN8 0 23 11 0 4 19 1 0) (packN8 2 17 16 0 13 6 10 0)) (.nd (packN8 3 22 8 0 12 18 9 0) (packN8 7 20 21 0 14 5 15 0))), v1Inv := (.nd (.nd (packN8 0 10 9 0 4 19 5 0) (packN8 2 21 14 0 22 17 7 0)) (.nd (packN8 12 18 13 0 23 11 6 0) (packN8 1 20 8 0 3 16 15 0))), s1 := (.nd (.nd (packN8 3 21 16 0 12 19 13 0) (packN8 7 6 15 0 5 17 11 0)) (.nd (packN8 9 20 10 0 0 1 14 0) (packN8 2 18 8 0 4 22 23 0))), v2 := (.nd (.nd (packN8 0 20 3 0 17 13 22 0) (packN8 2 11 16 0 14 15 18 0)) (.nd (packN8 1 12 4 0 9 8 21 0) (packN8 5 10 19 0 6 7 23 0))), v2Inv := (.nd (.nd (packN8 0 10 21 0 9 16 17 0) (packN8 2 14 19 0 7 12 6 0)) (.nd (packN8 1 4 5 0 3 13 20 0) (packN8 8 11 18 0 23 15 22 0))), s2 := (.nd (.nd (packN8 1 19 15 0 16 12 11 0) (packN8 5 23 13 0 3 21 6 0)) (.nd (packN8 2 9 14 0 17 18 8 0) (packN8 4 22 10 0 0 20 7 0))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_9_4_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_9 sfTw_9_4 sfItw_9_4 sfC_9_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_9_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 sfTw_9_4 (by decide))) := extend_tree_nz (by decide) sfHor_9 sfTw_9_4 sfTr_9_4_e sfTr_9_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_9_all (t : Fin 8) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_9) (twistFnT 8 (sfTwOf_9 t) (by decide))) := by
  have ht : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_9_0 m (by simpa using hm)
  · exact sfExt_9_1 m (by simpa using hm)
  · exact sfExt_9_2 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_9 sfTw_9_1 sfTw_9_3 (packN8 0 4 6 2 3 7 1 5) (packN8 0 4 6 2 3 7 1 5) rfl rfl rfl rfl (sfExt_9_1 m (by simpa using hm))
  · exact sfExt_9_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_9 sfTw_9_1 sfTw_9_5 (packN8 0 4 2 6 5 1 7 3) (packN8 0 4 2 6 5 1 7 3) rfl rfl rfl rfl (sfExt_9_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_9 sfTw_9_2 sfTw_9_6 (packN8 0 4 6 2 3 7 1 5) (packN8 0 4 6 2 3 7 1 5) rfl rfl rfl rfl (sfExt_9_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_9 sfTw_9_1 sfTw_9_7 (packN8 0 4 6 2 7 3 5 1) (packN8 0 4 6 2 7 3 5 1) rfl rfl rfl rfl (sfExt_9_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_10 : BTree Nat := (.nd (.nd (.nd (.nd (packN4 1 6 5 0) (.nd (.lf 0) (packN2 7 0))) (packN8 2 0 3 0 4 0 8 0)) (.nd (.nd (packN4 3 2 7 0) (.nd (packN2 5 0) (.lf 0))) (packN8 4 0 8 0 6 0 1 0))) (.nd (.nd (packN8 2 7 3 0 1 0 8 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 5 0 6 0))) (.nd (packN8 6 5 1 0 8 0 3 0) (.nd (packN4 7 0 2 0) (.nd (.lf 0) (packN2 4 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_10_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 0 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_10_1 : BTree Nat := (.nd (.nd (packN4 1 6 5 0) (.nd (.lf 0) (packN2 7 0))) (packN8 2 0 3 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_10_2 : BTree Nat := (.nd (packN8 2 7 3 0 1 0 8 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 5 0 6 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_10_3 : BTree Nat := (.nd (.nd (packN4 3 2 7 0) (.nd (packN2 5 0) (.lf 0))) (packN8 4 0 8 0 6 0 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_10_4 : BTree Nat := (.nd (packN8 4 0 8 0 3 0 1 0) (packN8 5 0 6 0 7 0 2 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_10_5 : BTree Nat := (.nd (packN8 5 1 6 0 4 0 2 0) (.nd (packN4 3 0 7 0) (.nd (packN2 8 0) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_10_6 : BTree Nat := (.nd (packN8 6 5 1 0 8 0 3 0) (.nd (packN4 7 0 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_10_7 : BTree Nat := (.nd (packN8 7 3 2 0 6 0 4 0) (.nd (.nd (packN2 8 0) (.lf 0)) (packN4 1 0 5 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_10_8 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 7 0 5 0)) (packN8 6 0 1 0 2 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_10 (t : Fin 9) : BTree Nat :=
  match t.val with
  | 0 => sfTw_10_0
  | 1 => sfTw_10_1
  | 2 => sfTw_10_2
  | 3 => sfTw_10_3
  | 4 => sfTw_10_4
  | 5 => sfTw_10_5
  | 6 => sfTw_10_6
  | 7 => sfTw_10_7
  | _ => sfTw_10_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_10_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 0 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_10_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 21 20 0 14 0 5 0) (packN8 34 0 16 0 6 0 28 0)) (.nd (packN8 8 18 17 0 12 0 30 0) (packN8 26 0 1 0 27 0 25 0))) (.nd (.nd (packN8 2 24 11 0 13 0 32 0) (packN8 35 0 10 0 33 0 19 0)) (.nd (packN8 7 9 15 0 3 0 31 0) (packN8 23 0 4 0 29 0 22 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 25 20 0 2 0 33 0) (packN8 23 0 16 0 10 0 28 0)) (.nd (packN8 1 4 34 0 21 0 6 0) (packN8 12 0 31 0 8 0 26 0))) (.nd (.nd (packN8 22 13 18 0 35 0 30 0) (packN8 24 0 32 0 9 0 15 0)) (.nd (packN8 11 5 29 0 17 0 14 0) (packN8 3 0 7 0 19 0 27 0)))), s0 := (.nd (.nd (.nd (packN8 2 30 10 0 7 0 18 0) (packN8 5 0 11 0 3 0 19 0)) (.nd (packN8 8 35 9 0 1 0 23 0) (packN8 33 0 21 0 13 0 31 0))) (.nd (.nd (.nd (packN4 4 27 15 0) (.nd (.lf 0) (packN2 22 0))) (packN8 32 0 24 0 12 0 20 0)) (.nd (packN8 6 26 25 0 17 0 29 0) (packN8 34 0 14 0 16 0 28 0)))), v1 := (.nd (.nd (.nd (packN8 0 12 31 0 21 0 28 0) (packN8 8 0 9 0 17 0 34 0)) (.nd (packN8 7 5 19 0 20 0 30 0) (packN8 32 0 2 0 13 0 24 0))) (.nd (.nd (packN8 1 14 22 0 18 0 27 0) (packN8 35 0 11 0 16 0 25 0)) (.nd (packN8 6 3 10 0 26 0 33 0) (packN8 23 0 29 0 4 0 15 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 6 13 0 4 0 30 0) (packN8 15 0 10 0 32 0 24 0)) (.nd (packN8 22 28 9 0 19 0 11 0) (packN8 3 0 17 0 33 0 26 0))) (.nd (.nd (packN8 1 27 12 0 20 0 29 0) (packN8 34 0 8 0 14 0 23 0)) (.nd (packN8 35 5 18 0 21 0 25 0) (packN8 2 0 7 0 31 0 16 0)))), s1 := (.nd (.nd (.nd (packN8 1 23 13 0 35 0 15 0) (packN8 31 0 26 0 14 0 27 0)) (.nd (packN8 29 25 20 0 9 0 17 0) (packN8 8 0 19 0 5 0 33 0))) (.nd (.nd (packN8 7 34 16 0 11 0 24 0) (packN8 3 0 18 0 4 0 28 0)) (.nd (packN8 0 32 10 0 2 0 30 0) (packN8 6 0 21 0 12 0 22 0)))), v2 := (.nd (.nd (.nd (packN8 0 20 29 0 4 0 8 0) (packN8 12 0 28 0 26 0 10 0)) (.nd (packN8 15 18 31 0 16 0 14 0) (packN8 30 0 2 0 33 0 22 0))) (.nd (.nd (packN8 6 19 32 0 7 0 17 0) (packN8 21 0 1 0 24 0 13 0)) (.nd (packN8 9 27 34 0 25 0 11 0) (packN8 3 0 5 0 35 0 23 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 17 10 0 24 0 13 0) (packN8 8 0 32 0 4 0 20 0)) (.nd (packN8 22 19 34 0 28 0 12 0) (packN8 1 0 30 0 26 0 6 0))) (.nd (.nd (packN8 21 14 25 0 3 0 11 0) (packN8 23 0 5 0 29 0 16 0)) (.nd (packN8 7 15 33 0 27 0 35 0) (packN8 9 0 31 0 2 0 18 0)))), s2 := (.nd (.nd (.nd (packN8 6 31 25 0 17 0 33 0) (packN8 7 0 19 0 21 0 1 0)) (.nd (packN8 5 28 27 0 13 0 24 0) (packN8 15 0 23 0 11 0 3 0))) (.nd (.nd (packN8 2 35 14 0 12 0 26 0) (packN8 8 0 30 0 22 0 32 0)) (.nd (.nd (packN4 4 29 18 0) (.nd (packN2 10 0) (.lf 0))) (packN8 16 0 20 0 9 0 34 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_10_0_e : TransverseLayerDecomp 4 9 (by decide) (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 sfTw_10_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_10 sfTw_10_0 sfItw_10_0 sfC_10_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_10_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 26 12 4 24 1 14 0) (packN8 21 8 10 6 16 22 23 0)) (.nd (packN8 3 17 9 7 25 19 5 0) (packN8 18 2 11 0 15 13 20 0))), v0Inv := (.nd (.nd (packN8 0 6 18 4 24 15 8 0) (packN8 19 3 10 16 26 22 12 0)) (.nd (packN8 20 17 9 5 13 2 23 0) (packN8 1 21 11 0 25 14 7 0))), s0 := (.nd (.nd (packN8 3 15 2 25 7 26 9 0) (packN8 1 24 11 17 0 13 5 0)) (.nd (packN8 19 8 10 16 23 18 4 0) (packN8 21 22 14 0 6 20 12 0))), v1 := (.nd (.nd (packN8 0 12 4 18 25 15 7 0) (packN8 10 24 5 2 23 11 13 0)) (.nd (packN8 1 21 3 20 26 17 16 0) (packN8 19 6 8 0 22 9 14 0))), v1Inv := (.nd (.nd (packN8 0 13 11 18 8 25 16 0) (packN8 26 24 2 5 19 7 15 0)) (.nd (packN8 1 21 23 4 10 17 14 0) (packN8 9 3 22 0 12 6 20 0))), s1 := (.nd (.nd (packN8 1 13 7 6 3 2 21 0) (packN8 0 20 19 23 15 4 12 0)) (.nd (packN8 10 11 18 26 8 24 14 0) (packN8 5 25 9 0 16 22 17 0))), v2 := (.nd (.nd (packN8 0 22 12 20 26 4 17 0) (packN8 15 7 10 18 6 2 23 0)) (.nd (packN8 9 25 13 19 8 5 14 0) (packN8 24 1 16 0 3 11 21 0))), v2Inv := (.nd (.nd (packN8 0 11 5 3 20 24 8 0) (packN8 22 26 10 4 6 16 13 0)) (.nd (packN8 19 12 1 17 21 15 9 0) (packN8 7 25 23 0 18 14 2 0))), s2 := (.nd (.nd (packN8 9 17 6 26 5 19 13 0) (packN8 11 0 16 8 3 25 23 0)) (.nd (packN8 4 14 15 7 2 22 10 0) (packN8 12 18 20 0 1 21 24 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_10_0_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 sfTw_10_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_10 sfTw_10_0 sfItw_10_0 sfC_10_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_10_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 sfTw_10_0 (by decide))) := extend_tree_zero (by decide) sfHor_10 sfTw_10_0 sfTr_10_0_e sfTr_10_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_10_1 : BTree Nat := (.nd (packN8 2 7 3 0 1 0 8 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 5 0 6 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_10_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 17 7 0 5 0 10 0) (packN8 2 0 15 0 12 0 14 0)) (.nd (packN8 1 6 16 0 3 0 13 0) (packN8 8 0 9 0 4 0 11 0))), v0Inv := (.nd (.nd (packN8 0 9 3 0 7 0 6 0) (packN8 2 0 12 0 17 0 14 0)) (.nd (packN8 1 16 11 0 4 0 13 0) (packN8 5 0 15 0 8 0 10 0))), s0 := (.nd (.nd (packN8 1 15 5 0 7 0 4 0) (.nd (packN4 8 0 13 0) (.nd (.lf 0) (packN2 11 0)))) (.nd (packN8 2 6 10 0 3 0 14 0) (packN8 12 0 17 0 16 0 9 0))), v1 := (.nd (.nd (packN8 0 6 13 0 9 0 8 0) (packN8 10 0 1 0 14 0 17 0)) (.nd (packN8 2 3 4 0 12 0 16 0) (packN8 11 0 7 0 5 0 15 0))), v1Inv := (.nd (.nd (packN8 0 13 12 0 9 0 5 0) (packN8 1 0 2 0 16 0 6 0)) (.nd (packN8 10 14 4 0 7 0 8 0) (packN8 17 0 3 0 11 0 15 0))), s1 := (.nd (.nd (packN8 2 17 16 0 1 0 14 0) (packN8 10 0 11 0 3 0 5 0)) (.nd (packN8 7 15 12 0 13 0 4 0) (.nd (.nd (.lf 0) (packN2 9 0)) (packN4 8 0 6 0)))), v2 := (.nd (.nd (packN8 0 2 7 0 16 0 14 0) (packN8 1 0 8 0 12 0 4 0)) (.nd (packN8 9 11 6 0 13 0 3 0) (packN8 10 0 17 0 15 0 5 0))), v2Inv := (.nd (.nd (packN8 0 4 10 0 14 0 6 0) (packN8 16 0 3 0 9 0 12 0)) (.nd (packN8 2 11 1 0 15 0 5 0) (packN8 13 0 17 0 8 0 7 0))), s2 := (.nd (.nd (packN8 9 13 17 0 5 0 15 0) (packN8 11 0 16 0 8 0 3 0)) (.nd (packN8 10 14 1 0 2 0 12 0) (.nd (.nd (packN2 4 0) (.lf 0)) (packN4 6 0 7 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_10_1_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 sfTw_10_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_10 sfTw_10_1 sfItw_10_1 sfC_10_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_10_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 10 5 17 23 7 24 0) (packN8 11 18 12 6 19 25 4 0)) (.nd (packN8 2 9 3 26 20 16 21 0) (packN8 14 1 15 0 22 8 13 0))), v0Inv := (.nd (.nd (packN8 0 21 23 12 14 5 10 0) (packN8 1 18 16 25 26 7 3 0)) (.nd (packN8 19 24 17 22 8 13 15 0) (packN8 9 6 2 0 20 4 11 0))), s0 := (.nd (.nd (packN8 2 25 17 21 13 19 15 0) (packN8 11 1 9 6 0 5 23 0)) (.nd (packN8 7 26 18 8 3 4 10 0) (packN8 12 22 14 0 16 20 24 0))), v1 := (.nd (.nd (packN8 0 11 26 7 25 14 12 0) (packN8 2 15 22 3 18 8 16 0)) (.nd (packN8 1 9 23 4 24 5 13 0) (packN8 19 17 21 0 20 6 10 0))), v1Inv := (.nd (.nd (packN8 0 14 22 5 25 7 12 0) (packN8 2 6 15 8 23 10 20 0)) (.nd (packN8 1 19 17 4 21 11 13 0) (packN8 26 3 16 0 24 9 18 0))), s1 := (.nd (.nd (packN8 1 10 6 18 3 26 13 0) (packN8 19 20 11 23 7 21 5 0)) (.nd (packN8 2 14 15 24 8 12 16 0) (packN8 0 25 9 0 4 22 17 0))), v2 := (.nd (.nd (packN8 0 19 24 17 13 3 5 0) (packN8 12 21 8 20 25 15 1 0)) (.nd (packN8 9 18 7 11 22 6 4 0) (packN8 14 23 2 0 26 16 10 0))), v2Inv := (.nd (.nd (packN8 0 23 10 8 13 26 2 0) (packN8 11 17 15 7 21 5 3 0)) (.nd (packN8 14 24 1 6 12 18 4 0) (packN8 20 16 25 0 9 19 22 0))), s2 := (.nd (.nd (packN8 9 17 2 7 1 0 14 0) (packN8 5 21 19 24 15 25 13 0)) (.nd (packN8 10 11 12 26 4 23 22 0) (packN8 6 18 20 0 8 3 16 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_10_1_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 sfTw_10_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_10 sfTw_10_1 sfItw_10_1 sfC_10_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_10_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 sfTw_10_1 (by decide))) := extend_tree_nz (by decide) sfHor_10 sfTw_10_1 sfTr_10_1_e sfTr_10_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_10_4 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 7 0 5 0)) (packN8 6 0 1 0 2 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_10_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 3 0 5 0 16 0) (packN8 8 0 14 0 7 0 10 0)) (.nd (packN8 6 9 11 0 4 0 13 0) (packN8 2 0 17 0 12 0 1 0))), v0Inv := (.nd (.nd (packN8 0 12 2 0 5 0 7 0) (packN8 3 0 14 0 1 0 10 0)) (.nd (packN8 15 11 17 0 4 0 13 0) (packN8 8 0 9 0 6 0 16 0))), s0 := (.nd (.nd (packN8 6 13 2 0 7 0 3 0) (packN8 5 0 1 0 8 0 17 0)) (.nd (.nd (.nd (packN2 15 16) (.lf 0)) (packN4 4 0 10 0)) (packN8 11 0 14 0 12 0 9 0))), v1 := (.nd (.nd (packN8 0 6 9 0 7 0 10 0) (packN8 2 0 14 0 13 0 17 0)) (.nd (packN8 1 3 12 0 8 0 11 0) (packN8 16 0 5 0 4 0 15 0))), v1Inv := (.nd (.nd (packN8 0 3 5 0 7 0 9 0) (packN8 2 0 12 0 16 0 10 0)) (.nd (packN8 1 14 8 0 11 0 6 0) (packN8 17 0 13 0 4 0 15 0))), s1 := (.nd (.nd (packN8 1 7 13 0 9 0 14 0) (packN8 16 0 11 0 3 0 5 0)) (.nd (packN8 2 15 12 0 10 0 4 0) (.nd (.nd (.lf 0) (packN2 17 0)) (packN4 8 0 6 0)))), v2 := (.nd (.nd (packN8 0 8 13 0 10 0 1 0) (packN8 11 0 6 0 15 0 3 0)) (.nd (packN8 2 17 14 0 16 0 4 0) (packN8 9 0 7 0 12 0 5 0))), v2Inv := (.nd (.nd (packN8 0 5 16 0 13 0 7 0) (packN8 1 0 4 0 10 0 9 0)) (.nd (packN8 12 17 3 0 15 0 8 0) (packN8 14 0 2 0 11 0 6 0))), s2 := (.nd (.nd (packN8 2 15 17 0 3 0 13 0) (packN8 11 0 16 0 7 0 6 0)) (.nd (packN8 4 0 10 0 8 0 14 0) (packN8 5 0 9 0 1 0 12 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_10_4_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 sfTw_10_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_10 sfTw_10_4 sfItw_10_4 sfC_10_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_10_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 5 12 16 14 8 10 0) (packN8 11 13 24 26 20 6 18 0)) (.nd (packN8 2 4 21 25 23 7 9 0) (packN8 17 22 1 0 3 15 19 0))), v0Inv := (.nd (.nd (packN8 0 24 20 10 17 6 8 0) (packN8 1 14 12 26 22 19 4 0)) (.nd (packN8 11 3 13 25 16 9 18 0) (packN8 7 15 2 0 21 5 23 0))), s0 := (.nd (.nd (packN8 2 25 7 1 13 3 21 0) (packN8 11 19 9 0 15 8 23 0)) (.nd (packN8 10 14 18 26 4 24 22 0) (packN8 12 5 17 0 6 20 16 0))), v1 := (.nd (.nd (packN8 0 20 5 10 24 26 4 0) (packN8 2 22 6 9 12 16 21 0)) (.nd (packN8 1 19 8 11 15 17 7 0) (packN8 25 23 3 0 14 13 18 0))), v1Inv := (.nd (.nd (packN8 0 22 9 4 12 16 6 0) (packN8 2 15 24 20 10 18 7 0)) (.nd (packN8 1 21 26 3 8 14 23 0) (packN8 11 17 25 0 13 19 5 0))), s1 := (.nd (.nd (packN8 1 13 6 15 7 19 14 0) (packN8 25 20 11 17 3 23 5 0)) (.nd (packN8 2 16 0 24 8 18 10 0) (packN8 4 22 9 0 21 26 12 0))), v2 := (.nd (.nd (packN8 0 4 12 21 8 10 20 0) (packN8 5 7 14 6 15 25 24 0)) (.nd (packN8 3 1 13 23 17 19 26 0) (packN8 2 16 11 0 9 22 18 0))), v2Inv := (.nd (.nd (packN8 0 19 4 14 16 12 8 0) (packN8 3 15 20 13 26 23 10 0)) (.nd (packN8 17 5 7 22 2 24 9 0) (packN8 1 21 11 0 18 25 6 0))), s2 := (.nd (.nd (packN8 3 10 17 18 1 26 13 0) (packN8 8 4 19 24 0 21 11 0)) (.nd (packN8 7 15 12 22 2 23 14 0) (packN8 5 25 20 0 16 6 9 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_10_4_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 sfTw_10_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_10 sfTw_10_4 sfItw_10_4 sfC_10_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_10_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 sfTw_10_4 (by decide))) := extend_tree_nz (by decide) sfHor_10 sfTw_10_4 sfTr_10_4_e sfTr_10_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_10_all (t : Fin 9) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_10) (twistFnT 9 (sfTwOf_10 t) (by decide))) := by
  have ht : ∀ x : Fin 9, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_10_0 m (by simpa using hm)
  · exact sfExt_10_1 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_10 sfTw_10_1 sfTw_10_2 (.nd (packN8 0 7 5 0 1 0 6 0) (packN8 2 0 4 0 3 0 8 0)) (.nd (packN8 0 7 5 0 1 0 6 0) (packN8 2 0 4 0 3 0 8 0)) rfl rfl rfl rfl (sfExt_10_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_10 sfTw_10_1 sfTw_10_3 (.nd (packN8 0 8 4 0 6 0 2 0) (packN8 3 0 7 0 1 0 5 0)) (.nd (packN8 0 8 4 0 6 0 2 0) (packN8 3 0 7 0 1 0 5 0)) rfl rfl rfl rfl (sfExt_10_1 m (by simpa using hm))
  · exact sfExt_10_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_10 sfTw_10_4 sfTw_10_5 (.nd (packN8 0 7 5 0 1 0 6 0) (packN8 2 0 4 0 3 0 8 0)) (.nd (packN8 0 7 5 0 1 0 6 0) (packN8 2 0 4 0 3 0 8 0)) rfl rfl rfl rfl (sfExt_10_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_10 sfTw_10_1 sfTw_10_6 (.nd (packN8 0 5 7 0 3 0 2 0) (packN8 6 0 4 0 1 0 8 0)) (.nd (packN8 0 7 5 0 6 0 1 0) (packN8 3 0 8 0 2 0 4 0)) rfl rfl rfl rfl (sfExt_10_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_10 sfTw_10_4 sfTw_10_7 (.nd (packN8 0 5 7 0 2 0 3 0) (packN8 1 0 8 0 6 0 4 0)) (.nd (packN8 0 5 7 0 2 0 3 0) (packN8 1 0 8 0 6 0 4 0)) rfl rfl rfl rfl (sfExt_10_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_10 sfTw_10_4 sfTw_10_8 (.nd (packN8 0 4 8 0 1 0 3 0) (packN8 2 0 7 0 6 0 5 0)) (.nd (packN8 0 4 8 0 1 0 3 0) (packN8 2 0 7 0 6 0 5 0)) rfl rfl rfl rfl (sfExt_10_4 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_13 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0)) (.nd (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 9 7 3 0 1 0 5 0))) (.nd (.nd (packN8 2 0 6 0 4 0 8 0) (packN8 3 1 7 0 5 0 9 0)) (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_2 : BTree Nat := (.nd (packN8 2 0 6 0 4 0 8 0) (packN8 3 1 7 0 5 0 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_3 : BTree Nat := (.nd (packN8 3 1 7 0 5 0 9 0) (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_4 : BTree Nat := (.nd (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0))) (packN8 5 3 9 0 7 0 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_5 : BTree Nat := (.nd (packN8 5 3 9 0 7 0 1 0) (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_6 : BTree Nat := (.nd (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)) (packN8 7 5 1 0 9 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_7 : BTree Nat := (.nd (packN8 7 5 1 0 9 0 3 0) (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_8 : BTree Nat := (.nd (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 9 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_13_9 : BTree Nat := (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_13 (t : Fin 10) : BTree Nat :=
  match t.val with
  | 0 => sfTw_13_0
  | 1 => sfTw_13_1
  | 2 => sfTw_13_2
  | 3 => sfTw_13_3
  | 4 => sfTw_13_4
  | 5 => sfTw_13_5
  | 6 => sfTw_13_6
  | 7 => sfTw_13_7
  | 8 => sfTw_13_8
  | _ => sfTw_13_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_13_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 25 2 0 12 0 21 0) (packN8 18 38 7 0 28 0 33 0)) (.nd (packN8 9 37 5 0 16 0 24 0) (packN8 11 31 27 0 22 0 13 0))) (.nd (.nd (packN8 1 35 4 0 14 0 23 0) (packN8 19 39 17 0 20 0 3 0)) (.nd (packN8 8 36 6 0 26 0 34 0) (packN8 10 30 29 0 32 0 15 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 15 10 0 3 0 26 0) (packN8 17 35 13 0 8 0 12 0)) (.nd (packN8 16 27 4 0 7 0 11 0) (packN8 19 36 14 0 9 0 39 0))) (.nd (.nd (packN8 1 28 21 0 2 0 32 0) (packN8 18 34 24 0 30 0 23 0)) (.nd (packN8 29 33 5 0 6 0 22 0) (packN8 20 37 25 0 31 0 38 0)))), s0 := (.nd (.nd (.nd (packN8 1 2 26 0 18 0 34 0) (packN8 5 38 22 0 14 0 20 0)) (.nd (packN8 4 33 19 0 12 0 28 0) (.nd (packN4 7 39 32 0) (.nd (packN2 16 0) (.lf 0))))) (.nd (.nd (packN8 9 3 27 0 8 0 35 0) (packN8 6 36 23 0 15 0 21 0)) (.nd (packN8 13 37 11 0 10 0 29 0) (packN8 17 31 24 0 25 0 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 12 7 0 39 0 5 0) (packN8 6 31 25 0 16 0 32 0)) (.nd (packN8 3 11 27 0 28 0 36 0) (packN8 38 20 14 0 19 0 23 0))) (.nd (.nd (packN8 2 13 37 0 29 0 35 0) (packN8 8 21 24 0 17 0 33 0)) (.nd (packN8 4 1 26 0 18 0 34 0) (packN8 30 10 15 0 9 0 22 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 28 12 0 5 0 21 0) (packN8 3 26 38 0 32 0 10 0)) (.nd (packN8 1 27 11 0 39 0 19 0) (packN8 4 6 31 0 22 0 7 0))) (.nd (.nd (packN8 35 29 13 0 15 0 20 0) (packN8 24 17 37 0 33 0 9 0)) (.nd (packN8 2 25 14 0 34 0 18 0) (packN8 16 8 30 0 23 0 36 0)))), s1 := (.nd (.nd (.nd (packN8 2 33 17 0 38 0 14 0) (packN8 6 34 10 0 13 0 18 0)) (.nd (.nd (packN4 3 32 16 0) (.nd (.lf 0) (packN2 25 0))) (packN8 8 30 12 0 15 0 39 0))) (.nd (.nd (packN8 31 23 19 0 7 0 24 0) (packN8 35 27 20 0 11 0 28 0)) (.nd (packN8 4 36 9 0 1 0 26 0) (packN8 37 29 22 0 5 0 21 0)))), v2 := (.nd (.nd (.nd (packN8 0 23 15 0 11 0 32 0) (packN8 3 38 19 0 26 0 34 0)) (.nd (packN8 7 27 18 0 22 0 33 0) (packN8 2 39 20 0 6 0 14 0))) (.nd (.nd (packN8 8 25 17 0 21 0 31 0) (packN8 1 37 29 0 36 0 4 0)) (.nd (packN8 5 28 10 0 24 0 35 0) (packN8 12 9 30 0 16 0 13 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 24 15 0 1 0 11 0) (packN8 29 13 22 0 7 0 35 0)) (.nd (packN8 6 28 18 0 19 0 12 0) (packN8 14 36 10 0 30 0 23 0))) (.nd (.nd (packN8 5 26 17 0 39 0 33 0) (packN8 3 37 9 0 31 0 21 0)) (.nd (packN8 4 27 20 0 8 0 34 0) (packN8 2 38 32 0 16 0 25 0)))), s2 := (.nd (.nd (.nd (packN8 8 31 15 0 7 0 26 0) (packN8 14 6 30 0 11 0 38 0)) (.nd (packN8 12 4 10 0 19 0 36 0) (packN8 16 37 24 0 13 0 32 0))) (.nd (.nd (.nd (packN4 2 35 18 0) (.nd (.lf 0) (packN2 27 0))) (packN8 3 39 22 0 23 0 20 0)) (.nd (packN8 1 34 29 0 21 0 28 0) (packN8 5 9 25 0 17 0 33 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_0_e : TransverseLayerDecomp 4 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_0 sfItw_13_0 sfC_13_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 18 19 24 5 29 14 22) (packN8 6 26 15 2 1 23 11 0)) (.nd (packN8 8 28 17 4 3 21 13 20) (packN8 7 27 16 12 9 25 10 0))), v0Inv := (.nd (.nd (packN8 0 11 1 24 25 29 27 17) (packN8 26 16 15 18 2 28 12 0)) (.nd (packN8 6 9 7 23 4 21 13 20) (packN8 5 8 14 19 3 22 10 0))), s0 := (.nd (.nd (packN8 8 14 6 4 2 0 22 26) (packN8 12 28 18 27 7 20 13 0)) (.nd (packN8 9 15 19 24 3 23 11 21) (packN8 1 17 10 29 5 25 16 0))), v1 := (.nd (.nd (packN8 0 20 17 5 23 12 7 3) (packN8 21 19 8 15 26 4 28 0)) (.nd (packN8 1 10 18 25 24 14 27 2) (packN8 22 11 9 13 16 6 29 0))), v1Inv := (.nd (.nd (packN8 0 7 10 5 22 16 20 14) (packN8 29 9 17 6 23 3 21 0)) (.nd (packN8 1 8 11 25 24 2 27 15) (packN8 28 18 19 13 12 4 26 0))), s1 := (.nd (.nd (packN8 1 17 9 26 6 10 14 29) (packN8 0 8 19 16 5 23 4 0)) (.nd (packN8 21 18 7 15 25 22 3 20) (packN8 2 11 12 28 27 24 13 0))), v2 := (.nd (.nd (packN8 0 11 25 4 18 24 8 12) (packN8 29 2 17 23 6 15 20 0)) (.nd (packN8 9 1 27 3 16 14 28 10) (packN8 19 22 7 13 26 5 21 0))), v2Inv := (.nd (.nd (packN8 0 5 12 20 24 14 28 13) (packN8 18 4 29 7 6 19 21 0)) (.nd (packN8 17 10 1 8 23 15 27 2) (packN8 25 3 16 9 11 26 22 0))), s2 := (.nd (.nd (packN8 9 6 28 14 3 21 10 20) (packN8 22 16 0 25 26 24 15 0)) (.nd (packN8 2 7 29 27 4 11 12 19) (packN8 23 18 1 17 8 13 5 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_0_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_0 sfItw_13_0 sfC_13_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_13_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_0 (by decide))) := extend_tree_zero (by decide) sfHor_13 sfTw_13_0 sfTr_13_0_e sfTr_13_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_13_1 : BTree Nat := (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 2 0 8 0 16 0) (packN8 9 12 19 0 6 0 5 0)) (.nd (packN8 1 3 11 0 7 0 15 0) (packN8 18 10 17 0 4 0 14 0))), v0Inv := (.nd (.nd (packN8 0 12 4 0 7 0 18 0) (packN8 8 3 19 0 6 0 15 0)) (.nd (packN8 1 11 2 0 14 0 16 0) (packN8 17 10 9 0 5 0 13 0))), s0 := (.nd (.nd (packN8 1 15 7 0 2 0 10 0) (.nd (.nd (packN2 11 8) (.lf 0)) (packN4 4 0 13 0))) (.nd (packN8 9 16 18 0 14 0 3 0) (packN8 12 17 19 0 6 0 5 0))), v1 := (.nd (.nd (packN8 0 11 2 0 5 0 7 0) (packN8 8 18 14 0 3 0 15 0)) (.nd (packN8 9 10 12 0 4 0 17 0) (packN8 6 19 16 0 1 0 13 0))), v1Inv := (.nd (.nd (packN8 0 11 2 0 5 0 9 0) (packN8 8 18 17 0 3 0 10 0)) (.nd (packN8 7 13 1 0 4 0 15 0) (packN8 6 19 16 0 12 0 14 0))), s1 := (.nd (.nd (packN8 9 7 6 0 3 0 14 0) (packN8 12 19 18 0 5 0 16 0)) (.nd (packN8 2 15 8 0 4 0 11 0) (packN8 1 0 10 0 17 0 13 0))), v2 := (.nd (.nd (packN8 0 16 1 0 7 0 4 0) (packN8 3 17 12 0 19 0 15 0)) (.nd (packN8 2 18 11 0 9 0 14 0) (packN8 5 8 13 0 10 0 6 0))), v2Inv := (.nd (.nd (packN8 0 16 19 0 12 0 10 0) (packN8 1 17 7 0 15 0 13 0)) (.nd (packN8 8 18 5 0 3 0 11 0) (packN8 2 6 9 0 4 0 14 0))), s2 := (.nd (.nd (.nd (.nd (packN2 2 18) (.lf 0)) (packN4 14 0 13 0)) (packN8 3 17 1 0 16 0 15 0)) (.nd (packN8 11 8 19 0 7 0 4 0) (packN8 5 10 12 0 9 0 6 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_1_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_1 sfItw_13_1 sfC_13_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 20 11 13 25 26 17 7) (packN8 4 28 10 5 22 14 9 0)) (.nd (packN8 2 29 12 3 24 16 19 8) (packN8 23 27 18 6 21 15 1 0))), v0Inv := (.nd (.nd (packN8 0 21 29 5 2 16 9 18) (packN8 1 11 10 20 27 6 22 0)) (.nd (packN8 15 12 14 4 26 7 24 17) (packN8 25 13 8 19 28 3 23 0))), s0 := (.nd (.nd (packN8 2 14 0 22 23 29 10 27) (packN8 4 17 18 16 7 21 15 0)) (.nd (packN8 20 19 1 24 6 11 3 28) (packN8 5 9 12 26 8 25 13 0))), v1 := (.nd (.nd (packN8 0 2 18 25 26 14 12 27) (packN8 20 3 11 16 9 5 23 0)) (.nd (packN8 10 1 19 6 7 24 22 29) (packN8 28 4 13 17 8 15 21 0))), v1Inv := (.nd (.nd (packN8 0 26 7 21 19 2 12 3) (packN8 16 8 1 4 25 13 20 0)) (.nd (packN8 17 27 6 24 22 15 11 29) (packN8 18 9 10 28 5 14 23 0))), s1 := (.nd (.nd (packN8 10 17 18 5 14 28 22 26) (packN8 1 19 20 7 16 23 24 0)) (.nd (packN8 3 27 8 6 15 2 12 0) (packN8 4 11 13 29 9 21 25 0))), v2 := (.nd (.nd (packN8 0 26 22 17 19 6 14 28) (packN8 11 27 2 16 21 5 23 0)) (.nd (packN8 1 25 3 15 29 4 13 9) (packN8 10 8 12 18 20 7 24 0))), v2Inv := (.nd (.nd (packN8 0 26 19 15 21 7 11 28) (packN8 10 27 3 16 20 8 12 0)) (.nd (packN8 1 24 29 17 22 6 13 5) (packN8 9 4 2 18 23 14 25 0))), s2 := (.nd (.nd (packN8 1 18 6 26 5 22 14 9) (packN8 12 28 19 25 4 3 13 0)) (.nd (packN8 11 15 0 27 7 20 23 21) (packN8 2 29 10 8 17 24 16 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_1_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_1 sfItw_13_1 sfC_13_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_13_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_1 (by decide))) := extend_tree_nz (by decide) sfHor_13 sfTw_13_1 sfTr_13_1_e sfTr_13_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_13_2 : BTree Nat := (.nd (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 9 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 11 12 0 4 0 7 0) (packN8 2 17 5 0 16 0 18 0)) (.nd (packN8 1 19 13 0 6 0 8 0) (packN8 3 9 15 0 14 0 10 0))), v0Inv := (.nd (.nd (packN8 0 6 13 0 4 0 8 0) (packN8 2 14 15 0 5 0 7 0)) (.nd (packN8 1 18 19 0 10 0 9 0) (packN8 3 17 16 0 12 0 11 0))), s0 := (.nd (.nd (packN8 1 14 18 0 6 0 13 0) (packN8 3 10 11 0 16 0 12 0)) (.nd (.nd (.nd (packN2 2 9) (.lf 0)) (packN4 15 0 5 0)) (packN8 4 17 19 0 8 0 7 0))), v1 := (.nd (.nd (packN8 0 6 16 0 4 0 1 0) (packN8 2 17 9 0 13 0 3 0)) (.nd (packN8 10 7 8 0 14 0 11 0) (packN8 12 18 19 0 15 0 5 0))), v1Inv := (.nd (.nd (packN8 0 8 9 0 4 0 3 0) (packN8 2 19 1 0 16 0 5 0)) (.nd (packN8 12 18 10 0 15 0 6 0) (packN8 14 11 13 0 17 0 7 0))), s1 := (.nd (.nd (packN8 10 8 9 0 14 0 4 0) (packN8 12 0 2 0 7 0 13 0)) (.nd (packN8 11 18 19 0 6 0 15 0) (packN8 5 1 3 0 17 0 16 0))), v2 := (.nd (.nd (packN8 0 15 13 0 7 0 19 0) (packN8 4 6 12 0 1 0 16 0)) (.nd (packN8 2 14 11 0 9 0 18 0) (packN8 5 8 10 0 3 0 17 0))), v2Inv := (.nd (.nd (packN8 0 14 19 0 2 0 10 0) (packN8 1 13 11 0 18 0 17 0)) (.nd (packN8 6 15 5 0 3 0 8 0) (packN8 7 12 9 0 4 0 16 0))), s2 := (.nd (.nd (.nd (.nd (packN2 2 17) (.lf 0)) (packN4 5 0 10 0)) (packN8 4 16 19 0 8 0 6 0)) (.nd (packN8 3 15 1 0 7 0 11 0) (packN8 13 18 12 0 9 0 14 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_2_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_2 sfItw_13_2 sfC_13_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 22 20 15 17 18 3 7) (packN8 11 6 4 26 29 12 23 0)) (.nd (packN8 1 24 2 16 27 10 13 9) (packN8 19 8 5 25 28 14 21 0))), v0Inv := (.nd (.nd (packN8 0 25 19 17 10 8 22 7) (packN8 9 20 21 26 18 16 23 0)) (.nd (packN8 1 4 29 27 11 15 13 6) (packN8 12 3 2 5 28 14 24 0))), s0 := (.nd (.nd (packN8 1 26 18 6 5 2 14 20) (packN8 4 10 12 25 8 24 15 0)) (.nd (packN8 11 27 0 7 3 22 23 28) (packN8 13 17 19 29 9 21 16 0))), v1 := (.nd (.nd (packN8 0 6 11 9 23 14 29 26) (packN8 12 17 20 18 15 25 3 0)) (.nd (packN8 2 7 10 19 5 24 1 8) (packN8 22 16 21 28 13 27 4 0))), v1Inv := (.nd (.nd (packN8 0 19 29 21 15 10 2 27) (packN8 1 26 9 28 16 3 20 0)) (.nd (packN8 13 18 24 22 5 11 7 12) (packN8 14 25 8 23 17 4 6 0))), s1 := (.nd (.nd (packN8 2 14 0 25 6 21 22 26) (packN8 12 28 20 8 7 23 24 0)) (.nd (packN8 3 16 19 27 15 29 11 1) (packN8 4 18 10 9 17 5 13 0))), v2 := (.nd (.nd (packN8 0 8 13 25 20 16 3 27) (packN8 19 5 11 24 4 17 1 0)) (.nd (packN8 10 7 12 23 22 18 2 28) (packN8 29 6 21 26 14 15 9 0))), v2Inv := (.nd (.nd (packN8 0 20 16 26 6 4 9 29) (packN8 13 21 1 27 19 5 7 0)) (.nd (packN8 14 22 15 24 18 11 8 3) (packN8 12 2 10 28 17 25 23 0))), s2 := (.nd (.nd (packN8 10 18 7 26 14 22 11 0) (packN8 1 17 19 27 16 4 13 0)) (.nd (packN8 9 15 8 23 6 3 12 20) (packN8 2 29 21 28 5 24 25 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_2_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_2 sfItw_13_2 sfC_13_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_13_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_2 (by decide))) := extend_tree_nz (by decide) sfHor_13 sfTw_13_2 sfTr_13_2_e sfTr_13_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_13_3 : BTree Nat := (.nd (packN8 7 5 1 0 9 0 3 0) (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 2 0 6 0 4 0) (packN8 3 18 10 0 9 0 7 0)) (.nd (packN8 1 8 12 0 16 0 14 0) (packN8 13 17 11 0 19 0 5 0))), v0Inv := (.nd (.nd (packN8 0 5 17 0 12 0 9 0) (packN8 8 18 10 0 4 0 13 0)) (.nd (packN8 1 19 6 0 15 0 3 0) (packN8 2 7 11 0 14 0 16 0))), s0 := (.nd (.nd (packN8 1 9 18 0 14 0 10 0) (packN8 12 17 11 0 16 0 7 0)) (.nd (packN8 3 0 19 0 15 0 6 0) (packN8 13 2 4 0 5 0 8 0))), v1 := (.nd (.nd (packN8 0 12 17 0 16 0 4 0) (packN8 1 19 8 0 13 0 3 0)) (.nd (packN8 9 11 7 0 14 0 2 0) (packN8 18 10 6 0 15 0 5 0))), v1Inv := (.nd (.nd (packN8 0 4 10 0 12 0 16 0) (packN8 13 3 19 0 11 0 5 0)) (.nd (packN8 2 8 1 0 15 0 6 0) (packN8 14 18 17 0 9 0 7 0))), s1 := (.nd (.nd (packN8 9 14 6 0 2 0 11 0) (.nd (.nd (packN2 3 16) (.lf 0)) (packN4 4 0 13 0))) (.nd (packN8 18 7 1 0 12 0 15 0) (packN8 5 10 19 0 8 0 17 0))), v2 := (.nd (.nd (packN8 0 6 16 0 13 0 10 0) (packN8 1 9 19 0 14 0 4 0)) (.nd (packN8 2 7 17 0 12 0 3 0) (packN8 11 8 18 0 15 0 5 0))), v2Inv := (.nd (.nd (packN8 0 8 19 0 14 0 5 0) (packN8 1 11 12 0 16 0 6 0)) (.nd (packN8 2 9 18 0 15 0 4 0) (packN8 13 10 3 0 17 0 7 0))), s2 := (.nd (.nd (.nd (.nd (packN2 2 17) (.lf 0)) (packN4 5 0 14 0)) (packN8 1 10 3 0 7 0 15 0)) (.nd (packN8 11 19 8 0 6 0 12 0) (packN8 4 18 13 0 9 0 16 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_3_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_3 sfItw_13_3 sfC_13_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 14 15 9 7 22 29 19) (packN8 6 21 3 28 23 11 17 0)) (.nd (packN8 8 4 13 26 24 12 27 10) (packN8 5 20 2 18 25 1 16 0))), v0Inv := (.nd (.nd (packN8 0 15 1 5 17 19 21 26) (packN8 11 27 29 25 2 20 16 0)) (.nd (packN8 23 14 24 7 3 18 9 12) (packN8 10 28 22 13 4 6 8 0))), s0 := (.nd (.nd (packN8 8 14 6 23 21 22 11 18) (packN8 29 19 0 28 5 12 4 0)) (.nd (packN8 9 16 26 15 7 20 3 27) (packN8 2 10 1 17 24 25 13 0))), v1 := (.nd (.nd (packN8 0 21 22 20 19 12 26 7) (packN8 28 13 25 18 15 4 6 0)) (.nd (packN8 1 11 24 10 17 2 16 9) (packN8 29 14 27 8 5 3 23 0))), v1Inv := (.nd (.nd (packN8 0 13 27 9 22 24 20 2) (packN8 21 26 25 12 14 8 19 0)) (.nd (packN8 1 5 29 10 7 16 18 3) (packN8 23 4 17 11 28 15 6 0))), s1 := (.nd (.nd (packN8 1 6 7 25 3 10 2 29) (packN8 4 8 18 16 23 24 12 0)) (.nd (packN8 28 15 0 27 22 11 14 19) (packN8 20 17 13 26 9 21 5 0))), v2 := (.nd (.nd (packN8 0 8 17 22 5 10 14 28) (packN8 1 19 16 29 6 13 26 0)) (.nd (packN8 2 9 18 21 4 12 24 27) (packN8 3 11 15 20 7 23 25 0))), v2Inv := (.nd (.nd (packN8 0 10 16 13 5 27 21 28) (packN8 1 9 20 14 6 24 12 0)) (.nd (packN8 2 8 17 15 4 25 22 26) (packN8 3 18 19 29 7 23 11 0))), s2 := (.nd (.nd (packN8 2 15 9 26 6 28 13 27) (packN8 1 16 12 25 7 21 24 0)) (.nd (packN8 3 18 19 8 4 29 23 20) (packN8 5 11 10 0 17 22 14 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_3_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_3 sfItw_13_3 sfC_13_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_13_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_3 (by decide))) := extend_tree_nz (by decide) sfHor_13 sfTw_13_3 sfTr_13_3_e sfTr_13_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_13_4 : BTree Nat := (.nd (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)) (packN8 7 5 1 0 9 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 10 9 0 4 0 15 0) (packN8 2 6 11 0 13 0 16 0)) (.nd (packN8 1 12 19 0 14 0 17 0) (packN8 3 8 5 0 7 0 18 0))), v0Inv := (.nd (.nd (packN8 0 14 19 0 4 0 17 0) (packN8 2 15 16 0 18 0 5 0)) (.nd (packN8 1 13 8 0 11 0 6 0) (packN8 3 9 10 0 7 0 12 0))), s0 := (.nd (.nd (.nd (.nd (packN2 1 18) (.lf 0)) (packN4 14 0 6 0)) (packN8 3 10 12 0 8 0 13 0)) (.nd (packN8 2 16 19 0 15 0 7 0) (packN8 4 11 5 0 9 0 17 0))), v1 := (.nd (.nd (packN8 0 2 3 0 6 0 15 0) (packN8 4 14 11 0 17 0 8 0)) (.nd (packN8 10 12 1 0 7 0 9 0) (packN8 5 16 13 0 19 0 18 0))), v1Inv := (.nd (.nd (packN8 0 19 14 0 2 0 17 0) (packN8 16 15 1 0 4 0 18 0)) (.nd (packN8 9 6 13 0 3 0 11 0) (packN8 8 7 10 0 5 0 12 0))), s1 := (.nd (.nd (packN8 10 0 18 0 5 0 14 0) (packN8 12 2 4 0 7 0 16 0)) (.nd (packN8 11 19 8 0 6 0 15 0) (packN8 1 3 13 0 17 0 9 0))), v2 := (.nd (.nd (packN8 0 18 7 0 16 0 12 0) (packN8 4 1 3 0 14 0 10 0)) (.nd (packN8 2 17 5 0 15 0 11 0) (packN8 6 9 13 0 8 0 19 0))), v2Inv := (.nd (.nd (packN8 0 4 7 0 2 0 12 0) (packN8 1 16 14 0 3 0 6 0)) (.nd (packN8 18 17 19 0 9 0 11 0) (packN8 10 15 13 0 8 0 5 0))), s2 := (.nd (.nd (packN8 2 15 7 0 6 0 11 0) (packN8 4 17 19 0 16 0 8 0)) (.nd (.nd (.nd (packN2 9 1) (.lf 0)) (packN4 3 0 12 0)) (packN8 13 18 10 0 5 0 14 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_4_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_4 sfItw_13_4 sfC_13_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 3 27 22 7 9 28) (packN8 11 13 6 24 21 15 10 0)) (.nd (packN8 1 14 4 25 20 5 19 2) (packN8 12 23 8 26 29 17 18 0))), v0Inv := (.nd (.nd (packN8 0 16 11 26 9 5 3 28) (packN8 29 15 14 27 10 4 17 0)) (.nd (packN8 1 23 12 25 21 6 18 7) (packN8 8 13 2 24 20 19 22 0))), s0 := (.nd (.nd (packN8 1 14 9 26 6 21 22 2) (packN8 0 16 18 28 8 20 13 0)) (.nd (packN8 11 27 19 24 15 29 23 3) (packN8 4 10 12 25 5 7 17 0))), v1 := (.nd (.nd (packN8 0 6 12 13 29 11 14 25) (packN8 18 17 20 16 1 5 23 0)) (.nd (packN8 8 7 10 15 27 21 24 9) (packN8 28 19 4 26 2 3 22 0))), v1Inv := (.nd (.nd (packN8 0 26 1 13 11 10 8 3) (packN8 7 2 9 27 16 15 12 0)) (.nd (packN8 6 18 29 28 22 21 24 4) (packN8 23 19 20 5 17 14 25 0))), s1 := (.nd (.nd (packN8 8 26 18 23 14 4 10 29) (packN8 12 28 20 25 7 6 24 0)) (.nd (packN8 2 19 0 9 3 5 15 27) (packN8 13 11 21 1 17 22 16 0))), v2 := (.nd (.nd (packN8 0 3 23 19 12 6 8 27) (packN8 11 4 22 20 15 17 9 0)) (.nd (packN8 10 2 21 29 14 16 7 26) (packN8 13 5 24 28 25 18 1 0))), v2Inv := (.nd (.nd (packN8 0 21 12 11 18 26 4 27) (packN8 17 23 1 29 20 10 5 0)) (.nd (packN8 15 22 14 7 19 9 3 25) (packN8 16 24 2 28 13 8 6 0))), s2 := (.nd (.nd (packN8 10 17 7 8 5 28 14 27) (packN8 4 19 11 0 16 24 15 0)) (.nd (packN8 3 18 1 23 6 22 12 20) (packN8 2 29 13 26 9 21 25 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_4_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_4 sfItw_13_4 sfC_13_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_13_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_4 (by decide))) := extend_tree_nz (by decide) sfHor_13 sfTw_13_4 sfTr_13_4_e sfTr_13_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_13_5 : BTree Nat := (.nd (packN8 5 3 9 0 7 0 1 0) (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 12 1 0 8 0 3 0) (packN8 5 13 19 0 17 0 4 0)) (.nd (packN8 10 11 9 0 7 0 2 0) (packN8 6 15 18 0 16 0 14 0))), v0Inv := (.nd (.nd (packN8 0 7 4 0 14 0 16 0) (packN8 13 11 1 0 3 0 15 0)) (.nd (packN8 8 6 9 0 2 0 18 0) (packN8 12 10 17 0 5 0 19 0))), s0 := (.nd (.nd (packN8 10 1 7 0 14 0 11 0) (packN8 4 3 5 0 8 0 12 0)) (.nd (packN8 9 16 19 0 6 0 15 0) (.nd (packN4 2 18 13 0) (.nd (packN2 17 0) (.lf 0))))), v1 := (.nd (.nd (packN8 0 16 14 0 4 0 10 0) (packN8 11 17 8 0 3 0 7 0)) (.nd (packN8 1 15 9 0 5 0 12 0) (packN8 19 2 18 0 13 0 6 0))), v1Inv := (.nd (.nd (packN8 0 16 10 0 4 0 13 0) (packN8 19 11 12 0 15 0 8 0)) (.nd (packN8 1 18 9 0 5 0 7 0) (packN8 6 3 2 0 14 0 17 0))), s1 := (.nd (.nd (packN8 1 15 18 0 5 0 7 0) (packN8 0 10 12 0 16 0 9 0)) (.nd (packN8 11 2 8 0 3 0 14 0) (packN8 13 4 19 0 6 0 17 0))), v2 := (.nd (.nd (packN8 0 15 6 0 2 0 17 0) (packN8 13 7 10 0 3 0 16 0)) (.nd (packN8 8 5 11 0 1 0 18 0) (packN8 12 9 19 0 4 0 14 0))), v2Inv := (.nd (.nd (packN8 0 14 1 0 7 0 3 0) (packN8 4 13 10 0 8 0 15 0)) (.nd (packN8 5 12 19 0 17 0 2 0) (packN8 6 11 9 0 18 0 16 0))), s2 := (.nd (.nd (packN8 8 14 13 0 6 0 2 0) (packN8 1 16 19 0 11 0 15 0)) (.nd (.nd (.nd (packN2 3 18) (.lf 0)) (packN4 7 0 12 0)) (packN8 4 17 10 0 9 0 5 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_5_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_5 sfItw_13_5 sfC_13_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_13_5_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 23 17 14 5 11 20 1) (packN8 3 18 28 25 6 12 22 0)) (.nd (packN8 2 8 27 15 7 10 21 9) (packN8 4 19 29 26 16 13 24 0))), v0Inv := (.nd (.nd (packN8 0 7 17 15 3 12 22 10) (packN8 1 18 21 27 6 14 24 0)) (.nd (packN8 28 8 29 26 4 13 23 11) (packN8 2 19 20 9 5 16 25 0))), s0 := (.nd (.nd (packN8 2 17 18 23 5 21 13 29) (packN8 3 19 12 1 16 24 15 0)) (.nd (packN8 9 27 0 26 7 22 14 20) (packN8 4 11 10 28 6 8 25 0))), v1 := (.nd (.nd (packN8 0 13 14 17 29 5 10 27) (packN8 11 22 9 16 2 8 28 0)) (.nd (packN8 1 23 24 15 4 6 18 25) (packN8 21 20 19 26 12 7 3 0))), v1Inv := (.nd (.nd (packN8 0 26 22 9 5 19 7 14) (packN8 6 13 12 27 21 18 8 0)) (.nd (packN8 1 24 10 29 20 3 16 4) (packN8 15 11 2 28 23 17 25 0))), s1 := (.nd (.nd (packN8 1 26 7 9 2 5 14 3) (packN8 12 28 18 27 8 20 24 0)) (.nd (packN8 11 15 19 0 6 29 23 4) (packN8 13 10 21 25 17 22 16 0))), v2 := (.nd (.nd (packN8 0 17 15 25 22 4 2 20) (packN8 9 16 3 26 11 21 29 0)) (.nd (packN8 8 18 5 24 12 6 27 10) (packN8 7 14 1 28 13 23 19 0))), v2Inv := (.nd (.nd (packN8 0 18 1 25 20 28 5 27) (packN8 12 17 29 26 21 4 19 0)) (.nd (packN8 11 16 2 24 9 22 7 14) (packN8 10 15 6 13 3 23 8 0))), s2 := (.nd (.nd (packN8 8 14 9 26 6 10 11 20) (packN8 27 16 0 28 21 12 4 0)) (.nd (packN8 2 18 7 24 3 23 15 19) (packN8 1 17 13 29 22 25 5 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_13_5_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_13 sfTw_13_5 sfItw_13_5 sfC_13_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_13_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 sfTw_13_5 (by decide))) := extend_tree_nz (by decide) sfHor_13 sfTw_13_5 sfTr_13_5_e sfTr_13_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_13_all (t : Fin 10) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_13) (twistFnT 10 (sfTwOf_13 t) (by decide))) := by
  have ht : ∀ x : Fin 10, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_13_0 m (by simpa using hm)
  · exact sfExt_13_1 m (by simpa using hm)
  · exact sfExt_13_2 m (by simpa using hm)
  · exact sfExt_13_3 m (by simpa using hm)
  · exact sfExt_13_4 m (by simpa using hm)
  · exact sfExt_13_5 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_13 sfTw_13_4 sfTw_13_6 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_13_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_13 sfTw_13_3 sfTw_13_7 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_13_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_13 sfTw_13_2 sfTw_13_8 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_13_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_13 sfTw_13_1 sfTw_13_9 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_13_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_22 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_3 : BTree Nat := (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_4 : BTree Nat := (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_5 : BTree Nat := (.nd (packN8 5 1 9 0 7 3 11 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_8 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_9 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_10 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_22_11 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_22 (t : Fin 12) : BTree Nat :=
  match t.val with
  | 0 => sfTw_22_0
  | 1 => sfTw_22_1
  | 2 => sfTw_22_2
  | 3 => sfTw_22_3
  | 4 => sfTw_22_4
  | 5 => sfTw_22_5
  | 6 => sfTw_22_6
  | 7 => sfTw_22_7
  | 8 => sfTw_22_8
  | 9 => sfTw_22_9
  | 10 => sfTw_22_10
  | _ => sfTw_22_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_22_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 45 15 0 5 46 42 0) (packN8 25 19 3 0 40 35 18 0)) (.nd (packN8 47 32 1 0 6 24 28 0) (packN8 29 9 41 0 26 22 8 0))) (.nd (.nd (packN8 11 33 13 0 7 36 30 0) (packN8 27 21 39 0 38 23 20 0)) (.nd (packN8 37 31 2 0 4 34 16 0) (packN8 17 10 43 0 14 12 44 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 34 27 0 30 12 42 0) (packN8 11 41 29 0 47 31 26 0)) (.nd (packN8 19 43 28 0 39 24 14 0) (packN8 10 13 46 0 15 40 25 0))) (.nd (.nd (packN8 18 33 7 0 38 22 4 0) (packN8 8 3 37 0 17 32 6 0)) (.nd (packN8 20 44 36 0 1 23 5 0) (packN8 9 21 45 0 16 2 35 0)))), s0 := (.nd (.nd (.nd (packN8 11 31 18 0 44 38 34 0) (packN8 40 24 8 0 0 45 16 0)) (.nd (packN8 3 35 20 0 46 30 14 0) (packN8 4 26 12 0 15 36 28 0))) (.nd (.nd (packN8 2 32 5 0 10 43 27 0) (packN8 7 25 9 0 1 33 17 0)) (.nd (packN8 39 23 21 0 47 42 29 0) (packN8 6 41 22 0 13 37 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 17 29 0 44 35 2 0) (packN8 5 9 24 0 7 21 39 0)) (.nd (packN8 3 6 26 0 20 34 36 0) (packN8 40 46 13 0 31 11 15 0))) (.nd (.nd (packN8 1 18 28 0 32 33 38 0) (packN8 41 45 12 0 43 23 27 0)) (.nd (packN8 4 8 25 0 19 22 37 0) (packN8 42 47 14 0 30 10 16 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 9 31 0 35 6 20 0) (packN8 3 26 10 0 21 8 17 0)) (.nd (packN8 24 42 33 0 47 7 18 0) (packN8 34 25 43 0 23 38 15 0))) (.nd (.nd (packN8 1 41 32 0 36 5 19 0) (packN8 4 27 44 0 22 37 16 0)) (.nd (packN8 2 40 11 0 46 13 29 0) (packN8 12 28 45 0 30 39 14 0)))), s1 := (.nd (.nd (.nd (packN8 1 20 17 0 9 42 12 0) (packN8 5 37 19 0 13 32 26 0)) (.nd (packN8 38 22 6 0 0 44 25 0) (packN8 8 36 21 0 2 47 29 0))) (.nd (.nd (packN8 3 34 18 0 45 40 24 0) (packN8 41 39 23 0 14 46 28 0)) (.nd (packN8 4 33 7 0 10 31 15 0) (packN8 43 27 11 0 16 35 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 6 38 0 25 32 22 0) (packN8 14 17 9 0 27 43 31 0)) (.nd (packN8 4 3 1 0 24 46 21 0) (packN8 23 18 8 0 40 47 41 0))) (.nd (.nd (packN8 2 5 37 0 35 34 20 0) (packN8 12 19 7 0 28 45 29 0)) (.nd (packN8 16 15 11 0 26 44 33 0) (packN8 13 30 10 0 39 36 42 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 40 3 0 22 14 10 0) (packN8 2 47 25 0 5 43 13 0)) (.nd (packN8 1 41 38 0 23 31 11 0) (packN8 32 16 24 0 4 42 39 0))) (.nd (.nd (packN8 18 27 36 0 20 30 8 0) (packN8 33 17 26 0 7 45 29 0)) (.nd (packN8 34 9 37 0 19 44 12 0) (packN8 21 15 6 0 35 46 28 0)))), s2 := (.nd (.nd (.nd (packN8 2 34 14 0 10 39 26 0) (packN8 16 0 21 0 23 43 40 0)) (.nd (packN8 4 46 30 0 22 6 27 0) (packN8 5 37 20 0 12 44 32 0))) (.nd (.nd (packN8 11 31 19 0 7 42 35 0) (packN8 3 1 33 0 25 47 41 0)) (.nd (packN8 15 24 18 0 9 45 28 0) (packN8 8 38 13 0 17 36 29 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_0_e : TransverseLayerDecomp 4 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_0 sfItw_22_0 sfC_22_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 13 22 0 18 0 29 0) (packN8 27 0 7 0 31 0 25 0)) (.nd (packN8 14 12 10 0 20 0 28 0) (packN8 4 0 5 0 9 0 11 0))) (.nd (.nd (packN8 2 23 34 0 19 0 30 0) (packN8 3 0 6 0 33 0 35 0)) (.nd (packN8 15 24 8 0 32 0 26 0) (packN8 16 0 17 0 21 0 1 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 11 7 0 19 0 35 0) (packN8 6 0 10 0 34 0 26 0)) (.nd (packN8 1 17 8 0 18 0 27 0) (packN8 21 0 16 0 2 0 25 0))) (.nd (.nd (packN8 31 13 23 0 14 0 28 0) (packN8 22 0 15 0 32 0 24 0)) (.nd (packN8 5 29 9 0 30 0 4 0) (packN8 20 0 33 0 3 0 12 0)))), s0 := (.nd (.nd (.nd (.nd (packN4 2 31 18 0) (.nd (packN2 7 0) (.lf 0))) (packN8 16 0 32 0 24 0 26 0)) (.nd (packN8 14 10 19 0 8 0 25 0) (packN8 5 0 34 0 15 0 28 0))) (.nd (.nd (packN8 13 9 29 0 21 0 35 0) (packN8 17 0 22 0 23 0 30 0)) (.nd (packN8 4 11 20 0 1 0 3 0) (packN8 6 0 12 0 27 0 33 0)))), v1 := (.nd (.nd (.nd (packN8 0 33 32 0 10 0 15 0) (packN8 14 0 4 0 19 0 27 0)) (.nd (packN8 2 23 18 0 7 0 5 0) (packN8 12 0 16 0 20 0 24 0))) (.nd (.nd (packN8 1 35 30 0 9 0 3 0) (packN8 13 0 28 0 21 0 25 0)) (.nd (packN8 26 11 6 0 31 0 29 0) (packN8 22 0 17 0 8 0 34 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 16 22 0 15 0 30 0) (packN8 20 0 14 0 6 0 21 0)) (.nd (packN8 2 31 18 0 8 0 3 0) (packN8 19 0 7 0 4 0 17 0))) (.nd (.nd (packN8 1 32 23 0 9 0 29 0) (packN8 26 0 13 0 5 0 27 0)) (.nd (packN8 25 33 12 0 35 0 28 0) (packN8 10 0 34 0 24 0 11 0)))), s1 := (.nd (.nd (.nd (packN8 1 30 17 0 32 0 34 0) (packN8 28 0 8 0 22 0 16 0)) (.nd (packN8 26 33 6 0 9 0 14 0) (packN8 4 0 10 0 13 0 18 0))) (.nd (.nd (packN8 2 35 15 0 7 0 24 0) (packN8 29 0 20 0 12 0 27 0)) (.nd (.nd (packN4 5 23 21 0) (.nd (.lf 0) (packN2 25 0))) (packN8 31 0 11 0 3 0 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 15 33 0 29 0 7 0) (packN8 8 0 20 0 24 0 3 0)) (.nd (packN8 11 14 23 0 27 0 4 0) (packN8 30 0 17 0 34 0 25 0))) (.nd (.nd (packN8 10 16 21 0 28 0 5 0) (packN8 6 0 18 0 35 0 1 0)) (.nd (packN8 9 12 22 0 26 0 2 0) (packN8 31 0 19 0 32 0 13 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 15 33 0 4 0 12 0) (packN8 26 0 20 0 35 0 9 0)) (.nd (packN8 27 14 21 0 1 0 11 0) (packN8 5 0 19 0 34 0 6 0))) (.nd (.nd (packN8 29 16 22 0 3 0 30 0) (packN8 25 0 17 0 31 0 8 0)) (.nd (packN8 28 13 23 0 2 0 10 0) (packN8 24 0 18 0 32 0 7 0)))), s2 := (.nd (.nd (.nd (packN8 10 33 14 0 6 0 35 0) (.nd (packN4 2 0 18 0) (.nd (.lf 0) (packN2 27 0)))) (.nd (packN8 3 32 17 0 11 0 24 0) (packN8 30 0 20 0 12 0 31 0))) (.nd (.nd (packN8 25 21 19 0 8 0 13 0) (packN8 4 0 23 0 15 0 28 0)) (.nd (packN8 1 34 7 0 9 0 26 0) (packN8 5 0 22 0 16 0 29 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_0_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_0 sfItw_22_0 sfC_22_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_22_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_0 (by decide))) := extend_tree_zero (by decide) sfHor_22 sfTw_22_0 sfTr_22_0_e sfTr_22_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_22_1 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 18 5 0 8 23 14 0) (packN8 4 20 1 0 9 22 16 0)) (.nd (packN8 2 19 3 0 10 12 15 0) (packN8 6 21 13 0 7 11 17 0))), v0Inv := (.nd (.nd (packN8 0 14 4 0 2 18 21 0) (packN8 1 16 5 0 3 22 12 0)) (.nd (packN8 10 15 6 0 8 19 11 0) (packN8 9 17 23 0 7 20 13 0))), s0 := (.nd (.nd (packN8 2 17 10 0 6 21 22 0) (packN8 4 19 9 0 8 11 15 0)) (.nd (packN8 13 18 7 0 3 23 14 0) (.nd (.nd (packN2 1 20) (.lf 0)) (packN4 5 12 16 0)))), v1 := (.nd (.nd (packN8 0 6 12 0 19 20 3 0) (packN8 22 7 2 0 15 11 16 0)) (.nd (packN8 10 18 1 0 17 9 4 0) (packN8 21 8 14 0 13 23 5 0))), v1Inv := (.nd (.nd (packN8 0 14 19 0 13 20 8 0) (packN8 10 17 1 0 16 2 11 0)) (.nd (packN8 9 5 21 0 15 3 7 0) (packN8 12 4 22 0 18 23 6 0))), s1 := (.nd (.nd (packN8 10 5 20 0 16 9 1 0) (packN8 14 7 22 0 18 21 3 0)) (.nd (packN8 2 15 11 0 6 19 12 0) (packN8 4 17 23 0 8 0 13 0))), v2 := (.nd (.nd (packN8 0 13 7 0 21 18 4 0) (packN8 11 22 17 0 8 14 3 0)) (.nd (packN8 1 23 6 0 9 16 15 0) (packN8 10 20 5 0 19 12 2 0))), v2Inv := (.nd (.nd (packN8 0 21 6 0 12 19 23 0) (packN8 15 20 3 0 9 18 22 0)) (.nd (packN8 1 10 5 0 11 4 16 0) (packN8 14 7 2 0 8 17 13 0))), s2 := (.nd (.nd (.nd (packN4 1 14 19 0) (.nd (packN2 15 18) (.lf 0))) (packN8 13 16 21 0 17 20 12 0)) (.nd (packN8 11 5 8 0 4 9 23 0) (packN8 2 7 10 0 6 22 3 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_1_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_1 sfItw_22_1 sfC_22_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 9 14 0 29 0 24 0) (packN8 22 0 3 0 18 0 30 0)) (.nd (packN8 8 23 25 0 4 0 33 0) (packN8 19 0 13 0 16 0 5 0))) (.nd (.nd (packN8 10 11 26 0 27 0 34 0) (packN8 21 0 1 0 17 0 28 0)) (.nd (packN8 20 35 2 0 6 0 32 0) (packN8 31 0 12 0 15 0 7 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 27 14 0 2 0 24 0) (packN8 10 0 3 0 23 0 29 0)) (.nd (packN8 19 25 12 0 1 0 17 0) (packN8 11 0 4 0 16 0 28 0))) (.nd (.nd (packN8 21 26 13 0 32 0 18 0) (packN8 30 0 5 0 22 0 8 0)) (.nd (packN8 20 35 6 0 33 0 9 0) (packN8 31 0 34 0 15 0 7 0)))), s0 := (.nd (.nd (.nd (packN8 10 30 15 0 20 0 34 0) (packN8 6 0 22 0 24 0 5 0)) (.nd (packN8 3 33 17 0 8 0 25 0) (packN8 18 0 21 0 26 0 28 0))) (.nd (.nd (packN8 13 32 16 0 11 0 2 0) (packN8 7 0 19 0 12 0 27 0)) (.nd (packN8 1 0 31 0 23 0 4 0) (packN8 9 0 35 0 14 0 29 0)))), v1 := (.nd (.nd (.nd (packN8 0 28 21 0 25 0 3 0) (packN8 35 0 18 0 23 0 8 0)) (.nd (packN8 11 4 32 0 14 0 6 0) (packN8 26 0 17 0 10 0 30 0))) (.nd (.nd (packN8 1 16 9 0 13 0 5 0) (packN8 24 0 19 0 22 0 31 0)) (.nd (packN8 34 2 20 0 12 0 7 0) (packN8 27 0 15 0 33 0 29 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 18 33 0 28 0 5 0) (packN8 34 0 19 0 11 0 32 0)) (.nd (packN8 35 3 20 0 14 0 6 0) (packN8 26 0 13 0 10 0 30 0))) (.nd (.nd (packN8 1 15 22 0 17 0 8 0) (packN8 25 0 16 0 9 0 31 0)) (.nd (packN8 24 4 21 0 2 0 7 0) (packN8 27 0 12 0 23 0 29 0)))), s1 := (.nd (.nd (.nd (packN8 1 20 4 0 31 0 26 0) (packN8 2 0 18 0 23 0 16 0)) (.nd (packN8 0 35 19 0 33 0 27 0) (packN8 7 0 10 0 12 0 29 0))) (.nd (.nd (packN8 11 21 15 0 32 0 13 0) (packN8 6 0 9 0 14 0 28 0)) (.nd (packN8 5 24 17 0 34 0 25 0) (packN8 8 0 22 0 3 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 32 23 0 5 0 14 0) (packN8 8 0 7 0 28 0 25 0)) (.nd (packN8 10 22 20 0 3 0 1 0) (packN8 29 0 18 0 15 0 33 0))) (.nd (.nd (packN8 11 34 21 0 4 0 2 0) (packN8 6 0 30 0 27 0 35 0)) (.nd (packN8 9 12 19 0 26 0 24 0) (packN8 17 0 16 0 13 0 31 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 32 23 0 4 0 27 0) (packN8 9 0 18 0 35 0 12 0)) (.nd (packN8 25 33 22 0 2 0 11 0) (packN8 5 0 34 0 24 0 21 0))) (.nd (.nd (packN8 26 30 7 0 3 0 28 0) (packN8 8 0 17 0 15 0 6 0)) (.nd (packN8 10 29 19 0 1 0 13 0) (packN8 20 0 16 0 14 0 31 0)))), s2 := (.nd (.nd (.nd (packN8 11 34 14 0 6 0 25 0) (.nd (packN4 3 0 19 0) (.nd (.lf 0) (packN2 27 0)))) (.nd (packN8 1 22 16 0 9 0 28 0) (packN8 29 0 12 0 2 0 18 0))) (.nd (.nd (packN8 24 31 5 0 8 0 35 0) (packN8 4 0 20 0 23 0 17 0)) (.nd (packN8 26 33 7 0 10 0 15 0) (packN8 30 0 21 0 13 0 32 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_1_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_1 sfItw_22_1 sfC_22_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_22_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_1 (by decide))) := extend_tree_nz (by decide) sfHor_22 sfTw_22_1 sfTr_22_1_e sfTr_22_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_22_2 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 17 0 21 18 4 0) (packN8 23 22 15 0 19 8 2 0)) (.nd (packN8 1 12 5 0 9 6 14 0) (packN8 11 20 16 0 7 10 3 0))), v0Inv := (.nd (.nd (packN8 0 11 22 0 12 19 17 0) (packN8 14 20 23 0 21 18 13 0)) (.nd (packN8 1 8 5 0 9 4 16 0) (packN8 15 6 3 0 7 2 10 0))), s0 := (.nd (.nd (packN8 1 4 10 0 14 18 22 0) (.nd (.nd (packN2 3 6) (.lf 0)) (packN4 8 20 2 0))) (.nd (packN8 23 5 19 0 15 9 12 0) (packN8 13 7 21 0 17 11 16 0))), v1 := (.nd (.nd (packN8 0 17 5 0 15 23 9 0) (packN8 12 20 6 0 1 10 18 0)) (.nd (packN8 2 19 4 0 13 22 8 0) (packN8 14 21 7 0 3 11 16 0))), v1Inv := (.nd (.nd (packN8 0 15 13 0 9 18 2 0) (packN8 1 14 22 0 10 21 3 0)) (.nd (packN8 6 16 12 0 8 19 5 0) (packN8 7 17 23 0 11 20 4 0))), s1 := (.nd (.nd (packN8 2 17 18 0 6 21 14 0) (packN8 12 16 11 0 7 10 15 0)) (.nd (packN8 3 19 8 0 4 23 1 0) (.nd (.nd (packN2 5 20) (.lf 0)) (packN4 9 22 13 0)))), v2 := (.nd (.nd (packN8 0 4 7 0 14 18 9 0) (packN8 23 15 20 0 6 21 1 0)) (.nd (packN8 12 3 8 0 16 19 11 0) (packN8 13 17 10 0 5 22 2 0))), v2Inv := (.nd (.nd (packN8 0 5 9 0 16 10 1 0) (packN8 15 20 11 0 6 23 4 0)) (.nd (packN8 14 19 12 0 7 22 3 0) (packN8 17 21 13 0 8 2 18 0))), s2 := (.nd (.nd (packN8 12 6 20 0 3 10 23 0) (packN8 4 19 9 0 5 0 16 0)) (.nd (packN8 2 18 11 0 7 22 14 0) (packN8 15 21 1 0 8 13 17 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_2_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_2 sfItw_22_2 sfC_22_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 34 4 0 32 0 27 0) (packN8 30 0 15 0 21 0 2 0)) (.nd (packN8 10 23 25 0 18 0 26 0) (packN8 31 0 17 0 7 0 35 0))) (.nd (.nd (packN8 11 22 3 0 20 0 28 0) (packN8 29 0 16 0 9 0 1 0)) (.nd (packN8 8 12 13 0 19 0 14 0) (packN8 33 0 5 0 6 0 24 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 8 21 0 3 0 31 0) (packN8 16 0 9 0 35 0 25 0)) (.nd (packN8 28 32 10 0 2 0 26 0) (packN8 15 0 33 0 27 0 4 0))) (.nd (.nd (packN8 29 7 22 0 13 0 18 0) (packN8 23 0 12 0 19 0 5 0)) (.nd (packN8 17 30 11 0 1 0 24 0) (packN8 14 0 34 0 20 0 6 0)))), s0 := (.nd (.nd (.nd (packN8 11 20 17 0 30 0 34 0) (.nd (packN4 3 0 18 0) (.nd (.lf 0) (packN2 26 0)))) (.nd (packN8 1 22 19 0 8 0 14 0) (packN8 4 0 23 0 2 0 29 0))) (.nd (.nd (packN8 35 32 5 0 7 0 13 0) (packN8 27 0 9 0 15 0 31 0)) (.nd (packN8 25 24 21 0 10 0 28 0) (packN8 6 0 12 0 16 0 33 0)))), v1 := (.nd (.nd (.nd (packN8 0 33 19 0 29 0 1 0) (packN8 14 0 6 0 26 0 20 0)) (.nd (packN8 3 32 30 0 25 0 12 0) (packN8 18 0 9 0 5 0 23 0))) (.nd (.nd (packN8 2 34 31 0 27 0 13 0) (packN8 16 0 8 0 4 0 21 0)) (.nd (packN8 15 10 28 0 24 0 22 0) (packN8 17 0 11 0 7 0 35 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 34 5 0 21 0 11 0) (packN8 13 0 28 0 26 0 19 0)) (.nd (packN8 1 33 6 0 35 0 12 0) (packN8 20 0 27 0 4 0 18 0))) (.nd (.nd (packN8 24 32 7 0 22 0 10 0) (packN8 14 0 29 0 25 0 8 0)) (.nd (packN8 2 31 16 0 23 0 9 0) (packN8 15 0 30 0 3 0 17 0)))), s1 := (.nd (.nd (.nd (packN8 2 10 18 0 9 0 26 0) (packN8 5 0 21 0 22 0 6 0)) (.nd (.nd (packN4 3 32 17 0) (.nd (.lf 0) (packN2 4 0))) (packN8 8 0 20 0 16 0 28 0))) (.nd (.nd (packN8 13 34 29 0 11 0 24 0) (packN8 7 0 23 0 12 0 27 0)) (.nd (packN8 15 33 31 0 1 0 25 0) (packN8 19 0 35 0 14 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 26 13 0 31 0 29 0) (packN8 6 0 2 0 21 0 19 0)) (.nd (packN8 3 35 12 0 10 0 8 0) (packN8 30 0 16 0 11 0 15 0))) (.nd (.nd (packN8 1 25 14 0 9 0 7 0) (packN8 18 0 4 0 33 0 17 0)) (.nd (packN8 5 34 24 0 22 0 20 0) (packN8 32 0 28 0 23 0 27 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 7 22 0 26 0 19 0) (packN8 21 0 27 0 18 0 23 0)) (.nd (packN8 20 35 5 0 10 0 32 0) (packN8 4 0 11 0 17 0 6 0))) (.nd (.nd (packN8 1 13 29 0 9 0 33 0) (packN8 3 0 12 0 16 0 24 0)) (.nd (packN8 2 34 28 0 14 0 31 0) (packN8 25 0 15 0 30 0 8 0)))), s2 := (.nd (.nd (.nd (packN8 1 31 28 0 20 0 2 0) (packN8 16 0 19 0 24 0 29 0)) (.nd (packN8 4 0 30 0 22 0 25 0) (packN8 18 0 21 0 12 0 32 0))) (.nd (.nd (packN8 3 11 15 0 10 0 35 0) (packN8 6 0 33 0 14 0 7 0)) (.nd (packN8 5 34 17 0 23 0 26 0) (packN8 8 0 13 0 27 0 9 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_2_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_2 sfItw_22_2 sfC_22_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_22_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_2 (by decide))) := extend_tree_nz (by decide) sfHor_22 sfTw_22_2 sfTr_22_2_e sfTr_22_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_22_3 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 5 0 1 19 10 0) (packN8 23 16 8 0 4 20 12 0)) (.nd (packN8 11 14 17 0 3 18 22 0) (packN8 2 7 9 0 6 21 13 0))), v0Inv := (.nd (.nd (packN8 0 18 10 0 6 22 14 0) (packN8 3 21 12 0 7 13 17 0)) (.nd (packN8 4 9 11 0 8 23 15 0) (packN8 5 20 1 0 19 2 16 0))), s0 := (.nd (.nd (packN8 11 7 9 0 6 21 13 0) (packN8 1 20 22 0 5 12 16 0)) (.nd (packN8 3 8 10 0 17 0 15 0) (packN8 4 18 23 0 19 2 14 0))), v1 := (.nd (.nd (packN8 0 3 6 0 22 14 17 0) (packN8 11 4 10 0 9 23 16 0)) (.nd (packN8 1 2 8 0 21 13 18 0) (packN8 20 5 19 0 7 12 15 0))), v1Inv := (.nd (.nd (packN8 0 14 9 0 18 3 23 0) (packN8 17 13 10 0 8 4 20 0)) (.nd (packN8 1 12 6 0 19 5 21 0) (packN8 16 11 2 0 7 22 15 0))), s1 := (.nd (.nd (.nd (packN4 1 15 10 0) (.nd (packN2 5 22) (.lf 0))) (packN8 4 16 19 0 8 21 13 0)) (.nd (packN8 11 18 7 0 14 9 23 0) (packN8 2 17 20 0 6 12 3 0))), v2 := (.nd (.nd (packN8 0 16 20 0 3 18 22 0) (packN8 14 15 21 0 7 11 13 0)) (.nd (packN8 2 17 19 0 5 9 1 0) (packN8 12 6 23 0 8 10 4 0))), v2Inv := (.nd (.nd (packN8 0 16 7 0 15 8 3 0) (packN8 1 20 23 0 19 12 2 0)) (.nd (packN8 13 17 21 0 5 10 14 0) (packN8 4 9 22 0 6 11 18 0))), s2 := (.nd (.nd (packN8 2 17 20 0 16 19 3 0) (.nd (.nd (packN2 14 9) (.lf 0)) (packN4 18 1 12 0))) (.nd (packN8 13 15 11 0 7 23 4 0) (packN8 5 21 10 0 8 22 6 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_3_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_3 sfItw_22_3 sfC_22_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_3_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 16 28 0 34 0 13 0) (packN8 4 0 27 0 19 0 20 0)) (.nd (packN8 3 14 18 0 10 0 11 0) (packN8 35 0 24 0 9 0 29 0))) (.nd (.nd (packN8 1 15 30 0 22 0 23 0) (packN8 2 0 26 0 21 0 8 0)) (.nd (packN8 5 12 6 0 31 0 32 0) (packN8 33 0 25 0 7 0 17 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 27 32 0 29 0 22 0) (packN8 4 0 28 0 35 0 16 0)) (.nd (packN8 5 8 18 0 10 0 21 0) (packN8 19 0 9 0 34 0 17 0))) (.nd (.nd (packN8 1 7 31 0 14 0 23 0) (packN8 3 0 13 0 24 0 30 0)) (.nd (packN8 2 6 12 0 26 0 20 0) (packN8 15 0 25 0 33 0 11 0)))), s0 := (.nd (.nd (.nd (packN8 1 20 15 0 29 0 25 0) (.nd (packN4 2 0 8 0) (.nd (.lf 0) (packN2 30 0)))) (.nd (packN8 35 22 6 0 31 0 24 0) (packN8 27 0 10 0 12 0 18 0))) (.nd (.nd (packN8 3 34 16 0 7 0 13 0) (packN8 4 0 9 0 23 0 17 0)) (.nd (packN8 5 33 21 0 32 0 26 0) (packN8 28 0 11 0 14 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 31 24 0 17 0 14 0) (packN8 8 0 2 0 22 0 25 0)) (.nd (packN8 10 32 34 0 18 0 15 0) (packN8 6 0 4 0 23 0 28 0))) (.nd (.nd (packN8 11 30 35 0 19 0 13 0) (packN8 7 0 3 0 21 0 26 0)) (.nd (packN8 9 33 1 0 20 0 27 0) (packN8 5 0 16 0 12 0 29 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 34 23 0 4 0 16 0) (packN8 22 0 11 0 15 0 30 0)) (.nd (packN8 20 18 10 0 2 0 29 0) (packN8 6 0 12 0 24 0 33 0))) (.nd (.nd (packN8 19 35 8 0 3 0 28 0) (packN8 7 0 13 0 25 0 31 0)) (.nd (packN8 21 17 9 0 1 0 27 0) (packN8 5 0 14 0 26 0 32 0)))), s1 := (.nd (.nd (.nd (packN8 11 33 14 0 7 0 35 0) (packN8 16 0 22 0 24 0 29 0)) (.nd (packN8 3 1 20 0 9 0 28 0) (packN8 5 0 21 0 13 0 32 0))) (.nd (.nd (packN8 2 0 19 0 8 0 26 0) (packN8 17 0 23 0 15 0 31 0)) (.nd (packN8 4 34 18 0 10 0 25 0) (packN8 6 0 12 0 27 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 4 17 0 21 0 11 0) (packN8 5 0 27 0 34 0 22 0)) (.nd (packN8 14 8 16 0 31 0 13 0) (packN8 19 0 30 0 3 0 35 0))) (.nd (.nd (packN8 2 6 18 0 33 0 1 0) (packN8 7 0 29 0 24 0 23 0)) (.nd (packN8 26 10 28 0 32 0 12 0) (packN8 20 0 9 0 15 0 25 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 11 18 0 34 0 13 0) (packN8 32 0 7 0 27 0 19 0)) (.nd (packN8 1 12 17 0 35 0 3 0) (packN8 33 0 28 0 2 0 22 0))) (.nd (.nd (packN8 25 9 16 0 23 0 31 0) (packN8 4 0 8 0 26 0 21 0)) (.nd (packN8 14 30 6 0 24 0 20 0) (packN8 5 0 29 0 15 0 10 0)))), s2 := (.nd (.nd (.nd (packN8 2 34 28 0 10 0 3 0) (packN8 6 0 21 0 22 0 27 0)) (.nd (.nd (packN4 14 24 16 0) (.nd (.lf 0) (packN2 5 0))) (packN8 8 0 23 0 26 0 9 0))) (.nd (.nd (packN8 13 31 18 0 11 0 4 0) (packN8 7 0 33 0 12 0 30 0)) (.nd (packN8 15 25 20 0 1 0 29 0) (packN8 19 0 35 0 17 0 32 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_3_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_3 sfItw_22_3 sfC_22_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_22_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_3 (by decide))) := extend_tree_nz (by decide) sfHor_22 sfTw_22_3 sfTr_22_3_e sfTr_22_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_22_4 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 2 0 9 1 17 0) (packN8 10 5 20 0 6 23 16 0)) (.nd (packN8 11 3 22 0 7 21 18 0) (packN8 8 13 19 0 4 12 14 0))), v0Inv := (.nd (.nd (packN8 0 14 3 0 7 10 23 0) (packN8 8 13 2 0 6 9 15 0)) (.nd (packN8 20 12 4 0 18 21 19 0) (packN8 17 11 1 0 5 22 16 0))), s0 := (.nd (.nd (.nd (packN4 11 14 9 0) (.nd (packN2 2 19) (.lf 0))) (packN8 22 16 8 0 4 20 15 0)) (.nd (packN8 21 18 7 0 13 23 1 0) (packN8 5 17 10 0 6 12 3 0))), v1 := (.nd (.nd (packN8 0 11 21 0 4 17 6 0) (packN8 1 13 12 0 7 8 10 0)) (.nd (packN8 2 23 22 0 5 16 18 0) (packN8 3 15 14 0 19 20 9 0))), v1Inv := (.nd (.nd (packN8 0 21 22 0 4 23 10 0) (packN8 1 13 14 0 12 9 11 0)) (.nd (packN8 2 20 15 0 5 8 18 0) (packN8 3 7 16 0 6 17 19 0))), s1 := (.nd (.nd (packN8 2 8 20 0 5 0 14 0) (packN8 1 10 9 0 18 12 6 0)) (.nd (packN8 3 16 11 0 7 22 15 0) (packN8 4 21 23 0 19 13 17 0))), v2 := (.nd (.nd (packN8 0 12 17 0 18 3 7 0) (packN8 11 14 6 0 21 22 16 0)) (.nd (packN8 1 13 5 0 20 23 15 0) (packN8 19 2 8 0 9 10 4 0))), v2Inv := (.nd (.nd (packN8 0 14 11 0 15 5 16 0) (packN8 19 4 23 0 10 22 18 0)) (.nd (packN8 1 8 7 0 9 6 17 0) (packN8 20 3 2 0 12 21 13 0))), s2 := (.nd (.nd (packN8 1 4 7 0 12 21 13 0) (.nd (.nd (packN2 3 20) (.lf 0)) (packN4 8 10 2 0))) (.nd (packN8 11 5 17 0 6 9 14 0) (packN8 23 18 19 0 15 22 16 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_4_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_4 sfItw_22_4 sfC_22_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 14 30 0 32 0 16 0) (packN8 23 0 27 0 20 0 5 0)) (.nd (packN8 3 13 19 0 22 0 6 0) (packN8 1 0 29 0 9 0 24 0))) (.nd (.nd (packN8 2 15 31 0 34 0 18 0) (packN8 11 0 28 0 8 0 25 0)) (.nd (packN8 35 12 7 0 21 0 4 0) (packN8 33 0 17 0 10 0 26 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 8 24 0 13 0 30 0) (packN8 27 0 12 0 35 0 21 0)) (.nd (packN8 1 9 25 0 15 0 31 0) (packN8 26 0 10 0 32 0 16 0))) (.nd (.nd (packN8 6 7 23 0 14 0 29 0) (packN8 28 0 11 0 34 0 22 0)) (.nd (packN8 2 3 18 0 5 0 20 0) (packN8 19 0 4 0 33 0 17 0)))), s0 := (.nd (.nd (.nd (packN8 2 34 18 0 9 0 26 0) (.nd (packN4 5 0 8 0) (.nd (.lf 0) (packN2 29 0)))) (.nd (packN8 3 22 6 0 30 0 14 0) (packN8 4 0 21 0 15 0 31 0))) (.nd (.nd (packN8 33 32 16 0 10 0 24 0) (packN8 25 0 20 0 12 0 17 0)) (.nd (packN8 35 23 7 0 1 0 28 0) (packN8 27 0 11 0 13 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 32 19 0 6 0 24 0) (packN8 27 0 9 0 4 0 12 0)) (.nd (packN8 13 11 30 0 5 0 2 0) (packN8 28 0 33 0 15 0 22 0))) (.nd (.nd (packN8 1 31 18 0 7 0 34 0) (packN8 26 0 21 0 16 0 23 0)) (.nd (packN8 25 10 29 0 3 0 14 0) (packN8 8 0 35 0 17 0 20 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 32 13 0 7 0 24 0) (packN8 12 0 31 0 28 0 6 0)) (.nd (packN8 26 25 17 0 35 0 5 0) (packN8 8 0 30 0 27 0 18 0))) (.nd (.nd (packN8 1 22 15 0 20 0 3 0) (packN8 10 0 21 0 2 0 19 0)) (.nd (packN8 11 23 16 0 34 0 4 0) (packN8 9 0 29 0 14 0 33 0)))), s1 := (.nd (.nd (.nd (packN8 1 31 15 0 6 0 34 0) (packN8 16 0 32 0 23 0 8 0)) (.nd (.nd (packN4 14 2 30 0) (.nd (.lf 0) (packN2 28 0))) (packN8 7 0 20 0 12 0 29 0))) (.nd (.nd (packN8 13 35 19 0 21 0 27 0) (packN8 3 0 33 0 25 0 9 0)) (.nd (packN8 4 24 18 0 10 0 26 0) (packN8 5 0 22 0 17 0 11 0)))), v2 := (.nd (.nd (.nd (packN8 0 16 31 0 24 0 17 0) (packN8 8 0 25 0 3 0 21 0)) (.nd (packN8 9 30 34 0 2 0 20 0) (packN8 22 0 6 0 27 0 13 0))) (.nd (.nd (packN8 11 28 33 0 4 0 18 0) (packN8 10 0 26 0 15 0 23 0)) (.nd (packN8 7 32 35 0 1 0 19 0) (packN8 12 0 5 0 29 0 14 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 35 32 0 4 0 8 0) (packN8 9 0 26 0 7 0 33 0)) (.nd (packN8 10 18 25 0 5 0 21 0) (packN8 22 0 6 0 31 0 34 0))) (.nd (.nd (packN8 11 17 24 0 2 0 20 0) (packN8 23 0 28 0 30 0 15 0)) (.nd (packN8 12 19 27 0 1 0 14 0) (packN8 3 0 29 0 13 0 16 0)))), s2 := (.nd (.nd (.nd (packN8 11 0 28 0 10 0 4 0) (packN8 2 0 19 0 24 0 30 0)) (.nd (packN8 1 35 20 0 22 0 6 0) (packN8 5 0 12 0 16 0 32 0))) (.nd (.nd (packN8 3 34 18 0 7 0 26 0) (packN8 17 0 23 0 14 0 31 0)) (.nd (packN8 15 25 21 0 9 0 29 0) (packN8 8 0 13 0 27 0 33 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_4_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_4 sfItw_22_4 sfC_22_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_22_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_4 (by decide))) := extend_tree_nz (by decide) sfHor_22 sfTw_22_4 sfTr_22_4_e sfTr_22_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_22_5 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 2 18 0 22 7 10 0) (packN8 13 12 15 0 4 20 9 0)) (.nd (packN8 1 14 16 0 3 8 11 0) (packN8 23 5 17 0 6 19 21 0))), v0Inv := (.nd (.nd (packN8 0 9 21 0 6 22 18 0) (packN8 16 8 12 0 7 4 17 0)) (.nd (packN8 1 11 14 0 19 15 2 0) (packN8 5 23 13 0 20 3 10 0))), s0 := (.nd (.nd (packN8 1 15 20 0 6 19 5 0) (packN8 14 16 11 0 18 3 12 0)) (.nd (packN8 13 10 21 0 7 2 23 0) (packN8 4 0 9 0 8 22 17 0))), v1 := (.nd (.nd (packN8 0 13 20 0 11 5 7 0) (packN8 3 16 10 0 19 23 8 0)) (.nd (packN8 2 14 22 0 18 4 6 0) (packN8 1 17 9 0 21 12 15 0))), v1Inv := (.nd (.nd (packN8 0 18 14 0 21 8 23 0) (packN8 1 5 10 0 13 9 17 0)) (.nd (packN8 3 19 11 0 20 7 16 0) (packN8 2 6 4 0 12 22 15 0))), s1 := (.nd (.nd (.nd (packN4 2 17 15 0) (.nd (packN2 23 22) (.lf 0))) (packN8 3 19 9 0 8 10 16 0)) (.nd (packN8 11 5 7 0 4 20 14 0) (packN8 1 21 18 0 6 12 13 0))), v2 := (.nd (.nd (packN8 0 5 20 0 16 22 7 0) (packN8 8 13 17 0 2 23 15 0)) (.nd (packN8 10 6 18 0 4 21 14 0) (packN8 9 12 19 0 1 11 3 0))), v2Inv := (.nd (.nd (packN8 0 4 2 0 5 8 19 0) (packN8 6 9 1 0 17 20 13 0)) (.nd (packN8 7 10 3 0 16 21 18 0) (packN8 15 11 23 0 12 22 14 0))), s2 := (.nd (.nd (packN8 10 4 9 0 2 18 22 0) (packN8 1 17 8 0 13 21 15 0)) (.nd (packN8 20 19 16 0 6 23 12 0) (.nd (.nd (packN2 5 7) (.lf 0)) (packN4 14 11 3 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_5_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_5 sfItw_22_5 sfC_22_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_5_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 32 1 0 17 0 7 0) (packN8 14 0 28 0 21 0 11 0)) (.nd (packN8 4 29 15 0 18 0 8 0) (packN8 24 0 25 0 34 0 35 0))) (.nd (.nd (packN8 2 30 13 0 19 0 9 0) (packN8 12 0 26 0 22 0 23 0)) (.nd (packN8 16 31 27 0 20 0 10 0) (packN8 5 0 6 0 3 0 33 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 32 3 0 26 0 6 0) (packN8 2 0 11 0 5 0 20 0)) (.nd (packN8 1 14 10 0 27 0 21 0) (packN8 23 0 13 0 4 0 33 0))) (.nd (.nd (packN8 16 31 8 0 25 0 22 0) (packN8 7 0 12 0 17 0 34 0)) (.nd (packN8 15 30 9 0 28 0 19 0) (packN8 24 0 29 0 18 0 35 0)))), s0 := (.nd (.nd (.nd (packN8 2 30 14 0 10 0 5 0) (packN8 16 0 21 0 24 0 26 0)) (.nd (packN8 4 3 20 0 11 0 25 0) (packN8 7 0 34 0 12 0 29 0))) (.nd (.nd (packN8 13 32 19 0 8 0 6 0) (packN8 17 0 22 0 15 0 31 0)) (.nd (packN8 1 33 18 0 23 0 28 0) (.nd (packN4 9 0 35 0) (.nd (packN2 27 0) (.lf 0)))))), v1 := (.nd (.nd (.nd (packN8 0 13 19 0 1 0 18 0) (packN8 16 0 26 0 32 0 4 0)) (.nd (packN8 9 22 8 0 30 0 5 0) (packN8 14 0 29 0 33 0 24 0))) (.nd (.nd (packN8 10 23 20 0 11 0 6 0) (packN8 15 0 27 0 34 0 35 0)) (.nd (packN8 28 12 7 0 31 0 3 0) (packN8 2 0 17 0 21 0 25 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 12 4 0 18 0 30 0) (packN8 28 0 17 0 35 0 3 0)) (.nd (packN8 7 13 24 0 1 0 20 0) (packN8 25 0 34 0 6 0 10 0))) (.nd (.nd (packN8 8 14 23 0 2 0 31 0) (packN8 26 0 15 0 32 0 22 0)) (.nd (packN8 27 29 16 0 9 0 21 0) (packN8 19 0 33 0 5 0 11 0)))), s1 := (.nd (.nd (.nd (packN8 10 34 15 0 7 0 25 0) (.nd (packN4 35 0 8 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 1 33 6 0 9 0 27 0) (packN8 5 0 12 0 2 0 31 0))) (.nd (.nd (packN8 11 21 18 0 28 0 13 0) (packN8 3 0 19 0 23 0 17 0)) (.nd (packN8 4 24 20 0 30 0 29 0) (packN8 26 0 22 0 14 0 32 0)))), v2 := (.nd (.nd (.nd (packN8 0 23 31 0 30 0 25 0) (packN8 22 0 4 0 15 0 26 0)) (.nd (packN8 32 9 7 0 16 0 34 0) (packN8 29 0 8 0 2 0 13 0))) (.nd (.nd (packN8 1 21 19 0 18 0 35 0) (packN8 10 0 6 0 3 0 14 0)) (.nd (packN8 20 11 5 0 17 0 24 0) (packN8 28 0 27 0 33 0 12 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 2 10 0 22 0 27 0) (packN8 20 0 3 0 31 0 7 0)) (.nd (packN8 14 26 9 0 5 0 28 0) (packN8 21 0 4 0 29 0 8 0))) (.nd (.nd (packN8 1 15 11 0 34 0 24 0) (packN8 19 0 33 0 30 0 6 0)) (.nd (packN8 13 25 17 0 35 0 23 0) (packN8 18 0 32 0 12 0 16 0)))), s2 := (.nd (.nd (.nd (packN8 1 20 17 0 27 0 26 0) (packN8 6 0 22 0 23 0 30 0)) (.nd (packN8 33 24 16 0 29 0 14 0) (packN8 8 0 10 0 13 0 18 0))) (.nd (.nd (packN8 32 31 15 0 11 0 35 0) (packN8 4 0 9 0 12 0 28 0)) (.nd (.nd (packN4 2 34 7 0) (.nd (.lf 0) (packN2 25 0))) (packN8 5 0 21 0 3 0 19 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_5_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_5 sfItw_22_5 sfC_22_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_22_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_5 (by decide))) := extend_tree_nz (by decide) sfHor_22 sfTw_22_5 sfTr_22_5_e sfTr_22_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_22_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_6_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 10 20 0 9 16 4 0) (packN8 3 17 7 0 14 13 23 0)) (.nd (packN8 1 11 19 0 8 15 5 0) (packN8 21 18 6 0 2 12 22 0))), v0Inv := (.nd (.nd (packN8 0 20 5 0 12 8 23 0) (packN8 7 19 16 0 11 15 6 0)) (.nd (packN8 1 18 4 0 13 3 22 0) (packN8 2 9 17 0 10 14 21 0))), s0 := (.nd (.nd (.nd (packN4 1 15 14 0) (.nd (packN2 5 19) (.lf 0))) (packN8 20 16 11 0 4 10 2 0)) (.nd (packN8 3 18 8 0 23 9 12 0) (packN8 21 7 17 0 6 22 13 0))), v1 := (.nd (.nd (packN8 0 7 2 0 22 14 9 0) (packN8 8 17 3 0 19 6 23 0)) (.nd (packN8 10 5 4 0 21 12 11 0) (packN8 20 16 15 0 1 18 13 0))), v1Inv := (.nd (.nd (packN8 0 19 2 0 9 3 21 0) (packN8 8 23 1 0 22 4 20 0)) (.nd (packN8 7 18 12 0 17 5 15 0) (packN8 10 6 13 0 16 14 11 0))), s1 := (.nd (.nd (packN8 10 14 20 0 3 22 6 0) (packN8 4 0 8 0 18 21 12 0)) (.nd (packN8 2 16 11 0 17 19 7 0) (packN8 15 1 23 0 5 13 9 0))), v2 := (.nd (.nd (packN8 0 18 10 0 6 14 12 0) (packN8 3 17 4 0 7 1 21 0)) (.nd (packN8 2 19 16 0 8 13 23 0) (packN8 5 15 22 0 9 11 20 0))), v2Inv := (.nd (.nd (packN8 0 9 5 0 10 15 12 0) (packN8 1 16 8 0 4 11 20 0)) (.nd (packN8 22 18 7 0 3 14 21 0) (packN8 2 17 23 0 6 13 19 0))), s2 := (.nd (.nd (packN8 2 4 7 0 22 18 23 0) (packN8 3 19 16 0 8 12 13 0)) (.nd (packN8 11 15 10 0 6 20 1 0) (.nd (.nd (packN2 5 17) (.lf 0)) (packN4 9 21 14 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_6_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_6 sfItw_22_6 sfC_22_6_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_22_6_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 14 26 0 30 0 19 0) (packN8 6 0 22 0 23 0 28 0)) (.nd (packN8 3 4 13 0 33 0 8 0) (packN8 34 0 20 0 9 0 17 0))) (.nd (.nd (packN8 1 16 25 0 31 0 7 0) (packN8 24 0 21 0 11 0 29 0)) (.nd (packN8 5 2 12 0 35 0 10 0) (packN8 32 0 18 0 27 0 15 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 7 33 0 26 0 5 0) (packN8 34 0 22 0 19 0 28 0)) (.nd (packN8 35 6 23 0 27 0 16 0) (packN8 4 0 20 0 32 0 8 0))) (.nd (.nd (packN8 1 10 30 0 14 0 17 0) (packN8 3 0 21 0 18 0 29 0)) (.nd (packN8 2 11 24 0 13 0 15 0) (packN8 25 0 12 0 31 0 9 0)))), s0 := (.nd (.nd (.nd (packN8 1 30 4 0 10 0 34 0) (packN8 2 0 18 0 22 0 29 0)) (.nd (packN8 0 32 19 0 28 0 25 0) (packN8 24 0 21 0 16 0 31 0))) (.nd (.nd (packN8 3 35 15 0 27 0 13 0) (packN8 6 0 20 0 12 0 17 0)) (.nd (packN8 5 23 7 0 9 0 26 0) (packN8 8 0 11 0 14 0 33 0)))), v1 := (.nd (.nd (.nd (packN8 0 28 4 0 34 0 31 0) (packN8 12 0 21 0 14 0 16 0)) (.nd (packN8 22 29 7 0 3 0 13 0) (packN8 25 0 20 0 8 0 18 0))) (.nd (.nd (packN8 10 27 5 0 33 0 1 0) (packN8 24 0 19 0 26 0 17 0)) (.nd (packN8 23 11 9 0 2 0 15 0) (packN8 35 0 32 0 6 0 30 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 23 28 0 14 0 5 0) (packN8 16 0 22 0 4 0 32 0)) (.nd (packN8 11 8 30 0 1 0 13 0) (packN8 15 0 2 0 12 0 31 0))) (.nd (.nd (packN8 25 9 29 0 19 0 6 0) (packN8 17 0 20 0 26 0 34 0)) (.nd (packN8 10 7 21 0 35 0 33 0) (packN8 18 0 3 0 27 0 24 0)))), s1 := (.nd (.nd (.nd (packN8 10 31 17 0 6 0 25 0) (packN8 5 0 32 0 24 0 27 0)) (.nd (packN8 14 33 30 0 22 0 8 0) (packN8 4 0 23 0 26 0 28 0))) (.nd (.nd (packN8 13 3 18 0 21 0 35 0) (packN8 7 0 19 0 15 0 11 0)) (.nd (.nd (packN4 2 34 20 0) (.nd (.lf 0) (packN2 29 0))) (packN8 9 0 12 0 16 0 1 0)))), v2 := (.nd (.nd (.nd (packN8 0 19 34 0 2 0 18 0) (packN8 23 0 27 0 9 0 24 0)) (.nd (packN8 14 29 3 0 11 0 28 0) (packN8 33 0 7 0 20 0 5 0))) (.nd (.nd (packN8 12 31 4 0 1 0 16 0) (packN8 21 0 25 0 8 0 35 0)) (.nd (packN8 13 30 15 0 10 0 26 0) (packN8 32 0 6 0 22 0 17 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 7 25 0 13 0 28 0) (packN8 17 0 14 0 1 0 26 0)) (.nd (packN8 8 16 24 0 11 0 27 0) (packN8 23 0 15 0 2 0 35 0))) (.nd (.nd (packN8 9 6 31 0 12 0 21 0) (packN8 30 0 5 0 3 0 34 0)) (.nd (packN8 18 29 32 0 10 0 20 0) (packN8 22 0 4 0 19 0 33 0)))), s2 := (.nd (.nd (.nd (packN8 12 2 28 0 20 0 35 0) (packN8 3 0 22 0 14 0 26 0)) (.nd (packN8 1 4 16 0 9 0 24 0) (.nd (packN4 18 0 34 0) (.nd (packN2 13 0) (.lf 0))))) (.nd (.nd (packN8 11 32 19 0 8 0 7 0) (packN8 17 0 33 0 23 0 30 0)) (.nd (packN8 15 5 31 0 10 0 25 0) (packN8 6 0 21 0 27 0 29 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_22_6_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_22 sfTw_22_6 sfItw_22_6 sfC_22_6_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_22_6 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 sfTw_22_6 (by decide))) := extend_tree_nz (by decide) sfHor_22 sfTw_22_6 sfTr_22_6_e sfTr_22_6_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_22_all (t : Fin 12) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_22) (twistFnT 12 (sfTwOf_22 t) (by decide))) := by
  have ht : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_22_0 m (by simpa using hm)
  · exact sfExt_22_1 m (by simpa using hm)
  · exact sfExt_22_2 m (by simpa using hm)
  · exact sfExt_22_3 m (by simpa using hm)
  · exact sfExt_22_4 m (by simpa using hm)
  · exact sfExt_22_5 m (by simpa using hm)
  · exact sfExt_22_6 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_22 sfTw_22_5 sfTw_22_7 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_22_5 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_22 sfTw_22_4 sfTw_22_8 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_22_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_22 sfTw_22_3 sfTw_22_9 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_22_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_22 sfTw_22_2 sfTw_22_10 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_22_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_22 sfTw_22_1 sfTw_22_11 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_22_1 m (by simpa using hm))

end AlspachSixReg
