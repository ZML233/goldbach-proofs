import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreHelper

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_2 : BTree Nat := (.nd (.nd (packN8 1 5 3 0 2 6 4 0) (packN8 5 2 0 4 6 3 1 0)) (.nd (packN8 2 6 4 1 3 0 5 0) (packN8 6 3 1 5 0 4 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_2_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_2_1 : BTree Nat := (packN8 1 5 3 0 2 6 4 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_2_2 : BTree Nat := (packN8 2 6 4 1 3 0 5 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_2_3 : BTree Nat := (packN8 3 0 5 2 4 1 6 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_2_4 : BTree Nat := (.nd (packN4 4 1 6 3) (.nd (packN2 5 2) (.lf 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_2_5 : BTree Nat := (packN8 5 2 0 4 6 3 1 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_2_6 : BTree Nat := (packN8 6 3 1 5 0 4 2 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_2 (t : Fin 7) : BTree Nat :=
  match t.val with
  | 0 => sfTw_2_0
  | 1 => sfTw_2_1
  | 2 => sfTw_2_2
  | 3 => sfTw_2_3
  | 4 => sfTw_2_4
  | 5 => sfTw_2_5
  | _ => sfTw_2_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_2_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_2_0_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 1 11 26 9 15 16 0) (packN8 4 10 19 27 12 14 24 0)) (.nd (packN8 5 3 18 25 7 20 23 0) (packN8 2 8 17 6 13 21 22 0))), v0Inv := (.nd (.nd (packN8 0 12 19 14 2 21 6 0) (packN8 3 9 18 24 27 15 22 0)) (.nd (packN8 16 11 4 25 1 23 7 0) (packN8 17 10 8 26 5 13 20 0))), s0 := (.nd (.nd (packN8 5 23 15 22 2 14 13 0) (packN8 9 19 8 25 0 1 21 0)) (.nd (packN8 3 16 7 27 4 26 11 0) (packN8 10 17 18 6 12 24 20 0))), v1 := (.nd (.nd (packN8 0 5 3 25 9 14 19 0) (packN8 1 13 11 22 17 16 27 0)) (.nd (packN8 2 6 4 23 10 15 20 0) (packN8 8 7 12 21 24 18 26 0))), v1Inv := (.nd (.nd (packN8 0 22 3 7 9 13 11 0) (packN8 1 23 5 15 17 26 20 0)) (.nd (packN8 2 6 4 24 16 27 18 0) (packN8 8 12 10 14 19 25 21 0))), s1 := (.nd (.nd (packN8 2 18 9 3 11 27 19 0) (packN8 1 25 17 5 13 21 15 0)) (.nd (packN8 8 24 10 23 6 0 7 0) (packN8 4 20 12 26 14 22 16 0))), v2 := (.nd (.nd (packN8 0 2 14 20 25 22 10 0) (packN8 6 21 9 8 26 17 5 0)) (.nd (packN8 1 23 16 13 24 15 12 0) (packN8 4 27 11 7 19 18 3 0))), v2Inv := (.nd (.nd (packN8 0 9 26 5 3 24 13 0) (packN8 16 23 12 6 2 20 8 0)) (.nd (packN8 1 22 10 4 14 18 25 0) (packN8 15 7 11 19 27 17 21 0))), s2 := (.nd (.nd (packN8 1 9 7 26 25 13 5 0) (packN8 23 20 12 19 4 15 16 0)) (.nd (packN8 6 18 11 24 3 27 8 0) (packN8 2 14 10 22 0 21 17 0))), d0 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))), d1 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_2_0_e : TransverseLayerDecomp 4 7 (by decide) (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_2 sfTw_2_0 sfItw_2_0 sfC_2_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_2_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 17 2 0 11 7 6 0) (packN8 19 8 3 0 10 0 14 0)) (.nd (packN8 5 15 1 0 12 0 20 0) (packN8 18 13 4 0 9 0 16 0))), v0Inv := (.nd (.nd (packN8 0 15 18 0 11 13 5 0) (packN8 8 3 6 0 12 0 14 0)) (.nd (packN8 9 16 7 0 1 0 19 0) (packN8 10 2 4 0 20 0 17 0))), s0 := (.nd (.nd (packN8 5 17 13 0 6 14 10 0) (packN8 1 11 9 0 20 0 16 0)) (.nd (packN8 3 15 2 0 19 0 7 0) (.nd (packN4 4 18 12 0) (.nd (.lf 0) (packN2 8 0))))), v1 := (.nd (.nd (packN8 0 1 4 0 10 14 20 0) (packN8 13 9 12 0 3 0 16 0)) (.nd (packN8 6 8 5 0 17 0 18 0) (packN8 11 7 19 0 2 0 15 0))), v1Inv := (.nd (.nd (packN8 0 14 17 0 8 12 10 0) (packN8 7 13 4 0 1 0 20 0)) (.nd (packN8 16 5 18 0 9 0 2 0) (packN8 6 11 3 0 19 0 15 0))), s1 := (.nd (.nd (packN8 6 15 9 0 5 18 19 0) (.nd (packN4 4 16 17 0) (.nd (packN2 13 0) (.lf 0)))) (.nd (packN8 8 3 7 0 12 0 11 0) (packN8 2 20 10 0 14 0 1 0))), v2 := (.nd (.nd (packN8 0 4 12 0 3 2 14 0) (packN8 6 9 20 0 8 0 17 0)) (.nd (packN8 1 11 13 0 10 0 19 0) (packN8 5 16 15 0 7 0 18 0))), v2Inv := (.nd (.nd (packN8 0 19 6 0 16 10 8 0) (packN8 20 15 5 0 2 0 12 0)) (.nd (packN8 1 14 18 0 3 0 9 0) (packN8 4 13 17 0 7 0 11 0))), s2 := (.nd (.nd (packN8 1 2 7 0 11 15 13 0) (packN8 0 4 8 0 5 0 19 0)) (.nd (packN8 6 18 16 0 3 0 20 0) (packN8 10 17 9 0 12 0 14 0))), d0 := (.lf false), d1 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))), d2 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_2_0_o : TransverseLayerDecomp 3 7 (by decide) (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_2 sfTw_2_0 sfItw_2_0 sfC_2_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_2_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 7) (layeredAdj m 7 (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_0 (by decide))) := extend_tree_zero (by decide) sfHor_2 sfTw_2_0 sfTr_2_0_e sfTr_2_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_2_1 : BTree Nat := (packN8 6 3 1 5 0 4 2 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_2_1_e : TreeLayerCert := { v0 := (.nd (packN8 0 5 9 4 1 10 13 0) (packN8 2 11 8 6 7 3 12 0)), v0Inv := (.nd (packN8 0 5 12 7 1 10 13 0) (packN8 2 4 8 6 11 9 3 0)), s0 := (.nd (.nd (packN4 2 13 6 5) (.nd (packN2 1 3) (.lf 0))) (packN8 7 8 11 12 4 10 9 0)), v1 := (.nd (packN8 0 2 5 11 12 10 1 0) (packN8 7 9 3 13 6 4 8 0)), v1Inv := (.nd (packN8 0 7 11 2 8 10 3 0) (packN8 6 9 4 13 5 12 1 0)), s1 := (.nd (packN8 7 2 11 6 9 4 5 0) (packN8 8 10 3 0 1 13 12 0)), v2 := (.nd (packN8 0 11 7 4 6 3 10 0) (packN8 1 9 8 5 13 2 12 0)), v2Inv := (.nd (packN8 0 5 12 7 11 6 2 0) (packN8 1 9 13 3 10 8 4 0)), s2 := (.nd (packN8 1 10 5 11 4 12 13 0) (packN8 6 3 0 7 2 9 8 0)), d0 := (.lf false), d1 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))), d2 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_2_1_e : TransverseLayerDecomp 2 7 (by decide) (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_2 sfTw_2_1 sfItw_2_1 sfC_2_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_2_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 17 5 0 2 20 8 0) (packN8 14 18 11 0 1 0 12 0)) (.nd (packN8 7 16 4 0 3 0 13 0) (packN8 15 19 9 0 6 0 10 0))), v0Inv := (.nd (.nd (packN8 0 17 12 0 9 20 14 0) (packN8 4 18 15 0 7 0 2 0)) (.nd (packN8 6 16 11 0 8 0 13 0) (packN8 5 19 10 0 1 0 3 0))), s0 := (.nd (.nd (packN8 7 18 13 0 11 0 10 0) (packN8 3 19 17 0 5 0 15 0)) (.nd (packN8 6 16 8 0 4 0 12 0) (packN8 1 20 9 0 14 0 2 0))), v1 := (.nd (.nd (packN8 0 16 13 0 15 5 7 0) (packN8 4 10 19 0 18 0 1 0)) (.nd (packN8 2 9 6 0 20 0 8 0) (packN8 17 3 12 0 11 0 14 0))), v1Inv := (.nd (.nd (packN8 0 16 13 0 2 5 11 0) (packN8 1 6 18 0 9 0 15 0)) (.nd (packN8 14 3 17 0 20 0 8 0) (packN8 19 10 7 0 12 0 4 0))), s1 := (.nd (.nd (packN8 2 9 1 0 17 18 7 0) (packN8 4 11 3 0 19 0 16 0)) (.nd (.nd (packN4 14 15 10 0) (.nd (.lf 0) (packN2 6 0))) (packN8 5 12 13 0 8 0 20 0))), v2 := (.nd (.nd (packN8 0 15 19 0 7 6 12 0) (packN8 2 3 18 0 20 0 10 0)) (.nd (packN8 1 16 17 0 13 0 11 0) (packN8 9 4 5 0 14 0 8 0))), v2Inv := (.nd (.nd (packN8 0 17 15 0 19 6 12 0) (packN8 2 10 14 0 20 0 7 0)) (.nd (packN8 1 9 3 0 11 0 5 0) (packN8 18 8 13 0 4 0 16 0))), s2 := (.nd (.nd (packN8 1 3 15 0 6 14 11 0) (.nd (packN4 9 5 8 0) (.nd (.lf 0) (packN2 19 0)))) (.nd (packN8 2 18 7 0 12 0 20 0) (packN8 4 17 10 0 13 0 16 0))), d0 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))), d1 := (.lf false), d2 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_2_1_o : TransverseLayerDecomp 3 7 (by decide) (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_2 sfTw_2_1 sfItw_2_1 sfC_2_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_2_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 7) (layeredAdj m 7 (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_1 (by decide))) := extend_tree_nz (by decide) sfHor_2 sfTw_2_1 sfTr_2_1_e sfTr_2_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_2_2 : BTree Nat := (packN8 5 2 0 4 6 3 1 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_2_2_e : TreeLayerCert := { v0 := (.nd (packN8 0 10 8 5 2 6 1 0) (packN8 7 11 13 12 9 4 3 0)), v0Inv := (.nd (packN8 0 4 11 13 2 8 10 0) (packN8 6 3 12 5 7 9 1 0)), s0 := (.nd (packN8 7 13 5 0 9 11 4 0) (packN8 3 8 12 1 10 6 2 0)), v1 := (.nd (packN8 0 12 3 4 6 9 7 0) (packN8 1 10 8 2 5 11 13 0)), v1Inv := (.nd (packN8 0 5 12 8 13 9 2 0) (packN8 1 10 3 7 4 11 6 0)), s1 := (.nd (packN8 1 7 2 10 0 9 5 0) (packN8 6 11 3 12 8 4 13 0)), v2 := (.nd (packN8 0 9 1 13 10 12 3 0) (packN8 5 7 2 6 8 11 4 0)), v2Inv := (.nd (packN8 0 3 7 10 5 2 13 0) (packN8 4 8 1 12 6 11 9 0)), s2 := (.nd (.nd (packN4 5 1 9 11) (.nd (packN2 3 8) (.lf 0))) (packN8 2 7 10 6 4 13 12 0)), d0 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_2_2_e : TransverseLayerDecomp 2 7 (by decide) (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_2 sfTw_2_2 sfItw_2_2 sfC_2_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_2_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 10 0 16 7 1 0) (packN8 3 13 9 0 19 0 18 0)) (.nd (packN8 5 20 11 0 14 0 6 0) (packN8 4 8 2 0 12 0 17 0))), v0Inv := (.nd (.nd (packN8 0 4 19 0 3 17 7 0) (packN8 11 14 8 0 13 0 5 0)) (.nd (packN8 12 15 10 0 1 0 18 0) (packN8 2 6 9 0 20 0 16 0))), s0 := (.nd (.nd (packN8 5 14 7 0 16 13 10 0) (packN8 1 17 11 0 18 0 19 0)) (.nd (packN8 6 15 2 0 3 0 8 0) (.nd (packN4 4 12 9 0) (.nd (.lf 0) (packN2 20 0))))), v1 := (.nd (.nd (packN8 0 14 17 0 18 6 9 0) (packN8 20 12 15 0 4 0 3 0)) (.nd (packN8 1 7 16 0 11 0 10 0) (packN8 19 13 8 0 5 0 2 0))), v1Inv := (.nd (.nd (packN8 0 9 11 0 6 2 18 0) (packN8 15 4 13 0 20 0 16 0)) (.nd (packN8 1 8 12 0 7 0 19 0) (packN8 14 3 5 0 17 0 10 0))), s1 := (.nd (.nd (packN8 1 15 9 0 5 19 13 0) (.nd (packN4 14 11 3 0) (.nd (.lf 0) (packN2 7 0)))) (.nd (packN8 20 16 10 0 17 0 6 0) (packN8 2 18 4 0 12 0 8 0))), v2 := (.nd (.nd (packN8 0 1 7 0 5 19 20 0) (packN8 4 10 16 0 11 0 15 0)) (.nd (packN8 2 8 9 0 12 0 14 0) (packN8 6 17 18 0 13 0 3 0))), v2Inv := (.nd (.nd (packN8 0 10 17 0 2 12 5 0) (packN8 1 11 18 0 3 0 13 0)) (.nd (packN8 16 19 9 0 4 0 7 0) (packN8 15 20 6 0 8 0 14 0))), s2 := (.nd (.nd (packN8 2 18 10 0 6 14 11 0) (packN8 4 20 17 0 5 0 15 0)) (.nd (packN8 8 19 16 0 12 0 7 0) (packN8 1 0 13 0 9 0 3 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_2_2_o : TransverseLayerDecomp 3 7 (by decide) (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_2 sfTw_2_2 sfItw_2_2 sfC_2_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_2_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 7) (layeredAdj m 7 (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_2 (by decide))) := extend_tree_nz (by decide) sfHor_2 sfTw_2_2 sfTr_2_2_e sfTr_2_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_2_3 : BTree Nat := (.nd (packN4 4 1 6 3) (.nd (packN2 5 2) (.lf 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_2_3_e : TreeLayerCert := { v0 := (.nd (packN8 0 3 10 13 8 5 1 0) (packN8 7 4 12 11 9 6 2 0)), v0Inv := (.nd (packN8 0 2 9 5 7 4 11 0) (packN8 6 3 10 12 8 13 1 0)), s0 := (.nd (packN8 7 9 5 1 3 12 13 0) (packN8 2 10 6 11 4 0 8 0)), v1 := (.nd (packN8 0 8 13 3 9 6 11 0) (packN8 2 4 12 5 7 1 10 0)), v1Inv := (.nd (packN8 0 8 9 5 1 7 10 0) (packN8 11 2 13 4 12 6 3 0)), s1 := (.nd (packN8 2 4 6 11 9 8 1 0) (packN8 3 7 0 12 5 10 13 0)), v2 := (.nd (packN8 0 5 2 10 8 7 11 0) (packN8 1 12 4 6 13 3 9 0)), v2Inv := (.nd (packN8 0 2 5 9 4 12 13 0) (packN8 1 7 8 3 11 6 10 0)), s2 := (.nd (.nd (packN4 1 13 11 7) (.nd (packN2 4 6) (.lf 0))) (packN8 8 5 12 2 10 9 3 0)), d0 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))), d1 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))), d2 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_2_3_e : TransverseLayerDecomp 2 7 (by decide) (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_2 sfTw_2_3 sfItw_2_3 sfC_2_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_2_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 8 2 0 11 18 15 0) (packN8 5 9 10 0 13 0 19 0)) (.nd (packN8 6 7 3 0 12 0 14 0) (packN8 4 16 17 0 20 0 1 0))), v0Inv := (.nd (.nd (packN8 0 19 16 0 3 7 5 0) (packN8 8 20 10 0 1 0 13 0)) (.nd (packN8 15 11 18 0 2 0 6 0) (packN8 9 14 4 0 17 0 12 0))), s0 := (.nd (.nd (packN8 6 18 7 0 11 2 13 0) (packN8 3 0 17 0 5 0 19 0)) (.nd (packN8 8 15 16 0 4 0 20 0) (packN8 10 1 12 0 9 0 14 0))), v1 := (.nd (.nd (packN8 0 4 19 0 5 7 9 0) (packN8 1 20 10 0 17 0 13 0)) (.nd (packN8 2 15 12 0 16 0 11 0) (packN8 3 14 8 0 18 0 6 0))), v1Inv := (.nd (.nd (packN8 0 5 11 0 16 18 9 0) (packN8 1 7 10 0 15 0 19 0)) (.nd (packN8 2 6 12 0 4 0 14 0) (packN8 3 8 13 0 20 0 17 0))), s1 := (.nd (.nd (packN8 2 17 9 0 15 14 10 0) (packN8 1 19 8 0 4 0 7 0)) (.nd (packN8 3 18 11 0 16 0 6 0) (.nd (packN4 5 12 13 0) (.nd (.lf 0) (packN2 20 0))))), v2 := (.nd (.nd (packN8 0 8 10 0 19 5 3 0) (packN8 6 7 2 0 18 0 16 0)) (.nd (packN8 1 13 9 0 20 0 14 0) (packN8 17 12 4 0 11 0 15 0))), v2Inv := (.nd (.nd (packN8 0 14 16 0 11 5 19 0) (packN8 10 6 8 0 2 0 13 0)) (.nd (packN8 1 3 9 0 20 0 17 0) (packN8 12 4 7 0 18 0 15 0))), s2 := (.nd (.nd (packN8 1 15 13 0 3 18 5 0) (packN8 4 11 9 0 17 0 16 0)) (.nd (.nd (packN4 6 19 2 0) (.nd (.lf 0) (packN2 7 0))) (packN8 14 20 10 0 12 0 8 0))), d0 := (.nd (.lf true) (.nd (.lf true) (packB2 true false))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_2_3_o : TransverseLayerDecomp 3 7 (by decide) (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_2 sfTw_2_3 sfItw_2_3 sfC_2_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_2_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 7) (layeredAdj m 7 (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 sfTw_2_3 (by decide))) := extend_tree_nz (by decide) sfHor_2 sfTw_2_3 sfTr_2_3_e sfTr_2_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_2_all (t : Fin 7) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 7) (layeredAdj m 7 (by decide) (horAdjT 7 sfHor_2) (twistFnT 7 (sfTwOf_2 t) (by decide))) := by
  have ht : ∀ x : Fin 7, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_2_0 m (by simpa using hm)
  · exact sfExt_2_1 m (by simpa using hm)
  · exact sfExt_2_2 m (by simpa using hm)
  · exact sfExt_2_3 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_2 sfTw_2_3 sfTw_2_4 (packN8 0 3 5 1 6 2 4 0) (packN8 0 3 5 1 6 2 4 0) rfl rfl rfl rfl (sfExt_2_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_2 sfTw_2_2 sfTw_2_5 (packN8 0 3 5 1 6 2 4 0) (packN8 0 3 5 1 6 2 4 0) rfl rfl rfl rfl (sfExt_2_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_2 sfTw_2_1 sfTw_2_6 (packN8 0 3 5 1 6 2 4 0) (packN8 0 3 5 1 6 2 4 0) rfl rfl rfl rfl (sfExt_2_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_4 : BTree Nat := (.nd (.nd (packN8 1 5 3 7 0 4 2 6) (packN8 4 0 6 2 5 1 7 3)) (.nd (packN8 2 6 0 4 3 7 1 5) (packN8 7 3 5 1 6 2 4 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_4_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_4_1 : BTree Nat := (packN8 1 5 3 7 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_4_2 : BTree Nat := (packN8 2 6 0 4 3 7 1 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_4_3 : BTree Nat := (packN8 3 7 1 5 2 6 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_4_4 : BTree Nat := (packN8 4 0 6 2 5 1 7 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_4_5 : BTree Nat := (packN8 5 1 7 3 4 0 6 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_4_6 : BTree Nat := (packN8 6 2 4 0 7 3 5 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_4_7 : BTree Nat := (packN8 7 3 5 1 6 2 4 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_4 (t : Fin 8) : BTree Nat :=
  match t.val with
  | 0 => sfTw_4_0
  | 1 => sfTw_4_1
  | 2 => sfTw_4_2
  | 3 => sfTw_4_3
  | 4 => sfTw_4_4
  | 5 => sfTw_4_5
  | 6 => sfTw_4_6
  | _ => sfTw_4_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_4_0 : BTree Nat := (packN8 0 4 2 6 1 5 3 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_4_0_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 31 19 3 10 6 26 22) (packN8 9 25 21 12 15 5 28 16)) (.nd (packN8 8 27 17 4 14 7 29 23) (packN8 13 1 18 20 11 2 30 24))), v0Inv := (.nd (.nd (packN8 0 30 1 31 25 27 26 14) (packN8 23 11 4 12 20 28 5 15)) (.nd (packN8 19 9 2 18 22 10 3 13) (packN8 24 8 7 17 21 29 6 16))), s0 := (.nd (.nd (packN8 8 24 9 0 12 22 20 30) (packN8 3 26 14 29 7 23 15 31)) (.nd (packN8 6 21 13 1 2 18 10 28) (packN8 4 17 19 25 5 16 11 27))), v1 := (.nd (.nd (packN8 0 9 5 19 22 28 16 12) (packN8 26 3 25 21 6 31 10 15)) (.nd (packN8 2 1 29 20 14 24 18 8) (packN8 30 27 17 13 4 23 11 7))), v1Inv := (.nd (.nd (packN8 0 12 29 21 7 25 28 20) (packN8 1 13 14 2 6 4 5 3)) (.nd (packN8 17 11 16 10 8 26 27 9) (packN8 18 24 15 19 31 23 30 22))), s1 := (.nd (.nd (packN8 2 18 15 31 5 21 8 24) (packN8 26 10 11 30 4 14 6 22)) (.nd (packN8 3 16 1 17 29 13 12 25) (packN8 27 20 9 28 0 19 7 23))), v2 := (.nd (.nd (packN8 0 22 31 6 15 26 12 16) (packN8 5 19 3 10 21 25 9 28)) (.nd (packN8 1 18 7 2 23 24 14 20) (packN8 13 27 11 8 29 30 17 4))), v2Inv := (.nd (.nd (packN8 0 28 27 21 31 29 12 30) (packN8 25 17 26 20 24 16 13 23)) (.nd (packN8 1 15 14 22 2 6 3 7) (packN8 10 18 11 19 9 5 4 8))), s2 := (.nd (.nd (packN8 1 20 16 25 0 28 14 4) (packN8 10 19 8 24 2 18 9 6)) (.nd (packN8 5 22 17 30 13 29 15 31) (packN8 11 27 12 26 3 21 23 7))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_4_0_e : TransverseLayerDecomp 4 8 (by decide) (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 sfTw_4_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_4 sfTw_4_0 sfItw_4_0 sfC_4_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_4_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 7 23 0 3 16 14 0) (packN8 5 22 11 0 18 9 13 0)) (.nd (packN8 1 6 19 0 2 17 12 0) (packN8 4 20 10 0 21 8 15 0))), v0Inv := (.nd (.nd (packN8 0 20 23 0 3 19 13 0) (packN8 5 6 11 0 17 18 12 0)) (.nd (packN8 1 21 22 0 2 7 14 0) (packN8 4 9 10 0 16 8 15 0))), s0 := (.nd (.nd (.nd (.nd (packN2 1 17) (.lf 0)) (packN4 3 16 13 0)) (packN8 18 21 14 0 22 20 12 0)) (.nd (packN8 5 9 8 0 4 23 15 0) (packN8 2 11 10 0 6 19 7 0))), v1 := (.nd (.nd (packN8 0 19 14 0 21 8 6 0) (packN8 12 11 17 0 13 23 10 0)) (.nd (packN8 4 3 22 0 5 16 2 0) (packN8 20 15 1 0 9 7 18 0))), v1Inv := (.nd (.nd (packN8 0 21 20 0 1 3 2 0) (packN8 13 15 14 0 12 9 8 0)) (.nd (packN8 11 10 7 0 5 4 6 0) (packN8 17 16 18 0 23 22 19 0))), s1 := (.nd (.nd (packN8 4 23 16 0 12 21 20 0) (packN8 10 19 18 0 2 17 22 0)) (.nd (packN8 6 1 14 0 13 5 9 0) (packN8 11 3 15 0 0 7 8 0))), v2 := (.nd (.nd (packN8 0 4 12 0 3 23 21 0) (packN8 5 14 10 0 9 18 19 0)) (.nd (packN8 2 6 8 0 1 22 17 0) (packN8 7 15 13 0 11 16 20 0))), v2Inv := (.nd (.nd (packN8 0 23 9 0 16 15 8 0) (packN8 1 22 10 0 17 21 18 0)) (.nd (packN8 5 13 6 0 2 12 11 0) (packN8 4 14 7 0 3 20 19 0))), s2 := (.nd (.nd (packN8 2 0 10 0 6 4 8 0) (packN8 5 16 13 0 14 18 15 0)) (.nd (packN8 9 19 11 0 7 17 21 0) (packN8 1 20 12 0 3 22 23 0))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_4_0_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 sfTw_4_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_4 sfTw_4_0 sfItw_4_0 sfC_4_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_4_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 sfTw_4_0 (by decide))) := extend_tree_zero (by decide) sfHor_4 sfTw_4_0 sfTr_4_0_e sfTr_4_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_4_1 : BTree Nat := (packN8 1 5 3 7 0 4 2 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_4_1_e : TreeLayerCert := { v0 := (.nd (packN8 0 5 7 2 10 4 11 1) (packN8 8 13 15 6 14 3 12 9)), v0Inv := (.nd (packN8 0 1 10 7 12 2 13 3) (packN8 14 15 8 9 11 6 4 5)), s0 := (.nd (packN8 8 10 3 5 6 14 1 7) (packN8 9 0 13 4 2 12 15 11)), v1 := (.nd (packN8 0 15 2 6 3 12 9 5) (packN8 1 13 11 7 10 14 8 4)), v1Inv := (.nd (packN8 0 7 15 10 4 3 12 11) (packN8 1 6 14 9 2 5 13 8)), s1 := (.nd (packN8 1 15 0 14 11 2 7 6) (packN8 3 8 4 12 10 9 5 13)), v2 := (.nd (packN8 0 15 8 10 5 9 4 3) (packN8 2 14 12 11 1 13 6 7)), v2Inv := (.nd (packN8 0 4 6 5 1 12 7 9) (packN8 3 10 2 11 14 13 15 8)), s2 := (.nd (packN8 2 12 6 4 5 11 15 9) (packN8 8 13 1 10 7 3 0 14)), d0 := (.lf true), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_4_1_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 sfTw_4_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_4 sfTw_4_1 sfItw_4_1 sfC_4_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_4_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 9 19 0 3 22 12 0) (packN8 5 6 15 0 21 16 10 0)) (.nd (packN8 2 1 23 0 18 17 14 0) (packN8 4 7 11 0 20 8 13 0))), v0Inv := (.nd (.nd (packN8 0 22 23 0 3 7 12 0) (packN8 1 5 14 0 18 20 13 0)) (.nd (packN8 17 21 16 0 2 6 15 0) (packN8 4 8 11 0 19 9 10 0))), s0 := (.nd (.nd (.nd (.nd (packN2 2 8) (.lf 0)) (packN4 3 19 14 0)) (packN8 5 21 13 0 7 17 10 0)) (.nd (packN8 6 16 1 0 4 20 9 0) (packN8 18 23 12 0 22 15 11 0))), v1 := (.nd (.nd (packN8 0 22 16 0 19 9 12 0) (packN8 6 21 10 0 3 15 5 0)) (.nd (packN8 4 23 18 0 11 14 13 0) (packN8 2 17 8 0 1 7 20 0))), v1Inv := (.nd (.nd (packN8 0 8 11 0 1 15 12 0) (packN8 3 9 10 0 2 16 21 0)) (.nd (packN8 7 19 20 0 14 18 13 0) (packN8 6 4 5 0 23 17 22 0))), s1 := (.nd (.nd (packN8 4 18 12 0 6 22 13 0) (packN8 19 10 8 0 2 23 15 0)) (.nd (packN8 16 9 14 0 20 17 5 0) (packN8 1 11 3 0 0 21 7 0))), v2 := (.nd (.nd (packN8 0 16 9 0 3 22 21 0) (packN8 5 6 15 0 10 19 12 0)) (.nd (packN8 1 23 8 0 2 18 4 0) (packN8 7 14 13 0 11 17 20 0))), v2Inv := (.nd (.nd (packN8 0 16 9 0 13 15 14 0) (packN8 5 21 6 0 18 20 19 0)) (.nd (packN8 1 23 8 0 2 12 11 0) (packN8 4 22 7 0 3 17 10 0))), s2 := (.nd (.nd (packN8 1 23 15 0 12 16 20 0) (packN8 10 19 11 0 14 18 22 0)) (.nd (packN8 5 0 8 0 7 4 21 0) (packN8 2 17 9 0 3 6 13 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_4_1_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 sfTw_4_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_4 sfTw_4_1 sfItw_4_1 sfC_4_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_4_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 sfTw_4_1 (by decide))) := extend_tree_nz (by decide) sfHor_4 sfTw_4_1 sfTr_4_1_e sfTr_4_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_4_3 : BTree Nat := (packN8 3 7 1 5 2 6 0 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_4_3_e : TreeLayerCert := { v0 := (.nd (packN8 0 10 15 5 12 6 9 3) (packN8 8 1 14 4 7 2 13 11)), v0Inv := (.nd (packN8 0 1 13 2 11 8 10 5) (packN8 9 6 12 7 14 15 3 4)), s0 := (.nd (packN8 8 12 3 7 5 1 2 9) (packN8 6 13 4 10 11 0 15 14)), v1 := (.nd (packN8 0 12 5 15 3 10 6 9) (packN8 1 14 13 11 7 8 4 2)), v1Inv := (.nd (packN8 0 11 7 8 15 10 6 9) (packN8 1 14 4 5 2 13 3 12)), s1 := (.nd (packN8 1 15 12 14 0 8 4 10) (packN8 3 2 13 6 7 9 5 11)), v2 := (.nd (packN8 0 3 12 5 15 9 10 6) (packN8 4 8 11 14 13 1 2 7)), v2Inv := (.nd (packN8 0 9 1 4 7 6 14 13) (packN8 11 10 12 3 8 5 15 2)), s2 := (.nd (packN8 4 9 15 11 3 2 7 6) (packN8 5 1 14 12 8 10 0 13)), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_4_3_e : TransverseLayerDecomp 2 8 (by decide) (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 sfTw_4_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_4 sfTw_4_3 sfItw_4_3 sfC_4_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_4_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 22 8 0 16 11 23 0) (packN8 10 1 13 0 7 17 6 0)) (.nd (packN8 2 5 12 0 20 9 4 0) (packN8 18 3 21 0 15 19 14 0))), v0Inv := (.nd (.nd (packN8 0 4 8 0 13 5 9 0) (packN8 1 3 2 0 14 16 15 0)) (.nd (packN8 18 22 21 0 17 11 10 0) (packN8 19 23 20 0 6 12 7 0))), s0 := (.nd (.nd (packN8 2 20 12 0 6 7 13 0) (packN8 10 16 18 0 14 5 22 0)) (.nd (packN8 3 19 17 0 1 23 21 0) (packN8 11 0 9 0 15 4 8 0))), v1 := (.nd (.nd (packN8 0 16 18 0 5 10 11 0) (packN8 6 15 20 0 17 9 4 0)) (.nd (packN8 1 23 22 0 2 13 12 0) (packN8 7 14 19 0 21 8 3 0))), v1Inv := (.nd (.nd (packN8 0 16 23 0 14 10 13 0) (packN8 5 8 20 0 2 9 19 0)) (.nd (packN8 1 6 22 0 4 7 21 0) (packN8 15 11 12 0 3 17 18 0))), s1 := (.nd (.nd (.nd (.nd (packN2 1 23) (.lf 0)) (packN4 3 19 4 0)) (packN8 17 22 13 0 7 20 10 0)) (.nd (packN8 6 21 8 0 2 18 9 0) (packN8 16 11 12 0 5 15 14 0))), v2 := (.nd (.nd (packN8 0 14 16 0 15 6 19 0) (packN8 5 20 22 0 10 3 1 0)) (.nd (packN8 4 12 17 0 11 2 18 0) (packN8 13 21 23 0 8 7 9 0))), v2Inv := (.nd (.nd (packN8 0 8 7 0 1 18 17 0) (packN8 21 13 6 0 20 10 16 0)) (.nd (packN8 14 9 15 0 2 19 3 0) (packN8 22 12 5 0 23 11 4 0))), s2 := (.nd (.nd (packN8 4 17 16 0 5 21 20 0) (packN8 3 1 8 0 2 23 12 0)) (.nd (packN8 9 22 14 0 13 6 15 0) (packN8 7 18 10 0 0 19 11 0))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_4_3_o : TransverseLayerDecomp 3 8 (by decide) (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 sfTw_4_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_4 sfTw_4_3 sfItw_4_3 sfC_4_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_4_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 sfTw_4_3 (by decide))) := extend_tree_nz (by decide) sfHor_4 sfTw_4_3 sfTr_4_3_e sfTr_4_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_4_all (t : Fin 8) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 8) (layeredAdj m 8 (by decide) (horAdjT 8 sfHor_4) (twistFnT 8 (sfTwOf_4 t) (by decide))) := by
  have ht : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_4_0 m (by simpa using hm)
  · exact sfExt_4_1 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_4 sfTw_4_1 sfTw_4_2 (packN8 0 4 1 5 2 6 3 7) (packN8 0 4 1 5 2 6 3 7) rfl rfl rfl rfl (sfExt_4_1 m (by simpa using hm))
  · exact sfExt_4_3 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_4 sfTw_4_1 sfTw_4_4 (packN8 0 2 1 3 4 6 5 7) (packN8 0 1 4 5 2 3 6 7) rfl rfl rfl rfl (sfExt_4_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_4 sfTw_4_3 sfTw_4_5 (packN8 0 2 4 6 1 3 5 7) (packN8 0 2 4 6 1 3 5 7) rfl rfl rfl rfl (sfExt_4_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_4 sfTw_4_3 sfTw_4_6 (packN8 0 2 7 5 1 3 6 4) (packN8 0 7 4 3 1 6 5 2) rfl rfl rfl rfl (sfExt_4_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_4 sfTw_4_1 sfTw_4_7 (packN8 0 2 1 3 7 5 6 4) (packN8 0 7 4 3 2 5 6 1) rfl rfl rfl rfl (sfExt_4_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_16 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 9 6 2 0 0 8 4 0) (packN8 10 7 3 0 1 0 5 0))) (.nd (.nd (packN8 2 10 6 0 4 1 8 0) (packN8 3 0 7 0 5 0 9 0)) (.nd (packN8 10 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 0 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 1 8 0) (packN8 3 0 7 0 5 0 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_3 : BTree Nat := (.nd (packN8 3 0 7 0 5 2 9 0) (packN8 4 1 8 0 6 0 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_4 : BTree Nat := (.nd (packN8 4 1 8 0 6 3 10 0) (.nd (packN4 5 2 9 0) (.nd (packN2 7 0) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_5 : BTree Nat := (.nd (.nd (packN4 5 2 9 0) (.nd (packN2 7 4) (.lf 0))) (packN8 6 3 10 0 8 0 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_6 : BTree Nat := (.nd (packN8 6 3 10 0 8 5 1 0) (.nd (.nd (packN2 7 4) (.lf 0)) (packN4 9 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_7 : BTree Nat := (.nd (.nd (.nd (packN2 7 4) (.lf 0)) (packN4 9 6 2 0)) (packN8 8 5 1 0 10 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_8 : BTree Nat := (.nd (packN8 8 5 1 0 10 7 3 0) (.nd (packN4 9 6 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_9 : BTree Nat := (.nd (packN8 9 6 2 0 0 8 4 0) (packN8 10 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_16_10 : BTree Nat := (.nd (packN8 10 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_16 (t : Fin 11) : BTree Nat :=
  match t.val with
  | 0 => sfTw_16_0
  | 1 => sfTw_16_1
  | 2 => sfTw_16_2
  | 3 => sfTw_16_3
  | 4 => sfTw_16_4
  | 5 => sfTw_16_5
  | 6 => sfTw_16_6
  | 7 => sfTw_16_7
  | 8 => sfTw_16_8
  | 9 => sfTw_16_9
  | _ => sfTw_16_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_16_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 22 39 0 32 14 7 0) (packN8 35 27 31 0 6 0 41 0)) (.nd (packN8 3 26 40 0 28 21 10 0) (packN8 34 15 19 0 4 0 42 0))) (.nd (.nd (packN8 1 24 38 0 30 12 9 0) (packN8 36 16 20 0 5 0 43 0)) (.nd (packN8 2 25 29 0 17 11 8 0) (packN8 23 13 18 0 37 0 33 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 8 37 0 27 18 33 0) (packN8 14 5 21 0 41 0 10 0)) (.nd (packN8 3 6 23 0 26 30 34 0) (packN8 12 17 32 0 40 0 9 0))) (.nd (.nd (packN8 1 31 11 0 25 28 35 0) (packN8 13 15 42 0 39 0 19 0)) (.nd (packN8 2 4 22 0 43 29 36 0) (packN8 24 16 7 0 38 0 20 0)))), s0 := (.nd (.nd (.nd (packN8 1 30 15 0 41 29 26 0) (packN8 37 34 19 0 21 0 17 0)) (.nd (packN8 35 23 7 0 8 33 25 0) (packN8 5 40 24 0 12 0 28 0))) (.nd (.nd (packN8 3 22 6 0 10 43 27 0) (packN8 4 39 11 0 14 0 31 0)) (.nd (packN8 2 36 18 0 0 42 16 0) (packN8 9 38 32 0 13 0 20 0)))), v1 := (.nd (.nd (.nd (packN8 0 15 4 0 12 37 42 0) (packN8 32 29 22 0 36 0 7 0)) (.nd (packN8 20 16 13 0 24 34 39 0) (packN8 10 27 30 0 5 0 19 0))) (.nd (.nd (packN8 9 14 2 0 23 35 40 0) (packN8 43 28 31 0 38 0 8 0)) (.nd (packN8 21 18 11 0 25 33 6 0) (packN8 1 26 41 0 3 0 17 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 4 34 0 29 25 10 0) (packN8 16 12 2 0 8 0 37 0)) (.nd (packN8 17 42 35 0 6 24 39 0) (packN8 27 13 20 0 33 0 22 0))) (.nd (.nd (packN8 7 43 31 0 1 23 11 0) (packN8 14 40 3 0 18 0 36 0)) (.nd (packN8 15 41 30 0 19 5 38 0) (packN8 28 26 9 0 32 0 21 0)))), s1 := (.nd (.nd (.nd (packN8 9 43 18 0 19 39 25 0) (packN8 2 38 21 0 23 0 27 0)) (.nd (packN8 13 33 29 0 1 40 37 0) (packN8 7 5 31 0 16 0 41 0))) (.nd (.nd (packN8 12 0 15 0 20 42 36 0) (packN8 3 35 32 0 11 0 28 0)) (.nd (packN8 4 34 17 0 22 10 26 0) (packN8 8 6 24 0 14 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 25 7 0 13 30 6 0) (packN8 43 37 28 0 18 0 31 0)) (.nd (packN8 1 3 41 0 11 21 9 0) (packN8 35 27 15 0 16 0 22 0))) (.nd (.nd (packN8 2 14 40 0 12 19 8 0) (packN8 33 38 26 0 17 0 32 0)) (.nd (packN8 34 36 39 0 20 10 42 0) (packN8 24 29 4 0 5 0 23 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 29 14 0 25 17 7 0) (packN8 23 35 11 0 9 0 20 0)) (.nd (packN8 1 3 12 0 43 27 21 0) (packN8 24 37 30 0 33 0 40 0))) (.nd (.nd (packN8 2 5 13 0 26 18 32 0) (packN8 15 36 42 0 8 0 39 0)) (.nd (packN8 34 6 41 0 10 4 38 0) (packN8 16 19 31 0 22 0 28 0)))), s2 := (.nd (.nd (.nd (packN8 2 22 5 0 9 41 13 0) (packN8 6 37 18 0 11 0 26 0)) (.nd (packN8 1 43 17 0 0 31 15 0) (packN8 8 27 23 0 3 0 19 0))) (.nd (.nd (packN8 34 35 16 0 42 39 14 0) (packN8 7 38 10 0 12 0 30 0)) (.nd (packN8 36 24 21 0 20 33 29 0) (packN8 40 28 25 0 4 0 32 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_0_e : TransverseLayerDecomp 4 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_0 sfItw_16_0 sfC_16_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 9 23 0 22 0 27 0) (packN8 26 0 8 0 12 0 18 0)) (.nd (packN8 2 0 30 0 13 0 15 0) (packN8 29 0 6 0 3 0 21 0))) (.nd (.nd (packN8 1 0 32 0 24 0 16 0) (packN8 28 0 7 0 14 0 20 0)) (.nd (packN8 4 0 19 0 11 0 17 0) (packN8 31 0 5 0 25 0 10 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 17 25 0 20 0 9 0) (packN8 3 0 29 0 12 0 5 0)) (.nd (packN8 2 0 28 0 31 0 4 0) (packN8 22 0 8 0 13 0 18 0))) (.nd (.nd (packN8 1 0 27 0 32 0 15 0) (packN8 23 0 30 0 10 0 6 0)) (.nd (packN8 14 0 19 0 11 0 24 0) (packN8 21 0 16 0 26 0 7 0)))), s0 := (.nd (.nd (.nd (packN8 1 30 15 0 7 0 13 0) (packN8 26 0 21 0 14 0 29 0)) (.nd (packN8 4 0 20 0 9 0 28 0) (packN8 5 0 24 0 3 0 19 0))) (.nd (.nd (.nd (packN4 2 0 18 0) (.nd (.lf 0) (packN2 23 0))) (packN8 27 0 10 0 11 0 31 0)) (.nd (packN8 25 0 8 0 12 0 16 0) (packN8 6 0 32 0 17 0 22 0)))), v1 := (.nd (.nd (.nd (packN8 0 22 24 0 23 0 28 0) (packN8 16 0 7 0 6 0 20 0)) (.nd (packN8 3 0 27 0 10 0 31 0) (packN8 13 0 19 0 15 0 21 0))) (.nd (.nd (packN8 2 0 25 0 1 0 30 0) (packN8 14 0 18 0 4 0 11 0)) (.nd (packN8 5 0 29 0 8 0 9 0) (packN8 12 0 17 0 26 0 32 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 31 4 0 11 0 16 0) (packN8 13 0 28 0 7 0 24 0)) (.nd (packN8 1 0 21 0 10 0 15 0) (packN8 12 0 32 0 5 0 25 0))) (.nd (.nd (packN8 9 0 23 0 27 0 17 0) (packN8 3 0 30 0 6 0 19 0)) (.nd (packN8 2 0 22 0 29 0 18 0) (packN8 20 0 8 0 14 0 26 0)))), s1 := (.nd (.nd (.nd (packN8 2 22 14 0 6 0 25 0) (packN8 15 0 11 0 23 0 30 0)) (.nd (packN8 3 0 19 0 8 0 24 0) (.nd (.nd (packN2 4 0) (.lf 0)) (packN4 13 0 31 0)))) (.nd (.nd (packN8 10 0 28 0 20 0 27 0) (packN8 16 0 32 0 12 0 7 0)) (.nd (packN8 5 0 17 0 21 0 29 0) (packN8 18 0 1 0 26 0 9 0)))), v2 := (.nd (.nd (.nd (packN8 0 11 29 0 1 0 25 0) (packN8 20 0 6 0 7 0 2 0)) (.nd (packN8 32 0 16 0 4 0 15 0) (packN8 21 0 27 0 8 0 23 0))) (.nd (.nd (packN8 10 0 18 0 3 0 14 0) (packN8 19 0 28 0 9 0 24 0)) (.nd (packN8 31 0 17 0 5 0 13 0) (packN8 12 0 26 0 30 0 22 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 2 18 0 14 0 29 0) (packN8 10 0 4 0 7 0 21 0)) (.nd (packN8 28 0 17 0 1 0 23 0) (packN8 20 0 31 0 25 0 15 0))) (.nd (.nd (packN8 8 0 19 0 13 0 24 0) (packN8 11 0 6 0 27 0 16 0)) (.nd (packN8 9 0 5 0 32 0 22 0) (packN8 12 0 30 0 26 0 3 0)))), s2 := (.nd (.nd (.nd (packN8 10 31 17 0 30 0 23 0) (packN8 5 0 19 0 1 0 27 0)) (.nd (packN8 24 0 16 0 32 0 25 0) (packN8 28 0 11 0 15 0 29 0))) (.nd (.nd (packN8 3 0 6 0 8 0 14 0) (packN8 7 0 12 0 2 0 18 0)) (.nd (.nd (packN4 4 0 21 0) (.nd (.lf 0) (packN2 26 0))) (packN8 9 0 22 0 13 0 20 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_0_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_0 sfItw_16_0 sfC_16_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_16_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_0 (by decide))) := extend_tree_zero (by decide) sfHor_16 sfTw_16_0 sfTr_16_0_e sfTr_16_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_16_1 : BTree Nat := (.nd (packN8 10 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 6 20 0 3 10 5 0) (packN8 12 19 17 0 13 0 15 0)) (.nd (packN8 1 8 18 0 14 21 4 0) (packN8 2 9 7 0 11 0 16 0))), v0Inv := (.nd (.nd (packN8 0 15 17 0 13 8 2 0) (packN8 3 9 20 0 16 0 5 0)) (.nd (packN8 1 10 19 0 12 21 6 0) (packN8 4 18 7 0 11 0 14 0))), s0 := (.nd (.nd (packN8 1 6 19 0 15 18 2 0) (packN8 3 17 21 0 8 0 13 0)) (.nd (packN8 12 7 10 0 4 0 11 0) (packN8 14 9 20 0 5 0 16 0))), v1 := (.nd (.nd (packN8 0 6 7 0 4 12 20 0) (packN8 1 15 8 0 16 0 19 0)) (.nd (packN8 2 5 9 0 14 11 21 0) (packN8 3 13 10 0 18 0 17 0))), v1Inv := (.nd (.nd (packN8 0 6 10 0 4 12 20 0) (packN8 1 7 11 0 16 0 5 0)) (.nd (packN8 2 15 9 0 17 13 19 0) (packN8 3 14 21 0 8 0 18 0))), s1 := (.nd (.nd (packN8 2 18 10 0 14 21 11 0) (packN8 1 7 20 0 5 0 16 0)) (.nd (packN8 3 6 8 0 15 19 12 0) (.nd (.nd (packN2 4 17) (.lf 0)) (packN4 9 0 13 0)))), v2 := (.nd (.nd (packN8 0 14 4 0 18 1 5 0) (packN8 20 21 13 0 7 0 17 0)) (.nd (packN8 9 12 2 0 8 10 16 0) (packN8 19 11 3 0 6 0 15 0))), v2Inv := (.nd (.nd (packN8 0 13 5 0 8 2 17 0) (packN8 9 4 21 0 7 0 16 0)) (.nd (packN8 20 14 1 0 12 18 10 0) (packN8 11 3 19 0 6 0 15 0))), s2 := (.nd (.nd (packN8 9 17 7 0 2 19 21 0) (.nd (.nd (packN2 13 8) (.lf 0)) (packN4 4 0 12 0))) (.nd (packN8 10 15 20 0 16 11 3 0) (packN8 5 18 1 0 6 0 14 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_1_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_1 sfItw_16_1 sfC_16_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 2 21 0 23 0 27 0) (packN8 5 0 18 0 20 0 15 0)) (.nd (packN8 3 0 31 0 22 0 17 0) (packN8 24 0 8 0 30 0 12 0))) (.nd (.nd (packN8 1 0 10 0 32 0 28 0) (packN8 26 0 7 0 9 0 14 0)) (.nd (packN8 4 0 29 0 11 0 16 0) (packN8 25 0 6 0 19 0 13 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 9 27 0 22 0 6 0) (packN8 3 0 12 0 30 0 25 0)) (.nd (packN8 32 0 20 0 17 0 5 0) (packN8 23 0 10 0 29 0 14 0))) (.nd (.nd (packN8 1 0 26 0 13 0 7 0) (packN8 4 0 16 0 31 0 19 0)) (.nd (packN8 2 0 15 0 11 0 24 0) (packN8 21 0 8 0 28 0 18 0)))), s0 := (.nd (.nd (.nd (packN8 1 22 15 0 6 0 25 0) (packN8 5 0 9 0 13 0 17 0)) (.nd (.nd (.nd (.lf 0) (packN2 7 0)) (packN4 31 0 24 0)) (packN8 27 0 11 0 12 0 19 0))) (.nd (.nd (packN8 3 0 16 0 30 0 23 0) (packN8 26 0 10 0 2 0 18 0)) (.nd (packN8 4 0 21 0 20 0 28 0) (packN8 8 0 32 0 14 0 29 0)))), v1 := (.nd (.nd (.nd (packN8 0 11 22 0 5 0 8 0) (packN8 28 0 15 0 14 0 31 0)) (.nd (packN8 9 0 24 0 4 0 30 0) (packN8 27 0 18 0 2 0 21 0))) (.nd (.nd (packN8 10 0 23 0 6 0 29 0) (packN8 26 0 17 0 3 0 20 0)) (.nd (packN8 7 0 13 0 25 0 32 0) (packN8 16 0 19 0 1 0 12 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 27 7 0 24 0 18 0) (packN8 10 0 29 0 31 0 4 0)) (.nd (packN8 14 0 22 0 1 0 5 0) (packN8 9 0 16 0 12 0 26 0))) (.nd (.nd (packN8 15 0 21 0 2 0 11 0) (packN8 8 0 30 0 19 0 25 0)) (.nd (packN8 13 0 23 0 32 0 6 0) (packN8 3 0 17 0 20 0 28 0)))), s1 := (.nd (.nd (.nd (packN8 10 31 5 0 29 0 13 0) (packN8 25 0 21 0 11 0 26 0)) (.nd (packN8 1 0 19 0 9 0 27 0) (packN8 4 0 23 0 3 0 32 0))) (.nd (.nd (packN8 22 0 18 0 7 0 14 0) (packN8 6 0 12 0 15 0 30 0)) (.nd (.nd (packN4 2 0 8 0) (.nd (.lf 0) (packN2 16 0))) (packN8 28 0 24 0 17 0 20 0)))), v2 := (.nd (.nd (.nd (packN8 0 32 31 0 4 0 19 0) (packN8 1 0 5 0 27 0 14 0)) (.nd (packN8 8 0 24 0 26 0 18 0) (packN8 23 0 6 0 28 0 11 0))) (.nd (.nd (packN8 9 0 22 0 15 0 20 0) (packN8 12 0 7 0 29 0 13 0)) (.nd (packN8 10 0 3 0 25 0 16 0) (packN8 2 0 17 0 30 0 21 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 32 27 0 2 0 18 0) (packN8 8 0 25 0 5 0 14 0)) (.nd (packN8 7 0 26 0 3 0 10 0) (packN8 22 0 17 0 28 0 15 0))) (.nd (.nd (packN8 4 0 23 0 1 0 11 0) (packN8 20 0 31 0 29 0 13 0)) (.nd (packN8 19 0 24 0 30 0 12 0) (packN8 21 0 6 0 9 0 16 0)))), s2 := (.nd (.nd (.nd (packN8 9 0 14 0 10 0 3 0) (packN8 15 0 18 0 23 0 30 0)) (.nd (packN8 4 0 16 0 1 0 25 0) (packN8 17 0 24 0 13 0 31 0))) (.nd (.nd (packN8 12 0 19 0 8 0 27 0) (packN8 7 0 32 0 11 0 28 0)) (.nd (packN8 5 0 20 0 21 0 29 0) (packN8 6 0 2 0 26 0 22 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_1_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_1 sfItw_16_1 sfC_16_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_16_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_1 (by decide))) := extend_tree_nz (by decide) sfHor_16 sfTw_16_1 sfTr_16_1_e sfTr_16_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_16_2 : BTree Nat := (.nd (packN8 9 6 2 0 0 8 4 0) (packN8 10 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 5 17 0 21 7 11 0) (packN8 10 6 14 0 18 0 2 0)) (.nd (packN8 1 4 15 0 20 9 13 0) (packN8 19 8 12 0 16 0 3 0))), v0Inv := (.nd (.nd (packN8 0 7 19 0 17 5 11 0) (packN8 14 6 2 0 18 0 10 0)) (.nd (packN8 1 8 21 0 16 4 13 0) (packN8 15 3 12 0 20 0 9 0))), s0 := (.nd (.nd (packN8 1 17 7 0 6 18 11 0) (packN8 3 16 19 0 8 0 12 0)) (.nd (.nd (.nd (packN2 10 15) (.lf 0)) (packN4 4 20 2 0)) (packN8 5 21 13 0 9 0 14 0))), v1 := (.nd (.nd (packN8 0 4 18 0 9 21 15 0) (packN8 11 12 5 0 17 0 14 0)) (.nd (packN8 2 13 7 0 8 10 16 0) (packN8 20 1 6 0 19 0 3 0))), v1Inv := (.nd (.nd (packN8 0 13 5 0 16 3 18 0) (packN8 1 8 21 0 11 0 14 0)) (.nd (packN8 19 6 4 0 10 20 17 0) (packN8 15 7 2 0 9 0 12 0))), s1 := (.nd (.nd (packN8 2 14 17 0 13 9 1 0) (.nd (.nd (packN2 11 7) (.lf 0)) (packN4 15 0 3 0))) (.nd (packN8 21 19 8 0 6 10 12 0) (packN8 4 18 20 0 5 0 16 0))), v2 := (.nd (.nd (packN8 0 18 15 0 3 19 16 0) (packN8 21 10 14 0 2 0 6 0)) (.nd (packN8 11 9 13 0 1 20 7 0) (packN8 12 8 5 0 4 0 17 0))), v2Inv := (.nd (.nd (packN8 0 12 19 0 7 21 3 0) (packN8 6 16 18 0 14 0 10 0)) (.nd (packN8 5 15 17 0 11 2 9 0) (packN8 4 20 1 0 13 0 8 0))), s2 := (.nd (.nd (packN8 11 7 19 0 15 0 3 0) (packN8 4 9 8 0 17 0 5 0)) (.nd (packN8 2 18 10 0 16 12 14 0) (packN8 1 20 21 0 6 0 13 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_2_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_2 sfItw_16_2 sfC_16_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 11 7 0 31 0 28 0) (packN8 24 0 19 0 6 0 15 0)) (.nd (packN8 2 0 29 0 18 0 27 0) (packN8 23 0 10 0 3 0 14 0))) (.nd (.nd (packN8 1 0 9 0 20 0 26 0) (packN8 25 0 21 0 4 0 13 0)) (.nd (packN8 22 0 30 0 17 0 16 0) (packN8 32 0 8 0 5 0 12 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 7 27 0 23 0 4 0) (packN8 13 0 9 0 31 0 24 0)) (.nd (packN8 2 0 10 0 22 0 25 0) (packN8 12 0 3 0 30 0 19 0))) (.nd (.nd (packN8 1 0 11 0 17 0 5 0) (packN8 15 0 21 0 29 0 18 0)) (.nd (packN8 14 0 20 0 32 0 26 0) (packN8 16 0 6 0 28 0 8 0)))), s0 := (.nd (.nd (.nd (packN8 1 31 15 0 28 0 25 0) (packN8 3 0 18 0 11 0 26 0)) (.nd (packN8 22 0 17 0 8 0 27 0) (packN8 4 0 24 0 12 0 19 0))) (.nd (.nd (packN8 2 0 6 0 29 0 23 0) (packN8 7 0 10 0 14 0 30 0)) (.nd (.nd (packN4 5 0 21 0) (.nd (.lf 0) (packN2 16 0))) (packN8 9 0 32 0 13 0 20 0)))), v1 := (.nd (.nd (.nd (packN8 0 31 14 0 4 0 26 0) (packN8 21 0 8 0 22 0 18 0)) (.nd (packN8 9 0 27 0 13 0 5 0) (packN8 23 0 17 0 1 0 28 0))) (.nd (.nd (packN8 10 0 25 0 2 0 6 0) (packN8 12 0 19 0 32 0 29 0)) (.nd (packN8 20 0 7 0 11 0 16 0) (packN8 24 0 15 0 3 0 30 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 13 27 0 20 0 7 0) (packN8 8 0 3 0 5 0 30 0)) (.nd (packN8 9 0 28 0 1 0 24 0) (packN8 25 0 12 0 16 0 31 0))) (.nd (.nd (packN8 14 0 22 0 2 0 17 0) (packN8 26 0 4 0 10 0 29 0)) (.nd (packN8 15 0 21 0 11 0 18 0) (packN8 19 0 6 0 23 0 32 0)))), s1 := (.nd (.nd (.nd (packN8 10 1 18 0 19 0 4 0) (packN8 2 0 21 0 23 0 30 0)) (.nd (packN8 13 0 29 0 9 0 6 0) (packN8 5 0 32 0 25 0 31 0))) (.nd (.nd (packN8 3 0 15 0 20 0 27 0) (packN8 16 0 12 0 11 0 28 0)) (.nd (packN8 14 0 17 0 22 0 7 0) (.nd (packN4 8 0 24 0) (.nd (packN2 26 0) (.lf 0)))))), v2 := (.nd (.nd (.nd (packN8 0 9 26 0 28 0 21 0) (packN8 22 0 1 0 15 0 18 0)) (.nd (packN8 3 0 13 0 16 0 20 0) (packN8 29 0 30 0 5 0 6 0))) (.nd (.nd (packN8 2 0 24 0 17 0 11 0) (packN8 31 0 10 0 4 0 7 0)) (.nd (packN8 23 0 12 0 14 0 19 0) (packN8 27 0 32 0 25 0 8 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 23 10 0 31 0 17 0) (packN8 13 0 26 0 19 0 8 0)) (.nd (packN8 1 0 28 0 21 0 16 0) (packN8 30 0 4 0 11 0 22 0))) (.nd (.nd (packN8 20 0 9 0 32 0 15 0) (packN8 14 0 24 0 18 0 6 0)) (.nd (packN8 2 0 27 0 25 0 7 0) (packN8 29 0 3 0 12 0 5 0)))), s2 := (.nd (.nd (.nd (packN8 2 21 14 0 9 0 13 0) (packN8 5 0 19 0 1 0 17 0)) (.nd (packN8 3 0 7 0 30 0 24 0) (packN8 8 0 31 0 15 0 32 0))) (.nd (.nd (.nd (packN4 10 0 16 0) (.nd (.lf 0) (packN2 26 0))) (packN8 25 0 11 0 12 0 27 0)) (.nd (packN8 23 0 18 0 20 0 28 0) (packN8 6 0 22 0 4 0 29 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_2_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_2 sfItw_16_2 sfC_16_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_16_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_2 (by decide))) := extend_tree_nz (by decide) sfHor_16 sfTw_16_2 sfTr_16_2_e sfTr_16_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_16_3 : BTree Nat := (.nd (packN8 8 5 1 0 10 7 3 0) (.nd (packN4 9 6 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 5 0 3 18 20 0) (packN8 21 6 8 0 12 0 2 0)) (.nd (packN8 10 7 16 0 14 19 1 0) (packN8 11 17 9 0 4 0 13 0))), v0Inv := (.nd (.nd (packN8 0 9 10 0 7 12 6 0) (packN8 14 20 1 0 18 0 5 0)) (.nd (packN8 13 19 11 0 8 2 15 0) (packN8 4 21 3 0 17 0 16 0))), s0 := (.nd (.nd (packN8 10 8 9 0 5 1 4 0) (packN8 13 19 21 0 17 0 12 0)) (.nd (packN8 2 18 20 0 16 11 15 0) (packN8 14 0 3 0 6 0 7 0))), v1 := (.nd (.nd (packN8 0 14 9 0 4 20 10 0) (packN8 3 12 19 0 5 0 16 0)) (.nd (packN8 1 13 17 0 6 11 18 0) (packN8 2 21 8 0 7 0 15 0))), v1Inv := (.nd (.nd (packN8 0 14 11 0 4 20 18 0) (packN8 3 13 12 0 5 0 16 0)) (.nd (packN8 1 9 8 0 6 19 17 0) (packN8 2 10 21 0 7 0 15 0))), s1 := (.nd (.nd (packN8 1 15 10 0 6 11 21 0) (packN8 4 16 18 0 5 0 13 0)) (.nd (packN8 3 19 17 0 7 20 12 0) (.nd (.nd (packN2 2 8) (.lf 0)) (packN4 9 0 14 0)))), v2 := (.nd (.nd (packN8 0 13 6 0 20 10 15 0) (packN8 21 12 16 0 7 0 3 0)) (.nd (packN8 2 11 14 0 18 9 4 0) (packN8 19 1 17 0 8 0 5 0))), v2Inv := (.nd (.nd (packN8 0 10 7 0 13 4 18 0) (packN8 1 5 20 0 8 0 9 0)) (.nd (packN8 19 11 21 0 15 2 16 0) (packN8 14 3 17 0 6 0 12 0))), s2 := (.nd (.nd (packN8 2 17 6 0 3 18 1 0) (packN8 21 7 9 0 14 0 16 0)) (.nd (.nd (.nd (packN2 10 15) (.lf 0)) (packN4 13 19 11 0)) (packN8 5 20 12 0 8 0 4 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_3_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_3 sfItw_16_3 sfC_16_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_3_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 9 23 0 12 0 24 0) (packN8 31 0 17 0 28 0 4 0)) (.nd (packN8 3 0 30 0 10 0 14 0) (packN8 21 0 16 0 27 0 7 0))) (.nd (.nd (packN8 2 0 32 0 1 0 13 0) (packN8 20 0 18 0 26 0 6 0)) (.nd (packN8 22 0 19 0 29 0 15 0) (packN8 11 0 5 0 25 0 8 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 17 22 0 31 0 24 0) (packN8 28 0 5 0 8 0 12 0)) (.nd (packN8 1 0 21 0 10 0 13 0) (packN8 29 0 3 0 26 0 18 0))) (.nd (.nd (packN8 9 0 20 0 32 0 15 0) (packN8 23 0 6 0 25 0 11 0)) (.nd (packN8 2 0 19 0 7 0 14 0) (packN8 30 0 16 0 27 0 4 0)))), s0 := (.nd (.nd (.nd (packN8 2 30 5 0 9 0 13 0) (packN8 6 0 21 0 1 0 26 0)) (.nd (packN8 3 0 16 0 29 0 27 0) (packN8 7 0 31 0 15 0 19 0))) (.nd (.nd (.nd (packN4 10 0 18 0) (.nd (.lf 0) (packN2 23 0))) (packN8 24 0 11 0 14 0 28 0)) (.nd (packN8 22 0 17 0 12 0 25 0) (packN8 8 0 32 0 4 0 20 0)))), v1 := (.nd (.nd (.nd (packN8 0 10 27 0 9 0 24 0) (packN8 23 0 6 0 29 0 13 0)) (.nd (packN8 3 0 15 0 30 0 14 0) (packN8 11 0 7 0 19 0 32 0))) (.nd (.nd (packN8 1 0 16 0 28 0 25 0) (packN8 22 0 5 0 18 0 2 0)) (.nd (packN8 4 0 17 0 31 0 12 0) (packN8 20 0 26 0 8 0 21 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 30 17 0 15 0 24 0) (packN8 3 0 7 0 27 0 9 0)) (.nd (packN8 29 0 13 0 32 0 23 0) (packN8 20 0 5 0 26 0 10 0))) (.nd (.nd (packN8 1 0 19 0 8 0 25 0) (packN8 21 0 31 0 28 0 12 0)) (.nd (packN8 2 0 14 0 6 0 16 0) (packN8 22 0 4 0 18 0 11 0)))), s1 := (.nd (.nd (.nd (packN8 1 21 15 0 27 0 25 0) (packN8 23 0 9 0 13 0 30 0)) (.nd (.nd (packN4 32 0 19 0) (.nd (.lf 0) (packN2 24 0))) (packN8 5 0 11 0 12 0 31 0))) (.nd (.nd (packN8 3 0 6 0 28 0 14 0) (packN8 7 0 10 0 2 0 18 0)) (.nd (packN8 4 0 8 0 20 0 16 0) (packN8 26 0 22 0 17 0 29 0)))), v2 := (.nd (.nd (.nd (packN8 0 30 23 0 10 0 5 0) (packN8 26 0 31 0 20 0 17 0)) (.nd (packN8 13 0 22 0 7 0 14 0) (packN8 6 0 2 0 21 0 27 0))) (.nd (.nd (packN8 11 0 24 0 9 0 3 0) (packN8 25 0 1 0 19 0 28 0)) (.nd (packN8 15 0 32 0 18 0 16 0) (packN8 8 0 4 0 12 0 29 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 19 27 0 7 0 17 0) (packN8 23 0 12 0 15 0 29 0)) (.nd (packN8 22 0 11 0 8 0 4 0) (packN8 6 0 18 0 26 0 32 0))) (.nd (.nd (packN8 21 0 28 0 9 0 5 0) (packN8 24 0 14 0 2 0 31 0)) (.nd (packN8 25 0 13 0 1 0 30 0) (packN8 10 0 16 0 3 0 20 0)))), s2 := (.nd (.nd (.nd (packN8 11 31 17 0 10 0 22 0) (packN8 5 0 19 0 23 0 27 0)) (.nd (packN8 4 0 20 0 9 0 25 0) (.nd (packN4 8 0 32 0) (.nd (packN2 16 0) (.lf 0))))) (.nd (.nd (packN8 2 0 28 0 7 0 6 0) (packN8 3 0 12 0 15 0 30 0)) (.nd (packN8 14 0 21 0 13 0 29 0) (packN8 18 0 24 0 26 0 1 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_3_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_3 sfItw_16_3 sfC_16_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_16_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_3 (by decide))) := extend_tree_nz (by decide) sfHor_16 sfTw_16_3 sfTr_16_3_e sfTr_16_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_16_4 : BTree Nat := (.nd (.nd (.nd (packN2 7 4) (.lf 0)) (packN4 9 6 2 0)) (packN8 8 5 1 0 10 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 12 20 0 14 16 6 0) (packN8 2 15 4 0 18 0 10 0)) (.nd (packN8 1 13 11 0 7 9 8 0) (packN8 3 17 5 0 19 0 21 0))), v0Inv := (.nd (.nd (packN8 0 20 13 0 10 8 16 0) (packN8 2 6 14 0 12 0 4 0)) (.nd (packN8 1 19 21 0 11 15 17 0) (packN8 3 7 9 0 5 0 18 0))), s0 := (.nd (.nd (packN8 1 9 10 0 5 11 13 0) (packN8 3 19 21 0 8 0 7 0)) (.nd (.nd (.nd (packN2 2 16) (.lf 0)) (packN4 6 12 15 0)) (packN8 14 20 4 0 18 0 17 0))), v1 := (.nd (.nd (packN8 0 17 8 0 5 21 13 0) (packN8 9 4 16 0 1 0 20 0)) (.nd (packN8 10 6 15 0 12 11 2 0) (packN8 7 3 14 0 19 0 18 0))), v1Inv := (.nd (.nd (packN8 0 10 8 0 18 14 5 0) (packN8 13 15 1 0 17 0 11 0)) (.nd (packN8 6 16 2 0 4 20 12 0) (packN8 19 7 21 0 3 0 9 0))), s1 := (.nd (.nd (packN8 10 14 15 0 3 18 1 0) (packN8 20 17 9 0 4 0 13 0)) (.nd (packN8 19 6 7 0 12 11 2 0) (.nd (.nd (packN2 21 8) (.lf 0)) (packN4 5 0 16 0)))), v2 := (.nd (.nd (packN8 0 10 6 0 14 16 20 0) (packN8 4 3 8 0 11 0 19 0)) (.nd (packN8 2 1 7 0 12 18 21 0) (packN8 15 5 9 0 13 0 17 0))), v2Inv := (.nd (.nd (packN8 0 20 10 0 2 12 5 0) (packN8 1 21 16 0 8 0 4 0)) (.nd (packN8 17 15 11 0 19 13 7 0) (packN8 18 14 6 0 9 0 3 0))), s2 := (.nd (.nd (packN8 2 18 9 0 15 21 11 0) (packN8 4 0 1 0 7 0 12 0)) (.nd (packN8 3 10 20 0 16 19 6 0) (packN8 5 17 13 0 8 0 14 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_4_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_4 sfItw_16_4 sfC_16_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 29 8 0 17 0 25 0) (packN8 23 0 2 0 11 0 18 0)) (.nd (packN8 21 0 30 0 13 0 9 0) (packN8 4 0 3 0 24 0 27 0))) (.nd (.nd (packN8 10 0 19 0 15 0 7 0) (packN8 5 0 1 0 22 0 16 0)) (.nd (packN8 32 0 31 0 12 0 20 0) (packN8 6 0 14 0 26 0 28 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 3 29 0 16 0 14 0) (packN8 6 0 27 0 11 0 31 0)) (.nd (packN8 20 0 28 0 1 0 15 0) (packN8 7 0 13 0 23 0 18 0))) (.nd (.nd (packN8 21 0 8 0 26 0 24 0) (packN8 5 0 2 0 10 0 32 0)) (.nd (packN8 22 0 17 0 12 0 30 0) (packN8 25 0 4 0 9 0 19 0)))), s0 := (.nd (.nd (.nd (packN8 10 23 27 0 19 0 26 0) (packN8 6 0 18 0 11 0 29 0)) (.nd (packN8 1 0 16 0 21 0 8 0) (packN8 17 0 24 0 25 0 31 0))) (.nd (.nd (packN8 3 0 15 0 20 0 7 0) (.nd (packN4 4 0 32 0) (.nd (packN2 12 0) (.lf 0)))) (.nd (packN8 14 0 30 0 22 0 28 0) (packN8 9 0 5 0 13 0 2 0)))), v1 := (.nd (.nd (.nd (packN8 0 11 25 0 13 0 32 0) (packN8 8 0 15 0 31 0 18 0)) (.nd (packN8 10 0 12 0 4 0 28 0) (packN8 6 0 5 0 27 0 21 0))) (.nd (.nd (packN8 1 0 23 0 2 0 30 0) (packN8 7 0 16 0 29 0 19 0)) (.nd (packN8 9 0 14 0 22 0 17 0) (packN8 24 0 3 0 26 0 20 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 24 21 0 4 0 7 0) (packN8 10 0 31 0 18 0 26 0)) (.nd (packN8 9 0 28 0 2 0 15 0) (packN8 6 0 11 0 19 0 25 0))) (.nd (.nd (packN8 1 0 27 0 3 0 16 0) (packN8 22 0 30 0 8 0 13 0)) (.nd (packN8 23 0 29 0 32 0 14 0) (packN8 5 0 17 0 20 0 12 0)))), s1 := (.nd (.nd (.nd (packN8 1 30 5 0 7 0 13 0) (packN8 22 0 11 0 14 0 17 0)) (.nd (packN8 4 0 19 0 9 0 25 0) (packN8 24 0 31 0 15 0 28 0))) (.nd (.nd (packN8 10 0 18 0 8 0 23 0) (packN8 3 0 20 0 2 0 27 0)) (.nd (.nd (packN4 32 0 21 0) (.nd (.lf 0) (packN2 26 0))) (packN8 6 0 12 0 16 0 29 0)))), v2 := (.nd (.nd (.nd (packN8 0 9 12 0 8 0 20 0) (packN8 15 0 14 0 18 0 23 0)) (.nd (packN8 3 0 11 0 5 0 32 0) (packN8 28 0 17 0 30 0 25 0))) (.nd (.nd (packN8 2 0 21 0 6 0 31 0) (packN8 26 0 16 0 29 0 24 0)) (.nd (packN8 4 0 13 0 7 0 22 0) (packN8 10 0 19 0 1 0 27 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 26 21 0 8 0 29 0) (packN8 3 0 24 0 16 0 6 0)) (.nd (packN8 1 0 12 0 7 0 5 0) (packN8 9 0 27 0 20 0 14 0))) (.nd (.nd (packN8 15 0 22 0 32 0 30 0) (packN8 10 0 17 0 19 0 13 0)) (.nd (packN8 2 0 23 0 18 0 31 0) (packN8 11 0 28 0 4 0 25 0)))), s2 := (.nd (.nd (.nd (packN8 2 22 17 0 6 0 25 0) (packN8 15 0 31 0 21 0 10 0)) (.nd (packN8 3 0 29 0 8 0 28 0) (packN8 5 0 23 0 16 0 1 0))) (.nd (.nd (.nd (packN4 12 0 19 0) (.nd (.lf 0) (packN2 27 0))) (packN8 7 0 11 0 14 0 30 0)) (.nd (packN8 4 0 20 0 13 0 9 0) (packN8 18 0 24 0 26 0 32 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_4_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_4 sfItw_16_4 sfC_16_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_16_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_4 (by decide))) := extend_tree_nz (by decide) sfHor_16 sfTw_16_4 sfTr_16_4_e sfTr_16_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_16_5 : BTree Nat := (.nd (packN8 6 3 10 0 8 5 1 0) (.nd (.nd (packN2 7 4) (.lf 0)) (packN4 9 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 14 12 0 6 8 18 0) (packN8 2 20 19 0 5 0 15 0)) (.nd (packN8 1 3 21 0 7 10 16 0) (packN8 4 9 17 0 11 0 13 0))), v0Inv := (.nd (.nd (packN8 0 13 20 0 3 18 8 0) (packN8 2 12 21 0 4 0 16 0)) (.nd (packN8 1 11 19 0 6 9 15 0) (packN8 17 10 7 0 5 0 14 0))), s0 := (.nd (.nd (packN8 1 15 10 0 6 9 21 0) (.nd (.nd (packN2 4 16) (.lf 0)) (packN4 7 0 3 0))) (.nd (packN8 2 18 8 0 11 19 14 0) (packN8 20 17 12 0 5 0 13 0))), v1 := (.nd (.nd (packN8 0 21 18 0 5 7 15 0) (packN8 3 11 12 0 8 0 16 0)) (.nd (packN8 2 20 1 0 6 9 17 0) (packN8 4 13 14 0 19 0 10 0))), v1Inv := (.nd (.nd (packN8 0 14 6 0 3 17 10 0) (packN8 1 8 15 0 5 0 11 0)) (.nd (packN8 9 13 21 0 4 16 19 0) (packN8 2 7 18 0 20 0 12 0))), s1 := (.nd (.nd (packN8 2 10 19 0 5 11 14 0) (packN8 3 1 21 0 8 0 15 0)) (.nd (.nd (.nd (packN2 12 16) (.lf 0)) (packN4 6 20 7 0)) (packN8 4 18 13 0 9 0 17 0))), v2 := (.nd (.nd (packN8 0 19 3 0 15 6 8 0) (packN8 21 13 16 0 10 0 18 0)) (.nd (packN8 11 2 5 0 9 17 7 0) (packN8 4 12 14 0 1 0 20 0))), v2Inv := (.nd (.nd (packN8 0 10 12 0 3 15 19 0) (packN8 17 14 6 0 20 0 11 0)) (.nd (packN8 7 21 5 0 9 2 18 0) (packN8 8 16 1 0 13 0 4 0))), s2 := (.nd (.nd (packN8 11 14 7 0 15 19 6 0) (packN8 13 20 1 0 17 0 8 0)) (.nd (packN8 3 0 10 0 16 4 12 0) (packN8 5 2 21 0 18 0 9 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_5_e : TransverseLayerDecomp 2 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_5 sfItw_16_5 sfC_16_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_16_5_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 28 14 0 6 0 30 0) (packN8 23 0 21 0 10 0 15 0)) (.nd (packN8 13 0 17 0 7 0 32 0) (packN8 22 0 18 0 2 0 25 0))) (.nd (.nd (packN8 11 0 16 0 8 0 31 0) (packN8 24 0 20 0 1 0 26 0)) (.nd (packN8 12 0 19 0 9 0 4 0) (packN8 5 0 29 0 3 0 27 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 26 17 0 9 0 5 0) (packN8 27 0 21 0 3 0 32 0)) (.nd (packN8 14 0 22 0 12 0 29 0) (packN8 8 0 6 0 16 0 24 0))) (.nd (.nd (packN8 13 0 18 0 11 0 30 0) (packN8 7 0 20 0 2 0 23 0)) (.nd (packN8 15 0 19 0 1 0 31 0) (packN8 10 0 4 0 28 0 25 0)))), s0 := (.nd (.nd (.nd (packN8 11 4 17 0 7 0 22 0) (.nd (packN4 15 0 18 0) (.nd (packN2 23 0) (.lf 0)))) (.nd (packN8 3 0 29 0 1 0 25 0) (packN8 8 0 5 0 16 0 31 0))) (.nd (.nd (packN8 2 0 19 0 10 0 27 0) (packN8 6 0 20 0 12 0 30 0)) (.nd (packN8 14 0 21 0 13 0 28 0) (packN8 9 0 24 0 26 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 2 8 0 18 0 6 0) (packN8 22 0 16 0 14 0 28 0)) (.nd (packN8 29 0 26 0 24 0 32 0) (packN8 20 0 3 0 21 0 15 0))) (.nd (.nd (packN8 1 0 9 0 7 0 23 0) (packN8 11 0 5 0 12 0 17 0)) (.nd (packN8 31 0 27 0 25 0 30 0) (packN8 19 0 4 0 10 0 13 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 26 20 0 16 0 10 0) (packN8 23 0 6 0 13 0 28 0)) (.nd (packN8 32 0 8 0 15 0 18 0) (packN8 24 0 4 0 12 0 27 0))) (.nd (.nd (packN8 1 0 29 0 17 0 11 0) (packN8 21 0 14 0 31 0 2 0)) (.nd (packN8 22 0 7 0 5 0 19 0) (packN8 9 0 25 0 30 0 3 0)))), s1 := (.nd (.nd (.nd (packN8 1 30 5 0 9 0 25 0) (packN8 6 0 19 0 21 0 17 0)) (.nd (.nd (.nd (.lf 0) (packN2 7 0)) (packN4 8 0 27 0)) (packN8 23 0 11 0 12 0 28 0))) (.nd (.nd (packN8 29 0 15 0 26 0 14 0) (packN8 3 0 10 0 2 0 31 0)) (.nd (packN8 4 0 18 0 20 0 16 0) (packN8 24 0 32 0 13 0 22 0)))), v2 := (.nd (.nd (.nd (packN8 0 10 2 0 21 0 15 0) (packN8 3 0 6 0 25 0 26 0)) (.nd (packN8 20 0 5 0 22 0 13 0) (packN8 12 0 18 0 19 0 29 0))) (.nd (.nd (packN8 9 0 4 0 32 0 14 0) (packN8 1 0 17 0 8 0 28 0)) (.nd (packN8 31 0 7 0 23 0 24 0) (packN8 11 0 16 0 30 0 27 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 9 23 0 13 0 27 0) (packN8 17 0 2 0 6 0 29 0)) (.nd (packN8 16 0 22 0 32 0 28 0) (packN8 20 0 10 0 25 0 15 0))) (.nd (.nd (packN8 5 0 21 0 1 0 12 0) (packN8 18 0 8 0 26 0 30 0)) (.nd (packN8 4 0 14 0 7 0 31 0) (packN8 19 0 11 0 24 0 3 0)))), s2 := (.nd (.nd (.nd (packN8 9 22 15 0 19 0 26 0) (packN8 5 0 31 0 11 0 29 0)) (.nd (.nd (packN4 4 0 16 0) (.nd (.lf 0) (packN2 28 0))) (packN8 17 0 23 0 13 0 2 0))) (.nd (.nd (packN8 12 0 18 0 20 0 8 0) (packN8 7 0 32 0 24 0 27 0)) (.nd (packN8 1 0 30 0 21 0 10 0) (packN8 6 0 25 0 14 0 3 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_16_5_o : TransverseLayerDecomp 3 11 (by decide) (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_16 sfTw_16_5 sfItw_16_5 sfC_16_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_16_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 sfTw_16_5 (by decide))) := extend_tree_nz (by decide) sfHor_16 sfTw_16_5 sfTr_16_5_e sfTr_16_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_16_all (t : Fin 11) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 11) (layeredAdj m 11 (by decide) (horAdjT 11 sfHor_16) (twistFnT 11 (sfTwOf_16 t) (by decide))) := by
  have ht : ∀ x : Fin 11, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_16_0 m (by simpa using hm)
  · exact sfExt_16_1 m (by simpa using hm)
  · exact sfExt_16_2 m (by simpa using hm)
  · exact sfExt_16_3 m (by simpa using hm)
  · exact sfExt_16_4 m (by simpa using hm)
  · exact sfExt_16_5 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_16 sfTw_16_5 sfTw_16_6 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_16_5 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_16 sfTw_16_4 sfTw_16_7 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_16_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_16 sfTw_16_3 sfTw_16_8 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_16_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_16 sfTw_16_2 sfTw_16_9 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_16_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_16 sfTw_16_1 sfTw_16_10 (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) (.nd (packN8 0 3 7 0 9 1 5 0) (packN8 10 2 6 0 8 0 4 0)) rfl rfl rfl rfl (sfExt_16_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_30 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 8 3 12 7 10 5 1 0) (.nd (.nd (packN2 9 4) (.lf 0)) (packN4 11 6 2 0)))) (.nd (.nd (packN8 5 0 9 4 7 2 11 0) (packN8 6 1 10 0 8 3 12 0)) (.nd (packN8 12 7 3 11 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_0 : BTree Nat := (.nd (packN8 0 8 4 12 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 12 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_2 : BTree Nat := (.nd (packN8 2 10 6 1 4 12 8 0) (packN8 3 11 7 0 5 0 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_3 : BTree Nat := (.nd (packN8 3 11 7 2 5 0 9 0) (packN8 4 12 8 0 6 1 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_4 : BTree Nat := (.nd (packN8 4 12 8 3 6 1 10 0) (packN8 5 0 9 0 7 2 11 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_5 : BTree Nat := (.nd (packN8 5 0 9 4 7 2 11 0) (packN8 6 1 10 0 8 3 12 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_6 : BTree Nat := (.nd (packN8 6 1 10 5 8 3 12 0) (.nd (packN4 7 2 11 0) (.nd (packN2 9 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_7 : BTree Nat := (.nd (.nd (packN4 7 2 11 6) (.nd (packN2 9 4) (.lf 0))) (packN8 8 3 12 0 10 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_8 : BTree Nat := (.nd (packN8 8 3 12 7 10 5 1 0) (.nd (.nd (packN2 9 4) (.lf 0)) (packN4 11 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_9 : BTree Nat := (.nd (packN8 9 4 0 8 11 6 2 0) (packN8 10 5 1 0 12 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_10 : BTree Nat := (.nd (packN8 10 5 1 9 12 7 3 0) (packN8 11 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_11 : BTree Nat := (.nd (packN8 11 6 2 10 0 8 4 0) (packN8 12 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_30_12 : BTree Nat := (.nd (packN8 12 7 3 11 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_30 (t : Fin 13) : BTree Nat :=
  match t.val with
  | 0 => sfTw_30_0
  | 1 => sfTw_30_1
  | 2 => sfTw_30_2
  | 3 => sfTw_30_3
  | 4 => sfTw_30_4
  | 5 => sfTw_30_5
  | 6 => sfTw_30_6
  | 7 => sfTw_30_7
  | 8 => sfTw_30_8
  | 9 => sfTw_30_9
  | 10 => sfTw_30_10
  | 11 => sfTw_30_11
  | _ => sfTw_30_12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_30_0 : BTree Nat := (.nd (packN8 0 8 4 12 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_30_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 34 19 36 25 35 44 0) (packN8 4 2 45 0 22 3 50 0)) (.nd (packN8 10 8 11 26 18 29 48 0) (packN8 51 40 47 0 15 41 32 0))) (.nd (.nd (packN8 5 21 24 31 17 30 43 0) (packN8 12 1 46 0 14 42 37 0)) (.nd (packN8 9 7 6 13 23 16 49 0) (packN8 38 27 39 0 20 28 33 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 30 43 26 34 38 17 0) (packN8 4 48 15 0 5 24 47 0)) (.nd (packN8 36 32 10 28 2 45 50 0) (packN8 19 7 12 0 13 21 41 0))) (.nd (.nd (packN8 37 31 9 27 3 46 8 0) (packN8 1 29 33 0 51 20 42 0)) (.nd (packN8 44 40 16 6 18 25 39 0) (packN8 35 23 11 0 14 22 49 0)))), s0 := (.nd (.nd (.nd (packN8 5 33 3 49 7 27 11 0) (packN8 12 31 19 0 51 43 36 0)) (.nd (packN8 1 21 23 37 9 41 13 0) (packN8 45 25 14 0 15 47 29 0))) (.nd (.nd (packN8 40 34 18 50 4 28 17 0) (packN8 10 32 8 0 0 46 16 0)) (.nd (packN8 42 30 24 38 6 48 35 0) (packN8 2 44 22 0 20 39 26 0)))), v1 := (.nd (.nd (.nd (packN8 0 45 35 16 29 13 36 0) (packN8 43 5 3 0 14 46 50 0)) (.nd (packN8 47 19 17 25 26 20 10 0) (packN8 38 31 41 0 9 28 39 0))) (.nd (.nd (packN8 8 32 22 24 34 21 23 0) (packN8 30 44 2 0 1 33 51 0)) (.nd (packN8 42 6 4 12 27 7 11 0) (packN8 37 18 49 0 48 15 40 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 33 48 15 1 31 49 0) (packN8 19 24 42 0 51 37 46 0)) (.nd (packN8 21 9 39 28 26 3 10 0) (packN8 35 6 17 0 12 44 5 0))) (.nd (.nd (packN8 13 45 18 23 14 22 50 0) (packN8 36 7 41 0 40 32 8 0)) (.nd (packN8 20 16 34 29 27 4 11 0) (packN8 43 30 25 0 47 2 38 0)))), s1 := (.nd (.nd (.nd (packN8 8 19 24 35 47 45 25 0) (packN8 3 23 7 0 0 31 15 0)) (.nd (packN8 41 26 13 51 11 43 27 0) (packN8 5 37 17 0 1 33 38 0))) (.nd (.nd (packN8 9 28 4 36 48 49 12 0) (packN8 44 29 20 0 21 32 34 0)) (.nd (packN8 2 22 6 39 50 30 14 0) (packN8 46 40 10 0 16 42 18 0)))), v2 := (.nd (.nd (.nd (packN8 0 34 27 33 9 4 10 0) (packN8 12 41 50 0 17 14 24 0)) (.nd (packN8 6 48 29 26 21 18 15 0) (packN8 3 51 44 0 31 25 36 0))) (.nd (.nd (packN8 1 47 28 38 22 5 2 0) (packN8 11 46 45 0 30 13 37 0)) (.nd (packN8 7 40 42 39 16 19 23 0) (packN8 8 43 49 0 32 20 35 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 15 11 34 7 35 28 0) (packN8 40 30 47 0 4 22 17 0)) (.nd (packN8 25 32 42 20 24 19 50 0) (packN8 2 49 9 0 44 37 13 0))) (.nd (.nd (packN8 1 48 12 23 8 36 46 0) (packN8 41 29 10 0 45 21 18 0)) (.nd (packN8 6 31 43 38 5 39 16 0) (packN8 3 51 27 0 26 33 14 0)))), s2 := (.nd (.nd (.nd (packN8 1 27 17 40 9 41 37 0) (packN8 5 35 33 0 11 49 29 0)) (.nd (packN8 15 47 19 45 2 50 39 0) (packN8 7 26 21 0 13 51 31 0))) (.nd (.nd (packN8 6 38 30 10 22 46 20 0) (packN8 18 36 16 0 25 44 42 0)) (.nd (packN8 8 34 14 43 3 4 28 0) (packN8 12 0 24 0 23 48 32 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_30_0_e : TransverseLayerDecomp 4 13 (by decide) (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_30 sfTw_30_0 sfItw_30_0 sfC_30_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_30_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 16 24 0 15 0 25 0) (packN8 1 21 32 0 37 0 27 0)) (.nd (packN8 4 34 18 0 33 0 30 0) (packN8 22 26 7 0 10 0 2 0))) (.nd (.nd (packN8 5 29 19 0 20 0 17 0) (packN8 14 13 6 0 36 0 28 0)) (.nd (packN8 9 8 31 0 38 0 35 0) (packN8 23 0 12 0 11 0 3 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 20 32 0 35 0 16 0) (packN8 2 13 9 0 23 0 29 0)) (.nd (packN8 30 34 18 0 14 0 38 0) (packN8 21 11 6 0 5 0 26 0))) (.nd (.nd (packN8 4 10 25 0 3 0 24 0) (packN8 1 12 36 0 37 0 33 0)) (.nd (packN8 31 27 17 0 15 0 28 0) (packN8 22 0 7 0 8 0 19 0)))), s0 := (.nd (.nd (.nd (packN8 5 6 29 0 21 0 19 0) (packN8 9 10 33 0 25 0 2 0)) (.nd (.nd (packN4 3 8 31 0) (.nd (packN2 11 0) (.lf 0))) (packN8 7 37 23 0 22 0 35 0))) (.nd (.nd (packN8 14 38 30 0 1 0 17 0) (packN8 4 36 13 0 26 0 34 0)) (.nd (packN8 16 27 18 0 24 0 28 0) (packN8 12 0 15 0 20 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 20 10 0 28 0 3 0) (packN8 18 26 30 0 9 0 21 0)) (.nd (packN8 6 32 36 0 34 0 17 0) (packN8 14 12 37 0 7 0 24 0))) (.nd (.nd (packN8 1 19 23 0 33 0 4 0) (packN8 13 38 29 0 8 0 16 0)) (.nd (packN8 5 27 31 0 35 0 22 0) (packN8 15 0 11 0 2 0 25 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 34 29 0 13 0 30 0) (packN8 25 18 32 0 38 0 8 0)) (.nd (packN8 15 10 4 0 16 0 36 0) (packN8 2 37 27 0 6 0 20 0))) (.nd (.nd (packN8 1 9 26 0 12 0 31 0) (packN8 3 22 28 0 5 0 21 0)) (.nd (packN8 24 11 33 0 23 0 35 0) (packN8 14 0 17 0 7 0 19 0)))), s1 := (.nd (.nd (.nd (packN8 1 27 24 0 7 0 25 0) (.nd (packN4 17 31 19 0) (.nd (.lf 0) (packN2 33 0)))) (.nd (packN8 10 35 13 0 23 0 38 0) (packN8 5 12 21 0 15 0 29 0))) (.nd (.nd (packN8 6 34 22 0 8 0 20 0) (packN8 18 11 16 0 14 0 37 0)) (.nd (packN8 4 9 32 0 3 0 26 0) (packN8 2 0 36 0 28 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 11 7 0 9 0 16 0) (packN8 28 38 24 0 26 0 27 0)) (.nd (packN8 3 4 32 0 5 0 2 0) (packN8 35 13 18 0 21 0 19 0))) (.nd (.nd (packN8 8 12 33 0 10 0 15 0) (packN8 36 25 23 0 34 0 14 0)) (.nd (packN8 29 30 37 0 31 0 1 0) (packN8 22 0 17 0 20 0 6 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 18 24 0 1 0 20 0) (packN8 34 5 15 0 33 0 4 0)) (.nd (packN8 26 13 22 0 9 0 12 0) (packN8 31 36 7 0 29 0 35 0))) (.nd (.nd (packN8 27 17 23 0 8 0 37 0) (packN8 10 19 14 0 38 0 3 0)) (.nd (packN8 2 6 30 0 32 0 28 0) (packN8 16 0 21 0 25 0 11 0)))), s2 := (.nd (.nd (.nd (packN8 8 37 15 0 3 0 23 0) (packN8 30 35 7 0 4 0 36 0)) (.nd (packN8 1 21 17 0 5 0 34 0) (packN8 11 25 9 0 19 0 38 0))) (.nd (.nd (packN8 27 32 16 0 10 0 13 0) (.nd (packN4 31 24 20 0) (.nd (.lf 0) (packN2 28 0)))) (.nd (packN8 29 22 6 0 12 0 14 0) (packN8 33 0 18 0 2 0 26 0)))), d0 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_30_0_o : TransverseLayerDecomp 3 13 (by decide) (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_30 sfTw_30_0 sfItw_30_0 sfC_30_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_30_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 13) (layeredAdj m 13 (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_0 (by decide))) := extend_tree_zero (by decide) sfHor_30 sfTw_30_0 sfTr_30_0_e sfTr_30_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_30_1 : BTree Nat := (.nd (packN8 12 7 3 11 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_30_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 19 3 7 5 17 25 0) (packN8 9 21 24 0 23 14 18 0)) (.nd (packN8 1 20 11 8 10 22 13 0) (packN8 4 16 12 0 15 2 6 0))), v0Inv := (.nd (.nd (packN8 0 19 25 10 3 17 11 0) (packN8 23 14 5 0 15 21 22 0)) (.nd (packN8 1 20 2 12 4 18 13 0) (packN8 8 16 9 0 24 6 7 0))), s0 := (.nd (.nd (packN8 1 17 0 12 5 21 25 0) (packN8 7 6 23 0 19 14 2 0)) (.nd (packN8 9 22 4 13 10 16 18 0) (packN8 11 20 24 0 8 15 3 0))), v1 := (.nd (.nd (packN8 0 23 6 1 3 8 5 0) (packN8 4 9 19 0 10 15 25 0)) (.nd (packN8 12 22 7 13 2 20 17 0) (packN8 16 21 18 0 11 14 24 0))), v1Inv := (.nd (.nd (packN8 0 3 20 15 2 21 1 0) (packN8 5 11 6 0 8 17 23 0)) (.nd (packN8 24 13 18 14 12 19 25 0) (packN8 4 10 7 0 9 16 22 0))), s1 := (.nd (.nd (packN8 12 3 20 23 16 15 4 0) (packN8 10 5 11 0 7 9 1 0)) (.nd (.nd (packN4 13 25 21 24) (.nd (packN2 17 8) (.lf 0))) (packN8 2 18 6 0 19 22 14 0))), v2 := (.nd (.nd (packN8 0 3 19 20 2 23 22 0) (packN8 6 17 13 0 16 12 9 0)) (.nd (packN8 5 4 14 25 15 11 10 0) (packN8 1 18 21 0 24 7 8 0))), v2Inv := (.nd (.nd (packN8 0 6 15 7 17 24 22 0) (packN8 4 19 13 0 2 12 9 0)) (.nd (packN8 3 18 14 25 1 11 10 0) (packN8 16 8 21 0 23 20 5 0))), s2 := (.nd (.nd (packN8 5 24 3 19 17 25 7 0) (packN8 15 23 9 0 1 10 13 0)) (.nd (packN8 2 18 8 0 6 22 21 0) (packN8 4 14 12 0 20 11 16 0))), d0 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_30_1_e : TransverseLayerDecomp 2 13 (by decide) (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_30 sfTw_30_1 sfItw_30_1 sfC_30_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_30_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 25 17 0 31 0 28 0) (packN8 11 2 14 0 29 0 23 0)) (.nd (packN8 9 26 21 0 35 0 16 0) (packN8 19 8 20 0 5 0 37 0))) (.nd (.nd (packN8 1 38 22 0 30 0 3 0) (packN8 6 7 15 0 4 0 36 0)) (.nd (packN8 10 27 13 0 34 0 24 0) (packN8 32 0 33 0 18 0 12 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 7 26 0 38 0 27 0) (packN8 13 29 22 0 31 0 24 0)) (.nd (packN8 36 11 15 0 3 0 34 0) (packN8 5 33 17 0 20 0 9 0))) (.nd (.nd (packN8 1 23 16 0 2 0 32 0) (packN8 14 30 18 0 19 0 12 0)) (.nd (packN8 25 10 6 0 4 0 35 0) (packN8 37 0 28 0 21 0 8 0)))), s0 := (.nd (.nd (.nd (.nd (packN4 1 31 24 0) (.nd (.lf 0) (packN2 23 0))) (packN8 5 37 33 0 25 0 3 0)) (.nd (packN8 7 29 17 0 11 0 27 0) (packN8 19 26 21 0 15 0 35 0))) (.nd (.nd (packN8 9 28 22 0 10 0 38 0) (packN8 18 12 13 0 14 0 4 0)) (.nd (packN8 16 34 32 0 6 0 2 0) (packN8 8 0 36 0 20 0 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 36 21 0 10 0 31 0) (packN8 27 19 3 0 16 0 38 0)) (.nd (packN8 7 22 9 0 30 0 34 0) (packN8 15 13 1 0 25 0 24 0))) (.nd (.nd (packN8 12 35 8 0 5 0 26 0) (packN8 28 18 2 0 17 0 37 0)) (.nd (packN8 32 14 4 0 29 0 33 0) (packN8 23 0 6 0 20 0 11 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 3 12 0 17 0 30 0) (packN8 19 32 15 0 1 0 5 0)) (.nd (packN8 21 26 37 0 8 0 25 0) (packN8 23 28 34 0 35 0 10 0))) (.nd (.nd (packN8 22 27 13 0 18 0 14 0) (packN8 9 29 16 0 38 0 11 0)) (.nd (packN8 20 33 36 0 31 0 4 0) (packN8 2 0 7 0 6 0 24 0)))), s1 := (.nd (.nd (.nd (packN8 12 27 17 0 9 0 11 0) (packN8 3 35 21 0 7 0 15 0)) (.nd (packN8 1 33 13 0 5 0 34 0) (packN8 31 37 14 0 19 0 29 0))) (.nd (.nd (packN8 6 38 25 0 4 0 20 0) (.nd (packN4 30 24 8 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 2 22 18 0 36 0 28 0) (packN8 32 0 10 0 23 0 26 0)))), v2 := (.nd (.nd (.nd (packN8 0 3 15 0 13 0 31 0) (packN8 20 17 9 0 27 0 37 0)) (.nd (packN8 6 12 21 0 1 0 28 0) (packN8 24 38 23 0 10 0 33 0))) (.nd (.nd (packN8 5 11 16 0 26 0 36 0) (packN8 19 30 22 0 35 0 32 0)) (.nd (packN8 7 4 34 0 14 0 29 0) (packN8 25 0 18 0 2 0 8 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 29 17 0 31 0 6 0) (packN8 35 25 4 0 34 0 26 0)) (.nd (packN8 15 19 23 0 14 0 9 0) (packN8 2 38 21 0 11 0 37 0))) (.nd (.nd (packN8 10 30 36 0 20 0 7 0) (packN8 1 28 18 0 8 0 27 0)) (.nd (packN8 32 13 5 0 33 0 12 0) (packN8 3 0 22 0 16 0 24 0)))), s2 := (.nd (.nd (.nd (packN8 5 33 21 0 3 0 25 0) (packN8 17 28 19 0 4 0 29 0)) (.nd (packN8 15 9 31 0 2 0 1 0) (packN8 7 0 23 0 27 0 38 0))) (.nd (.nd (packN8 14 8 30 0 22 0 13 0) (packN8 6 32 34 0 26 0 37 0)) (.nd (packN8 11 10 24 0 12 0 35 0) (packN8 20 0 18 0 16 0 36 0)))), d0 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_30_1_o : TransverseLayerDecomp 3 13 (by decide) (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_30 sfTw_30_1 sfItw_30_1 sfC_30_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_30_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 13) (layeredAdj m 13 (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_1 (by decide))) := extend_tree_nz (by decide) sfHor_30 sfTw_30_1 sfTr_30_1_e sfTr_30_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_30_2 : BTree Nat := (.nd (packN8 11 6 2 10 0 8 4 0) (packN8 12 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_30_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 19 16 11 5 25 17 0) (packN8 9 21 14 0 23 2 7 0)) (.nd (packN8 1 8 15 12 10 13 18 0) (packN8 4 20 22 0 24 3 6 0))), v0Inv := (.nd (.nd (packN8 0 8 17 7 3 19 25 0) (packN8 22 13 5 0 15 11 10 0)) (.nd (packN8 1 12 2 20 4 18 21 0) (packN8 23 16 24 0 14 6 9 0))), s0 := (.nd (.nd (.nd (packN4 1 15 21 16) (.nd (packN2 5 25) (.lf 0))) (packN8 3 7 23 0 19 17 22 0)) (.nd (packN8 9 18 4 13 10 20 2 0) (packN8 11 8 12 0 6 24 14 0))), v1 := (.nd (.nd (packN8 0 1 22 9 14 17 20 0) (packN8 18 15 12 0 16 11 24 0)) (.nd (packN8 5 2 23 8 3 6 19 0) (packN8 13 4 7 0 21 10 25 0))), v1Inv := (.nd (.nd (packN8 0 6 25 14 19 12 10 0) (packN8 17 2 23 0 21 8 4 0)) (.nd (packN8 16 20 24 15 1 7 3 0) (packN8 5 13 22 0 11 9 18 0))), s1 := (.nd (.nd (packN8 5 21 0 25 17 19 7 0) (packN8 15 13 9 0 11 23 3 0)) (.nd (packN8 2 6 8 1 18 22 14 0) (packN8 16 24 10 0 20 12 4 0))), v2 := (.nd (.nd (packN8 0 14 4 11 2 15 16 0) (packN8 21 18 25 0 8 9 6 0)) (.nd (packN8 13 19 12 24 7 20 5 0) (packN8 10 23 17 0 3 22 1 0))), v2Inv := (.nd (.nd (packN8 0 12 6 25 8 21 9 0) (packN8 4 18 3 0 14 23 16 0)) (.nd (packN8 15 11 22 10 13 2 1 0) (packN8 7 17 24 0 5 19 20 0))), s2 := (.nd (.nd (packN8 13 5 3 0 12 9 25 0) (packN8 7 23 2 0 1 11 19 0)) (.nd (packN8 14 16 22 17 6 10 21 0) (packN8 4 18 24 0 8 15 20 0))), d0 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_30_2_e : TransverseLayerDecomp 2 13 (by decide) (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_30 sfTw_30_2 sfItw_30_2 sfC_30_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_30_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 30 24 0 11 0 13 0) (packN8 8 25 16 0 33 0 27 0)) (.nd (packN8 2 36 14 0 7 0 31 0) (packN8 34 37 5 0 22 0 4 0))) (.nd (.nd (packN8 1 35 19 0 6 0 26 0) (packN8 21 38 29 0 9 0 28 0)) (.nd (packN8 3 12 15 0 20 0 32 0) (packN8 10 0 18 0 23 0 17 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 27 20 0 4 0 16 0) (packN8 30 34 11 0 35 0 29 0)) (.nd (packN8 2 6 23 0 7 0 25 0) (packN8 9 37 14 0 18 0 32 0))) (.nd (.nd (packN8 1 12 31 0 13 0 36 0) (packN8 22 38 5 0 24 0 21 0)) (.nd (packN8 3 33 17 0 8 0 28 0) (packN8 10 0 15 0 19 0 26 0)))), s0 := (.nd (.nd (.nd (packN8 1 27 29 0 21 0 19 0) (packN8 17 12 33 0 25 0 4 0)) (.nd (packN8 3 10 13 0 11 0 31 0) (packN8 7 37 23 0 15 0 35 0))) (.nd (.nd (packN8 2 9 30 0 22 0 38 0) (packN8 18 0 34 0 26 0 5 0)) (.nd (packN8 8 36 14 0 6 0 28 0) (packN8 20 0 24 0 16 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 10 17 0 21 0 38 0) (packN8 11 19 28 0 35 0 36 0)) (.nd (packN8 4 1 23 0 14 0 29 0) (packN8 25 8 34 0 3 0 7 0))) (.nd (.nd (packN8 5 9 18 0 13 0 30 0) (packN8 24 32 33 0 27 0 31 0)) (.nd (packN8 12 6 15 0 22 0 37 0) (packN8 20 0 26 0 16 0 2 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 37 15 0 38 0 5 0) (packN8 2 28 7 0 3 0 20 0)) (.nd (packN8 31 22 17 0 32 0 23 0) (packN8 35 24 11 0 10 0 25 0))) (.nd (.nd (packN8 34 21 16 0 33 0 6 0) (packN8 1 27 8 0 9 0 26 0)) (.nd (packN8 14 12 36 0 4 0 13 0) (packN8 30 0 18 0 19 0 29 0)))), s1 := (.nd (.nd (.nd (.nd (packN4 5 8 17 0) (.nd (.lf 0) (packN2 25 0))) (packN8 12 31 21 0 11 0 33 0)) (.nd (packN8 10 26 23 0 9 0 38 0) (packN8 19 30 35 0 22 0 29 0))) (.nd (.nd (packN8 6 34 18 0 1 0 20 0) (packN8 4 36 13 0 14 0 37 0)) (.nd (packN8 16 27 32 0 24 0 3 0) (packN8 2 0 15 0 28 0 7 0)))), v2 := (.nd (.nd (.nd (packN8 0 24 6 0 35 0 26 0) (packN8 9 17 19 0 36 0 38 0)) (.nd (packN8 7 21 31 0 29 0 14 0) (packN8 3 13 15 0 10 0 32 0))) (.nd (.nd (packN8 12 16 30 0 34 0 27 0) (packN8 4 25 20 0 23 0 33 0)) (.nd (packN8 8 22 18 0 28 0 1 0) (packN8 11 0 2 0 5 0 37 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 30 33 0 3 0 32 0) (packN8 5 12 21 0 1 0 11 0)) (.nd (packN8 23 9 19 0 14 0 24 0) (packN8 16 28 35 0 26 0 17 0))) (.nd (.nd (packN8 27 29 36 0 4 0 37 0) (packN8 15 31 34 0 38 0 10 0)) (.nd (packN8 6 8 20 0 7 0 25 0) (packN8 2 0 13 0 22 0 18 0)))), s2 := (.nd (.nd (.nd (packN8 12 37 21 0 9 0 16 0) (packN8 3 23 15 0 7 0 36 0)) (.nd (packN8 26 29 19 0 5 0 27 0) (packN8 30 33 17 0 1 0 31 0))) (.nd (.nd (packN8 38 32 25 0 4 0 13 0) (.nd (packN4 6 24 22 0) (.nd (.lf 0) (packN2 28 0)))) (.nd (packN8 11 34 20 0 35 0 14 0) (packN8 8 0 10 0 2 0 18 0)))), d0 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_30_2_o : TransverseLayerDecomp 3 13 (by decide) (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_30 sfTw_30_2 sfItw_30_2 sfC_30_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_30_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 13) (layeredAdj m 13 (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_2 (by decide))) := extend_tree_nz (by decide) sfHor_30 sfTw_30_2 sfTr_30_2_e sfTr_30_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_30_4 : BTree Nat := (.nd (packN8 9 4 0 8 11 6 2 0) (packN8 10 5 1 0 12 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_30_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 3 14 20 25 23 0) (packN8 2 16 9 0 6 18 21 0)) (.nd (packN8 1 17 8 5 15 13 22 0) (packN8 7 24 10 0 11 19 12 0))), v0Inv := (.nd (.nd (packN8 0 18 9 19 16 4 15 0) (packN8 2 22 11 0 6 13 24 0)) (.nd (packN8 1 17 10 20 25 14 21 0) (packN8 8 23 7 0 3 12 5 0))), s0 := (.nd (.nd (packN8 1 24 9 25 17 15 4 0) (packN8 7 19 23 0 11 21 5 0)) (.nd (packN8 2 16 10 13 0 12 18 0) (packN8 8 14 3 0 20 22 6 0))), v1 := (.nd (.nd (packN8 0 1 23 21 14 25 11 0) (packN8 17 4 5 0 2 7 19 0)) (.nd (packN8 8 9 18 13 15 12 20 0) (packN8 22 3 10 0 24 16 6 0))), v1Inv := (.nd (.nd (packN8 0 23 1 7 18 13 21 0) (packN8 6 9 11 0 15 3 4 0)) (.nd (packN8 16 2 17 20 10 24 25 0) (packN8 19 14 12 0 22 8 5 0))), s1 := (.nd (.nd (packN8 8 21 17 23 3 19 7 0) (packN8 24 5 11 0 1 14 15 0)) (.nd (.nd (packN4 9 22 4 12) (.nd (packN2 10 13) (.lf 0))) (packN8 25 6 20 0 16 18 2 0))), v2 := (.nd (.nd (packN8 0 6 16 9 19 20 14 0) (packN8 11 8 23 0 2 17 4 0)) (.nd (packN8 12 7 15 22 10 25 13 0) (packN8 24 21 1 0 3 18 5 0))), v2Inv := (.nd (.nd (packN8 0 8 18 3 14 20 1 0) (packN8 6 23 5 0 16 25 12 0)) (.nd (packN8 11 22 24 21 15 19 13 0) (packN8 7 4 2 0 17 10 9 0))), s2 := (.nd (.nd (packN8 12 15 21 19 5 25 11 0) (packN8 3 9 2 0 7 0 13 0)) (.nd (packN8 14 18 22 17 6 20 4 0) (packN8 16 10 24 0 8 1 23 0))), d0 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_30_4_e : TransverseLayerDecomp 2 13 (by decide) (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_30 sfTw_30_4 sfItw_30_4 sfC_30_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_30_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 4 8 0 38 0 1 0) (packN8 28 19 33 0 15 0 37 0)) (.nd (packN8 11 10 35 0 27 0 31 0) (packN8 16 13 7 0 22 0 25 0))) (.nd (.nd (packN8 12 5 30 0 26 0 9 0) (packN8 29 18 20 0 23 0 24 0)) (.nd (packN8 6 32 34 0 14 0 36 0) (packN8 3 0 2 0 21 0 17 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 35 6 0 16 0 29 0) (packN8 32 27 21 0 1 0 4 0)) (.nd (packN8 23 19 37 0 34 0 9 0) (packN8 3 8 14 0 11 0 17 0))) (.nd (.nd (packN8 24 20 31 0 25 0 30 0) (packN8 33 28 15 0 38 0 5 0)) (.nd (packN8 7 18 36 0 2 0 10 0) (packN8 22 0 13 0 12 0 26 0)))), s0 := (.nd (.nd (.nd (packN8 12 19 3 0 30 0 25 0) (packN8 5 37 7 0 11 0 29 0)) (.nd (packN8 1 33 13 0 32 0 27 0) (packN8 28 26 21 0 15 0 35 0))) (.nd (.nd (packN8 9 20 4 0 31 0 17 0) (.nd (packN4 10 24 8 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 38 34 18 0 6 0 14 0) (packN8 2 0 22 0 23 0 36 0)))), v1 := (.nd (.nd (.nd (packN8 0 38 26 0 6 0 15 0) (packN8 17 23 9 0 21 0 18 0)) (.nd (packN8 14 11 12 0 24 0 27 0) (packN8 29 35 3 0 25 0 32 0))) (.nd (.nd (packN8 1 33 34 0 19 0 28 0) (packN8 30 36 8 0 20 0 31 0)) (.nd (packN8 22 10 4 0 16 0 5 0) (packN8 7 0 2 0 13 0 37 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 30 11 0 21 0 10 0) (packN8 19 37 13 0 18 0 25 0)) (.nd (packN8 23 17 28 0 35 0 16 0) (packN8 8 32 3 0 2 0 5 0))) (.nd (.nd (packN8 1 33 4 0 20 0 14 0) (packN8 27 31 12 0 15 0 6 0)) (.nd (packN8 22 38 9 0 34 0 26 0) (packN8 7 0 36 0 24 0 29 0)))), s1 := (.nd (.nd (.nd (packN8 1 37 21 0 3 0 16 0) (packN8 9 35 25 0 4 0 27 0)) (.nd (packN8 15 12 31 0 23 0 34 0) (packN8 19 33 17 0 22 0 29 0))) (.nd (.nd (packN8 14 11 30 0 8 0 13 0) (packN8 18 38 20 0 26 0 7 0)) (.nd (packN8 2 0 24 0 10 0 5 0) (packN8 6 0 36 0 28 0 32 0)))), v2 := (.nd (.nd (.nd (packN8 0 31 34 0 27 0 17 0) (packN8 36 12 19 0 10 0 11 0)) (.nd (packN8 6 38 13 0 22 0 23 0) (packN8 33 8 15 0 37 0 4 0))) (.nd (.nd (packN8 5 30 21 0 35 0 18 0) (packN8 28 7 20 0 2 0 3 0)) (.nd (packN8 1 25 14 0 9 0 24 0) (packN8 32 0 16 0 29 0 26 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 7 23 0 38 0 27 0) (packN8 30 4 21 0 36 0 5 0)) (.nd (packN8 13 16 25 0 12 0 31 0) (packN8 2 34 10 0 19 0 33 0))) (.nd (.nd (packN8 3 6 24 0 11 0 35 0) (packN8 1 14 17 0 18 0 15 0)) (.nd (packN8 29 9 20 0 28 0 8 0) (packN8 37 0 26 0 22 0 32 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 5 27 17 0) (.nd (.lf 0) (packN2 11 0))) (packN8 26 28 15 0 7 0 33 0)) (.nd (packN8 37 21 23 0 2 0 31 0) (packN8 1 25 9 0 19 0 38 0))) (.nd (.nd (packN8 36 32 18 0 10 0 12 0) (packN8 6 29 13 0 14 0 34 0)) (.nd (packN8 4 22 20 0 3 0 35 0) (packN8 8 0 24 0 16 0 30 0)))), d0 := (.lf false), d1 := (.nd (.nd (.lf true) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_30_4_o : TransverseLayerDecomp 3 13 (by decide) (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_30 sfTw_30_4 sfItw_30_4 sfC_30_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_30_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 13) (layeredAdj m 13 (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 sfTw_30_4 (by decide))) := extend_tree_nz (by decide) sfHor_30 sfTw_30_4 sfTr_30_4_e sfTr_30_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_30_all (t : Fin 13) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 13) (layeredAdj m 13 (by decide) (horAdjT 13 sfHor_30) (twistFnT 13 (sfTwOf_30 t) (by decide))) := by
  have ht : ∀ x : Fin 13, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_30_0 m (by simpa using hm)
  · exact sfExt_30_1 m (by simpa using hm)
  · exact sfExt_30_2 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_30 sfTw_30_2 sfTw_30_3 (.nd (packN8 0 12 6 5 3 2 9 0) (packN8 8 7 1 0 11 10 4 0)) (.nd (packN8 0 1 7 8 10 11 4 0) (packN8 5 6 12 0 2 3 9 0)) rfl rfl rfl rfl (sfExt_30_2 m (by simpa using hm))
  · exact sfExt_30_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_30 sfTw_30_1 sfTw_30_5 (.nd (packN8 0 1 7 8 10 11 4 0) (packN8 5 6 12 0 2 3 9 0)) (.nd (packN8 0 12 6 5 3 2 9 0) (packN8 8 7 1 0 11 10 4 0)) rfl rfl rfl rfl (sfExt_30_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_30 sfTw_30_4 sfTw_30_6 (.nd (packN8 0 12 6 5 3 2 9 0) (packN8 8 7 1 0 11 10 4 0)) (.nd (packN8 0 1 7 8 10 11 4 0) (packN8 5 6 12 0 2 3 9 0)) rfl rfl rfl rfl (sfExt_30_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_30 sfTw_30_4 sfTw_30_7 (.nd (packN8 0 1 7 8 10 11 4 0) (packN8 5 6 12 0 2 3 9 0)) (.nd (packN8 0 12 6 5 3 2 9 0) (packN8 8 7 1 0 11 10 4 0)) rfl rfl rfl rfl (sfExt_30_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_30 sfTw_30_1 sfTw_30_8 (.nd (packN8 0 12 6 5 3 2 9 0) (packN8 8 7 1 0 11 10 4 0)) (.nd (packN8 0 1 7 8 10 11 4 0) (packN8 5 6 12 0 2 3 9 0)) rfl rfl rfl rfl (sfExt_30_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_30 sfTw_30_4 sfTw_30_9 (.nd (packN8 0 5 9 1 11 3 7 0) (packN8 12 4 8 0 10 2 6 0)) (.nd (packN8 0 5 9 1 11 3 7 0) (packN8 12 4 8 0 10 2 6 0)) rfl rfl rfl rfl (sfExt_30_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_30 sfTw_30_2 sfTw_30_10 (.nd (packN8 0 1 7 8 10 11 4 0) (packN8 5 6 12 0 2 3 9 0)) (.nd (packN8 0 12 6 5 3 2 9 0) (packN8 8 7 1 0 11 10 4 0)) rfl rfl rfl rfl (sfExt_30_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_30 sfTw_30_2 sfTw_30_11 (.nd (packN8 0 5 9 1 11 3 7 0) (packN8 12 4 8 0 10 2 6 0)) (.nd (packN8 0 5 9 1 11 3 7 0) (packN8 12 4 8 0 10 2 6 0)) rfl rfl rfl rfl (sfExt_30_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_30 sfTw_30_1 sfTw_30_12 (.nd (packN8 0 5 9 1 11 3 7 0) (packN8 12 4 8 0 10 2 6 0)) (.nd (packN8 0 5 9 1 11 3 7 0) (packN8 12 4 8 0 10 2 6 0)) rfl rfl rfl rfl (sfExt_30_1 m (by simpa using hm))

end AlspachSixReg
