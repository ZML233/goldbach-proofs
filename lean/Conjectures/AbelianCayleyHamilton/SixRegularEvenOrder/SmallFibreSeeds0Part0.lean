import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreHelper

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_1 : BTree Nat := (.nd (.nd (packN8 1 5 3 0 2 0 4 0) (.nd (.nd (packN2 4 2) (.lf 0)) (packN4 5 3 1 0))) (.nd (packN8 2 0 4 0 3 1 5 0) (packN8 5 3 1 0 0 4 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_1_0 : BTree Nat := (packN8 0 4 2 0 1 5 3 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_1_1 : BTree Nat := (packN8 1 5 3 0 2 0 4 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_1_2 : BTree Nat := (packN8 2 0 4 0 3 1 5 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_1_3 : BTree Nat := (.nd (packN4 3 1 5 0) (.nd (packN2 4 2) (.lf 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_1_4 : BTree Nat := (.nd (.nd (packN2 4 2) (.lf 0)) (packN4 5 3 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_1_5 : BTree Nat := (packN8 5 3 1 0 0 4 2 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_1 (t : Fin 6) : BTree Nat :=
  match t.val with
  | 0 => sfTw_1_0
  | 1 => sfTw_1_1
  | 2 => sfTw_1_2
  | 3 => sfTw_1_3
  | 4 => sfTw_1_4
  | _ => sfTw_1_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_1_0 : BTree Nat := (packN8 0 4 2 0 1 5 3 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_1_0_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 11 14 0 22 15 21 0) (packN8 10 7 19 0 2 12 1 0)) (.nd (packN8 4 6 13 0 20 17 3 0) (packN8 16 9 23 0 8 18 5 0))), v0Inv := (.nd (.nd (packN8 0 3 7 0 1 5 22 0) (packN8 6 23 2 0 17 4 8 0)) (.nd (packN8 14 21 19 0 15 12 9 0) (packN8 13 10 16 0 18 11 20 0))), s0 := (.nd (.nd (packN8 4 22 14 0 10 2 18 0) (packN8 8 0 16 0 7 20 13 0)) (.nd (packN8 5 12 15 0 11 3 19 0) (packN8 1 23 6 0 9 21 17 0))), v1 := (.nd (.nd (packN8 0 19 7 0 18 14 9 0) (packN8 4 21 10 0 17 12 2 0)) (.nd (packN8 5 20 11 0 23 16 3 0) (packN8 22 15 8 0 13 6 1 0))), v1Inv := (.nd (.nd (packN8 0 21 11 0 2 17 22 0) (packN8 14 4 10 0 23 3 20 0)) (.nd (packN8 15 6 12 0 1 18 7 0) (packN8 13 16 9 0 8 5 19 0))), s1 := (.nd (.nd (packN8 5 12 9 0 22 21 6 0) (packN8 1 23 8 0 0 18 16 0)) (.nd (packN8 19 13 3 0 4 15 7 0) (packN8 2 20 10 0 11 17 14 0))), v2 := (.nd (.nd (packN8 0 19 17 0 6 5 12 0) (packN8 7 22 15 0 9 4 20 0)) (.nd (packN8 1 21 16 0 10 3 14 0) (packN8 8 23 13 0 11 2 18 0))), v2Inv := (.nd (.nd (packN8 0 9 3 0 22 14 12 0) (packN8 23 15 5 0 4 18 13 0)) (.nd (packN8 1 8 6 0 20 17 11 0) (packN8 21 16 7 0 2 19 10 0))), s2 := (.nd (.nd (packN8 1 15 6 0 2 18 14 0) (packN8 0 19 9 0 10 23 20 0)) (.nd (packN8 7 16 11 0 3 22 12 0) (packN8 4 21 17 0 8 5 13 0))), d0 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d1 := (.lf false), d2 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_1_0_e : TransverseLayerDecomp 4 6 (by decide) (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_1 sfTw_1_0 sfItw_1_0 sfC_1_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_1_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 7 0 12 0 16 0) (packN8 8 0 11 0 13 0 15 0)) (.nd (packN8 2 5 9 0 17 0 14 0) (packN8 6 0 10 0 1 0 3 0))), v0Inv := (.nd (.nd (packN8 0 12 2 0 16 0 4 0) (packN8 1 0 11 0 3 0 13 0)) (.nd (packN8 7 5 9 0 17 0 6 0) (packN8 15 0 10 0 8 0 14 0))), s0 := (.nd (.nd (packN8 2 14 6 0 5 0 17 0) (packN8 8 0 16 0 12 0 15 0)) (.nd (.nd (packN4 7 13 11 0) (.nd (.lf 0) (packN2 1 0))) (packN8 4 0 10 0 9 0 3 0))), v1 := (.nd (.nd (packN8 0 13 5 0 14 0 4 0) (packN8 7 0 17 0 1 0 9 0)) (.nd (packN8 6 12 11 0 2 0 10 0) (packN8 8 0 16 0 3 0 15 0))), v1Inv := (.nd (.nd (packN8 0 11 3 0 12 0 17 0) (packN8 5 0 13 0 1 0 4 0)) (.nd (packN8 6 10 14 0 8 0 16 0) (packN8 7 0 9 0 2 0 15 0))), s1 := (.nd (.nd (.nd (packN4 6 4 14 0) (.nd (packN2 10 0) (.lf 0))) (packN8 1 0 9 0 7 0 2 0)) (.nd (packN8 3 16 15 0 11 0 12 0) (packN8 5 0 17 0 8 0 13 0))), v2 := (.nd (.nd (packN8 0 2 13 0 15 0 10 0) (packN8 5 0 11 0 12 0 9 0)) (.nd (packN8 1 4 7 0 16 0 8 0) (packN8 17 0 6 0 14 0 3 0))), v2Inv := (.nd (.nd (packN8 0 5 13 0 17 0 6 0) (packN8 16 0 12 0 11 0 7 0)) (.nd (packN8 1 3 14 0 2 0 8 0) (packN8 15 0 10 0 9 0 4 0))), s2 := (.nd (.nd (.nd (packN4 1 12 9 0) (.nd (.lf 0) (packN2 14 0))) (packN8 4 0 8 0 10 0 13 0)) (.nd (packN8 5 15 3 0 17 0 7 0) (packN8 2 0 6 0 11 0 16 0))), d0 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d1 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_1_0_o : TransverseLayerDecomp 3 6 (by decide) (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_1 sfTw_1_0 sfItw_1_0 sfC_1_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_1_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 6) (layeredAdj m 6 (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_0 (by decide))) := extend_tree_zero (by decide) sfHor_1 sfTw_1_0 sfTr_1_0_e sfTr_1_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_1_1 : BTree Nat := (packN8 5 3 1 0 0 4 2 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_1_1_e : TreeLayerCert := { v0 := (.nd (packN8 0 2 4 0 7 6 5 0) (packN8 1 8 10 0 9 11 3 0)), v0Inv := (.nd (packN8 0 9 4 0 8 5 10 0) (packN8 1 3 6 0 7 11 2 0)), s0 := (.nd (packN8 1 6 10 0 8 5 11 0) (packN8 7 4 3 0 2 0 9 0)), v1 := (.nd (packN8 0 7 11 0 1 3 10 0) (packN8 2 8 9 0 5 4 6 0)), v1Inv := (.nd (packN8 0 9 11 0 1 6 7 0) (packN8 2 5 3 0 10 4 8 0)), s1 := (.nd (.nd (.nd (packN2 2 3) (.lf 0)) (packN4 1 6 7 0)) (packN8 5 10 11 0 4 9 8 0)), v2 := (.nd (packN8 0 9 7 0 4 1 10 0) (packN8 5 3 11 0 2 6 8 0)), v2Inv := (.nd (packN8 0 7 2 0 3 6 11 0) (packN8 10 8 1 0 9 5 4 0)), s2 := (.nd (.nd (packN4 5 9 2 0) (.nd (packN2 7 8) (.lf 0))) (packN8 6 3 4 0 1 10 11 0)), d0 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d1 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_1_1_e : TransverseLayerDecomp 2 6 (by decide) (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_1 sfTw_1_1 sfItw_1_1 sfC_1_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_1_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 12 0 6 0 1 0) (packN8 4 0 2 0 14 0 11 0)) (.nd (packN8 5 17 13 0 8 0 7 0) (packN8 10 0 3 0 16 0 9 0))), v0Inv := (.nd (.nd (packN8 0 7 5 0 2 0 8 0) (packN8 10 0 3 0 4 0 6 0)) (.nd (packN8 12 17 15 0 1 0 9 0) (packN8 11 0 14 0 13 0 16 0))), s0 := (.nd (.nd (packN8 5 12 14 0 10 0 13 0) (packN8 3 0 6 0 8 0 16 0)) (.nd (packN8 7 0 15 0 4 0 2 0) (packN8 1 0 9 0 11 0 17 0))), v1 := (.nd (.nd (packN8 0 3 1 0 9 0 16 0) (packN8 8 0 11 0 6 0 13 0)) (.nd (packN8 2 4 5 0 7 0 15 0) (packN8 10 0 17 0 12 0 14 0))), v1Inv := (.nd (.nd (packN8 0 12 2 0 17 0 7 0) (packN8 1 0 3 0 6 0 15 0)) (.nd (packN8 8 11 4 0 9 0 14 0) (packN8 16 0 10 0 5 0 13 0))), s1 := (.nd (.nd (.nd (packN4 2 15 10 0) (.nd (.lf 0) (packN2 1 0))) (packN8 8 0 9 0 12 0 3 0)) (.nd (packN8 5 16 7 0 11 0 14 0) (packN8 4 0 17 0 6 0 13 0))), v2 := (.nd (.nd (packN8 0 11 13 0 15 0 3 0) (packN8 2 0 8 0 12 0 16 0)) (.nd (packN8 1 6 7 0 14 0 5 0) (packN8 4 0 9 0 17 0 10 0))), v2Inv := (.nd (.nd (packN8 0 14 10 0 3 0 6 0) (packN8 2 0 15 0 17 0 5 0)) (.nd (packN8 1 7 11 0 13 0 8 0) (packN8 12 0 16 0 9 0 4 0))), s2 := (.nd (.nd (packN8 1 10 9 0 15 0 17 0) (.nd (packN4 4 0 11 0) (.nd (.lf 0) (packN2 12 0)))) (.nd (packN8 2 13 3 0 16 0 7 0) (packN8 5 0 6 0 8 0 14 0))), d0 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d1 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_1_1_o : TransverseLayerDecomp 3 6 (by decide) (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_1 sfTw_1_1 sfItw_1_1 sfC_1_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_1_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 6) (layeredAdj m 6 (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_1 (by decide))) := extend_tree_nz (by decide) sfHor_1 sfTw_1_1 sfTr_1_1_e sfTr_1_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_1_2 : BTree Nat := (.nd (.nd (packN2 4 2) (.lf 0)) (packN4 5 3 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_1_2_e : TreeLayerCert := { v0 := (.nd (packN8 0 11 9 0 3 4 6 0) (packN8 1 5 8 0 7 2 10 0)), v0Inv := (.nd (packN8 0 5 10 0 11 7 6 0) (packN8 1 4 9 0 2 8 3 0)), s0 := (.nd (packN8 1 6 2 0 0 11 10 0) (packN8 3 8 4 0 7 5 9 0)), v1 := (.nd (packN8 0 2 7 0 10 9 11 0) (packN8 4 3 6 0 8 5 1 0)), v1Inv := (.nd (packN8 0 3 1 0 8 2 5 0) (packN8 7 10 11 0 9 6 4 0)), s1 := (.nd (packN8 4 7 10 0 3 8 11 0) (.nd (.nd (packN2 2 5) (.lf 0)) (packN4 9 1 6 0))), v2 := (.nd (packN8 0 7 4 0 2 9 5 0) (packN8 6 11 3 0 8 10 1 0)), v2Inv := (.nd (packN8 0 3 4 0 2 11 1 0) (packN8 7 10 6 0 5 9 8 0)), s2 := (.nd (packN8 6 4 3 0 8 0 2 0) (packN8 7 10 1 0 5 9 11 0)), d0 := (.lf false), d1 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d2 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_1_2_e : TransverseLayerDecomp 2 6 (by decide) (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_1 sfTw_1_2 sfItw_1_2 sfC_1_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_1_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 10 0 3 0 14 0) (packN8 2 0 7 0 11 0 12 0)) (.nd (packN8 4 16 6 0 5 0 13 0) (packN8 1 0 8 0 9 0 17 0))), v0Inv := (.nd (.nd (packN8 0 17 11 0 1 0 14 0) (packN8 2 0 8 0 9 0 12 0)) (.nd (packN8 3 15 7 0 5 0 13 0) (packN8 4 0 6 0 10 0 16 0))), s0 := (.nd (.nd (packN8 4 0 14 0 2 0 17 0) (packN8 1 0 6 0 7 0 13 0)) (.nd (packN8 3 15 10 0 11 0 12 0) (packN8 5 0 9 0 8 0 16 0))), v1 := (.nd (.nd (packN8 0 12 5 0 17 0 10 0) (packN8 3 0 9 0 7 0 14 0)) (.nd (packN8 2 6 15 0 11 0 4 0) (packN8 13 0 8 0 1 0 16 0))), v1Inv := (.nd (.nd (packN8 0 15 11 0 13 0 16 0) (packN8 1 0 12 0 17 0 14 0)) (.nd (packN8 7 4 10 0 8 0 3 0) (packN8 2 0 5 0 6 0 9 0))), s1 := (.nd (.nd (packN8 2 12 10 0 14 0 6 0) (.nd (packN4 3 0 4 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 5 11 8 0 15 0 17 0) (packN8 13 0 7 0 1 0 9 0))), v2 := (.nd (.nd (packN8 0 4 2 0 10 0 13 0) (packN8 17 0 14 0 6 0 9 0)) (.nd (packN8 1 5 12 0 11 0 7 0) (packN8 16 0 15 0 8 0 3 0))), v2Inv := (.nd (.nd (packN8 0 3 7 0 16 0 9 0) (packN8 8 0 4 0 6 0 10 0)) (.nd (packN8 1 2 14 0 17 0 12 0) (packN8 15 0 5 0 13 0 11 0))), s2 := (.nd (.nd (packN8 1 10 2 0 5 0 14 0) (packN8 12 0 11 0 8 0 15 0)) (.nd (.nd (packN4 17 16 3 0) (.nd (.lf 0) (packN2 7 0))) (packN8 4 0 6 0 9 0 13 0))), d0 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_1_2_o : TransverseLayerDecomp 3 6 (by decide) (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_1 sfTw_1_2 sfItw_1_2 sfC_1_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_1_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 6) (layeredAdj m 6 (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_2 (by decide))) := extend_tree_nz (by decide) sfHor_1 sfTw_1_2 sfTr_1_2_e sfTr_1_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_1_3 : BTree Nat := (.nd (packN4 3 1 5 0) (.nd (packN2 4 2) (.lf 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_1_3_e : TreeLayerCert := { v0 := (.nd (packN8 0 8 10 0 7 11 3 0) (packN8 4 2 9 0 1 5 6 0)), v0Inv := (.nd (packN8 0 8 1 0 9 4 7 0) (packN8 3 5 11 0 6 10 2 0)), s0 := (.nd (packN8 4 2 7 0 11 9 8 0) (.nd (.nd (packN2 10 3) (.lf 0)) (packN4 6 5 1 0))), v1 := (.nd (packN8 0 7 2 0 5 11 10 0) (packN8 1 6 4 0 3 9 8 0)), v1Inv := (.nd (packN8 0 7 5 0 4 6 9 0) (packN8 1 11 2 0 3 10 8 0)), s1 := (.nd (packN8 1 7 10 0 4 8 11 0) (packN8 5 0 3 0 2 9 6 0)), v2 := (.nd (packN8 0 7 4 0 1 10 8 0) (packN8 2 11 5 0 3 6 9 0)), v2Inv := (.nd (packN8 0 6 4 0 1 10 11 0) (packN8 2 7 5 0 3 9 8 0)), s2 := (.nd (.nd (packN4 2 9 5 0) (.nd (packN2 1 6) (.lf 0))) (packN8 3 7 8 0 4 10 11 0)), d0 := (.lf false), d1 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_1_3_e : TransverseLayerDecomp 2 6 (by decide) (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_1 sfTw_1_3 sfItw_1_3 sfC_1_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_1_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 12 0 15 0 9 0) (packN8 1 0 8 0 13 0 10 0)) (.nd (packN8 2 5 6 0 14 0 11 0) (packN8 16 0 7 0 17 0 4 0))), v0Inv := (.nd (.nd (packN8 0 3 10 0 15 0 8 0) (packN8 1 0 14 0 9 0 5 0)) (.nd (packN8 2 7 12 0 17 0 6 0) (packN8 16 0 13 0 11 0 4 0))), s0 := (.nd (.nd (packN8 2 15 7 0 3 0 6 0) (packN8 1 0 4 0 8 0 13 0)) (.nd (.nd (packN4 16 12 11 0) (.nd (.lf 0) (packN2 17 0))) (packN8 5 0 10 0 9 0 14 0))), v1 := (.nd (.nd (packN8 0 5 8 0 14 0 13 0) (packN8 3 0 17 0 10 0 6 0)) (.nd (packN8 1 4 2 0 16 0 7 0) (packN8 12 0 15 0 9 0 11 0))), v1Inv := (.nd (.nd (packN8 0 5 8 0 17 0 3 0) (packN8 9 0 6 0 14 0 4 0)) (.nd (packN8 1 10 7 0 16 0 12 0) (packN8 2 0 15 0 13 0 11 0))), s1 := (.nd (.nd (.nd (packN4 1 10 2 0) (.nd (.lf 0) (packN2 14 0))) (packN8 17 0 9 0 11 0 16 0)) (.nd (packN8 3 15 8 0 4 0 7 0) (packN8 12 0 5 0 6 0 13 0))), v2 := (.nd (.nd (packN8 0 9 11 0 14 0 13 0) (packN8 10 0 16 0 1 0 2 0)) (.nd (packN8 6 15 17 0 5 0 4 0) (packN8 8 0 12 0 7 0 3 0))), v2Inv := (.nd (.nd (packN8 0 10 3 0 13 0 11 0) (packN8 14 0 2 0 1 0 4 0)) (.nd (packN8 6 9 16 0 5 0 12 0) (packN8 15 0 8 0 7 0 17 0))), s2 := (.nd (.nd (packN8 6 12 14 0 2 0 13 0) (packN8 3 0 8 0 10 0 5 0)) (.nd (packN8 7 16 15 0 1 0 4 0) (.nd (packN4 9 0 17 0) (.nd (packN2 11 0) (.lf 0))))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_1_3_o : TransverseLayerDecomp 3 6 (by decide) (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_1 sfTw_1_3 sfItw_1_3 sfC_1_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_1_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 6) (layeredAdj m 6 (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 sfTw_1_3 (by decide))) := extend_tree_nz (by decide) sfHor_1 sfTw_1_3 sfTr_1_3_e sfTr_1_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_1_all (t : Fin 6) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 6) (layeredAdj m 6 (by decide) (horAdjT 6 sfHor_1) (twistFnT 6 (sfTwOf_1 t) (by decide))) := by
  have ht : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_1_0 m (by simpa using hm)
  · exact sfExt_1_1 m (by simpa using hm)
  · exact sfExt_1_2 m (by simpa using hm)
  · exact sfExt_1_3 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_1 sfTw_1_2 sfTw_1_4 (packN8 0 2 4 0 5 1 3 0) (packN8 0 2 4 0 5 1 3 0) rfl rfl rfl rfl (sfExt_1_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_1 sfTw_1_1 sfTw_1_5 (packN8 0 2 4 0 5 1 3 0) (packN8 0 2 4 0 5 1 3 0) rfl rfl rfl rfl (sfExt_1_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_11 : BTree Nat := (.nd (.nd (.nd (packN8 1 0 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0)) (.nd (.nd (packN4 7 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 8 0 3 0 1 0 5 0))) (.nd (.nd (packN8 2 1 6 0 4 0 8 0) (.nd (packN4 3 0 7 0) (.nd (packN2 5 0) (.lf 0)))) (.nd (packN8 8 7 3 0 1 0 5 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 2 0 6 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_11_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 0 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_11_1 : BTree Nat := (.nd (packN8 1 0 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_11_2 : BTree Nat := (.nd (packN8 2 1 6 0 4 0 8 0) (.nd (packN4 3 0 7 0) (.nd (packN2 5 0) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_11_3 : BTree Nat := (.nd (.nd (packN4 3 2 7 0) (.nd (packN2 5 0) (.lf 0))) (packN8 4 0 8 0 6 0 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_11_4 : BTree Nat := (.nd (packN8 4 3 8 0 6 0 1 0) (.nd (.nd (packN2 5 0) (.lf 0)) (packN4 7 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_11_5 : BTree Nat := (.nd (.nd (.nd (packN2 5 4) (.lf 0)) (packN4 7 0 2 0)) (packN8 6 0 1 0 8 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_11_6 : BTree Nat := (.nd (packN8 6 5 1 0 8 0 3 0) (.nd (packN4 7 0 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_11_7 : BTree Nat := (.nd (.nd (packN4 7 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 8 0 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_11_8 : BTree Nat := (.nd (packN8 8 7 3 0 1 0 5 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 2 0 6 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_11 (t : Fin 9) : BTree Nat :=
  match t.val with
  | 0 => sfTw_11_0
  | 1 => sfTw_11_1
  | 2 => sfTw_11_2
  | 3 => sfTw_11_3
  | 4 => sfTw_11_4
  | 5 => sfTw_11_5
  | 6 => sfTw_11_6
  | 7 => sfTw_11_7
  | _ => sfTw_11_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_11_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 0 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 5 21 0 14 0 34 0) (packN8 32 0 31 0 11 0 19 0)) (.nd (packN8 28 7 13 0 17 0 18 0) (packN8 24 0 35 0 29 0 12 0))) (.nd (.nd (packN8 1 6 22 0 16 0 25 0) (packN8 23 0 33 0 2 0 10 0)) (.nd (packN8 30 8 4 0 9 0 26 0) (packN8 15 0 27 0 20 0 3 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 4 9 0 35 0 6 0) (packN8 19 0 15 0 30 0 2 0)) (.nd (packN8 13 24 26 0 29 0 27 0) (packN8 33 0 17 0 8 0 3 0))) (.nd (.nd (packN8 1 21 10 0 11 0 25 0) (packN8 32 0 16 0 18 0 14 0)) (.nd (packN8 31 22 28 0 12 0 23 0) (packN8 34 0 5 0 7 0 20 0)))), s0 := (.nd (.nd (.nd (.nd (packN4 1 23 17 0) (.nd (.lf 0) (packN2 15 0))) (packN8 31 0 21 0 3 0 30 0)) (.nd (packN8 29 25 26 0 12 0 19 0) (packN8 7 0 13 0 16 0 32 0))) (.nd (.nd (packN8 28 35 9 0 11 0 18 0) (packN8 6 0 22 0 4 0 20 0)) (.nd (packN8 5 27 10 0 2 0 34 0) (packN8 8 0 24 0 14 0 33 0)))), v1 := (.nd (.nd (.nd (packN8 0 13 17 0 35 0 28 0) (packN8 6 0 3 0 22 0 21 0)) (.nd (packN8 5 16 1 0 25 0 18 0) (packN8 32 0 31 0 11 0 14 0))) (.nd (.nd (packN8 7 15 8 0 26 0 27 0) (packN8 33 0 30 0 20 0 23 0)) (.nd (packN8 4 9 2 0 24 0 19 0) (packN8 34 0 29 0 10 0 12 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 6 34 0 17 0 11 0) (packN8 3 0 13 0 31 0 24 0)) (.nd (packN8 19 7 26 0 15 0 9 0) (packN8 4 0 12 0 30 0 21 0))) (.nd (.nd (packN8 18 5 16 0 35 0 10 0) (packN8 2 0 28 0 32 0 23 0)) (.nd (packN8 20 8 27 0 14 0 25 0) (packN8 1 0 29 0 33 0 22 0)))), s1 := (.nd (.nd (.nd (packN8 7 34 9 0 1 0 22 0) (packN8 6 0 11 0 13 0 27 0)) (.nd (packN8 3 35 19 0 17 0 25 0) (packN8 33 0 20 0 12 0 31 0))) (.nd (.nd (.nd (packN4 2 32 8 0) (.nd (.lf 0) (packN2 24 0))) (packN8 4 0 23 0 15 0 28 0)) (.nd (packN8 30 26 21 0 10 0 18 0) (packN8 5 0 14 0 16 0 29 0)))), v2 := (.nd (.nd (.nd (packN8 0 21 26 0 20 0 22 0) (packN8 1 0 7 0 8 0 14 0)) (.nd (packN8 4 29 33 0 28 0 32 0) (packN8 9 0 25 0 15 0 11 0))) (.nd (.nd (packN8 2 30 24 0 19 0 31 0) (packN8 10 0 16 0 6 0 13 0)) (.nd (packN8 3 27 34 0 35 0 5 0) (packN8 18 0 23 0 17 0 12 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 26 21 0 12 0 17 0) (packN8 2 0 8 0 31 0 10 0)) (.nd (packN8 1 19 7 0 5 0 16 0) (packN8 13 0 24 0 28 0 33 0))) (.nd (.nd (packN8 4 18 15 0 6 0 22 0) (packN8 27 0 32 0 29 0 34 0)) (.nd (packN8 3 11 9 0 30 0 35 0) (packN8 20 0 23 0 14 0 25 0)))), s2 := (.nd (.nd (.nd (packN8 2 5 25 0 6 0 33 0) (packN8 3 0 19 0 21 0 35 0)) (.nd (packN8 4 7 20 0 9 0 24 0) (packN8 15 0 31 0 13 0 29 0))) (.nd (.nd (packN8 10 34 26 0 18 0 23 0) (packN8 14 0 30 0 11 0 27 0)) (.nd (.nd (packN4 1 8 28 0) (.nd (packN2 12 0) (.lf 0))) (packN8 16 0 22 0 17 0 32 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_0_e : TransverseLayerDecomp 4 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_0 sfItw_11_0 sfC_11_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 5 8 9 20 22 0) (packN8 10 12 15 7 25 19 3 0)) (.nd (packN8 1 13 14 6 16 18 21 0) (packN8 17 11 24 0 23 26 2 0))), v0Inv := (.nd (.nd (packN8 0 5 24 11 16 20 18 0) (packN8 15 21 2 23 25 12 9 0)) (.nd (packN8 1 3 4 6 8 13 17 0) (packN8 14 22 19 0 26 7 10 0))), s0 := (.nd (.nd (packN8 1 25 6 22 13 18 11 0) (packN8 4 19 17 8 7 21 15 0)) (.nd (packN8 10 9 16 23 14 3 12 0) (packN8 2 26 20 0 0 5 24 0))), v1 := (.nd (.nd (packN8 0 2 6 26 13 5 12 0) (packN8 10 3 16 18 23 8 19 0)) (.nd (packN8 9 1 15 25 22 7 21 0) (packN8 11 4 14 0 24 17 20 0))), v1Inv := (.nd (.nd (packN8 0 10 22 7 19 15 12 0) (packN8 16 26 2 24 8 5 11 0)) (.nd (packN8 17 23 1 25 20 13 4 0) (packN8 18 14 3 0 21 6 9 0))), s1 := (.nd (.nd (packN8 9 14 17 6 5 2 21 0) (packN8 1 0 11 25 15 23 12 0)) (.nd (packN8 3 26 10 18 7 19 22 0) (packN8 4 20 13 0 8 24 16 0))), v2 := (.nd (.nd (packN8 0 20 7 19 18 5 13 0) (packN8 11 4 17 8 24 12 23 0)) (.nd (packN8 2 22 16 1 26 3 14 0) (packN8 9 6 15 0 25 10 21 0))), v2Inv := (.nd (.nd (packN8 0 9 26 6 18 16 22 0) (packN8 1 4 23 5 19 17 13 0)) (.nd (packN8 25 10 3 7 20 15 12 0) (packN8 21 24 2 0 8 14 11 0))), s2 := (.nd (.nd (packN8 2 17 0 25 6 22 10 0) (packN8 11 26 19 24 5 4 23 0)) (.nd (packN8 8 15 18 7 3 20 14 0) (packN8 12 1 9 0 16 21 13 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_0_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_0 sfItw_11_0 sfC_11_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_11_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_0 (by decide))) := extend_tree_zero (by decide) sfHor_11 sfTw_11_0 sfTr_11_0_e sfTr_11_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_11_1 : BTree Nat := (.nd (packN8 8 7 3 0 1 0 5 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 2 0 6 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 16 12 0 7 0 3 0) (packN8 6 0 2 0 14 0 10 0)) (.nd (packN8 8 17 4 0 5 0 1 0) (packN8 15 0 11 0 13 0 9 0))), v0Inv := (.nd (.nd (packN8 0 16 1 0 9 0 8 0) (packN8 10 0 14 0 2 0 6 0)) (.nd (packN8 13 17 15 0 5 0 7 0) (packN8 12 0 11 0 4 0 3 0))), s0 := (.nd (.nd (packN8 8 17 6 0 2 0 4 0) (packN8 11 0 9 0 15 0 13 0)) (.nd (packN8 10 0 16 0 14 0 12 0) (packN8 1 0 3 0 5 0 7 0))), v1 := (.nd (.nd (packN8 0 10 3 0 16 0 17 0) (packN8 8 0 13 0 6 0 11 0)) (.nd (packN8 1 2 4 0 14 0 9 0) (packN8 7 0 15 0 5 0 12 0))), v1Inv := (.nd (.nd (packN8 0 4 2 0 9 0 15 0) (packN8 17 0 16 0 6 0 5 0)) (.nd (packN8 1 12 13 0 7 0 10 0) (packN8 8 0 14 0 3 0 11 0))), s1 := (.nd (.nd (packN8 1 14 7 0 13 0 10 0) (.nd (.nd (.lf 0) (packN2 2 0)) (packN4 5 0 6 0))) (.nd (packN8 8 9 11 0 3 0 15 0) (packN8 4 0 12 0 16 0 17 0))), v2 := (.nd (.nd (packN8 0 1 17 0 5 0 14 0) (packN8 6 0 16 0 11 0 3 0)) (.nd (packN8 7 9 8 0 13 0 12 0) (packN8 4 0 15 0 10 0 2 0))), v2Inv := (.nd (.nd (packN8 0 10 9 0 3 0 13 0) (packN8 15 0 7 0 2 0 12 0)) (.nd (packN8 16 8 17 0 4 0 5 0) (packN8 14 0 6 0 1 0 11 0))), s2 := (.nd (.nd (packN8 7 15 16 0 5 0 3 0) (packN8 1 0 17 0 4 0 12 0)) (.nd (.nd (.nd (packN2 9 8) (.lf 0)) (packN4 13 0 11 0)) (packN8 2 0 10 0 6 0 14 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_1_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_1 sfItw_11_1 sfC_11_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 19 15 10 13 23 9 0) (packN8 3 18 7 26 5 8 12 0)) (.nd (packN8 2 20 24 17 22 6 11 0) (packN8 4 25 16 0 14 1 21 0))), v0Inv := (.nd (.nd (packN8 0 11 22 9 3 17 14 0) (packN8 1 18 24 26 21 5 7 0)) (.nd (packN8 23 25 12 19 6 15 4 0) (packN8 2 16 13 0 10 20 8 0))), s0 := (.nd (.nd (packN8 2 9 1 7 13 18 21 0) (packN8 3 25 17 0 8 5 15 0)) (.nd (packN8 10 26 11 23 14 19 22 0) (packN8 4 20 12 0 16 6 24 0))), v1 := (.nd (.nd (packN8 0 23 2 16 24 6 3 0) (packN8 18 13 10 9 20 8 4 0)) (.nd (packN8 1 14 19 17 22 7 5 0) (packN8 26 15 12 0 11 25 21 0))), v1Inv := (.nd (.nd (packN8 0 24 22 4 14 6 11 0) (packN8 8 2 10 3 20 5 17 0)) (.nd (packN8 1 25 26 23 13 15 18 0) (packN8 12 9 7 0 21 16 19 0))), s1 := (.nd (.nd (packN8 1 17 25 22 21 11 3 0) (packN8 19 26 12 24 7 20 13 0)) (.nd (packN8 18 9 0 16 4 23 15 0) (packN8 5 10 2 0 8 14 6 0))), v2 := (.nd (.nd (packN8 0 18 20 15 4 13 24 0) (packN8 5 10 22 8 1 14 26 0)) (.nd (packN8 7 9 21 17 2 12 25 0) (packN8 6 11 23 0 3 16 19 0))), v2Inv := (.nd (.nd (packN8 0 23 26 12 4 8 21 0) (packN8 5 16 18 14 3 10 22 0)) (.nd (packN8 6 25 17 13 2 9 20 0) (packN8 7 15 19 0 1 11 24 0))), s2 := (.nd (.nd (packN8 7 15 0 25 2 21 14 0) (packN8 1 9 11 19 4 23 16 0)) (.nd (packN8 3 8 10 26 6 22 12 0) (packN8 20 18 13 0 5 24 17 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_1_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_1 sfItw_11_1 sfC_11_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_11_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_1 (by decide))) := extend_tree_nz (by decide) sfHor_11 sfTw_11_1 sfTr_11_1_e sfTr_11_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_11_2 : BTree Nat := (.nd (.nd (packN4 7 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 8 0 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 10 15 0 16 0 11 0) (packN8 1 0 5 0 6 0 12 0)) (.nd (packN8 2 9 14 0 7 0 13 0) (packN8 17 0 4 0 8 0 3 0))), v0Inv := (.nd (.nd (packN8 0 4 7 0 11 0 14 0) (packN8 1 0 16 0 6 0 9 0)) (.nd (packN8 2 3 17 0 10 0 13 0) (packN8 15 0 12 0 5 0 8 0))), s0 := (.nd (.nd (packN8 2 7 15 0 11 0 3 0) (packN8 1 0 9 0 8 0 5 0)) (.nd (.nd (.nd (packN2 17 16) (.lf 0)) (packN4 4 0 12 0)) (packN8 10 0 13 0 6 0 14 0))), v1 := (.nd (.nd (packN8 0 8 11 0 6 0 14 0) (packN8 3 0 9 0 12 0 15 0)) (.nd (packN8 1 7 2 0 5 0 13 0) (packN8 4 0 16 0 10 0 17 0))), v1Inv := (.nd (.nd (packN8 0 11 16 0 3 0 6 0) (packN8 9 0 7 0 4 0 12 0)) (.nd (packN8 1 15 10 0 5 0 13 0) (packN8 2 0 8 0 17 0 14 0))), s1 := (.nd (.nd (packN8 1 14 7 0 6 0 10 0) (packN8 9 0 11 0 5 0 13 0)) (.nd (packN8 3 8 16 0 12 0 15 0) (.nd (packN4 4 0 2 0) (.nd (.lf 0) (packN2 17 0))))), v2 := (.nd (.nd (packN8 0 15 14 0 17 0 2 0) (packN8 1 0 5 0 11 0 13 0)) (.nd (packN8 8 16 7 0 9 0 4 0) (packN8 10 0 3 0 12 0 6 0))), v2Inv := (.nd (.nd (packN8 0 17 1 0 13 0 7 0) (packN8 12 0 3 0 15 0 8 0)) (.nd (packN8 2 4 5 0 10 0 14 0) (packN8 11 0 6 0 9 0 16 0))), s2 := (.nd (.nd (packN8 8 0 1 0 13 0 14 0) (packN8 4 0 17 0 15 0 7 0)) (.nd (packN8 10 9 11 0 3 0 6 0) (packN8 2 0 12 0 5 0 16 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_2_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_2 sfItw_11_2 sfC_11_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 6 2 14 1 22 19 0) (packN8 17 24 12 25 9 4 5 0)) (.nd (packN8 8 15 11 16 10 20 3 0) (packN8 26 23 21 0 18 13 7 0))), v0Inv := (.nd (.nd (packN8 0 25 1 18 22 21 10 0) (packN8 8 7 5 3 16 20 24 0)) (.nd (packN8 4 2 6 26 14 11 23 0) (packN8 13 12 9 0 15 19 17 0))), s0 := (.nd (.nd (packN8 8 25 17 23 13 4 21 0) (packN8 11 2 9 1 15 20 16 0)) (.nd (packN8 10 26 18 0 7 19 14 0) (packN8 5 3 12 0 6 22 24 0))), v1 := (.nd (.nd (packN8 0 20 15 24 4 25 10 0) (packN8 3 18 9 7 5 21 13 0)) (.nd (packN8 1 19 16 8 6 23 12 0) (packN8 2 26 17 0 14 22 11 0))), v1Inv := (.nd (.nd (packN8 0 9 25 24 4 16 13 0) (packN8 3 18 12 19 5 23 7 0)) (.nd (packN8 1 11 10 20 6 22 14 0) (packN8 2 17 15 0 26 21 8 0))), s1 := (.nd (.nd (packN8 1 9 7 8 6 19 13 0) (packN8 4 26 12 25 5 24 15 0)) (.nd (packN8 3 10 17 23 14 22 11 0) (packN8 2 18 20 0 0 21 16 0))), v2 := (.nd (.nd (packN8 0 5 17 10 6 25 14 0) (packN8 1 20 7 9 13 26 3 0)) (.nd (packN8 2 21 16 11 22 24 12 0) (packN8 8 18 23 0 15 19 4 0))), v2Inv := (.nd (.nd (packN8 0 9 3 21 15 18 13 0) (packN8 1 19 24 22 4 5 12 0)) (.nd (packN8 2 8 26 20 16 17 6 0) (packN8 14 23 25 0 10 11 7 0))), s2 := (.nd (.nd (packN8 2 7 6 26 5 18 3 0) (packN8 1 25 11 19 22 13 12 0)) (.nd (packN8 8 16 0 24 21 20 15 0) (packN8 4 10 9 0 23 14 17 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_2_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_2 sfItw_11_2 sfC_11_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_11_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_2 (by decide))) := extend_tree_nz (by decide) sfHor_11 sfTw_11_2 sfTr_11_2_e sfTr_11_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_11_3 : BTree Nat := (.nd (packN8 6 5 1 0 8 0 3 0) (.nd (packN4 7 0 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 6 14 0 2 0 12 0) (packN8 16 0 17 0 3 0 13 0)) (.nd (packN8 9 15 8 0 4 0 11 0) (packN8 1 0 10 0 5 0 7 0))), v0Inv := (.nd (.nd (packN8 0 2 9 0 5 0 12 0) (packN8 4 0 11 0 16 0 8 0)) (.nd (packN8 3 10 1 0 7 0 14 0) (packN8 6 0 13 0 15 0 17 0))), s0 := (.nd (.nd (packN8 9 1 17 0 3 0 11 0) (packN8 4 0 12 0 15 0 8 0)) (.nd (packN8 2 10 16 0 14 0 7 0) (.nd (packN4 5 0 13 0) (.nd (packN2 6 0) (.lf 0))))), v1 := (.nd (.nd (packN8 0 1 2 0 4 0 15 0) (packN8 5 0 16 0 9 0 12 0)) (.nd (packN8 7 8 17 0 10 0 13 0) (packN8 6 0 14 0 11 0 3 0))), v1Inv := (.nd (.nd (packN8 0 10 17 0 4 0 14 0) (packN8 8 0 5 0 3 0 11 0)) (.nd (packN8 16 9 6 0 2 0 13 0) (packN8 15 0 7 0 1 0 12 0))), s1 := (.nd (.nd (.nd (.nd (packN2 7 14) (.lf 0)) (packN4 10 0 3 0)) (packN8 17 0 9 0 4 0 15 0)) (.nd (packN8 8 16 11 0 6 0 12 0) (packN8 1 0 2 0 5 0 13 0))), v2 := (.nd (.nd (packN8 0 3 12 0 5 0 16 0) (packN8 10 0 8 0 13 0 17 0)) (.nd (packN8 1 2 6 0 4 0 15 0) (packN8 11 0 7 0 14 0 9 0))), v2Inv := (.nd (.nd (packN8 0 12 10 0 5 0 8 0) (packN8 17 0 2 0 9 0 7 0)) (.nd (packN8 1 14 15 0 4 0 6 0) (packN8 16 0 3 0 11 0 13 0))), s2 := (.nd (.nd (packN8 1 15 7 0 13 0 6 0) (.nd (.nd (.lf 0) (packN2 11 0)) (packN4 8 0 12 0))) (.nd (packN8 10 9 3 0 4 0 14 0) (packN8 2 0 5 0 16 0 17 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_3_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_3 sfItw_11_3 sfC_11_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 9 15 21 3 19 23 0) (packN8 2 12 26 7 14 20 17 0)) (.nd (packN8 1 11 24 6 5 18 8 0) (packN8 4 10 25 0 13 22 16 0))), v0Inv := (.nd (.nd (packN8 0 15 13 9 3 22 18 0) (packN8 2 21 19 10 25 23 6 0)) (.nd (packN8 1 14 16 11 5 24 7 0) (packN8 4 20 17 0 26 12 8 0))), s0 := (.nd (.nd (packN8 1 9 17 26 3 22 10 0) (packN8 4 20 19 25 7 21 13 0)) (.nd (packN8 2 16 11 23 14 6 15 0) (packN8 5 18 12 0 0 8 24 0))), v1 := (.nd (.nd (packN8 0 14 6 23 8 26 10 0) (packN8 3 25 17 24 5 20 13 0)) (.nd (packN8 2 16 15 22 7 19 11 0) (packN8 1 18 9 0 4 21 12 0))), v1Inv := (.nd (.nd (packN8 0 17 4 26 7 22 15 0) (packN8 1 19 12 20 8 25 16 0)) (.nd (packN8 3 10 11 18 6 23 14 0) (packN8 2 21 13 0 5 24 9 0))), s1 := (.nd (.nd (packN8 2 25 7 0 6 21 14 0) (packN8 3 26 11 19 15 24 16 0)) (.nd (packN8 8 9 10 18 4 23 12 0) (packN8 1 20 13 0 5 22 17 0))), v2 := (.nd (.nd (packN8 0 16 17 3 20 4 24 0) (packN8 6 22 1 9 2 21 14 0)) (.nd (packN8 8 7 10 18 11 19 23 0) (packN8 5 13 25 0 26 12 15 0))), v2Inv := (.nd (.nd (packN8 0 16 1 12 20 4 23 0) (packN8 6 25 9 7 2 18 14 0)) (.nd (packN8 10 8 26 11 3 22 19 0) (packN8 24 21 5 0 17 13 15 0))), s2 := (.nd (.nd (packN8 8 7 6 23 19 11 3 0) (packN8 26 9 1 17 5 13 15 0)) (.nd (packN8 25 10 0 24 20 12 4 0) (packN8 18 21 2 0 22 14 16 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_3_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_3 sfItw_11_3 sfC_11_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_11_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_3 (by decide))) := extend_tree_nz (by decide) sfHor_11 sfTw_11_3 sfTr_11_3_e sfTr_11_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_11_4 : BTree Nat := (.nd (.nd (.nd (packN2 5 4) (.lf 0)) (packN4 7 0 2 0)) (packN8 6 0 1 0 8 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 7 14 0 17 0 4 0) (packN8 1 0 11 0 16 0 3 0)) (.nd (packN8 2 8 13 0 9 0 5 0) (packN8 10 0 6 0 15 0 12 0))), v0Inv := (.nd (.nd (packN8 0 6 17 0 12 0 15 0) (packN8 1 0 3 0 11 0 8 0)) (.nd (packN8 2 4 5 0 13 0 9 0) (packN8 14 0 10 0 16 0 7 0))), s0 := (.nd (.nd (.nd (.nd (packN2 2 15) (.lf 0)) (packN4 5 0 7 0)) (packN8 1 0 17 0 4 0 13 0)) (.nd (packN8 10 9 16 0 3 0 11 0) (packN8 12 0 6 0 8 0 14 0))), v1 := (.nd (.nd (packN8 0 12 2 0 5 0 8 0) (packN8 11 0 3 0 7 0 15 0)) (.nd (packN8 9 14 4 0 6 0 17 0) (packN8 10 0 1 0 16 0 13 0))), v1Inv := (.nd (.nd (packN8 0 7 12 0 9 0 16 0) (packN8 8 0 3 0 5 0 17 0)) (.nd (packN8 11 13 1 0 4 0 15 0) (packN8 10 0 2 0 6 0 14 0))), s1 := (.nd (.nd (packN8 9 2 17 0 3 0 14 0) (.nd (packN4 4 0 5 0) (.nd (packN2 7 0) (.lf 0)))) (.nd (packN8 8 15 11 0 6 0 12 0) (packN8 1 0 10 0 16 0 13 0))), v2 := (.nd (.nd (packN8 0 5 10 0 8 0 3 0) (packN8 15 0 11 0 4 0 16 0)) (.nd (packN8 1 7 12 0 13 0 17 0) (packN8 6 0 2 0 9 0 14 0))), v2Inv := (.nd (.nd (packN8 0 14 4 0 6 0 9 0) (packN8 11 0 8 0 3 0 15 0)) (.nd (packN8 1 13 7 0 16 0 5 0) (packN8 12 0 10 0 17 0 2 0))), s2 := (.nd (.nd (packN8 1 14 13 0 9 0 11 0) (packN8 3 0 12 0 8 0 5 0)) (.nd (packN8 15 16 10 0 7 0 4 0) (.nd (packN4 17 0 2 0) (.nd (.lf 0) (packN2 6 0))))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_4_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_4 sfItw_11_4 sfC_11_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_11_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 21 4 17 6 14 26 0) (packN8 3 10 25 7 11 16 23 0)) (.nd (packN8 1 19 2 8 20 15 24 0) (packN8 5 12 18 0 13 9 22 0))), v0Inv := (.nd (.nd (packN8 0 22 25 13 8 5 19 0) (packN8 9 11 18 12 4 15 20 0)) (.nd (packN8 1 24 23 10 3 16 7 0) (packN8 2 17 6 0 26 14 21 0))), s0 := (.nd (.nd (packN8 1 9 7 23 2 11 14 0) (packN8 25 26 12 24 20 21 15 0)) (.nd (packN8 3 8 17 18 6 19 4 0) (packN8 5 10 13 0 0 22 16 0))), v1 := (.nd (.nd (packN8 0 6 15 5 21 9 25 0) (packN8 11 1 22 23 16 20 3 0)) (.nd (packN8 2 8 13 14 7 18 26 0) (packN8 12 10 24 0 17 19 4 0))), v1Inv := (.nd (.nd (packN8 0 6 17 11 15 22 3 0) (packN8 1 21 19 13 16 10 25 0)) (.nd (packN8 18 7 20 12 24 4 9 0) (packN8 14 23 2 0 5 26 8 0))), s1 := (.nd (.nd (packN8 2 17 1 25 6 19 21 0) (packN8 11 20 9 3 8 24 23 0)) (.nd (packN8 10 15 18 26 14 7 22 0) (packN8 4 5 12 0 16 0 13 0))), v2 := (.nd (.nd (packN8 0 6 14 10 21 18 2 0) (packN8 22 5 12 9 25 26 24 0)) (.nd (packN8 8 7 13 11 23 19 1 0) (packN8 20 4 3 0 16 17 15 0))), v2Inv := (.nd (.nd (packN8 0 7 1 14 19 3 10 0) (packN8 12 20 24 22 16 2 8 0)) (.nd (packN8 13 23 26 6 18 4 9 0) (packN8 11 21 25 0 17 5 15 0))), s2 := (.nd (.nd (packN8 8 14 22 15 18 21 3 0) (packN8 1 19 11 17 7 20 13 0)) (.nd (packN8 24 10 0 16 4 23 12 0) (packN8 2 26 9 0 5 25 6 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_11_4_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_11 sfTw_11_4 sfItw_11_4 sfC_11_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_11_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 sfTw_11_4 (by decide))) := extend_tree_nz (by decide) sfHor_11 sfTw_11_4 sfTr_11_4_e sfTr_11_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_11_all (t : Fin 9) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_11) (twistFnT 9 (sfTwOf_11 t) (by decide))) := by
  have ht : ∀ x : Fin 9, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_11_0 m (by simpa using hm)
  · exact sfExt_11_1 m (by simpa using hm)
  · exact sfExt_11_2 m (by simpa using hm)
  · exact sfExt_11_3 m (by simpa using hm)
  · exact sfExt_11_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_11 sfTw_11_4 sfTw_11_5 (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) rfl rfl rfl rfl (sfExt_11_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_11 sfTw_11_3 sfTw_11_6 (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) rfl rfl rfl rfl (sfExt_11_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_11 sfTw_11_2 sfTw_11_7 (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) rfl rfl rfl rfl (sfExt_11_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_11 sfTw_11_1 sfTw_11_8 (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) rfl rfl rfl rfl (sfExt_11_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_14 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0)) (.nd (packN8 7 5 1 0 9 0 3 0) (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))))) (.nd (.nd (packN8 3 1 7 0 5 0 9 0) (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0)))) (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_2 : BTree Nat := (.nd (packN8 2 0 6 0 4 0 8 0) (packN8 3 1 7 0 5 0 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_3 : BTree Nat := (.nd (packN8 3 1 7 0 5 0 9 0) (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_4 : BTree Nat := (.nd (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0))) (packN8 5 3 9 0 7 0 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_5 : BTree Nat := (.nd (packN8 5 3 9 0 7 0 1 0) (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_6 : BTree Nat := (.nd (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)) (packN8 7 5 1 0 9 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_7 : BTree Nat := (.nd (packN8 7 5 1 0 9 0 3 0) (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_8 : BTree Nat := (.nd (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 9 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_14_9 : BTree Nat := (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_14 (t : Fin 10) : BTree Nat :=
  match t.val with
  | 0 => sfTw_14_0
  | 1 => sfTw_14_1
  | 2 => sfTw_14_2
  | 3 => sfTw_14_3
  | 4 => sfTw_14_4
  | 5 => sfTw_14_5
  | 6 => sfTw_14_6
  | 7 => sfTw_14_7
  | 8 => sfTw_14_8
  | _ => sfTw_14_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_14_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_14_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 37 13 0 22 0 35 0) (packN8 31 39 4 0 11 0 26 0)) (.nd (packN8 8 33 2 0 15 0 24 0) (packN8 28 20 6 0 19 0 17 0))) (.nd (.nd (packN8 9 30 12 0 25 0 34 0) (packN8 38 29 5 0 18 0 27 0)) (.nd (packN8 1 32 3 0 14 0 23 0) (packN8 21 10 36 0 16 0 7 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 35 15 0 2 0 26 0) (packN8 20 23 38 0 17 0 6 0)) (.nd (packN8 18 25 13 0 39 0 28 0) (packN8 22 5 8 0 11 0 33 0))) (.nd (.nd (packN8 3 34 30 0 1 0 9 0) (packN8 21 32 7 0 16 0 37 0)) (.nd (packN8 19 24 14 0 12 0 29 0) (packN8 31 36 27 0 10 0 4 0)))), s0 := (.nd (.nd (.nd (packN8 9 39 13 0 1 0 23 0) (packN8 5 35 10 0 2 0 21 0)) (.nd (.nd (packN4 3 24 19 0) (.nd (.lf 0) (packN2 27 0))) (packN8 36 28 25 0 11 0 33 0))) (.nd (.nd (packN8 31 32 7 0 8 0 15 0) (packN8 6 30 22 0 12 0 20 0)) (.nd (packN8 4 34 16 0 18 0 17 0) (packN8 37 29 26 0 14 0 38 0)))), v1 := (.nd (.nd (.nd (packN8 0 35 24 0 17 0 13 0) (packN8 22 19 37 0 39 0 26 0)) (.nd (packN8 2 28 4 0 8 0 33 0) (packN8 11 6 20 0 31 0 15 0))) (.nd (.nd (packN8 1 25 14 0 18 0 3 0) (packN8 12 9 27 0 30 0 16 0)) (.nd (packN8 32 29 34 0 38 0 36 0) (packN8 10 7 23 0 21 0 5 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 3 29 0 10 0 16 0) (packN8 18 27 22 0 5 0 34 0)) (.nd (packN8 2 19 9 0 7 0 28 0) (packN8 38 11 4 0 17 0 13 0))) (.nd (.nd (packN8 1 26 8 0 37 0 33 0) (packN8 31 20 15 0 24 0 35 0)) (.nd (packN8 25 32 36 0 6 0 21 0) (packN8 39 12 23 0 30 0 14 0)))), s1 := (.nd (.nd (.nd (packN8 1 22 15 0 38 0 14 0) (packN8 34 26 23 0 11 0 29 0)) (.nd (packN8 32 37 8 0 17 0 16 0) (packN8 7 39 12 0 4 0 31 0))) (.nd (.nd (packN8 2 36 18 0 6 0 28 0) (packN8 35 27 24 0 3 0 19 0)) (.nd (packN8 33 25 9 0 10 0 20 0) (packN8 0 30 13 0 5 0 21 0)))), v2 := (.nd (.nd (.nd (packN8 0 8 26 0 19 0 35 0) (packN8 17 11 33 0 28 0 39 0)) (.nd (packN8 6 4 22 0 15 0 37 0) (packN8 13 20 31 0 24 0 2 0))) (.nd (.nd (packN8 3 7 29 0 12 0 38 0) (packN8 14 21 34 0 27 0 9 0)) (.nd (packN8 16 1 23 0 18 0 36 0) (packN8 10 30 32 0 25 0 5 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 23 3 0 32 0 14 0) (packN8 34 27 38 0 9 0 12 0)) (.nd (packN8 30 21 11 0 7 0 16 0) (packN8 2 25 18 0 5 0 39 0))) (.nd (.nd (packN8 35 20 4 0 29 0 15 0) (packN8 31 26 37 0 6 0 17 0)) (.nd (packN8 1 24 8 0 36 0 13 0) (packN8 33 28 19 0 10 0 22 0)))), s2 := (.nd (.nd (.nd (packN8 3 35 17 0 7 0 25 0) (packN8 1 39 30 0 15 0 27 0)) (.nd (packN8 5 31 28 0 19 0 29 0) (.nd (packN4 16 37 23 0) (.nd (packN2 13 0) (.lf 0))))) (.nd (.nd (packN8 11 34 14 0 2 0 26 0) (packN8 8 36 20 0 10 0 22 0)) (.nd (packN8 6 38 12 0 21 0 24 0) (packN8 4 9 33 0 18 0 32 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_14_0_e : TransverseLayerDecomp 4 10 (by decide) (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_14 sfTw_14_0 sfItw_14_0 sfC_14_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_14_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 6 18 22 27 25 9 13) (packN8 8 4 10 20 14 12 26 0)) (.nd (packN8 1 7 11 21 24 15 29 3) (packN8 28 5 19 23 17 2 16 0))), v0Inv := (.nd (.nd (packN8 0 15 2 5 18 26 22 3) (packN8 23 8 10 14 16 24 6 0)) (.nd (packN8 1 7 12 20 19 25 28 13) (packN8 29 11 9 4 17 27 21 0))), s0 := (.nd (.nd (packN8 1 6 28 14 5 23 2 27) (packN8 22 11 19 16 7 21 17 0)) (.nd (packN8 8 18 29 15 25 20 3 26) (packN8 0 9 10 24 4 13 12 0))), v1 := (.nd (.nd (packN8 0 28 14 16 26 3 2 10) (packN8 17 22 21 12 24 5 8 0)) (.nd (packN8 7 29 11 19 25 6 9 20) (packN8 27 23 1 13 4 15 18 0))), v1Inv := (.nd (.nd (packN8 0 24 14 6 7 29 26 16) (packN8 12 15 28 4 21 18 8 0)) (.nd (packN8 11 2 13 5 22 10 27 17) (packN8 20 25 9 3 1 19 23 0))), s1 := (.nd (.nd (packN8 7 19 18 4 14 0 13 29) (packN8 9 28 20 25 5 23 11 0)) (.nd (packN8 2 27 8 24 15 1 10 22) (packN8 6 12 21 26 17 3 16 0))), v2 := (.nd (.nd (packN8 0 5 25 15 23 20 1 17) (packN8 6 7 12 13 21 19 3 0)) (.nd (packN8 9 8 22 14 24 29 4 10) (packN8 26 27 11 16 28 18 2 0))), v2Inv := (.nd (.nd (packN8 0 27 17 5 13 20 10 7) (packN8 15 23 29 3 2 9 25 0)) (.nd (packN8 12 28 1 8 16 6 26 21) (packN8 14 22 11 19 18 4 24 0))), s2 := (.nd (.nd (packN8 9 17 7 21 3 29 11 25) (packN8 5 15 0 23 26 12 13 0)) (.nd (packN8 4 10 6 22 8 28 16 19) (packN8 2 18 1 20 27 24 14 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_14_0_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_14 sfTw_14_0 sfItw_14_0 sfC_14_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_14_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_0 (by decide))) := extend_tree_zero (by decide) sfHor_14 sfTw_14_0 sfTr_14_0_e sfTr_14_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_14_1 : BTree Nat := (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_14_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 19 0 15 0 1 0) (packN8 8 6 11 0 17 0 3 0)) (.nd (packN8 7 5 12 0 14 0 2 0) (packN8 18 9 10 0 16 0 13 0))), v0Inv := (.nd (.nd (packN8 0 7 2 0 16 0 9 0) (packN8 13 3 11 0 18 0 5 0)) (.nd (packN8 12 6 19 0 17 0 15 0) (packN8 14 8 10 0 1 0 4 0))), s0 := (.nd (.nd (packN8 7 19 18 0 5 0 11 0) (packN8 3 15 1 0 9 0 17 0)) (.nd (.nd (.nd (packN2 2 16) (.lf 0)) (packN4 6 0 4 0)) (packN8 13 12 10 0 8 0 14 0))), v1 := (.nd (.nd (packN8 0 12 7 0 5 0 8 0) (packN8 4 10 18 0 6 0 11 0)) (.nd (packN8 3 13 17 0 15 0 1 0) (packN8 14 19 9 0 16 0 2 0))), v1Inv := (.nd (.nd (packN8 0 7 12 0 2 0 16 0) (packN8 15 10 18 0 6 0 3 0)) (.nd (packN8 13 9 11 0 4 0 17 0) (packN8 1 19 14 0 8 0 5 0))), s1 := (.nd (.nd (packN8 3 7 1 0 14 0 13 0) (packN8 12 9 19 0 16 0 5 0)) (.nd (packN8 11 18 8 0 15 0 10 0) (packN8 4 0 2 0 17 0 6 0))), v2 := (.nd (.nd (packN8 0 5 16 0 6 0 18 0) (packN8 4 17 14 0 12 0 9 0)) (.nd (packN8 1 8 13 0 3 0 19 0) (packN8 7 10 11 0 15 0 2 0))), v2Inv := (.nd (.nd (packN8 0 8 17 0 2 0 6 0) (packN8 15 12 19 0 4 0 10 0)) (.nd (packN8 1 18 14 0 16 0 9 0) (packN8 5 13 11 0 3 0 7 0))), s2 := (.nd (.nd (packN8 1 13 17 0 7 0 15 0) (.nd (.nd (packN2 5 19) (.lf 0)) (packN4 3 0 11 0))) (.nd (packN8 4 10 2 0 8 0 14 0) (packN8 12 9 18 0 6 0 16 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_14_1_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_14 sfTw_14_1 sfItw_14_1 sfC_14_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_14_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 6 28 11 20 2 22) (packN8 17 13 4 26 24 8 19 0)) (.nd (packN8 10 16 7 27 21 1 9 29) (packN8 14 23 3 25 5 18 12 0))), v0Inv := (.nd (.nd (packN8 0 17 22 6 10 20 15 24) (packN8 12 23 1 26 8 28 3 0)) (.nd (packN8 21 2 13 27 7 5 18 29) (packN8 11 14 4 25 9 19 16 0))), s0 := (.nd (.nd (packN8 10 13 18 5 3 1 15 27) (packN8 9 28 17 25 7 29 11 0)) (.nd (packN8 8 14 19 22 6 24 23 0) (packN8 2 12 21 26 4 20 16 0))), v1 := (.nd (.nd (packN8 0 4 28 17 13 19 22 6) (packN8 11 15 24 8 20 26 2 0)) (.nd (packN8 1 14 25 27 10 16 21 3) (packN8 12 18 23 9 29 7 5 0))), v1Inv := (.nd (.nd (packN8 0 21 26 10 16 6 3 8) (packN8 14 19 5 22 28 12 17 0)) (.nd (packN8 1 24 27 9 15 13 4 7) (packN8 29 20 2 25 23 11 18 0))), s1 := (.nd (.nd (packN8 1 26 9 23 14 29 13 25) (packN8 5 19 20 7 3 21 15 0)) (.nd (packN8 11 27 6 24 4 2 10 28) (packN8 0 16 12 8 17 22 18 0))), v2 := (.nd (.nd (packN8 0 4 17 24 15 22 19 28) (packN8 8 2 11 20 6 13 26 0)) (.nd (packN8 7 1 18 27 25 3 29 9) (packN8 5 12 10 21 16 14 23 0))), v2Inv := (.nd (.nd (packN8 0 7 2 24 16 26 19 28) (packN8 18 9 11 14 6 20 23 0)) (.nd (packN8 17 8 29 5 3 27 22 13) (packN8 21 12 10 25 1 15 4 0))), s2 := (.nd (.nd (packN8 7 17 5 27 1 21 22 9) (packN8 12 11 19 23 16 3 24 0)) (.nd (packN8 2 18 0 6 15 28 14 26) (packN8 13 29 10 20 8 4 25 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_14_1_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_14 sfTw_14_1 sfItw_14_1 sfC_14_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_14_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_1 (by decide))) := extend_tree_nz (by decide) sfHor_14 sfTw_14_1 sfTr_14_1_e sfTr_14_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_14_2 : BTree Nat := (.nd (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 9 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_14_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 13 0 17 0 11 0) (packN8 8 2 19 0 6 0 15 0)) (.nd (packN8 1 3 16 0 7 0 18 0) (packN8 9 10 12 0 5 0 14 0))), v0Inv := (.nd (.nd (packN8 0 9 2 0 16 0 11 0) (packN8 18 13 19 0 6 0 15 0)) (.nd (packN8 1 4 3 0 7 0 8 0) (packN8 17 10 12 0 5 0 14 0))), s0 := (.nd (.nd (packN8 1 19 9 0 3 0 11 0) (.nd (.nd (packN2 10 15) (.lf 0)) (packN4 5 0 4 0))) (.nd (packN8 8 7 17 0 13 0 16 0) (packN8 2 12 18 0 6 0 14 0))), v1 := (.nd (.nd (packN8 0 11 4 0 19 0 17 0) (packN8 8 6 15 0 2 0 13 0)) (.nd (packN8 7 3 5 0 1 0 14 0) (packN8 18 9 16 0 12 0 10 0))), v1Inv := (.nd (.nd (packN8 0 11 2 0 8 0 7 0) (packN8 6 3 15 0 18 0 13 0)) (.nd (packN8 5 12 19 0 9 0 14 0) (packN8 17 4 16 0 1 0 10 0))), s1 := (.nd (.nd (packN8 7 17 18 0 5 0 4 0) (packN8 12 19 11 0 9 0 13 0)) (.nd (.nd (.nd (packN2 2 14) (.lf 0)) (packN4 15 0 10 0)) (packN8 6 1 3 0 8 0 16 0))), v2 := (.nd (.nd (packN8 0 19 11 0 15 0 8 0) (packN8 13 17 6 0 4 0 2 0)) (.nd (packN8 3 10 14 0 7 0 5 0) (packN8 12 18 16 0 1 0 9 0))), v2Inv := (.nd (.nd (packN8 0 11 12 0 6 0 3 0) (packN8 14 19 17 0 10 0 9 0)) (.nd (packN8 7 18 15 0 13 0 2 0) (packN8 1 16 8 0 5 0 4 0))), s2 := (.nd (.nd (packN8 3 8 5 0 1 0 15 0) (packN8 9 0 17 0 16 0 6 0)) (.nd (packN8 11 18 19 0 2 0 12 0) (packN8 13 10 14 0 4 0 7 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_14_2_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_14 sfTw_14_2 sfItw_14_2 sfC_14_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_14_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 21 12 26 29 14 5 6) (packN8 4 27 9 15 10 18 13 0)) (.nd (packN8 1 28 19 25 20 17 23 7) (packN8 22 24 2 16 11 8 3 0))), v0Inv := (.nd (.nd (packN8 0 27 23 19 2 5 8 17) (packN8 11 22 6 24 28 3 20 0)) (.nd (packN8 1 21 10 25 12 16 14 4) (packN8 15 9 7 18 29 13 26 0))), s0 := (.nd (.nd (packN8 1 6 26 14 22 10 19 27) (packN8 5 8 11 25 7 29 17 0)) (.nd (packN8 4 18 2 15 23 28 3 20) (packN8 21 9 12 24 0 13 16 0))), v1 := (.nd (.nd (packN8 0 17 14 3 1 22 27 18) (packN8 19 26 21 5 12 24 8 0)) (.nd (packN8 10 16 11 4 2 25 9 28) (packN8 29 23 20 15 13 6 7 0))), v1Inv := (.nd (.nd (packN8 0 17 14 22 25 11 6 29) (packN8 5 28 1 18 23 20 8 0)) (.nd (packN8 4 16 13 21 26 10 7 3) (packN8 24 2 9 12 15 19 27 0))), s1 := (.nd (.nd (packN8 10 26 7 6 5 27 13 0) (packN8 12 28 19 23 3 25 11 0)) (.nd (packN8 2 16 8 24 15 20 14 1) (packN8 4 29 21 9 17 22 18 0))), v2 := (.nd (.nd (packN8 0 26 12 11 23 13 7 6) (packN8 2 17 14 8 21 19 28 0)) (.nd (packN8 3 27 15 1 24 16 25 9) (packN8 20 10 4 5 22 18 29 0))), v2Inv := (.nd (.nd (packN8 0 21 26 5 11 3 8 14) (packN8 2 23 19 16 28 7 10 0)) (.nd (packN8 25 18 29 13 27 6 20 15) (packN8 1 22 24 17 12 4 9 0))), s2 := (.nd (.nd (packN8 3 19 5 21 7 23 15 29) (packN8 20 11 13 27 9 12 4 0)) (.nd (packN8 8 10 0 28 6 22 16 26) (packN8 2 18 1 17 25 24 14 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_14_2_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_14 sfTw_14_2 sfItw_14_2 sfC_14_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_14_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_2 (by decide))) := extend_tree_nz (by decide) sfHor_14 sfTw_14_2 sfTr_14_2_e sfTr_14_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_14_5 : BTree Nat := (.nd (packN8 5 3 9 0 7 0 1 0) (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_14_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 10 15 0 2 0 13 0) (packN8 4 6 17 0 19 0 1 0)) (.nd (packN8 7 5 18 0 12 0 8 0) (packN8 3 9 14 0 16 0 11 0))), v0Inv := (.nd (.nd (packN8 0 7 13 0 2 0 5 0) (packN8 4 9 16 0 18 0 11 0)) (.nd (packN8 14 10 19 0 17 0 12 0) (packN8 3 6 15 0 1 0 8 0))), s0 := (.nd (.nd (packN8 7 15 1 0 3 0 19 0) (packN8 12 17 5 0 9 0 13 0)) (.nd (.nd (.nd (packN2 11 14) (.lf 0)) (packN4 6 0 8 0)) (packN8 2 16 10 0 4 0 18 0))), v1 := (.nd (.nd (packN8 0 7 1 0 13 0 19 0) (packN8 6 5 14 0 17 0 11 0)) (.nd (packN8 3 8 4 0 10 0 18 0) (packN8 16 15 9 0 2 0 12 0))), v1Inv := (.nd (.nd (packN8 0 3 17 0 9 0 15 0) (packN8 7 13 5 0 2 0 10 0)) (.nd (packN8 8 6 11 0 18 0 4 0) (packN8 1 12 14 0 16 0 19 0))), s1 := (.nd (.nd (packN8 3 13 5 0 14 0 7 0) (packN8 1 11 17 0 16 0 9 0)) (.nd (packN8 4 2 19 0 15 0 10 0) (.nd (packN4 6 18 12 0) (.nd (packN2 8 0) (.lf 0))))), v2 := (.nd (.nd (packN8 0 5 15 0 7 0 18 0) (packN8 16 19 13 0 11 0 9 0)) (.nd (packN8 1 4 12 0 6 0 8 0) (packN8 17 10 3 0 14 0 2 0))), v2Inv := (.nd (.nd (packN8 0 2 13 0 17 0 9 0) (packN8 15 12 19 0 5 0 7 0)) (.nd (packN8 1 3 14 0 16 0 10 0) (packN8 11 18 6 0 4 0 8 0))), s2 := (.nd (.nd (packN8 1 17 9 0 19 0 13 0) (.nd (.nd (packN2 5 8) (.lf 0)) (packN4 11 0 15 0))) (.nd (packN8 16 7 2 0 4 0 3 0) (packN8 18 10 14 0 6 0 12 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_14_5_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_14 sfTw_14_5 sfItw_14_5 sfC_14_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_14_5_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 22 20 8 17 26 24) (packN8 13 6 28 15 11 19 2 0)) (.nd (packN8 3 7 21 5 18 10 27 9) (packN8 23 16 25 14 12 29 1 0))), v0Inv := (.nd (.nd (packN8 0 19 4 28 16 24 7 10) (packN8 14 5 21 12 18 8 27 0)) (.nd (packN8 15 20 29 11 25 9 2 23) (packN8 1 22 6 13 17 3 26 0))), s0 := (.nd (.nd (packN8 3 17 18 9 7 5 22 25) (packN8 1 11 19 27 16 21 24 0)) (.nd (packN8 4 10 0 26 15 28 23 20) (packN8 13 29 12 2 6 8 14 0))), v1 := (.nd (.nd (packN8 0 15 2 13 24 26 8 22) (packN8 11 19 6 20 28 4 17 0)) (.nd (packN8 1 12 9 10 27 29 7 25) (packN8 21 16 5 23 3 14 18 0))), v1Inv := (.nd (.nd (packN8 0 19 12 4 22 26 17 6) (packN8 8 15 25 20 10 28 23 0)) (.nd (packN8 1 14 9 29 11 3 24 21) (packN8 7 18 2 5 13 27 16 0))), s1 := (.nd (.nd (packN8 1 26 7 27 14 23 19 3) (packN8 9 15 20 29 5 25 13 0)) (.nd (packN8 11 18 6 0 8 24 10 4) (packN8 2 16 21 28 17 22 12 0))), v2 := (.nd (.nd (packN8 0 13 8 20 28 4 24 11) (packN8 22 2 26 17 19 6 15 0)) (.nd (packN8 7 12 1 27 18 3 25 10) (packN8 29 5 23 14 9 21 16 0))), v2Inv := (.nd (.nd (packN8 0 15 8 12 20 24 17 4) (packN8 18 5 29 10 22 2 27 0)) (.nd (packN8 9 26 7 13 19 23 16 3) (packN8 21 6 28 25 1 11 14 0))), s2 := (.nd (.nd (packN8 7 13 1 25 3 27 2 18) (packN8 5 19 0 23 21 29 11 0)) (.nd (packN8 26 14 8 15 4 20 12 28) (packN8 6 9 10 17 22 24 16 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_14_5_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_14 sfTw_14_5 sfItw_14_5 sfC_14_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_14_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 sfTw_14_5 (by decide))) := extend_tree_nz (by decide) sfHor_14 sfTw_14_5 sfTr_14_5_e sfTr_14_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_14_all (t : Fin 10) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_14) (twistFnT 10 (sfTwOf_14 t) (by decide))) := by
  have ht : ∀ x : Fin 10, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_14_0 m (by simpa using hm)
  · exact sfExt_14_1 m (by simpa using hm)
  · exact sfExt_14_2 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_14 sfTw_14_1 sfTw_14_3 (.nd (packN8 0 4 2 0 6 0 8 0) (packN8 3 7 5 0 9 0 1 0)) (.nd (packN8 0 6 8 0 4 0 2 0) (packN8 7 3 5 0 1 0 9 0)) rfl rfl rfl rfl (sfExt_14_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_14 sfTw_14_2 sfTw_14_4 (.nd (packN8 0 6 8 0 4 0 2 0) (packN8 7 3 5 0 1 0 9 0)) (.nd (packN8 0 4 2 0 6 0 8 0) (packN8 3 7 5 0 9 0 1 0)) rfl rfl rfl rfl (sfExt_14_2 m (by simpa using hm))
  · exact sfExt_14_5 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_14 sfTw_14_2 sfTw_14_6 (.nd (packN8 0 4 2 0 6 0 8 0) (packN8 3 7 5 0 9 0 1 0)) (.nd (packN8 0 6 8 0 4 0 2 0) (packN8 7 3 5 0 1 0 9 0)) rfl rfl rfl rfl (sfExt_14_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_14 sfTw_14_1 sfTw_14_7 (.nd (packN8 0 6 8 0 4 0 2 0) (packN8 7 3 5 0 1 0 9 0)) (.nd (packN8 0 4 2 0 6 0 8 0) (packN8 3 7 5 0 9 0 1 0)) rfl rfl rfl rfl (sfExt_14_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_14 sfTw_14_2 sfTw_14_8 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_14_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_14 sfTw_14_1 sfTw_14_9 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_14_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_23 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))) (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_3 : BTree Nat := (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_4 : BTree Nat := (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_5 : BTree Nat := (.nd (packN8 5 1 9 0 7 3 11 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_8 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_9 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_10 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_23_11 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_23 (t : Fin 12) : BTree Nat :=
  match t.val with
  | 0 => sfTw_23_0
  | 1 => sfTw_23_1
  | 2 => sfTw_23_2
  | 3 => sfTw_23_3
  | 4 => sfTw_23_4
  | 5 => sfTw_23_5
  | 6 => sfTw_23_6
  | 7 => sfTw_23_7
  | 8 => sfTw_23_8
  | 9 => sfTw_23_9
  | 10 => sfTw_23_10
  | _ => sfTw_23_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_23_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 21 30 0 2 13 8 0) (packN8 24 10 41 0 28 34 6 0)) (.nd (packN8 23 45 39 0 15 26 4 0) (packN8 37 19 43 0 32 47 17 0))) (.nd (.nd (packN8 11 33 42 0 3 14 5 0) (packN8 25 22 40 0 31 46 18 0)) (.nd (packN8 12 9 38 0 27 35 7 0) (packN8 1 16 44 0 29 36 20 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 14 39 0 24 21 4 0) (packN8 26 47 31 0 3 23 12 0)) (.nd (packN8 8 44 29 0 36 17 42 0) (packN8 28 19 37 0 41 45 16 0))) (.nd (.nd (packN8 7 33 30 0 35 20 5 0) (packN8 25 6 32 0 40 34 15 0)) (.nd (packN8 9 43 38 0 1 22 11 0) (packN8 27 18 2 0 10 46 13 0)))), s0 := (.nd (.nd (.nd (packN8 11 29 13 0 5 43 25 0) (packN8 7 0 21 0 24 8 31 0)) (.nd (packN8 3 46 17 0 22 39 35 0) (packN8 18 41 19 0 26 47 42 0))) (.nd (.nd (packN8 2 45 20 0 10 40 37 0) (packN8 4 1 33 0 14 9 30 0)) (.nd (packN8 15 34 16 0 23 44 28 0) (packN8 6 38 12 0 27 36 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 34 21 0 8 43 28 0) (packN8 45 30 2 0 23 17 39 0)) (.nd (packN8 10 26 15 0 47 41 4 0) (packN8 32 19 37 0 13 6 24 0))) (.nd (.nd (packN8 1 25 18 0 11 42 16 0) (packN8 44 31 38 0 22 5 36 0)) (.nd (packN8 46 27 14 0 35 29 3 0) (packN8 20 7 40 0 12 9 33 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 6 25 0 8 23 30 0) (packN8 26 29 7 0 15 5 24 0)) (.nd (packN8 20 32 17 0 2 41 34 0) (packN8 46 21 13 0 19 3 36 0))) (.nd (.nd (packN8 1 31 44 0 47 42 33 0) (packN8 45 22 16 0 14 4 43 0)) (.nd (packN8 27 11 38 0 9 40 35 0) (packN8 39 28 12 0 18 10 37 0)))), s1 := (.nd (.nd (.nd (packN8 1 20 4 0 11 28 33 0) (packN8 3 24 8 0 21 32 16 0)) (.nd (packN8 38 25 15 0 46 41 27 0) (packN8 9 37 13 0 2 45 31 0))) (.nd (.nd (packN8 10 34 5 0 0 29 26 0) (packN8 6 40 18 0 12 44 17 0)) (.nd (packN8 39 23 7 0 47 42 30 0) (packN8 43 36 22 0 14 35 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 39 10 0 43 19 26 0) (packN8 45 32 41 0 21 17 13 0)) (.nd (packN8 6 24 2 0 34 23 28 0) (packN8 37 30 47 0 8 15 4 0))) (.nd (.nd (packN8 3 27 11 0 31 20 29 0) (packN8 36 33 44 0 9 16 1 0)) (.nd (packN8 42 35 5 0 22 14 25 0) (packN8 46 18 38 0 7 12 40 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 36 45 0 14 31 34 0) (packN8 30 5 41 0 47 21 26 0)) (.nd (packN8 18 10 39 0 16 3 24 0) (packN8 2 23 11 0 43 7 38 0))) (.nd (.nd (packN8 29 37 44 0 13 20 27 0) (packN8 19 6 12 0 28 4 25 0)) (.nd (packN8 1 35 40 0 17 8 33 0) (packN8 15 32 42 0 46 22 9 0)))), s2 := (.nd (.nd (.nd (packN8 3 33 15 0 7 39 35 0) (packN8 40 37 23 0 0 47 25 0)) (.nd (packN8 5 22 19 0 11 45 29 0) (packN8 42 26 21 0 17 43 18 0))) (.nd (.nd (packN8 4 30 16 0 8 44 13 0) (packN8 41 46 9 0 1 36 28 0)) (.nd (packN8 6 32 20 0 2 31 24 0) (packN8 10 27 14 0 12 38 34 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_0_e : TransverseLayerDecomp 4 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_0 sfItw_23_0 sfC_23_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 20 31 0 26 0 21 0) (packN8 17 0 4 0 12 0 11 0)) (.nd (packN8 8 35 6 0 1 0 34 0) (packN8 30 0 19 0 27 0 14 0))) (.nd (.nd (packN8 9 32 7 0 25 0 33 0) (packN8 18 0 16 0 15 0 2 0)) (.nd (packN8 5 24 3 0 13 0 10 0) (packN8 29 0 22 0 28 0 23 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 33 21 0 2 0 35 0) (packN8 20 0 32 0 12 0 15 0)) (.nd (packN8 29 26 5 0 27 0 8 0) (packN8 18 0 23 0 30 0 6 0))) (.nd (.nd (packN8 10 25 4 0 1 0 9 0) (packN8 3 0 24 0 11 0 7 0)) (.nd (packN8 19 34 22 0 28 0 14 0) (packN8 17 0 31 0 13 0 16 0)))), s0 := (.nd (.nd (.nd (.nd (packN4 9 35 19 0) (.nd (packN2 5 0) (.lf 0))) (packN8 16 0 32 0 15 0 31 0)) (.nd (packN8 14 10 30 0 11 0 25 0) (packN8 3 0 21 0 23 0 29 0))) (.nd (.nd (packN8 13 34 18 0 8 0 1 0) (packN8 17 0 33 0 12 0 26 0)) (.nd (packN8 4 24 22 0 2 0 28 0) (packN8 6 0 20 0 27 0 7 0)))), v1 := (.nd (.nd (.nd (packN8 0 30 20 0 29 0 25 0) (packN8 10 0 19 0 14 0 11 0)) (.nd (packN8 2 24 32 0 16 0 22 0) (packN8 6 0 4 0 18 0 26 0))) (.nd (.nd (packN8 3 33 8 0 17 0 34 0) (packN8 9 0 7 0 15 0 35 0)) (.nd (packN8 1 12 31 0 13 0 23 0) (packN8 5 0 28 0 21 0 27 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 18 10 0 17 0 34 0) (packN8 22 0 16 0 35 0 23 0)) (.nd (packN8 2 25 14 0 4 0 30 0) (packN8 6 0 26 0 12 0 32 0))) (.nd (.nd (packN8 3 33 9 0 5 0 24 0) (packN8 7 0 15 0 11 0 8 0)) (.nd (packN8 1 29 20 0 28 0 31 0) (packN8 21 0 27 0 13 0 19 0)))), s1 := (.nd (.nd (.nd (packN8 3 31 13 0 32 0 12 0) (.nd (packN4 28 0 8 0) (.nd (.lf 0) (packN2 25 0)))) (.nd (packN8 1 22 21 0 9 0 27 0) (packN8 5 0 23 0 15 0 33 0))) (.nd (.nd (packN8 10 24 16 0 6 0 34 0) (packN8 29 0 20 0 14 0 17 0)) (.nd (packN8 2 26 7 0 35 0 30 0) (packN8 4 0 11 0 18 0 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 10 23 0 20 0 16 0) (packN8 2 0 33 0 30 0 24 0)) (.nd (packN8 4 8 21 0 18 0 3 0) (packN8 14 0 29 0 34 0 13 0))) (.nd (.nd (packN8 1 7 12 0 19 0 15 0) (packN8 26 0 32 0 31 0 25 0)) (.nd (packN8 5 11 9 0 6 0 27 0) (packN8 17 0 28 0 35 0 22 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 21 24 0 34 0 28 0) (packN8 2 0 8 0 17 0 23 0)) (.nd (packN8 4 14 10 0 32 0 5 0) (packN8 11 0 31 0 6 0 12 0))) (.nd (.nd (packN8 1 20 7 0 19 0 29 0) (packN8 3 0 18 0 30 0 22 0)) (.nd (packN8 26 15 9 0 35 0 27 0) (packN8 33 0 16 0 25 0 13 0)))), s2 := (.nd (.nd (.nd (packN8 1 29 15 0 11 0 25 0) (packN8 5 0 19 0 21 0 16 0)) (.nd (packN8 26 35 6 0 7 0 14 0) (packN8 30 0 10 0 17 0 31 0))) (.nd (.nd (packN8 4 32 20 0 33 0 13 0) (packN8 2 0 9 0 22 0 28 0)) (.nd (.nd (packN4 27 23 18 0) (.nd (.lf 0) (packN2 24 0))) (packN8 8 0 12 0 3 0 34 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_0_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_0 sfItw_23_0 sfC_23_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_23_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_0 (by decide))) := extend_tree_zero (by decide) sfHor_23 sfTw_23_0 sfTr_23_0_e sfTr_23_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_23_1 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 11 20 0 5 1 18 0) (packN8 13 3 14 0 9 22 19 0)) (.nd (packN8 12 2 17 0 6 10 7 0) (packN8 16 4 15 0 21 23 8 0))), v0Inv := (.nd (.nd (packN8 0 3 15 0 19 8 1 0) (packN8 17 12 21 0 5 22 10 0)) (.nd (packN8 20 9 6 0 4 7 2 0) (packN8 18 14 16 0 13 23 11 0))), s0 := (.nd (.nd (packN8 12 5 11 0 1 17 13 0) (packN8 3 7 22 0 9 23 15 0)) (.nd (packN8 10 14 21 0 6 20 16 0) (packN8 4 8 2 0 19 0 18 0))), v1 := (.nd (.nd (packN8 0 21 9 0 14 4 19 0) (packN8 2 17 11 0 20 6 15 0)) (.nd (packN8 1 18 10 0 23 7 16 0) (packN8 13 5 22 0 8 3 12 0))), v1Inv := (.nd (.nd (packN8 0 13 7 0 20 6 15 0) (packN8 2 17 9 0 22 11 4 0)) (.nd (packN8 1 18 8 0 19 16 3 0) (packN8 23 12 10 0 21 5 14 0))), s1 := (.nd (.nd (packN8 1 15 9 0 7 8 21 0) (packN8 13 17 11 0 3 19 23 0)) (.nd (packN8 2 5 10 0 4 18 14 0) (packN8 0 16 22 0 6 20 12 0))), v2 := (.nd (.nd (packN8 0 10 4 0 18 1 2 0) (packN8 20 22 3 0 17 23 8 0)) (.nd (packN8 9 21 15 0 6 12 5 0) (packN8 19 13 14 0 16 11 7 0))), v2Inv := (.nd (.nd (packN8 0 7 14 0 8 2 21 0) (packN8 12 4 16 0 5 18 11 0)) (.nd (packN8 20 6 1 0 13 17 19 0) (packN8 10 3 23 0 15 22 9 0))), s2 := (.nd (.nd (packN8 9 4 7 0 15 19 23 0) (packN8 5 6 21 0 17 13 2 0)) (.nd (packN8 12 16 20 0 8 22 1 0) (.nd (.nd (packN2 14 18) (.lf 0)) (packN4 10 11 3 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_1_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_1 sfItw_23_1 sfC_23_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 2 28 0 8 0 21 0) (packN8 30 0 32 0 23 0 4 0)) (.nd (packN8 15 26 34 0 17 0 24 0) (packN8 19 0 6 0 13 0 10 0))) (.nd (.nd (packN8 3 14 25 0 5 0 12 0) (packN8 7 0 29 0 22 0 1 0)) (.nd (packN8 18 35 33 0 20 0 27 0) (packN8 31 0 9 0 16 0 11 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 20 15 0 8 0 26 0) (packN8 28 0 11 0 25 0 16 0)) (.nd (packN8 32 18 3 0 30 0 34 0) (packN8 22 0 13 0 33 0 4 0))) (.nd (.nd (packN8 29 19 10 0 23 0 17 0) (packN8 9 0 24 0 14 0 21 0)) (.nd (packN8 1 35 6 0 31 0 27 0) (packN8 5 0 12 0 2 0 7 0)))), s0 := (.nd (.nd (.nd (packN8 3 29 28 0 5 0 27 0) (packN8 1 0 23 0 24 0 25 0)) (.nd (packN8 14 33 30 0 11 0 35 0) (packN8 9 0 13 0 26 0 7 0))) (.nd (.nd (packN8 10 32 20 0 21 0 34 0) (packN8 17 0 12 0 16 0 6 0)) (.nd (packN8 15 0 31 0 2 0 4 0) (packN8 19 0 22 0 18 0 8 0)))), v1 := (.nd (.nd (.nd (packN8 0 6 15 0 10 0 34 0) (packN8 19 0 4 0 26 0 13 0)) (.nd (packN8 32 8 17 0 24 0 23 0) (packN8 21 0 28 0 30 0 2 0))) (.nd (.nd (packN8 9 7 14 0 33 0 35 0) (packN8 18 0 5 0 29 0 1 0)) (.nd (packN8 20 11 16 0 25 0 12 0) (packN8 22 0 31 0 27 0 3 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 2 19 0 34 0 10 0) (packN8 20 0 3 0 27 0 22 0)) (.nd (packN8 30 24 5 0 8 0 12 0) (packN8 32 0 7 0 17 0 14 0))) (.nd (.nd (packN8 29 9 18 0 1 0 11 0) (packN8 21 0 6 0 28 0 13 0)) (.nd (packN8 31 25 4 0 35 0 15 0) (packN8 33 0 26 0 16 0 23 0)))), s1 := (.nd (.nd (.nd (packN8 9 20 4 0 11 0 25 0) (packN8 5 0 19 0 13 0 31 0)) (.nd (packN8 3 35 21 0 33 0 29 0) (packN8 7 0 10 0 17 0 27 0))) (.nd (.nd (packN8 2 24 16 0 32 0 26 0) (packN8 28 0 22 0 1 0 30 0)) (.nd (.nd (packN4 6 23 18 0) (.nd (.lf 0) (packN2 15 0))) (packN8 8 0 12 0 14 0 34 0)))), v2 := (.nd (.nd (.nd (packN8 0 19 26 0 21 0 2 0) (packN8 32 0 17 0 10 0 23 0)) (.nd (packN8 24 15 28 0 8 0 13 0) (packN8 30 0 6 0 4 0 34 0))) (.nd (.nd (packN8 1 16 27 0 20 0 25 0) (packN8 31 0 18 0 7 0 11 0)) (.nd (packN8 35 12 29 0 9 0 14 0) (packN8 33 0 5 0 3 0 22 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 4 33 0 10 0 2 0) (packN8 14 0 9 0 35 0 18 0)) (.nd (packN8 24 30 21 0 12 0 16 0) (packN8 22 0 31 0 27 0 6 0))) (.nd (.nd (packN8 1 7 20 0 11 0 25 0) (packN8 23 0 8 0 26 0 19 0)) (.nd (packN8 15 3 32 0 29 0 17 0) (packN8 13 0 28 0 34 0 5 0)))), s2 := (.nd (.nd (.nd (packN8 1 31 15 0 9 0 35 0) (.nd (packN4 3 0 8 0) (.nd (.lf 0) (packN2 29 0)))) (.nd (packN8 25 22 6 0 7 0 27 0) (packN8 5 0 19 0 23 0 33 0))) (.nd (.nd (packN8 24 21 18 0 10 0 13 0) (packN8 2 0 20 0 14 0 17 0)) (.nd (packN8 26 32 16 0 34 0 28 0) (packN8 4 0 11 0 12 0 30 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_1_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_1 sfItw_23_1 sfC_23_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_23_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_1 (by decide))) := extend_tree_nz (by decide) sfHor_23 sfTw_23_1 sfTr_23_1_e sfTr_23_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_23_2 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 17 0 6 2 10 0) (packN8 21 4 13 0 19 23 8 0)) (.nd (packN8 11 3 16 0 9 1 20 0) (packN8 18 14 22 0 7 12 5 0))), v0Inv := (.nd (.nd (packN8 0 9 14 0 18 13 23 0) (packN8 20 3 12 0 4 11 19 0)) (.nd (packN8 21 8 5 0 15 2 10 0) (packN8 17 6 1 0 7 22 16 0))), s0 := (.nd (.nd (.nd (packN4 11 13 5 0) (.nd (packN2 14 8) (.lf 0))) (packN8 1 6 20 0 9 10 2 0)) (.nd (packN8 23 16 19 0 15 18 22 0) (packN8 4 7 21 0 17 12 3 0))), v1 := (.nd (.nd (packN8 0 23 15 0 4 10 17 0) (packN8 6 13 19 0 2 8 21 0)) (.nd (packN8 3 14 16 0 5 11 20 0) (packN8 7 1 18 0 12 9 22 0))), v1Inv := (.nd (.nd (packN8 0 9 22 0 4 13 7 0) (packN8 6 11 20 0 2 15 17 0)) (.nd (packN8 19 12 23 0 5 14 18 0) (packN8 1 10 21 0 3 16 8 0))), s1 := (.nd (.nd (packN8 3 19 9 0 5 21 15 0) (packN8 12 17 11 0 7 23 13 0)) (.nd (.nd (.nd (packN2 10 20) (.lf 0)) (packN4 2 22 1 0)) (packN8 6 18 8 0 4 14 16 0))), v2 := (.nd (.nd (packN8 0 13 15 0 6 23 10 0) (packN8 4 2 8 0 17 19 21 0)) (.nd (packN8 1 3 18 0 5 20 9 0) (packN8 16 11 7 0 14 22 12 0))), v2Inv := (.nd (.nd (packN8 0 3 10 0 2 21 15 0) (packN8 18 9 12 0 4 23 7 0)) (.nd (packN8 1 6 13 0 5 14 16 0) (packN8 17 22 19 0 11 20 8 0))), s2 := (.nd (.nd (packN8 1 6 7 0 16 19 13 0) (packN8 11 8 9 0 5 0 15 0)) (.nd (packN8 4 14 21 0 17 12 3 0) (packN8 2 22 23 0 10 20 18 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_2_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_2 sfItw_23_2 sfC_23_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 25 11 0 28 0 14 0) (packN8 21 0 18 0 26 0 31 0)) (.nd (packN8 10 6 7 0 30 0 35 0) (packN8 17 0 12 0 5 0 33 0))) (.nd (.nd (packN8 1 3 8 0 27 0 23 0) (packN8 20 0 15 0 4 0 34 0)) (.nd (packN8 22 9 19 0 29 0 32 0) (packN8 16 0 13 0 2 0 24 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 27 7 0 17 0 31 0) (packN8 13 0 5 0 22 0 8 0)) (.nd (packN8 15 29 20 0 2 0 12 0) (packN8 34 0 3 0 24 0 10 0))) (.nd (.nd (packN8 1 30 6 0 35 0 32 0) (packN8 14 0 4 0 23 0 11 0)) (.nd (packN8 33 26 19 0 16 0 9 0) (packN8 18 0 25 0 21 0 28 0)))), s0 := (.nd (.nd (.nd (packN8 1 31 28 0 7 0 25 0) (packN8 5 0 17 0 13 0 27 0)) (.nd (packN8 11 33 15 0 22 0 4 0) (packN8 9 0 21 0 23 0 29 0))) (.nd (.nd (.nd (packN4 10 24 16 0) (.nd (.lf 0) (packN2 3 0))) (packN8 2 0 20 0 14 0 26 0)) (.nd (packN8 6 32 18 0 8 0 30 0) (packN8 19 0 35 0 12 0 34 0)))), v1 := (.nd (.nd (.nd (packN8 0 8 18 0 16 0 31 0) (packN8 24 0 35 0 20 0 29 0)) (.nd (packN8 15 10 14 0 22 0 33 0) (packN8 1 0 25 0 12 0 6 0))) (.nd (.nd (packN8 3 9 17 0 13 0 30 0) (packN8 2 0 34 0 23 0 7 0)) (.nd (packN8 27 11 26 0 19 0 32 0) (packN8 4 0 28 0 21 0 5 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 27 8 0 32 0 4 0) (packN8 7 0 12 0 14 0 23 0)) (.nd (packN8 5 21 16 0 34 0 19 0) (packN8 30 0 10 0 18 0 25 0))) (.nd (.nd (packN8 6 26 17 0 33 0 22 0) (packN8 31 0 15 0 9 0 28 0)) (.nd (packN8 1 20 11 0 35 0 3 0) (packN8 29 0 13 0 2 0 24 0)))), s1 := (.nd (.nd (.nd (packN8 3 29 13 0 9 0 2 0) (packN8 16 0 23 0 21 0 31 0)) (.nd (packN8 1 25 17 0 11 0 35 0) (packN8 5 0 19 0 26 0 33 0))) (.nd (.nd (packN8 4 32 14 0 10 0 28 0) (packN8 8 0 18 0 22 0 7 0)) (.nd (.nd (packN4 15 34 20 0) (.nd (.lf 0) (packN2 24 0))) (packN8 6 0 12 0 27 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 11 8 0 27 0 14 0) (packN8 1 0 7 0 28 0 31 0)) (.nd (packN8 24 22 32 0 17 0 16 0) (packN8 25 0 3 0 18 0 21 0))) (.nd (.nd (packN8 12 23 20 0 5 0 15 0) (packN8 13 0 4 0 6 0 9 0)) (.nd (packN8 35 34 10 0 29 0 19 0) (packN8 26 0 2 0 30 0 33 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 18 26 0 16 0 2 0) (packN8 21 0 17 0 1 0 12 0)) (.nd (packN8 23 35 14 0 19 0 7 0) (packN8 13 0 34 0 24 0 15 0))) (.nd (.nd (packN8 4 31 10 0 29 0 6 0) (packN8 9 0 30 0 5 0 11 0)) (.nd (packN8 22 3 27 0 32 0 8 0) (packN8 20 0 33 0 25 0 28 0)))), s2 := (.nd (.nd (.nd (packN8 12 10 19 0 20 0 35 0) (packN8 3 0 32 0 24 0 6 0)) (.nd (packN8 14 0 30 0 7 0 27 0) (packN8 18 0 34 0 15 0 8 0))) (.nd (.nd (packN8 13 11 29 0 21 0 26 0) (packN8 17 0 33 0 25 0 28 0)) (.nd (packN8 2 1 31 0 23 0 5 0) (packN8 4 0 22 0 16 0 9 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_2_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_2 sfItw_23_2 sfC_23_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_23_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_2 (by decide))) := extend_tree_nz (by decide) sfHor_23 sfTw_23_2 sfTr_23_2_e sfTr_23_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_23_3 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 8 0 2 21 14 0) (packN8 10 19 16 0 6 23 5 0)) (.nd (packN8 11 22 7 0 3 20 17 0) (packN8 1 18 15 0 9 12 4 0))), v0Inv := (.nd (.nd (packN8 0 10 8 0 15 21 23 0) (packN8 4 19 2 0 6 17 12 0)) (.nd (packN8 3 13 7 0 14 20 16 0) (packN8 5 18 1 0 9 22 11 0))), s0 := (.nd (.nd (.nd (packN4 11 15 7 0) (.nd (packN2 13 23) (.lf 0))) (packN8 3 21 1 0 9 19 17 0)) (.nd (packN8 2 5 8 0 4 20 22 0) (packN8 6 18 10 0 16 12 14 0))), v1 := (.nd (.nd (packN8 0 2 18 0 22 19 17 0) (packN8 4 11 5 0 12 10 13 0)) (.nd (packN8 3 23 6 0 21 7 16 0) (packN8 1 20 8 0 15 9 14 0))), v1Inv := (.nd (.nd (packN8 0 13 11 0 2 19 6 0) (packN8 16 8 22 0 9 4 15 0)) (.nd (packN8 3 12 23 0 10 5 14 0) (packN8 1 20 18 0 21 17 7 0))), s1 := (.nd (.nd (packN8 3 13 17 0 1 19 15 0) (packN8 23 6 9 0 5 21 2 0)) (.nd (.nd (.nd (packN2 22 16) (.lf 0)) (packN4 8 12 14 0)) (packN8 4 7 20 0 10 11 18 0))), v2 := (.nd (.nd (packN8 0 2 4 0 3 17 22 0) (packN8 13 8 19 0 6 9 14 0)) (.nd (packN8 1 11 16 0 15 18 23 0) (packN8 12 20 10 0 7 21 5 0))), v2Inv := (.nd (.nd (packN8 0 9 18 0 8 19 3 0) (packN8 16 21 11 0 6 12 14 0)) (.nd (packN8 1 20 22 0 15 23 2 0) (packN8 4 10 17 0 7 13 5 0))), s2 := (.nd (.nd (packN8 1 19 20 0 16 17 3 0) (packN8 11 9 22 0 7 23 5 0)) (.nd (packN8 13 18 21 0 2 0 12 0) (packN8 15 10 8 0 4 14 6 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_3_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_3 sfItw_23_3 sfC_23_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_3_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 28 17 0 4 0 8 0) (packN8 23 0 30 0 15 0 32 0)) (.nd (packN8 2 24 21 0 13 0 19 0) (packN8 34 0 10 0 6 0 26 0))) (.nd (.nd (packN8 3 25 20 0 16 0 7 0) (packN8 22 0 9 0 27 0 35 0)) (.nd (packN8 14 33 18 0 12 0 31 0) (packN8 1 0 11 0 5 0 29 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 28 9 0 24 0 34 0) (packN8 8 0 17 0 11 0 32 0)) (.nd (packN8 2 6 19 0 22 0 30 0) (packN8 14 0 5 0 3 0 20 0))) (.nd (.nd (packN8 7 35 16 0 21 0 33 0) (packN8 15 0 18 0 10 0 31 0)) (.nd (packN8 1 29 26 0 23 0 13 0) (packN8 25 0 4 0 12 0 27 0)))), s0 := (.nd (.nd (.nd (packN8 3 35 13 0 7 0 33 0) (packN8 16 0 21 0 15 0 25 0)) (.nd (packN8 14 1 30 0 11 0 29 0) (packN8 5 0 34 0 23 0 9 0))) (.nd (.nd (packN8 4 0 20 0 10 0 24 0) (packN8 17 0 18 0 12 0 28 0)) (.nd (packN8 2 26 31 0 8 0 6 0) (packN8 19 0 22 0 27 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 19 13 0 4 0 23 0) (packN8 26 0 30 0 24 0 8 0)) (.nd (packN8 2 6 10 0 28 0 32 0) (packN8 15 0 21 0 34 0 17 0))) (.nd (.nd (packN8 1 18 22 0 7 0 11 0) (packN8 14 0 33 0 35 0 29 0)) (.nd (packN8 5 9 31 0 27 0 20 0) (packN8 3 0 12 0 25 0 16 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 26 31 0 28 0 12 0) (packN8 8 0 27 0 23 0 10 0)) (.nd (packN8 2 14 33 0 18 0 4 0) (packN8 34 0 17 0 5 0 20 0))) (.nd (.nd (packN8 1 21 30 0 35 0 15 0) (packN8 3 0 22 0 16 0 29 0)) (.nd (packN8 7 13 32 0 25 0 11 0) (packN8 9 0 24 0 6 0 19 0)))), s1 := (.nd (.nd (.nd (packN8 1 20 19 0 29 0 35 0) (packN8 7 0 8 0 23 0 27 0)) (.nd (packN8 5 25 6 0 31 0 14 0) (packN8 9 0 10 0 15 0 33 0))) (.nd (.nd (.nd (packN4 2 21 16 0) (.nd (.lf 0) (packN2 13 0))) (packN8 26 0 12 0 22 0 17 0)) (.nd (packN8 4 34 18 0 32 0 24 0) (packN8 28 0 11 0 3 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 6 30 0 21 0 15 0) (packN8 23 0 34 0 4 0 13 0)) (.nd (packN8 2 24 32 0 8 0 17 0) (packN8 19 0 28 0 26 0 10 0))) (.nd (.nd (packN8 11 3 29 0 9 0 18 0) (packN8 20 0 31 0 25 0 1 0)) (.nd (packN8 35 12 33 0 5 0 14 0) (packN8 22 0 16 0 27 0 7 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 18 23 0 10 0 34 0) (packN8 12 0 5 0 35 0 22 0)) (.nd (packN8 2 20 25 0 30 0 14 0) (packN8 32 0 7 0 27 0 16 0))) (.nd (.nd (packN8 29 19 26 0 9 0 13 0) (packN8 11 0 8 0 28 0 17 0)) (.nd (packN8 33 3 6 0 1 0 15 0) (packN8 31 0 4 0 24 0 21 0)))), s2 := (.nd (.nd (.nd (packN8 11 33 15 0 5 0 12 0) (.nd (packN4 25 0 19 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 35 31 17 0 7 0 27 0) (packN8 3 0 21 0 13 0 29 0))) (.nd (.nd (packN8 10 34 14 0 8 0 26 0) (packN8 4 0 9 0 1 0 32 0)) (.nd (packN8 24 23 22 0 2 0 30 0) (packN8 6 0 20 0 18 0 28 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_3_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_3 sfItw_23_3 sfC_23_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_23_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_3 (by decide))) := extend_tree_nz (by decide) sfHor_23 sfTw_23_3 sfTr_23_3_e sfTr_23_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_23_4 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 17 0 8 21 2 0) (packN8 10 19 4 0 15 23 6 0)) (.nd (packN8 11 22 16 0 7 20 3 0) (packN8 9 18 1 0 14 12 5 0))), v0Inv := (.nd (.nd (packN8 0 9 4 0 10 21 23 0) (packN8 12 19 2 0 14 17 7 0)) (.nd (packN8 11 8 3 0 15 20 16 0) (packN8 13 18 1 0 5 22 6 0))), s0 := (.nd (.nd (.nd (packN4 11 4 7 0) (.nd (packN2 1 23) (.lf 0))) (packN8 3 21 9 0 5 19 17 0)) (.nd (packN8 2 16 8 0 13 20 22 0) (packN8 6 18 10 0 15 12 14 0))), v1 := (.nd (.nd (packN8 0 13 15 0 10 4 8 0) (packN8 23 2 17 0 21 6 19 0)) (.nd (packN8 3 14 18 0 1 7 11 0) (packN8 22 5 20 0 12 9 16 0))), v1Inv := (.nd (.nd (packN8 0 15 12 0 20 11 7 0) (packN8 18 9 4 0 22 3 17 0)) (.nd (packN8 5 10 23 0 19 6 16 0) (packN8 1 14 13 0 21 2 8 0))), s1 := (.nd (.nd (packN8 3 13 11 0 7 8 15 0) (packN8 5 17 1 0 9 10 2 0)) (.nd (.nd (.nd (packN2 21 20) (.lf 0)) (packN4 4 12 14 0)) (packN8 23 16 19 0 6 22 18 0))), v2 := (.nd (.nd (packN8 0 23 8 0 4 10 21 0) (packN8 13 6 17 0 15 19 2 0)) (.nd (packN8 1 14 5 0 3 7 22 0) (packN8 12 18 9 0 16 20 11 0))), v2Inv := (.nd (.nd (packN8 0 7 8 0 4 23 3 0) (packN8 14 19 20 0 18 13 17 0)) (.nd (packN8 1 10 11 0 9 12 2 0) (packN8 5 22 15 0 21 16 6 0))), s2 := (.nd (.nd (packN8 1 8 5 0 3 0 4 0) (packN8 11 10 7 0 18 2 6 0)) (.nd (packN8 13 9 21 0 17 22 12 0) (packN8 15 20 23 0 19 14 16 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_4_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_4 sfItw_23_4 sfC_23_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 32 17 0 5 0 25 0) (packN8 31 0 35 0 9 0 11 0)) (.nd (packN8 2 21 15 0 7 0 22 0) (packN8 18 0 27 0 28 0 30 0))) (.nd (.nd (packN8 1 20 14 0 4 0 13 0) (packN8 19 0 24 0 29 0 10 0)) (.nd (packN8 34 12 3 0 8 0 23 0) (packN8 6 0 26 0 16 0 33 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 32 15 0 11 0 21 0) (packN8 9 0 33 0 35 0 14 0)) (.nd (packN8 2 3 6 0 29 0 23 0) (packN8 7 0 26 0 17 0 30 0))) (.nd (.nd (packN8 1 31 16 0 12 0 24 0) (packN8 8 0 34 0 25 0 13 0)) (.nd (packN8 19 20 5 0 28 0 22 0) (packN8 10 0 27 0 18 0 4 0)))), s0 := (.nd (.nd (.nd (packN8 1 20 17 0 9 0 27 0) (.nd (packN4 7 0 21 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 34 31 6 0 30 0 25 0) (packN8 5 0 23 0 15 0 33 0))) (.nd (.nd (packN8 2 32 14 0 29 0 13 0) (packN8 4 0 12 0 22 0 28 0)) (.nd (packN8 35 24 18 0 10 0 26 0) (packN8 8 0 11 0 3 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 6 13 0 24 0 5 0) (packN8 19 0 34 0 18 0 31 0)) (.nd (packN8 10 2 26 0 16 0 29 0) (packN8 23 0 28 0 33 0 27 0))) (.nd (.nd (packN8 9 3 14 0 4 0 17 0) (packN8 20 0 25 0 21 0 30 0)) (.nd (packN8 22 11 35 0 15 0 32 0) (packN8 12 0 8 0 1 0 7 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 27 10 0 23 0 8 0) (packN8 9 0 5 0 7 0 22 0)) (.nd (packN8 34 20 12 0 2 0 18 0) (packN8 32 0 3 0 17 0 29 0))) (.nd (.nd (packN8 15 14 25 0 1 0 21 0) (packN8 24 0 13 0 16 0 26 0)) (.nd (packN8 33 19 4 0 35 0 30 0) (packN8 31 0 6 0 11 0 28 0)))), s1 := (.nd (.nd (.nd (packN8 9 31 15 0 5 0 4 0) (packN8 16 0 23 0 24 0 8 0)) (.nd (packN8 11 25 21 0 22 0 35 0) (packN8 3 0 19 0 26 0 27 0))) (.nd (.nd (packN8 13 1 29 0 10 0 28 0) (packN8 17 0 33 0 14 0 32 0)) (.nd (.nd (packN4 2 34 20 0) (.nd (.lf 0) (packN2 7 0))) (packN8 6 0 12 0 18 0 30 0)))), v2 := (.nd (.nd (.nd (packN8 0 14 20 0 13 0 21 0) (packN8 10 0 29 0 28 0 24 0)) (.nd (packN8 4 35 18 0 15 0 34 0) (packN8 19 0 6 0 11 0 5 0))) (.nd (.nd (packN8 3 23 17 0 12 0 22 0) (packN8 7 0 26 0 31 0 25 0)) (.nd (packN8 1 32 30 0 27 0 33 0) (packN8 16 0 9 0 8 0 2 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 35 7 0 15 0 28 0) (packN8 2 0 16 0 9 0 12 0)) (.nd (packN8 31 26 18 0 4 0 21 0) (packN8 22 0 25 0 32 0 19 0))) (.nd (.nd (packN8 3 27 17 0 23 0 29 0) (packN8 30 0 24 0 8 0 20 0)) (.nd (packN8 1 34 6 0 14 0 11 0) (packN8 5 0 33 0 10 0 13 0)))), s2 := (.nd (.nd (.nd (packN8 3 0 13 0 20 0 25 0) (packN8 1 0 17 0 15 0 31 0)) (.nd (packN8 14 33 30 0 7 0 6 0) (packN8 9 0 34 0 23 0 29 0))) (.nd (.nd (packN8 10 24 18 0 21 0 5 0) (packN8 2 0 22 0 12 0 26 0)) (.nd (packN8 4 32 16 0 8 0 28 0) (packN8 19 0 35 0 27 0 11 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_4_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_4 sfItw_23_4 sfC_23_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_23_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_4 (by decide))) := extend_tree_nz (by decide) sfHor_23 sfTw_23_4 sfTr_23_4_e sfTr_23_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_23_5 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 8 18 0 16 1 23 0) (packN8 6 3 7 0 20 5 10 0)) (.nd (packN8 9 15 19 0 17 4 22 0) (packN8 13 2 14 0 21 12 11 0))), v0Inv := (.nd (.nd (packN8 0 4 16 0 21 6 23 0) (packN8 19 8 14 0 2 13 11 0)) (.nd (packN8 20 5 1 0 22 7 3 0) (packN8 18 9 15 0 10 12 17 0))), s0 := (.nd (.nd (.nd (packN4 9 17 15 0) (.nd (packN2 5 21) (.lf 0))) (packN8 1 19 11 0 13 10 23 0)) (.nd (packN8 4 20 6 0 12 18 16 0) (packN8 2 7 8 0 14 22 3 0))), v1 := (.nd (.nd (packN8 0 3 23 0 13 18 9 0) (packN8 2 5 1 0 21 16 7 0)) (.nd (packN8 11 6 20 0 22 15 8 0) (packN8 14 17 10 0 12 19 4 0))), v1Inv := (.nd (.nd (packN8 0 22 13 0 15 9 7 0) (packN8 2 20 11 0 17 5 3 0)) (.nd (packN8 10 19 12 0 18 6 4 0) (packN8 16 23 1 0 14 8 21 0))), s1 := (.nd (.nd (packN8 11 19 7 0 3 1 23 0) (packN8 14 15 9 0 5 21 13 0)) (.nd (packN8 10 18 8 0 17 12 22 0) (packN8 6 0 2 0 4 20 16 0))), v2 := (.nd (.nd (packN8 0 21 7 0 15 20 23 0) (packN8 13 5 18 0 17 22 16 0)) (.nd (packN8 1 2 6 0 14 19 4 0) (packN8 12 8 11 0 10 3 9 0))), v2Inv := (.nd (.nd (packN8 0 14 19 0 13 20 3 0) (packN8 17 10 7 0 9 22 5 0)) (.nd (packN8 1 6 15 0 18 16 2 0) (packN8 23 21 11 0 8 12 4 0))), s2 := (.nd (.nd (packN8 1 9 20 0 16 19 15 0) (packN8 5 11 7 0 18 3 17 0)) (.nd (packN8 13 10 21 0 8 2 12 0) (packN8 0 22 23 0 6 4 14 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_5_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_5 sfItw_23_5 sfC_23_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_5_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 34 4 0 19 0 8 0) (packN8 26 0 30 0 23 0 6 0)) (.nd (packN8 10 24 32 0 17 0 15 0) (packN8 28 0 21 0 13 0 2 0))) (.nd (.nd (packN8 11 35 1 0 20 0 27 0) (packN8 25 0 18 0 22 0 5 0)) (.nd (packN8 7 12 29 0 14 0 3 0) (packN8 31 0 9 0 16 0 33 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 18 15 0 24 0 34 0) (packN8 16 0 9 0 35 0 6 0)) (.nd (packN8 30 32 21 0 2 0 4 0) (packN8 28 0 13 0 11 0 20 0))) (.nd (.nd (packN8 17 31 10 0 23 0 5 0) (packN8 29 0 22 0 14 0 19 0)) (.nd (packN8 27 33 8 0 1 0 25 0) (packN8 3 0 12 0 26 0 7 0)))), s0 := (.nd (.nd (.nd (packN8 11 29 4 0 27 0 12 0) (.nd (packN4 1 0 17 0) (.nd (.lf 0) (packN2 31 0)))) (.nd (packN8 33 35 21 0 7 0 25 0) (packN8 5 0 13 0 23 0 18 0))) (.nd (.nd (packN8 32 34 14 0 8 0 28 0) (packN8 2 0 9 0 16 0 30 0)) (.nd (packN8 6 24 20 0 10 0 15 0) (packN8 26 0 22 0 3 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 24 2 0 28 0 15 0) (packN8 8 0 10 0 23 0 21 0)) (.nd (packN8 6 34 26 0 30 0 19 0) (packN8 17 0 13 0 4 0 32 0))) (.nd (.nd (packN8 9 25 14 0 27 0 18 0) (packN8 5 0 1 0 35 0 20 0)) (.nd (packN8 7 31 29 0 11 0 22 0) (packN8 16 0 12 0 3 0 33 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 30 7 0 4 0 32 0) (packN8 14 0 29 0 23 0 8 0)) (.nd (packN8 16 34 25 0 20 0 18 0) (packN8 2 0 27 0 17 0 10 0))) (.nd (.nd (packN8 21 31 6 0 1 0 33 0) (packN8 5 0 28 0 22 0 19 0)) (.nd (packN8 15 13 26 0 11 0 9 0) (packN8 3 0 12 0 24 0 35 0)))), s1 := (.nd (.nd (.nd (packN8 9 33 28 0 5 0 25 0) (packN8 3 0 32 0 15 0 27 0)) (.nd (packN8 14 31 19 0 1 0 29 0) (packN8 7 0 21 0 26 0 11 0))) (.nd (.nd (packN8 13 24 16 0 6 0 34 0) (packN8 17 0 20 0 12 0 10 0)) (.nd (packN8 2 4 22 0 23 0 30 0) (.nd (packN4 8 0 35 0) (.nd (packN2 18 0) (.lf 0)))))), v2 := (.nd (.nd (.nd (packN8 0 10 24 0 21 0 13 0) (packN8 8 0 19 0 32 0 17 0)) (.nd (packN8 2 34 4 0 30 0 6 0) (packN8 23 0 15 0 26 0 28 0))) (.nd (.nd (packN8 1 22 5 0 33 0 25 0) (packN8 20 0 16 0 35 0 29 0)) (.nd (packN8 11 3 7 0 31 0 18 0) (packN8 12 0 14 0 27 0 9 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 12 21 0 4 0 16 0) (packN8 18 0 5 0 7 0 30 0)) (.nd (packN8 2 34 27 0 32 0 14 0) (packN8 26 0 33 0 23 0 10 0))) (.nd (.nd (packN8 1 9 28 0 31 0 25 0) (packN8 17 0 8 0 24 0 29 0)) (.nd (packN8 35 13 20 0 3 0 15 0) (packN8 19 0 6 0 22 0 11 0)))), s2 := (.nd (.nd (.nd (packN8 1 35 15 0 20 0 5 0) (packN8 7 0 23 0 21 0 9 0)) (.nd (packN8 11 3 17 0 22 0 27 0) (packN8 18 0 34 0 13 0 31 0))) (.nd (.nd (packN8 2 30 29 0 10 0 6 0) (packN8 4 0 33 0 25 0 28 0)) (.nd (packN8 0 26 16 0 8 0 24 0) (packN8 19 0 12 0 14 0 32 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_5_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_5 sfItw_23_5 sfC_23_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_23_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_5 (by decide))) := extend_tree_nz (by decide) sfHor_23 sfTw_23_5 sfTr_23_5_e sfTr_23_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_23_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_6_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 17 0 4 21 19 0) (packN8 2 15 23 0 8 6 10 0)) (.nd (packN8 3 14 11 0 7 12 16 0) (packN8 5 9 22 0 20 18 1 0))), v0Inv := (.nd (.nd (packN8 0 13 6 0 4 7 21 0) (packN8 2 23 14 0 22 11 17 0)) (.nd (packN8 15 8 19 0 3 20 16 0) (packN8 1 12 9 0 5 10 18 0))), s0 := (.nd (.nd (packN8 3 10 20 0 7 17 6 0) (packN8 5 0 1 0 18 19 15 0)) (.nd (packN8 13 11 21 0 4 12 14 0) (packN8 2 16 23 0 8 22 9 0))), v1 := (.nd (.nd (packN8 0 21 2 0 6 17 15 0) (packN8 8 23 19 0 10 13 4 0)) (.nd (packN8 9 20 1 0 7 16 3 0) (packN8 5 14 18 0 11 12 22 0))), v1Inv := (.nd (.nd (packN8 0 21 2 0 14 17 23 0) (packN8 8 11 6 0 4 15 19 0)) (.nd (packN8 9 20 1 0 3 16 22 0) (packN8 13 10 7 0 5 18 12 0))), s1 := (.nd (.nd (.nd (packN4 9 13 5 0) (.nd (packN2 22 23) (.lf 0))) (packN8 1 15 11 0 7 21 17 0)) (.nd (packN8 19 16 8 0 6 20 12 0) (packN8 4 18 2 0 10 14 3 0))), v2 := (.nd (.nd (packN8 0 13 17 0 15 2 6 0) (packN8 4 19 21 0 23 8 10 0)) (.nd (packN8 1 7 18 0 12 14 9 0) (packN8 16 20 3 0 5 11 22 0))), v2Inv := (.nd (.nd (packN8 0 3 22 0 2 19 5 0) (packN8 20 9 14 0 12 15 21 0)) (.nd (packN8 1 8 13 0 7 10 16 0) (packN8 11 18 23 0 17 6 4 0))), s2 := (.nd (.nd (packN8 1 15 11 0 16 2 23 0) (packN8 14 21 22 0 9 13 8 0)) (.nd (packN8 4 18 10 0 17 3 7 0) (.nd (.nd (packN2 6 20) (.lf 0)) (packN4 19 5 12 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_6_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_6 sfItw_23_6 sfC_23_6_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_23_6_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 12 4 0 22 0 15 0) (packN8 26 0 19 0 33 0 7 0)) (.nd (packN8 23 27 6 0 31 0 13 0) (packN8 28 0 17 0 2 0 9 0))) (.nd (.nd (packN8 11 24 5 0 34 0 16 0) (packN8 29 0 20 0 3 0 8 0)) (.nd (packN8 35 30 18 0 32 0 25 0) (packN8 10 0 14 0 1 0 21 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 11 25 0 29 0 33 0) (packN8 16 0 21 0 32 0 6 0)) (.nd (packN8 14 9 19 0 7 0 4 0) (packN8 18 0 8 0 23 0 35 0))) (.nd (.nd (packN8 15 12 22 0 30 0 27 0) (packN8 17 0 31 0 26 0 5 0)) (.nd (packN8 13 3 20 0 1 0 34 0) (packN8 28 0 2 0 24 0 10 0)))), s0 := (.nd (.nd (.nd (packN8 11 33 13 0 9 0 27 0) (packN8 5 0 17 0 24 0 10 0)) (.nd (packN8 1 31 19 0 22 0 29 0) (.nd (packN4 18 0 34 0) (.nd (packN2 15 0) (.lf 0))))) (.nd (.nd (packN8 4 3 14 0 21 0 7 0) (packN8 6 0 12 0 25 0 28 0)) (.nd (packN8 2 26 20 0 23 0 30 0) (packN8 8 0 35 0 16 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 33 14 0 30 0 32 0) (packN8 19 0 27 0 34 0 1 0)) (.nd (packN8 4 6 12 0 28 0 11 0) (packN8 17 0 8 0 5 0 22 0))) (.nd (.nd (packN8 3 24 23 0 31 0 29 0) (packN8 16 0 26 0 35 0 13 0)) (.nd (packN8 7 9 15 0 25 0 10 0) (packN8 18 0 20 0 2 0 21 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 24 5 0 22 0 33 0) (packN8 2 0 23 0 18 0 10 0)) (.nd (packN8 15 12 7 0 27 0 21 0) (packN8 34 0 30 0 16 0 8 0))) (.nd (.nd (packN8 28 32 6 0 35 0 11 0) (packN8 14 0 31 0 29 0 25 0)) (.nd (packN8 1 13 4 0 26 0 20 0) (packN8 3 0 17 0 19 0 9 0)))), s1 := (.nd (.nd (.nd (packN8 3 29 17 0 20 0 6 0) (packN8 7 0 32 0 15 0 25 0)) (.nd (packN8 14 35 30 0 1 0 8 0) (packN8 9 0 21 0 23 0 31 0))) (.nd (.nd (.nd (packN4 13 24 18 0) (.nd (.lf 0) (packN2 34 0))) (packN8 2 0 33 0 22 0 11 0)) (.nd (packN8 4 5 16 0 10 0 26 0) (packN8 19 0 12 0 27 0 28 0)))), v2 := (.nd (.nd (.nd (packN8 0 26 28 0 18 0 5 0) (packN8 22 0 33 0 7 0 32 0)) (.nd (packN8 31 13 4 0 3 0 11 0) (packN8 20 0 29 0 9 0 24 0))) (.nd (.nd (packN8 1 14 16 0 15 0 8 0) (packN8 23 0 30 0 10 0 35 0)) (.nd (packN8 19 12 34 0 6 0 2 0) (packN8 21 0 17 0 27 0 25 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 28 17 0 25 0 30 0) (packN8 18 0 6 0 35 0 16 0)) (.nd (packN8 27 19 8 0 13 0 32 0) (packN8 11 0 4 0 33 0 21 0))) (.nd (.nd (packN8 1 20 23 0 14 0 31 0) (packN8 24 0 7 0 34 0 22 0)) (.nd (packN8 10 29 3 0 26 0 15 0) (packN8 12 0 5 0 9 0 2 0)))), s2 := (.nd (.nd (.nd (packN8 1 35 4 0 11 0 25 0) (.nd (packN4 34 0 21 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 32 33 15 0 9 0 14 0) (packN8 7 0 23 0 13 0 29 0))) (.nd (.nd (packN8 31 30 5 0 27 0 26 0) (packN8 8 0 18 0 12 0 17 0)) (.nd (packN8 6 24 22 0 2 0 28 0) (packN8 10 0 20 0 3 0 19 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_23_6_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_23 sfTw_23_6 sfItw_23_6 sfC_23_6_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_23_6 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 sfTw_23_6 (by decide))) := extend_tree_nz (by decide) sfHor_23 sfTw_23_6 sfTr_23_6_e sfTr_23_6_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_23_all (t : Fin 12) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_23) (twistFnT 12 (sfTwOf_23 t) (by decide))) := by
  have ht : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_23_0 m (by simpa using hm)
  · exact sfExt_23_1 m (by simpa using hm)
  · exact sfExt_23_2 m (by simpa using hm)
  · exact sfExt_23_3 m (by simpa using hm)
  · exact sfExt_23_4 m (by simpa using hm)
  · exact sfExt_23_5 m (by simpa using hm)
  · exact sfExt_23_6 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_23 sfTw_23_5 sfTw_23_7 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_23_5 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_23 sfTw_23_4 sfTw_23_8 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_23_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_23 sfTw_23_3 sfTw_23_9 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_23_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_23 sfTw_23_2 sfTw_23_10 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_23_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_23 sfTw_23_1 sfTw_23_11 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_23_1 m (by simpa using hm))

end AlspachSixReg
