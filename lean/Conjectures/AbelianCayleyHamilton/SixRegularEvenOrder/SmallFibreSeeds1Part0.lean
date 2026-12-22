import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreHelper

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_0 : BTree Nat := (.nd (.nd (packN8 1 0 3 0 2 0 4 0) (.nd (.nd (packN2 3 2) (.lf 0)) (packN4 4 0 1 0))) (.nd (.nd (packN4 2 1 4 0) (.nd (packN2 3 0) (.lf 0))) (.nd (packN4 4 3 1 0) (.nd (.lf 0) (packN2 2 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_0_0 : BTree Nat := (packN8 0 4 2 0 1 0 3 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_0_1 : BTree Nat := (packN8 1 0 3 0 2 0 4 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_0_2 : BTree Nat := (.nd (packN4 2 1 4 0) (.nd (packN2 3 0) (.lf 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_0_3 : BTree Nat := (.nd (.nd (packN2 3 2) (.lf 0)) (packN4 4 0 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_0_4 : BTree Nat := (.nd (packN4 4 3 1 0) (.nd (.lf 0) (packN2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_0 (t : Fin 5) : BTree Nat :=
  match t.val with
  | 0 => sfTw_0_0
  | 1 => sfTw_0_1
  | 2 => sfTw_0_2
  | 3 => sfTw_0_3
  | _ => sfTw_0_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_0_0 : BTree Nat := (packN8 0 4 2 0 1 0 3 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_0_0_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 19 5 0 10 0 2 0) (packN8 16 9 8 0 12 0 15 0)) (.nd (packN8 1 14 6 0 13 0 17 0) (packN8 11 4 3 0 7 0 18 0))), v0Inv := (.nd (.nd (packN8 0 2 10 0 19 0 6 0) (packN8 12 15 4 0 9 0 17 0)) (.nd (packN8 1 13 18 0 8 0 5 0) (packN8 11 16 3 0 7 0 14 0))), s0 := (.nd (.nd (.nd (packN4 1 11 3 0) (.nd (.lf 0) (packN2 7 0))) (packN8 17 19 13 0 8 0 9 0)) (.nd (packN8 16 15 4 0 6 0 12 0) (packN8 2 14 10 0 5 0 18 0))), v1 := (.nd (.nd (packN8 0 17 9 0 1 0 14 0) (packN8 4 16 10 0 7 0 13 0)) (.nd (packN8 2 19 5 0 6 0 11 0) (packN8 3 15 12 0 8 0 18 0))), v1Inv := (.nd (.nd (packN8 0 18 7 0 2 0 11 0) (packN8 1 15 10 0 5 0 12 0)) (.nd (packN8 4 16 8 0 9 0 14 0) (packN8 3 17 13 0 6 0 19 0))), s1 := (.nd (.nd (packN8 2 15 9 0 3 0 14 0) (packN8 4 17 12 0 7 0 11 0)) (.nd (packN8 6 19 5 0 10 0 18 0) (.nd (packN4 1 16 13 0) (.nd (packN2 8 0) (.lf 0))))), v2 := (.nd (.nd (packN8 0 14 9 0 17 0 4 0) (packN8 18 8 2 0 11 0 15 0)) (.nd (packN8 3 13 7 0 12 0 19 0) (packN8 16 5 1 0 6 0 10 0))), v2Inv := (.nd (.nd (packN8 0 3 18 0 12 0 5 0) (packN8 10 2 15 0 7 0 16 0)) (.nd (packN8 11 4 8 0 19 0 17 0) (packN8 1 13 6 0 9 0 14 0))), s2 := (.nd (.nd (packN8 3 17 5 0 19 0 11 0) (packN8 1 16 14 0 9 0 13 0)) (.nd (.nd (packN4 4 12 7 0) (.nd (.lf 0) (packN2 8 0))) (packN8 18 15 6 0 2 0 10 0))), d0 := (.lf false), d1 := (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_0_0_e : TransverseLayerDecomp 4 5 (by decide) (by decide) (horAdjT 5 sfHor_0) (twistFnT 5 sfTw_0_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_0 sfTw_0_0 sfItw_0_0 sfC_0_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_0_0_o : TreeLayerCert := { v0 := (.nd (packN8 0 9 12 2 11 5 13 4) (packN8 1 6 14 3 10 7 8 0)), v0Inv := (.nd (packN8 0 7 14 4 12 3 9 5) (packN8 1 8 10 6 13 2 11 0)), s0 := (.nd (packN8 1 9 0 14 3 12 5 13) (packN8 11 6 7 8 4 10 2 0)), v1 := (.nd (packN8 0 9 6 13 12 8 4 5) (packN8 2 7 1 10 11 3 14 0)), v1Inv := (.nd (packN8 0 10 6 2 1 13 4 7) (packN8 5 8 14 12 11 3 9 0)), s1 := (.nd (packN8 2 3 14 11 12 5 1 9) (packN8 4 7 0 10 13 6 8 0)), v2 := (.nd (packN8 0 6 4 11 1 12 5 10) (packN8 3 7 9 14 2 13 8 0)), v2Inv := (.nd (packN8 0 7 4 10 3 14 8 13) (packN8 2 5 6 11 1 12 9 0)), s2 := (.nd (packN8 3 6 9 13 4 0 7 10) (packN8 2 5 8 11 1 14 12 0)), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_0_0_o : TransverseLayerDecomp 3 5 (by decide) (by decide) (horAdjT 5 sfHor_0) (twistFnT 5 sfTw_0_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_0 sfTw_0_0 sfItw_0_0 sfC_0_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_0_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 5) (layeredAdj m 5 (by decide) (horAdjT 5 sfHor_0) (twistFnT 5 sfTw_0_0 (by decide))) := extend_tree_zero (by decide) sfHor_0 sfTw_0_0 sfTr_0_0_e sfTr_0_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_0_1 : BTree Nat := (.nd (packN4 4 3 1 0) (.nd (.lf 0) (packN2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_0_1_e : TreeLayerCert := { v0 := (.nd (packN8 0 9 1 0 2 0 8 0) (packN8 3 5 4 0 6 0 7 0)), v0Inv := (.nd (packN8 0 6 5 0 2 0 3 0) (packN8 4 8 9 0 1 0 7 0)), s0 := (.nd (packN8 3 7 8 0 6 0 1 0) (.nd (.nd (packN2 4 5) (.lf 0)) (packN4 2 0 9 0))), v1 := (.nd (packN8 0 9 8 0 1 0 7 0) (packN8 2 4 3 0 5 0 6 0)), v1Inv := (.nd (packN8 0 4 9 0 1 0 7 0) (packN8 2 8 3 0 5 0 6 0)), s1 := (.nd (.nd (.nd (packN2 2 3) (.lf 0)) (packN4 1 0 9 0)) (packN8 5 4 8 0 7 0 6 0)), v2 := (.nd (packN8 0 8 2 0 3 0 5 0) (packN8 1 9 7 0 4 0 6 0)), v2Inv := (.nd (packN8 0 8 3 0 4 0 7 0) (packN8 1 9 6 0 2 0 5 0)), s2 := (.nd (packN8 1 9 2 0 7 0 8 0) (packN8 3 0 6 0 4 0 5 0)), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_0_1_e : TransverseLayerDecomp 2 5 (by decide) (by decide) (horAdjT 5 sfHor_0) (twistFnT 5 sfTw_0_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_0 sfTw_0_1 sfItw_0_1 sfC_0_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_0_1_o : TreeLayerCert := { v0 := (.nd (packN8 0 9 10 11 6 7 13 3) (packN8 1 8 14 2 5 12 4 0)), v0Inv := (.nd (packN8 0 9 7 11 13 4 2 5) (packN8 1 8 3 6 14 12 10 0)), s0 := (.nd (packN8 1 7 9 11 3 14 5 13) (packN8 6 8 10 4 0 2 12 0)), v1 := (.nd (packN8 0 12 1 9 4 8 11 5) (packN8 2 13 10 7 3 6 14 0)), v1Inv := (.nd (packN8 0 10 2 8 1 5 11 7) (packN8 4 12 14 9 3 6 13 0)), s1 := (.nd (packN8 2 6 3 13 4 11 9 12) (packN8 10 7 0 8 1 14 5 0)), v2 := (.nd (packN8 0 10 7 5 1 3 11 14) (packN8 4 12 6 9 2 8 13 0)), v2Inv := (.nd (packN8 0 11 1 9 3 8 5 14) (packN8 2 13 12 7 10 6 4 0)), s2 := (.nd (packN8 4 5 1 3 7 12 11 0) (packN8 2 14 9 10 8 13 6 0)), d0 := (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)), d1 := (.lf false), d2 := (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_0_1_o : TransverseLayerDecomp 3 5 (by decide) (by decide) (horAdjT 5 sfHor_0) (twistFnT 5 sfTw_0_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_0 sfTw_0_1 sfItw_0_1 sfC_0_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_0_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 5) (layeredAdj m 5 (by decide) (horAdjT 5 sfHor_0) (twistFnT 5 sfTw_0_1 (by decide))) := extend_tree_nz (by decide) sfHor_0 sfTw_0_1 sfTr_0_1_e sfTr_0_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_0_all (t : Fin 5) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 5) (layeredAdj m 5 (by decide) (horAdjT 5 sfHor_0) (twistFnT 5 (sfTwOf_0 t) (by decide))) := by
  have ht : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl
  · exact sfExt_0_0 m (by simpa using hm)
  · exact sfExt_0_1 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_0 sfTw_0_1 sfTw_0_2 (packN8 0 3 4 0 2 0 1 0) (packN8 0 2 1 0 3 0 4 0) rfl rfl rfl rfl (sfExt_0_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_0 sfTw_0_1 sfTw_0_3 (packN8 0 2 1 0 3 0 4 0) (packN8 0 3 4 0 2 0 1 0) rfl rfl rfl rfl (sfExt_0_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_0 sfTw_0_1 sfTw_0_4 (packN8 0 1 3 0 4 0 2 0) (packN8 0 1 3 0 4 0 2 0) rfl rfl rfl rfl (sfExt_0_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_12 : BTree Nat := (.nd (.nd (.nd (packN8 1 0 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0)) (.nd (packN8 6 5 1 0 8 0 3 0) (.nd (packN4 7 0 2 0) (.nd (.lf 0) (packN2 4 0))))) (.nd (.nd (.nd (packN4 3 2 7 0) (.nd (packN2 5 0) (.lf 0))) (packN8 4 0 8 0 6 0 1 0)) (.nd (packN8 8 7 3 0 1 0 5 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 2 0 6 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_12_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 0 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_12_1 : BTree Nat := (.nd (packN8 1 0 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_12_2 : BTree Nat := (.nd (packN8 2 1 6 0 4 0 8 0) (.nd (packN4 3 0 7 0) (.nd (packN2 5 0) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_12_3 : BTree Nat := (.nd (.nd (packN4 3 2 7 0) (.nd (packN2 5 0) (.lf 0))) (packN8 4 0 8 0 6 0 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_12_4 : BTree Nat := (.nd (packN8 4 3 8 0 6 0 1 0) (.nd (.nd (packN2 5 0) (.lf 0)) (packN4 7 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_12_5 : BTree Nat := (.nd (.nd (.nd (packN2 5 4) (.lf 0)) (packN4 7 0 2 0)) (packN8 6 0 1 0 8 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_12_6 : BTree Nat := (.nd (packN8 6 5 1 0 8 0 3 0) (.nd (packN4 7 0 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_12_7 : BTree Nat := (.nd (.nd (packN4 7 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 8 0 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_12_8 : BTree Nat := (.nd (packN8 8 7 3 0 1 0 5 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 2 0 6 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_12 (t : Fin 9) : BTree Nat :=
  match t.val with
  | 0 => sfTw_12_0
  | 1 => sfTw_12_1
  | 2 => sfTw_12_2
  | 3 => sfTw_12_3
  | 4 => sfTw_12_4
  | 5 => sfTw_12_5
  | 6 => sfTw_12_6
  | 7 => sfTw_12_7
  | _ => sfTw_12_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_12_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 0 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 8 20 0 30 0 25 0) (packN8 22 0 15 0 35 0 12 0)) (.nd (packN8 28 2 23 0 32 0 10 0) (packN8 4 0 7 0 18 0 14 0))) (.nd (.nd (packN8 1 5 26 0 33 0 16 0) (packN8 13 0 6 0 27 0 11 0)) (.nd (packN8 19 3 24 0 29 0 9 0) (packN8 31 0 34 0 21 0 17 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 10 25 0 32 0 19 0) (packN8 6 0 16 0 28 0 2 0)) (.nd (packN8 34 23 14 0 26 0 17 0) (packN8 21 0 4 0 30 0 8 0))) (.nd (.nd (packN8 1 9 31 0 27 0 24 0) (packN8 33 0 15 0 5 0 11 0)) (.nd (packN8 35 12 3 0 29 0 13 0) (packN8 22 0 18 0 20 0 7 0)))), s0 := (.nd (.nd (.nd (packN8 1 29 10 0 5 0 15 0) (packN8 31 0 26 0 11 0 19 0)) (.nd (packN8 3 25 21 0 9 0 23 0) (packN8 7 0 13 0 17 0 33 0))) (.nd (.nd (packN8 28 32 8 0 12 0 16 0) (packN8 2 0 20 0 4 0 35 0)) (.nd (packN8 0 27 22 0 14 0 18 0) (packN8 34 0 24 0 6 0 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 18 13 0 22 0 23 0) (packN8 1 0 29 0 35 0 15 0)) (.nd (packN8 3 33 21 0 28 0 5 0) (packN8 19 0 11 0 7 0 17 0))) (.nd (.nd (packN8 6 24 12 0 31 0 32 0) (packN8 10 0 2 0 8 0 9 0)) (.nd (packN8 4 27 30 0 34 0 14 0) (packN8 25 0 20 0 16 0 26 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 25 15 0 13 0 33 0) (packN8 3 0 23 0 17 0 10 0)) (.nd (packN8 21 11 32 0 5 0 31 0) (packN8 1 0 8 0 27 0 19 0))) (.nd (.nd (packN8 4 34 30 0 29 0 7 0) (packN8 26 0 18 0 16 0 20 0)) (.nd (packN8 2 12 6 0 22 0 35 0) (packN8 14 0 24 0 28 0 9 0)))), s1 := (.nd (.nd (.nd (packN8 6 5 13 0 7 0 33 0) (packN8 1 0 23 0 21 0 34 0)) (.nd (packN8 11 35 24 0 19 0 18 0) (packN8 3 0 31 0 15 0 29 0))) (.nd (.nd (packN8 10 27 26 0 17 0 22 0) (packN8 14 0 30 0 12 0 2 0)) (.nd (.nd (packN4 4 8 25 0) (.nd (packN2 20 0) (.lf 0))) (packN8 16 0 32 0 9 0 28 0)))), v2 := (.nd (.nd (.nd (packN8 0 20 21 0 33 0 16 0) (packN8 7 0 13 0 35 0 30 0)) (.nd (packN8 2 18 23 0 31 0 12 0) (packN8 5 0 11 0 25 0 28 0))) (.nd (.nd (packN8 8 19 22 0 34 0 15 0) (packN8 4 0 10 0 26 0 27 0)) (.nd (packN8 1 9 14 0 32 0 3 0) (packN8 6 0 17 0 24 0 29 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 11 24 0 1 0 15 0) (packN8 5 0 32 0 26 0 30 0)) (.nd (packN8 2 9 34 0 21 0 13 0) (packN8 7 0 17 0 19 0 28 0))) (.nd (.nd (packN8 3 8 23 0 35 0 14 0) (packN8 6 0 16 0 20 0 31 0)) (.nd (packN8 27 12 33 0 22 0 29 0) (packN8 4 0 18 0 25 0 10 0)))), s2 := (.nd (.nd (.nd (packN8 8 35 15 0 2 0 21 0) (packN8 5 0 19 0 3 0 29 0)) (.nd (packN8 1 31 9 0 11 0 25 0) (packN8 33 0 23 0 13 0 27 0))) (.nd (.nd (.nd (packN4 7 34 16 0) (.nd (.lf 0) (packN2 24 0))) (packN8 6 0 22 0 10 0 20 0)) (.nd (packN8 30 26 18 0 17 0 28 0) (packN8 4 0 14 0 12 0 32 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_0_e : TransverseLayerDecomp 4 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_0 sfItw_12_0 sfC_12_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 1 12 10 23 16 25 0) (packN8 15 8 20 18 6 14 4 0)) (.nd (packN8 9 2 21 19 5 13 22 0) (packN8 24 17 26 0 3 11 7 0))), v0Inv := (.nd (.nd (packN8 0 20 18 3 14 10 8 0) (packN8 17 26 24 11 6 13 22 0)) (.nd (packN8 16 19 1 12 5 9 21 0) (packN8 7 25 23 0 15 4 2 0))), s0 := (.nd (.nd (packN8 9 13 17 23 7 26 21 0) (packN8 8 0 19 25 3 4 11 0)) (.nd (packN8 2 16 15 22 6 20 14 0) (packN8 12 18 10 0 1 5 24 0))), v1 := (.nd (.nd (packN8 0 17 25 18 2 14 12 0) (packN8 4 8 16 6 20 22 10 0)) (.nd (packN8 1 26 7 24 11 23 13 0) (packN8 3 5 15 0 19 21 9 0))), v1Inv := (.nd (.nd (packN8 0 10 18 25 2 6 12 0) (packN8 4 24 14 17 26 22 20 0)) (.nd (packN8 1 16 15 8 19 23 13 0) (packN8 3 7 5 0 9 21 11 0))), s1 := (.nd (.nd (packN8 1 15 5 6 3 19 13 0) (packN8 11 24 9 8 0 21 23 0)) (.nd (packN8 4 26 17 7 14 18 10 0) (packN8 2 25 20 0 16 22 12 0))), v2 := (.nd (.nd (packN8 0 26 19 6 25 11 5 0) (packN8 21 9 13 8 10 14 20 0)) (.nd (packN8 3 18 22 7 16 17 2 0) (packN8 24 12 4 0 1 15 23 0))), v2Inv := (.nd (.nd (packN8 0 5 26 3 11 14 19 0) (packN8 13 17 6 16 24 9 22 0)) (.nd (packN8 7 21 18 4 12 2 10 0) (packN8 1 8 20 0 25 15 23 0))), s2 := (.nd (.nd (packN8 3 10 0 25 5 23 11 0) (packN8 20 9 1 18 7 13 15 0)) (.nd (packN8 19 14 12 16 2 24 4 0) (packN8 21 22 17 0 8 26 6 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_0_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_0 sfItw_12_0 sfC_12_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_12_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_0 (by decide))) := extend_tree_zero (by decide) sfHor_12 sfTw_12_0 sfTr_12_0_e sfTr_12_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_12_1 : BTree Nat := (.nd (packN8 8 7 3 0 1 0 5 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 2 0 6 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 7 0 13 0 12 0) (packN8 2 0 1 0 17 0 10 0)) (.nd (packN8 3 6 4 0 14 0 11 0) (packN8 5 0 9 0 8 0 16 0))), v0Inv := (.nd (.nd (packN8 0 15 7 0 9 0 12 0) (packN8 2 0 14 0 17 0 5 0)) (.nd (packN8 10 6 11 0 3 0 4 0) (packN8 1 0 13 0 8 0 16 0))), s0 := (.nd (.nd (packN8 3 15 7 0 1 0 11 0) (.nd (packN4 5 0 16 0) (.nd (.lf 0) (packN2 17 0)))) (.nd (packN8 9 8 12 0 13 0 14 0) (packN8 2 0 10 0 4 0 6 0))), v1 := (.nd (.nd (packN8 0 11 16 0 10 0 3 0) (packN8 2 0 12 0 15 0 5 0)) (.nd (packN8 8 17 13 0 9 0 6 0) (packN8 1 0 4 0 7 0 14 0))), v1Inv := (.nd (.nd (packN8 0 8 1 0 11 0 10 0) (packN8 2 0 4 0 13 0 15 0)) (.nd (packN8 3 17 5 0 14 0 9 0) (packN8 12 0 16 0 7 0 6 0))), s1 := (.nd (.nd (packN8 8 13 2 0 3 0 4 0) (packN8 1 0 9 0 5 0 11 0)) (.nd (packN8 10 0 15 0 14 0 12 0) (packN8 6 0 17 0 16 0 7 0))), v2 := (.nd (.nd (packN8 0 17 11 0 14 0 4 0) (packN8 7 0 10 0 12 0 8 0)) (.nd (packN8 1 9 2 0 15 0 5 0) (packN8 6 0 13 0 3 0 16 0))), v2Inv := (.nd (.nd (packN8 0 15 14 0 12 0 6 0) (packN8 9 0 10 0 3 0 4 0)) (.nd (packN8 1 16 17 0 13 0 11 0) (packN8 7 0 8 0 2 0 5 0))), s2 := (.nd (.nd (packN8 1 17 16 0 5 0 3 0) (packN8 10 0 13 0 14 0 15 0)) (.nd (.nd (.nd (packN2 7 9) (.lf 0)) (packN4 8 0 4 0)) (packN8 11 0 2 0 6 0 12 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_1_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_1 sfItw_12_1 sfC_12_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 25 4 24 1 12 0) (packN8 20 13 18 6 22 8 17 0)) (.nd (packN8 3 16 26 5 23 2 11 0) (packN8 21 10 9 0 19 7 14 0))), v0Inv := (.nd (.nd (packN8 0 17 22 4 24 2 12 0) (packN8 21 10 19 9 26 6 15 0)) (.nd (packN8 20 14 11 8 25 3 18 0) (packN8 1 7 13 0 23 5 16 0))), s0 := (.nd (.nd (packN8 3 13 7 23 5 21 11 0) (packN8 8 9 1 18 0 19 15 0)) (.nd (packN8 2 14 12 26 6 24 10 0) (packN8 20 25 17 0 4 22 16 0))), v1 := (.nd (.nd (packN8 0 24 22 8 2 1 20 0) (packN8 10 21 14 26 12 16 6 0)) (.nd (packN8 9 18 5 17 3 7 23 0) (packN8 19 4 11 0 13 25 15 0))), v1Inv := (.nd (.nd (packN8 0 22 24 16 19 12 6 0) (packN8 4 17 2 26 14 8 10 0)) (.nd (packN8 20 25 1 23 9 18 7 0) (packN8 5 3 11 0 21 13 15 0))), s1 := (.nd (.nd (packN8 9 25 17 18 1 23 13 0) (packN8 3 21 19 0 15 5 11 0)) (.nd (packN8 7 26 10 8 14 4 22 0) (packN8 12 2 20 0 16 6 24 0))), v2 := (.nd (.nd (packN8 0 21 13 2 20 17 7 0) (packN8 18 15 3 8 23 10 25 0)) (.nd (packN8 1 12 4 5 26 16 24 0) (packN8 19 9 6 0 14 11 22 0))), v2Inv := (.nd (.nd (packN8 0 21 26 13 9 4 17 0) (packN8 24 2 22 5 11 15 7 0)) (.nd (packN8 1 20 19 14 25 16 8 0) (packN8 10 3 23 0 12 6 18 0))), s2 := (.nd (.nd (packN8 1 10 0 25 3 26 15 0) (packN8 5 19 11 23 7 21 13 0)) (.nd (packN8 18 16 17 22 8 12 4 0) (packN8 6 20 2 0 24 14 9 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_1_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_1 sfItw_12_1 sfC_12_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_12_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_1 (by decide))) := extend_tree_nz (by decide) sfHor_12 sfTw_12_1 sfTr_12_1_e sfTr_12_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_12_2 : BTree Nat := (.nd (.nd (packN4 7 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 8 0 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 2 0 6 0 8 0) (packN8 4 0 14 0 12 0 11 0)) (.nd (packN8 1 16 5 0 3 0 17 0) (packN8 7 0 15 0 9 0 10 0))), v0Inv := (.nd (.nd (packN8 0 17 12 0 2 0 6 0) (packN8 8 0 15 0 4 0 10 0)) (.nd (packN8 1 13 7 0 9 0 16 0) (packN8 5 0 14 0 3 0 11 0))), s0 := (.nd (.nd (packN8 1 0 17 0 7 0 9 0) (packN8 5 0 13 0 3 0 15 0)) (.nd (packN8 4 11 2 0 14 0 16 0) (packN8 12 0 10 0 6 0 8 0))), v1 := (.nd (.nd (packN8 0 2 9 0 3 0 14 0) (packN8 5 0 16 0 1 0 12 0)) (.nd (packN8 6 8 15 0 10 0 13 0) (packN8 4 0 7 0 17 0 11 0))), v1Inv := (.nd (.nd (packN8 0 10 17 0 3 0 14 0) (packN8 16 0 5 0 1 0 12 0)) (.nd (packN8 6 7 8 0 2 0 13 0) (packN8 4 0 15 0 11 0 9 0))), s1 := (.nd (.nd (.nd (.nd (packN2 6 7) (.lf 0)) (packN4 3 0 11 0)) (packN8 8 0 1 0 5 0 13 0)) (.nd (packN8 17 9 15 0 4 0 12 0) (packN8 10 0 2 0 14 0 16 0))), v2 := (.nd (.nd (packN8 0 10 15 0 7 0 11 0) (packN8 2 0 13 0 5 0 17 0)) (.nd (packN8 3 9 6 0 8 0 14 0) (packN8 1 0 4 0 12 0 16 0))), v2Inv := (.nd (.nd (packN8 0 15 5 0 11 0 7 0) (packN8 2 0 16 0 9 0 13 0)) (.nd (packN8 3 14 17 0 6 0 10 0) (packN8 1 0 12 0 4 0 8 0))), s2 := (.nd (.nd (packN8 3 10 5 0 11 0 15 0) (packN8 1 0 9 0 13 0 17 0)) (.nd (.nd (.nd (packN2 7 16) (.lf 0)) (packN4 12 0 4 0)) (packN8 2 0 14 0 8 0 6 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_2_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_2 sfItw_12_2 sfC_12_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 12 1 22 24 20 10 0) (packN8 6 14 4 25 5 18 17 0)) (.nd (packN8 3 11 7 19 8 26 16 0) (packN8 15 23 13 0 2 21 9 0))), v0Inv := (.nd (.nd (packN8 0 13 5 4 10 20 16 0) (packN8 7 22 12 21 2 24 18 0)) (.nd (packN8 8 14 15 26 6 23 11 0) (packN8 1 25 17 0 9 19 3 0))), s0 := (.nd (.nd (packN8 3 17 5 8 13 26 11 0) (packN8 1 21 16 18 15 19 23 0)) (.nd (packN8 7 9 12 0 2 22 10 0) (packN8 6 25 14 0 4 20 24 0))), v1 := (.nd (.nd (packN8 0 23 11 13 12 24 2 0) (packN8 4 16 19 6 9 5 17 0)) (.nd (packN8 1 7 20 22 15 21 8 0) (packN8 3 25 18 0 10 14 26 0))), v1Inv := (.nd (.nd (packN8 0 18 13 20 2 9 4 0) (packN8 12 11 7 15 26 25 23 0)) (.nd (packN8 1 14 6 19 22 21 24 0) (packN8 3 10 8 0 17 16 5 0))), s1 := (.nd (.nd (packN8 1 25 17 21 3 19 15 0) (packN8 8 2 11 23 0 6 13 0)) (.nd (packN8 4 26 10 24 14 5 22 0) (packN8 12 18 20 0 16 7 9 0))), v2 := (.nd (.nd (packN8 0 3 12 24 5 26 14 0) (packN8 7 10 16 9 20 22 11 0)) (.nd (packN8 8 19 13 18 4 25 17 0) (packN8 6 1 15 0 21 23 2 0))), v2Inv := (.nd (.nd (packN8 0 10 1 24 5 6 8 0) (packN8 15 25 18 20 3 22 12 0)) (.nd (packN8 19 13 26 21 4 7 9 0) (packN8 16 17 14 0 2 23 11 0))), s2 := (.nd (.nd (packN8 8 15 7 18 20 21 13 0) (packN8 3 9 1 25 5 23 17 0)) (.nd (packN8 26 11 0 22 4 12 16 0) (packN8 19 10 2 0 6 24 14 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_2_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_2 sfItw_12_2 sfC_12_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_12_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_2 (by decide))) := extend_tree_nz (by decide) sfHor_12 sfTw_12_2 sfTr_12_2_e sfTr_12_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_12_3 : BTree Nat := (.nd (packN8 6 5 1 0 8 0 3 0) (.nd (packN4 7 0 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 17 12 0 3 0 11 0) (packN8 7 0 14 0 10 0 1 0)) (.nd (packN8 6 8 15 0 9 0 2 0) (packN8 4 0 5 0 13 0 16 0))), v0Inv := (.nd (.nd (packN8 0 15 17 0 3 0 8 0) (packN8 13 0 6 0 1 0 10 0)) (.nd (packN8 14 16 5 0 11 0 7 0) (packN8 4 0 12 0 2 0 9 0))), s0 := (.nd (.nd (.nd (.nd (packN2 6 17) (.lf 0)) (packN4 3 0 15 0)) (packN8 1 0 13 0 7 0 5 0)) (.nd (packN8 16 8 10 0 11 0 12 0) (packN8 9 0 2 0 4 0 14 0))), v1 := (.nd (.nd (packN8 0 16 3 0 17 0 13 0) (packN8 12 0 5 0 8 0 1 0)) (.nd (packN8 9 15 6 0 14 0 7 0) (packN8 11 0 4 0 2 0 10 0))), v1Inv := (.nd (.nd (packN8 0 16 6 0 11 0 2 0) (packN8 7 0 15 0 9 0 5 0)) (.nd (packN8 14 4 1 0 10 0 12 0) (packN8 8 0 3 0 13 0 17 0))), s1 := (.nd (.nd (packN8 9 15 2 0 13 0 11 0) (packN8 3 0 16 0 5 0 8 0)) (.nd (packN8 10 14 12 0 4 0 7 0) (.nd (packN4 6 0 17 0) (.nd (packN2 1 0) (.lf 0))))), v2 := (.nd (.nd (packN8 0 12 7 0 11 0 17 0) (packN8 4 0 5 0 13 0 15 0)) (.nd (packN8 1 3 8 0 14 0 9 0) (packN8 10 0 2 0 16 0 6 0))), v2Inv := (.nd (.nd (packN8 0 7 9 0 2 0 16 0) (packN8 11 0 3 0 15 0 5 0)) (.nd (packN8 1 12 13 0 10 0 6 0) (packN8 17 0 4 0 8 0 14 0))), s2 := (.nd (.nd (packN8 1 7 5 0 10 0 3 0) (packN8 17 0 11 0 12 0 13 0)) (.nd (packN8 4 9 15 0 2 0 16 0) (.nd (.nd (.lf 0) (packN2 14 0)) (packN4 8 0 6 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_3_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_3 sfItw_12_3 sfC_12_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 16 24 11 19 1 0) (packN8 15 21 22 8 9 26 5 0)) (.nd (packN8 6 12 13 23 17 20 4 0) (packN8 14 18 7 0 10 25 2 0))), v0Inv := (.nd (.nd (packN8 0 8 26 24 13 21 17 0) (packN8 15 19 7 22 1 10 3 0)) (.nd (packN8 12 5 6 23 14 18 9 0) (packN8 16 20 4 0 11 25 2 0))), s0 := (.nd (.nd (packN8 6 13 0 23 5 26 21 0) (packN8 3 19 16 25 15 7 11 0)) (.nd (packN8 4 9 10 24 2 18 22 0) (packN8 12 20 17 0 1 8 14 0))), v1 := (.nd (.nd (packN8 0 10 21 19 17 14 15 0) (packN8 2 20 7 3 18 22 12 0)) (.nd (packN8 1 11 6 4 26 23 9 0) (packN8 8 5 16 0 24 25 13 0))), v1Inv := (.nd (.nd (packN8 0 11 3 7 25 18 14 0) (packN8 2 6 16 5 9 22 20 0)) (.nd (packN8 1 4 13 23 19 8 15 0) (packN8 26 24 17 0 10 21 12 0))), s1 := (.nd (.nd (packN8 1 15 17 21 3 5 13 0) (packN8 8 24 11 18 7 25 23 0)) (.nd (packN8 2 26 12 19 14 6 10 0) (packN8 0 4 20 0 16 22 9 0))), v2 := (.nd (.nd (packN8 0 19 4 12 6 23 16 0) (packN8 18 21 14 24 8 2 1 0)) (.nd (packN8 9 22 13 15 5 26 25 0) (packN8 3 20 17 0 7 11 10 0))), v2Inv := (.nd (.nd (packN8 0 12 6 26 8 19 24 0) (packN8 22 2 15 21 4 17 10 0)) (.nd (packN8 14 11 1 13 5 18 9 0) (packN8 3 16 23 0 7 20 25 0))), s2 := (.nd (.nd (packN8 9 25 7 0 13 23 15 0) (packN8 11 3 19 2 5 21 17 0)) (.nd (packN8 10 16 18 1 8 20 14 0) (packN8 6 22 12 0 4 26 24 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_3_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_3 sfItw_12_3 sfC_12_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_12_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_3 (by decide))) := extend_tree_nz (by decide) sfHor_12 sfTw_12_3 sfTr_12_3_e sfTr_12_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_12_4 : BTree Nat := (.nd (.nd (.nd (packN2 5 4) (.lf 0)) (packN4 7 0 2 0)) (packN8 6 0 1 0 8 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 7 16 0 4 0 11 0) (packN8 2 0 9 0 14 0 15 0)) (.nd (packN8 3 8 10 0 13 0 6 0) (packN8 5 0 12 0 17 0 1 0))), v0Inv := (.nd (.nd (packN8 0 8 17 0 4 0 11 0) (packN8 2 0 9 0 13 0 6 0)) (.nd (packN8 15 7 10 0 3 0 5 0) (packN8 1 0 12 0 16 0 14 0))), s0 := (.nd (.nd (.nd (.nd (packN2 3 10) (.lf 0)) (packN4 13 0 11 0)) (packN8 5 0 9 0 15 0 17 0)) (.nd (packN8 7 16 12 0 4 0 14 0) (packN8 2 0 6 0 8 0 1 0))), v1 := (.nd (.nd (packN8 0 11 16 0 4 0 6 0) (packN8 17 0 12 0 10 0 8 0)) (.nd (packN8 9 14 15 0 1 0 5 0) (packN8 3 0 7 0 13 0 2 0))), v1Inv := (.nd (.nd (packN8 0 8 14 0 4 0 10 0) (packN8 15 0 6 0 12 0 17 0)) (.nd (packN8 5 2 1 0 13 0 7 0) (packN8 3 0 16 0 11 0 9 0))), s1 := (.nd (.nd (packN8 9 15 2 0 1 0 7 0) (.nd (packN4 11 0 13 0) (.nd (packN2 5 0) (.lf 0)))) (.nd (packN8 10 3 17 0 8 0 16 0) (packN8 4 0 14 0 6 0 12 0))), v2 := (.nd (.nd (packN8 0 3 14 0 7 0 17 0) (packN8 2 0 10 0 9 0 13 0)) (.nd (packN8 1 6 5 0 4 0 8 0) (packN8 16 0 11 0 15 0 12 0))), v2Inv := (.nd (.nd (packN8 0 3 13 0 5 0 15 0) (packN8 2 0 10 0 17 0 8 0)) (.nd (packN8 1 12 6 0 9 0 14 0) (packN8 16 0 11 0 4 0 7 0))), s2 := (.nd (.nd (packN8 1 7 13 0 9 0 3 0) (.nd (packN4 16 0 11 0) (.nd (.lf 0) (packN2 5 0)))) (.nd (packN8 2 8 15 0 10 0 12 0) (packN8 6 0 17 0 4 0 14 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_4_e : TransverseLayerDecomp 2 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_4 sfItw_12_4 sfC_12_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_12_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 8 18 5 20 4 10 0) (packN8 12 26 7 23 15 22 25 0)) (.nd (packN8 9 17 21 14 6 13 16 0) (packN8 11 3 1 0 24 19 2 0))), v0Inv := (.nd (.nd (packN8 0 13 16 7 20 4 2 0) (packN8 15 8 12 18 5 22 25 0)) (.nd (packN8 11 17 1 14 24 9 21 0) (packN8 19 23 3 0 10 26 6 0))), s0 := (.nd (.nd (packN8 9 25 17 18 13 6 11 0) (packN8 8 21 16 3 15 19 23 0)) (.nd (packN8 10 26 12 2 14 7 22 0) (packN8 4 5 20 0 1 0 24 0))), v1 := (.nd (.nd (packN8 0 9 20 4 16 22 2 0) (packN8 6 12 24 8 10 26 14 0)) (.nd (packN8 3 15 23 5 13 25 11 0) (packN8 7 21 1 0 19 18 17 0))), v1Inv := (.nd (.nd (packN8 0 4 26 10 24 8 18 0) (packN8 12 23 6 22 2 20 14 0)) (.nd (packN8 11 15 16 21 25 19 5 0) (packN8 1 7 13 0 3 9 17 0))), s1 := (.nd (.nd (packN8 3 13 0 1 5 23 21 0) (packN8 11 4 19 18 7 25 17 0)) (.nd (packN8 2 9 15 26 8 22 10 0) (packN8 6 20 14 0 16 24 12 0))), v2 := (.nd (.nd (packN8 0 11 20 2 8 14 19 0) (packN8 4 16 24 6 23 12 9 0)) (.nd (packN8 1 17 21 5 22 13 18 0) (packN8 7 15 25 0 26 3 10 0))), v2Inv := (.nd (.nd (packN8 0 18 4 10 2 8 22 0) (packN8 24 13 15 7 26 5 20 0)) (.nd (packN8 1 17 14 11 25 9 21 0) (packN8 23 12 16 0 3 6 19 0))), s2 := (.nd (.nd (packN8 1 15 22 25 7 21 3 0) (packN8 5 9 11 20 0 23 13 0)) (.nd (packN8 4 16 10 19 6 24 12 0) (packN8 2 18 17 0 8 26 14 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (packB8 true false true false true false true false)), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_12_4_o : TransverseLayerDecomp 3 9 (by decide) (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_12 sfTw_12_4 sfItw_12_4 sfC_12_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_12_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 sfTw_12_4 (by decide))) := extend_tree_nz (by decide) sfHor_12 sfTw_12_4 sfTr_12_4_e sfTr_12_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_12_all (t : Fin 9) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 9) (layeredAdj m 9 (by decide) (horAdjT 9 sfHor_12) (twistFnT 9 (sfTwOf_12 t) (by decide))) := by
  have ht : ∀ x : Fin 9, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_12_0 m (by simpa using hm)
  · exact sfExt_12_1 m (by simpa using hm)
  · exact sfExt_12_2 m (by simpa using hm)
  · exact sfExt_12_3 m (by simpa using hm)
  · exact sfExt_12_4 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_12 sfTw_12_4 sfTw_12_5 (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) rfl rfl rfl rfl (sfExt_12_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_12 sfTw_12_3 sfTw_12_6 (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) rfl rfl rfl rfl (sfExt_12_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_12 sfTw_12_2 sfTw_12_7 (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) rfl rfl rfl rfl (sfExt_12_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_12 sfTw_12_1 sfTw_12_8 (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) (.nd (packN8 0 1 5 0 7 0 3 0) (packN8 8 0 4 0 6 0 2 0)) rfl rfl rfl rfl (sfExt_12_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_15 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0)) (.nd (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)) (packN8 7 5 1 0 9 0 3 0))) (.nd (.nd (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0))) (packN8 5 3 9 0 7 0 1 0)) (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_2 : BTree Nat := (.nd (packN8 2 0 6 0 4 0 8 0) (packN8 3 1 7 0 5 0 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_3 : BTree Nat := (.nd (packN8 3 1 7 0 5 0 9 0) (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_4 : BTree Nat := (.nd (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0))) (packN8 5 3 9 0 7 0 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_5 : BTree Nat := (.nd (packN8 5 3 9 0 7 0 1 0) (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_6 : BTree Nat := (.nd (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)) (packN8 7 5 1 0 9 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_7 : BTree Nat := (.nd (packN8 7 5 1 0 9 0 3 0) (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_8 : BTree Nat := (.nd (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 9 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_15_9 : BTree Nat := (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_15 (t : Fin 10) : BTree Nat :=
  match t.val with
  | 0 => sfTw_15_0
  | 1 => sfTw_15_1
  | 2 => sfTw_15_2
  | 3 => sfTw_15_3
  | 4 => sfTw_15_4
  | 5 => sfTw_15_5
  | 6 => sfTw_15_6
  | 7 => sfTw_15_7
  | 8 => sfTw_15_8
  | _ => sfTw_15_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_15_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 0 6 0) (packN8 1 9 5 0 3 0 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 12 10 0 34 0 21 0) (packN8 25 20 28 0 3 0 8 0)) (.nd (packN8 5 14 17 0 37 0 32 0) (packN8 39 36 23 0 1 0 19 0))) (.nd (.nd (packN8 4 18 16 0 33 0 31 0) (packN8 35 26 29 0 2 0 9 0)) (.nd (packN8 15 24 27 0 7 0 38 0) (packN8 30 6 22 0 11 0 13 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 26 17 0 28 0 35 0) (packN8 1 38 36 0 32 0 20 0)) (.nd (packN8 13 8 33 0 16 0 37 0) (packN8 39 27 23 0 34 0 7 0))) (.nd (.nd (packN8 14 9 18 0 29 0 4 0) (packN8 2 10 24 0 31 0 21 0)) (.nd (packN8 12 5 30 0 15 0 19 0) (packN8 11 6 22 0 3 0 25 0)))), s0 := (.nd (.nd (.nd (packN8 4 38 17 0 9 0 20 0) (packN8 5 6 26 0 18 0 29 0)) (.nd (packN8 1 33 14 0 16 0 36 0) (packN8 0 8 21 0 24 0 34 0))) (.nd (.nd (packN8 11 37 27 0 19 0 35 0) (packN8 15 7 31 0 12 0 23 0)) (.nd (packN8 2 39 13 0 10 0 28 0) (packN8 3 30 22 0 25 0 32 0)))), v1 := (.nd (.nd (.nd (packN8 0 39 2 0 20 0 22 0) (packN8 34 17 31 0 16 0 14 0)) (.nd (packN8 5 23 36 0 27 0 11 0) (packN8 25 19 38 0 7 0 3 0))) (.nd (.nd (packN8 1 33 32 0 21 0 12 0) (packN8 24 18 37 0 6 0 4 0)) (.nd (packN8 35 13 30 0 26 0 15 0) (packN8 29 10 28 0 8 0 9 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 17 12 0 15 0 5 0) (packN8 29 18 8 0 25 0 23 0)) (.nd (packN8 16 4 37 0 39 0 11 0) (packN8 13 22 24 0 28 0 19 0))) (.nd (.nd (packN8 1 33 36 0 31 0 6 0) (packN8 2 21 9 0 35 0 7 0)) (.nd (packN8 30 3 38 0 26 0 10 0) (packN8 14 32 34 0 27 0 20 0)))), s1 := (.nd (.nd (.nd (packN8 1 36 6 0 2 0 25 0) (packN8 3 30 21 0 11 0 22 0)) (.nd (.nd (packN4 32 24 19 0) (.nd (.lf 0) (packN2 16 0))) (packN8 7 28 12 0 4 0 31 0))) (.nd (.nd (packN8 5 23 18 0 39 0 29 0) (packN8 35 38 27 0 17 0 20 0)) (.nd (packN8 9 34 10 0 15 0 26 0) (packN8 8 33 13 0 14 0 37 0)))), v2 := (.nd (.nd (.nd (packN8 0 32 28 0 19 0 1 0) (packN8 2 14 37 0 34 0 21 0)) (.nd (packN8 5 3 23 0 39 0 17 0) (packN8 16 20 35 0 8 0 26 0))) (.nd (.nd (packN8 9 33 24 0 29 0 7 0) (packN8 12 10 36 0 4 0 25 0)) (.nd (packN8 6 13 27 0 38 0 11 0) (packN8 15 30 31 0 18 0 22 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 32 6 0 14 0 17 0) (packN8 13 21 38 0 5 0 16 0)) (.nd (packN8 4 12 15 0 37 0 30 0) (packN8 3 11 31 0 36 0 39 0))) (.nd (.nd (packN8 24 33 26 0 1 0 29 0) (packN8 2 20 28 0 35 0 9 0)) (.nd (packN8 34 22 8 0 27 0 19 0) (packN8 25 10 18 0 7 0 23 0)))), s2 := (.nd (.nd (.nd (packN8 9 33 15 0 18 0 23 0) (packN8 8 35 30 0 16 0 24 0)) (.nd (packN8 12 4 28 0 20 0 22 0) (.nd (packN4 2 34 32 0) (.nd (packN2 10 0) (.lf 0))))) (.nd (.nd (packN8 7 3 11 0 5 0 26 0) (packN8 6 36 25 0 14 0 39 0)) (.nd (packN8 13 31 29 0 21 0 37 0) (packN8 17 38 27 0 19 0 1 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_0_e : TransverseLayerDecomp 4 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_0 sfItw_15_0 sfC_15_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_0_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 15 8 23 17 2 24 19) (packN8 21 4 29 12 6 26 10 0)) (.nd (packN8 1 5 28 13 16 22 20 9) (packN8 11 3 25 18 7 27 14 0))), v0Inv := (.nd (.nd (packN8 0 5 8 12 18 13 26 9) (packN8 20 27 14 22 6 21 15 0)) (.nd (packN8 1 4 29 11 17 2 25 10) (packN8 19 28 3 23 7 24 16 0))), s0 := (.nd (.nd (packN8 1 6 28 20 3 10 18 29) (packN8 22 19 14 27 7 26 15 0)) (.nd (packN8 21 16 0 24 4 11 12 25) (packN8 2 9 17 23 8 13 5 0))), v1 := (.nd (.nd (packN8 0 22 27 15 23 6 9 29) (packN8 14 25 1 10 13 12 18 0)) (.nd (packN8 4 21 7 11 3 2 8 20) (packN8 24 26 5 19 17 16 28 0))), v1Inv := (.nd (.nd (packN8 0 23 13 3 1 29 22 15) (packN8 21 14 26 19 20 16 2 0)) (.nd (packN8 10 7 12 18 11 17 6 28) (packN8 5 27 25 8 9 4 24 0))), s1 := (.nd (.nd (packN8 4 15 18 23 14 0 16 22) (packN8 12 28 19 6 2 21 24 0)) (.nd (packN8 5 27 8 26 9 25 17 20) (packN8 13 29 10 7 1 3 11 0))), v2 := (.nd (.nd (packN8 0 12 18 27 15 8 9 16) (packN8 5 1 7 20 13 24 23 0)) (.nd (packN8 6 11 17 21 19 4 29 10) (packN8 25 2 3 26 14 28 22 0))), v2Inv := (.nd (.nd (packN8 0 28 20 22 21 26 16 23) (packN8 19 8 29 27 1 15 7 0)) (.nd (packN8 18 9 12 3 2 25 6 13) (packN8 11 5 17 24 10 14 4 0))), s2 := (.nd (.nd (packN8 6 10 4 28 24 26 11 27) (packN8 8 17 0 16 5 12 18 0)) (.nd (packN8 2 7 29 15 25 20 14 23) (packN8 9 13 1 21 3 22 19 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_0_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_0 sfItw_15_0 sfC_15_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_15_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_0 (by decide))) := extend_tree_zero (by decide) sfHor_15 sfTw_15_0 sfTr_15_0_e sfTr_15_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_15_1 : BTree Nat := (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 12 0 10 0 17 0) (packN8 5 8 19 0 15 0 6 0)) (.nd (packN8 4 2 13 0 14 0 16 0) (packN8 1 9 18 0 11 0 7 0))), v0Inv := (.nd (.nd (packN8 0 13 18 0 1 0 8 0) (packN8 17 11 4 0 14 0 5 0)) (.nd (packN8 3 12 19 0 2 0 9 0) (packN8 16 10 7 0 15 0 6 0))), s0 := (.nd (.nd (packN8 4 6 9 0 5 0 13 0) (packN8 8 17 14 0 7 0 15 0)) (.nd (.nd (.nd (packN2 10 16) (.lf 0)) (packN4 1 0 19 0)) (packN8 2 18 12 0 3 0 11 0))), v1 := (.nd (.nd (packN8 0 12 6 0 8 0 13 0) (packN8 11 15 9 0 1 0 14 0)) (.nd (packN8 10 16 5 0 7 0 4 0) (packN8 17 19 3 0 2 0 18 0))), v1Inv := (.nd (.nd (packN8 0 17 4 0 13 0 16 0) (packN8 7 15 1 0 8 0 14 0)) (.nd (packN8 6 3 10 0 9 0 12 0) (packN8 11 19 2 0 5 0 18 0))), s1 := (.nd (.nd (packN8 10 15 7 0 14 0 16 0) (packN8 6 12 11 0 5 0 18 0)) (.nd (packN8 2 8 3 0 9 0 4 0) (packN8 13 0 17 0 1 0 19 0))), v2 := (.nd (.nd (packN8 0 14 18 0 12 0 16 0) (packN8 11 15 19 0 4 0 17 0)) (.nd (packN8 1 5 9 0 3 0 7 0) (packN8 2 6 10 0 8 0 13 0))), v2Inv := (.nd (.nd (packN8 0 12 7 0 6 0 4 0) (packN8 3 8 11 0 19 0 16 0)) (.nd (packN8 1 14 9 0 17 0 15 0) (packN8 5 10 2 0 13 0 18 0))), s2 := (.nd (.nd (packN8 1 7 18 0 8 0 3 0) (.nd (packN4 12 9 16 0) (.nd (.lf 0) (packN2 5 0)))) (.nd (packN8 11 13 19 0 15 0 14 0) (packN8 4 10 2 0 17 0 6 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_1_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_1 sfItw_15_1 sfC_15_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_1_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 14 27 10 2 22 5 23) (packN8 7 25 20 12 11 9 8 0)) (.nd (packN8 6 15 21 16 1 28 4 29) (packN8 3 26 24 13 17 19 18 0))), v0Inv := (.nd (.nd (packN8 0 25 14 11 13 10 26 21) (packN8 4 15 24 19 1 20 16 0)) (.nd (packN8 5 7 22 18 12 9 27 29) (packN8 3 23 6 8 2 28 17 0))), s0 := (.nd (.nd (packN8 6 12 18 5 8 24 13 9) (packN8 1 14 16 22 7 28 15 0)) (.nd (packN8 11 27 19 26 4 20 23 0) (packN8 2 10 17 21 3 29 25 0))), v1 := (.nd (.nd (packN8 0 8 21 27 14 29 19 5) (packN8 20 6 12 16 3 24 17 0)) (.nd (packN8 1 2 11 26 4 28 13 9) (packN8 10 25 18 15 22 23 7 0))), v1Inv := (.nd (.nd (packN8 0 26 16 22 5 2 10 21) (packN8 17 11 3 25 18 7 4 0)) (.nd (packN8 1 14 29 19 28 8 13 20) (packN8 6 12 9 24 15 23 27 0))), s1 := (.nd (.nd (packN8 1 15 2 23 3 10 18 24) (packN8 6 19 14 16 25 21 4 0)) (.nd (packN8 20 7 0 29 9 11 17 28) (packN8 22 13 12 26 8 27 5 0))), v2 := (.nd (.nd (packN8 0 18 24 20 12 5 9 11) (packN8 23 16 13 19 21 7 27 0)) (.nd (packN8 4 17 14 29 2 1 8 10) (packN8 22 6 3 15 25 26 28 0))), v2Inv := (.nd (.nd (packN8 0 18 13 8 1 24 4 15) (packN8 5 16 29 23 19 3 9 0)) (.nd (packN8 21 17 12 7 20 6 10 25) (packN8 11 26 28 14 22 2 27 0))), s2 := (.nd (.nd (packN8 4 6 27 14 23 29 2 18) (packN8 21 17 0 20 5 12 13 0)) (.nd (packN8 7 16 8 24 1 25 3 19) (packN8 9 15 10 28 26 22 11 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_1_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_1 sfItw_15_1 sfC_15_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_15_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_1 (by decide))) := extend_tree_nz (by decide) sfHor_15 sfTw_15_1 sfTr_15_1_e sfTr_15_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_15_2 : BTree Nat := (.nd (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 9 7 3 0 1 0 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 11 8 0 14 0 18 0) (packN8 5 16 1 0 12 0 13 0)) (.nd (packN8 9 15 7 0 4 0 17 0) (packN8 6 10 19 0 2 0 3 0))), v0Inv := (.nd (.nd (packN8 0 18 8 0 5 0 6 0) (packN8 7 12 19 0 3 0 4 0)) (.nd (packN8 10 13 1 0 2 0 14 0) (packN8 15 11 16 0 9 0 17 0))), s0 := (.nd (.nd (packN8 9 10 7 0 12 0 2 0) (.nd (.nd (packN2 8 17) (.lf 0)) (packN4 14 0 4 0))) (.nd (packN8 19 13 5 0 6 0 3 0) (packN8 11 18 15 0 1 0 16 0))), v1 := (.nd (.nd (packN8 0 6 15 0 19 0 12 0) (packN8 5 3 10 0 17 0 8 0)) (.nd (packN8 1 2 14 0 9 0 18 0) (packN8 13 4 11 0 7 0 16 0))), v1Inv := (.nd (.nd (packN8 0 15 14 0 19 0 12 0) (packN8 17 13 10 0 16 0 9 0)) (.nd (packN8 1 6 5 0 2 0 3 0) (packN8 18 4 11 0 7 0 8 0))), s1 := (.nd (.nd (.nd (packN4 1 6 16 0) (.nd (.lf 0) (packN2 18 0))) (packN8 3 8 11 0 2 0 10 0)) (.nd (packN8 5 7 17 0 13 0 19 0) (packN8 4 9 12 0 15 0 14 0))), v2 := (.nd (.nd (packN8 0 12 15 0 9 0 1 0) (packN8 7 14 10 0 4 0 17 0)) (.nd (packN8 6 13 19 0 8 0 11 0) (packN8 3 18 2 0 5 0 16 0))), v2Inv := (.nd (.nd (packN8 0 15 5 0 6 0 16 0) (packN8 11 19 10 0 1 0 18 0)) (.nd (packN8 12 14 4 0 7 0 17 0) (packN8 3 9 13 0 2 0 8 0))), s2 := (.nd (.nd (packN8 6 12 4 0 5 0 13 0) (packN8 1 0 2 0 7 0 18 0)) (.nd (packN8 11 16 8 0 15 0 14 0) (packN8 9 10 17 0 3 0 19 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_2_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_2 sfItw_15_2 sfC_15_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_2_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 2 15 27 29 28 16 14) (packN8 5 4 13 20 21 8 7 0)) (.nd (packN8 1 3 19 26 25 18 17 10) (packN8 23 22 12 24 11 9 6 0))), v0Inv := (.nd (.nd (packN8 0 12 22 27 18 26 11 20) (packN8 16 21 29 25 15 19 28 0)) (.nd (packN8 1 13 23 5 2 6 10 4) (packN8 17 9 7 24 14 3 8 0))), s0 := (.nd (.nd (packN8 1 17 9 14 22 24 16 18) (packN8 3 8 0 20 2 28 10 0)) (.nd (packN8 5 7 27 21 23 11 12 25) (packN8 4 13 15 26 6 29 19 0))), v1 := (.nd (.nd (packN8 0 23 1 13 16 7 19 3) (packN8 5 26 12 27 20 4 28 0)) (.nd (packN8 6 22 11 17 10 8 29 9) (packN8 15 25 18 21 2 14 24 0))), v1Inv := (.nd (.nd (packN8 0 4 21 15 22 6 10 14) (packN8 7 11 5 18 1 17 23 0)) (.nd (packN8 8 25 29 19 2 27 24 13) (packN8 28 12 9 26 20 16 3 0))), s1 := (.nd (.nd (packN8 6 10 4 23 14 2 18 24) (packN8 1 19 20 25 5 26 13 0)) (.nd (packN8 11 27 0 7 15 3 17 28) (packN8 9 29 12 21 8 22 16 0))), v2 := (.nd (.nd (packN8 0 8 18 7 19 21 24 27) (packN8 5 12 15 13 11 29 16 0)) (.nd (packN8 4 2 14 3 10 20 6 28) (packN8 9 22 25 23 17 1 26 0))), v2Inv := (.nd (.nd (packN8 0 14 16 12 1 21 18 29) (packN8 17 8 5 15 13 19 9 0)) (.nd (packN8 23 7 3 11 2 20 26 22) (packN8 25 4 6 28 24 27 10 0))), s2 := (.nd (.nd (packN8 4 26 2 6 5 29 22 0) (packN8 12 14 11 8 16 21 15 0)) (.nd (packN8 7 18 19 24 9 20 23 1) (packN8 13 10 17 28 3 27 25 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_2_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_2 sfItw_15_2 sfC_15_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_15_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_2 (by decide))) := extend_tree_nz (by decide) sfHor_15 sfTw_15_2 sfTr_15_2_e sfTr_15_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_15_3 : BTree Nat := (.nd (packN8 7 5 1 0 9 0 3 0) (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 12 4 0 18 0 10 0) (packN8 2 19 7 0 15 0 17 0)) (.nd (packN8 6 13 3 0 8 0 11 0) (packN8 1 9 14 0 5 0 16 0))), v0Inv := (.nd (.nd (packN8 0 15 5 0 8 0 16 0) (packN8 2 4 12 0 1 0 11 0)) (.nd (packN8 3 14 19 0 7 0 17 0) (packN8 9 18 13 0 10 0 6 0))), s0 := (.nd (.nd (packN8 6 12 15 0 3 0 13 0) (packN8 1 8 11 0 2 0 10 0)) (.nd (.nd (.nd (packN2 18 16) (.lf 0)) (packN4 4 0 19 0)) (packN8 7 9 17 0 14 0 5 0))), v1 := (.nd (.nd (packN8 0 9 1 0 12 0 10 0) (packN8 14 13 15 0 6 0 2 0)) (.nd (packN8 4 3 11 0 5 0 19 0) (packN8 18 17 16 0 7 0 8 0))), v1Inv := (.nd (.nd (packN8 0 11 15 0 1 0 4 0) (packN8 14 3 12 0 6 0 2 0)) (.nd (packN8 8 19 16 0 5 0 18 0) (packN8 17 13 9 0 7 0 10 0))), s1 := (.nd (.nd (packN8 4 10 9 0 14 0 5 0) (packN8 8 12 19 0 7 0 18 0)) (.nd (packN8 11 0 3 0 6 0 17 0) (packN8 13 2 15 0 1 0 16 0))), v2 := (.nd (.nd (packN8 0 12 15 0 16 0 7 0) (packN8 5 3 18 0 13 0 4 0)) (.nd (packN8 1 2 19 0 6 0 8 0) (packN8 9 10 17 0 14 0 11 0))), v2Inv := (.nd (.nd (packN8 0 4 13 0 14 0 16 0) (packN8 17 10 19 0 5 0 7 0)) (.nd (packN8 1 11 3 0 2 0 6 0) (packN8 18 9 15 0 12 0 8 0))), s2 := (.nd (.nd (packN8 1 6 4 0 11 0 2 0) (.nd (.nd (packN2 3 17) (.lf 0)) (packN4 13 0 15 0))) (.nd (packN8 5 7 16 0 9 0 14 0) (packN8 10 18 12 0 8 0 19 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_3_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_3 sfItw_15_3 sfC_15_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_3_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 8 28 12 23 3 15 14) (packN8 2 5 26 19 25 21 17 0)) (.nd (packN8 1 9 27 18 24 20 11 10) (packN8 6 4 16 13 29 22 7 0))), v0Inv := (.nd (.nd (packN8 0 11 16 5 19 21 24 8) (packN8 2 25 29 10 3 23 28 0)) (.nd (packN8 1 14 17 6 18 22 27 7) (packN8 20 26 13 9 15 4 12 0))), s0 := (.nd (.nd (packN8 1 15 9 25 3 21 18 27) (packN8 6 19 0 16 23 12 10 0)) (.nd (packN8 2 7 5 29 4 22 14 28) (packN8 20 13 17 26 8 24 11 0))), v1 := (.nd (.nd (packN8 0 27 18 20 29 13 9 5) (packN8 8 16 15 11 22 7 25 0)) (.nd (packN8 4 17 14 10 23 3 26 6) (packN8 2 12 19 1 28 24 21 0))), v1Inv := (.nd (.nd (packN8 0 18 2 23 1 24 19 7) (packN8 3 8 25 13 29 6 9 0)) (.nd (packN8 27 17 12 14 28 15 20 4) (packN8 21 11 26 16 22 5 10 0))), s1 := (.nd (.nd (packN8 4 12 2 20 8 10 13 18) (packN8 29 14 11 25 0 28 15 0)) (.nd (packN8 5 16 26 21 6 27 3 23) (packN8 7 9 1 17 24 22 19 0))), v2 := (.nd (.nd (packN8 0 19 14 8 12 22 7 23) (packN8 3 20 28 17 21 15 16 0)) (.nd (packN8 9 29 24 18 11 5 6 27) (packN8 2 26 1 13 4 25 10 0))), v2Inv := (.nd (.nd (packN8 0 14 24 9 7 18 4 10) (packN8 3 25 15 19 13 20 8 0)) (.nd (packN8 11 26 1 23 21 6 27 17) (packN8 2 16 5 29 12 28 22 0))), s2 := (.nd (.nd (packN8 9 10 18 28 14 26 11 1) (packN8 12 17 19 22 16 5 24 0)) (.nd (packN8 7 13 3 8 15 4 23 20) (packN8 2 29 21 0 6 27 25 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_3_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_3 sfItw_15_3 sfC_15_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_15_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_3 (by decide))) := extend_tree_nz (by decide) sfHor_15 sfTw_15_3 sfTr_15_3_e sfTr_15_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_15_4 : BTree Nat := (.nd (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)) (packN8 7 5 1 0 9 0 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 9 0 14 0 7 0) (packN8 5 6 2 0 11 0 18 0)) (.nd (packN8 1 12 8 0 10 0 17 0) (packN8 4 16 3 0 15 0 19 0))), v0Inv := (.nd (.nd (packN8 0 19 9 0 3 0 17 0) (packN8 10 14 5 0 18 0 4 0)) (.nd (packN8 1 13 8 0 2 0 16 0) (packN8 11 15 6 0 12 0 7 0))), s0 := (.nd (.nd (packN8 1 0 2 0 14 0 6 0) (packN8 3 19 11 0 16 0 10 0)) (.nd (packN8 5 18 8 0 4 0 12 0) (packN8 7 13 15 0 17 0 9 0))), v1 := (.nd (.nd (packN8 0 14 1 0 9 0 11 0) (packN8 3 16 13 0 6 0 18 0)) (.nd (packN8 4 15 7 0 5 0 12 0) (packN8 19 10 17 0 2 0 8 0))), v1Inv := (.nd (.nd (packN8 0 18 15 0 1 0 13 0) (packN8 7 14 19 0 6 0 16 0)) (.nd (packN8 8 11 4 0 5 0 10 0) (packN8 2 3 12 0 9 0 17 0))), s1 := (.nd (.nd (packN8 4 10 14 0 3 0 18 0) (.nd (.nd (packN2 1 8) (.lf 0)) (packN4 2 0 15 0))) (.nd (packN8 7 11 5 0 6 0 17 0) (packN8 19 9 12 0 13 0 16 0))), v2 := (.nd (.nd (packN8 0 14 5 0 4 0 16 0) (packN8 7 3 1 0 19 0 2 0)) (.nd (packN8 6 13 11 0 10 0 12 0) (packN8 8 9 17 0 15 0 18 0))), v2Inv := (.nd (.nd (packN8 0 12 3 0 4 0 13 0) (packN8 14 15 5 0 1 0 16 0)) (.nd (packN8 10 11 19 0 8 0 17 0) (packN8 18 6 9 0 2 0 7 0))), s2 := (.nd (.nd (packN8 6 12 4 0 10 0 2 0) (packN8 18 14 19 0 7 0 13 0)) (.nd (.nd (.nd (packN2 17 16) (.lf 0)) (packN4 11 0 3 0)) (packN8 9 15 1 0 8 0 5 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_4_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_4 sfItw_15_4 sfC_15_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_4_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 29 15 9 27 12 19) (packN8 7 5 26 17 24 18 1 0)) (.nd (packN8 6 4 20 16 25 28 11 10) (packN8 8 21 22 13 23 14 2 0))), v0Inv := (.nd (.nd (packN8 0 25 3 6 17 9 12 21) (packN8 15 22 29 10 1 11 23 0)) (.nd (packN8 14 26 4 5 18 19 27 8) (packN8 16 28 13 20 2 7 24 0))), s0 := (.nd (.nd (packN8 6 17 9 23 5 26 11 18) (packN8 3 14 0 22 7 12 15 0)) (.nd (packN8 2 13 25 24 21 27 19 20) (packN8 4 10 1 28 8 29 16 0))), v1 := (.nd (.nd (packN8 0 5 29 8 16 23 17 14) (packN8 27 3 21 20 22 12 19 0)) (.nd (packN8 1 9 25 24 6 13 18 4) (packN8 26 7 11 10 28 2 15 0))), v1Inv := (.nd (.nd (packN8 0 4 24 25 29 26 22 7) (packN8 23 13 27 3 5 6 28 0)) (.nd (packN8 1 12 17 9 16 10 21 8) (packN8 18 14 11 2 19 20 15 0))), s1 := (.nd (.nd (packN8 1 6 24 20 0 10 2 29) (packN8 8 19 14 16 22 28 4 0)) (.nd (packN8 27 18 3 21 9 11 12 25) (packN8 7 15 17 26 23 13 5 0))), v2 := (.nd (.nd (packN8 0 23 28 16 3 4 1 25) (packN8 19 21 6 11 14 18 17 0)) (.nd (packN8 9 22 2 10 13 8 7 26) (packN8 29 20 5 15 24 12 27 0))), v2Inv := (.nd (.nd (packN8 0 24 21 7 20 19 23 8) (packN8 9 22 25 29 10 17 6 0)) (.nd (packN8 12 14 1 28 11 18 5 3) (packN8 4 2 26 15 13 16 27 0))), s2 := (.nd (.nd (packN8 9 10 18 28 8 4 16 2) (packN8 6 12 11 0 5 21 24 0)) (.nd (packN8 7 27 19 26 1 20 14 3) (packN8 13 29 15 23 17 22 25 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_4_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_4 sfItw_15_4 sfC_15_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_15_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_4 (by decide))) := extend_tree_nz (by decide) sfHor_15 sfTw_15_4 sfTr_15_4_e sfTr_15_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_15_5 : BTree Nat := (.nd (packN8 5 3 9 0 7 0 1 0) (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 3 16 0 13 0 5 0) (packN8 7 19 11 0 18 0 8 0)) (.nd (packN8 1 4 6 0 14 0 9 0) (packN8 12 10 15 0 17 0 2 0))), v0Inv := (.nd (.nd (packN8 0 8 14 0 17 0 3 0) (packN8 15 6 19 0 9 0 5 0)) (.nd (packN8 1 7 13 0 12 0 4 0) (packN8 16 18 10 0 2 0 11 0))), s0 := (.nd (.nd (packN8 1 6 2 0 19 0 13 0) (.nd (.nd (packN2 3 17) (.lf 0)) (packN4 11 0 18 0))) (.nd (packN8 7 16 8 0 9 0 14 0) (packN8 4 10 15 0 12 0 5 0))), v1 := (.nd (.nd (packN8 0 5 7 0 11 0 18 0) (packN8 2 14 9 0 13 0 16 0)) (.nd (packN8 6 4 3 0 17 0 12 0) (packN8 1 15 19 0 8 0 10 0))), v1Inv := (.nd (.nd (packN8 0 14 7 0 17 0 13 0) (packN8 2 12 15 0 1 0 18 0)) (.nd (packN8 3 5 10 0 16 0 6 0) (packN8 9 11 4 0 8 0 19 0))), s1 := (.nd (.nd (packN8 6 10 7 0 14 0 16 0) (packN8 1 12 5 0 2 0 15 0)) (.nd (packN8 11 13 19 0 4 0 8 0) (.nd (packN4 9 18 17 0) (.nd (packN2 3 0) (.lf 0))))), v2 := (.nd (.nd (packN8 0 11 16 0 3 0 7 0) (packN8 8 14 5 0 19 0 2 0)) (.nd (packN8 4 10 1 0 13 0 17 0) (packN8 18 9 6 0 15 0 12 0))), v2Inv := (.nd (.nd (packN8 0 8 2 0 1 0 15 0) (packN8 14 3 17 0 11 0 18 0)) (.nd (packN8 9 13 19 0 10 0 5 0) (packN8 4 6 16 0 12 0 7 0))), s2 := (.nd (.nd (packN8 4 1 18 0 8 0 11 0) (packN8 12 3 14 0 7 0 9 0)) (.nd (.nd (.nd (packN2 5 2) (.lf 0)) (packN4 6 0 19 0)) (packN8 13 15 10 0 17 0 16 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_5_e : TransverseLayerDecomp 2 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_5 sfItw_15_5 sfC_15_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_15_5_o : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 17 25 13 22 3 19 5) (packN8 29 1 20 16 27 8 14 0)) (.nd (packN8 4 11 24 12 21 7 15 9) (packN8 28 2 10 6 26 23 18 0))), v0Inv := (.nd (.nd (packN8 0 26 22 9 1 10 25 3) (packN8 19 15 11 7 27 4 14 0)) (.nd (packN8 18 16 29 8 28 5 24 2) (packN8 20 12 17 6 21 23 13 0))), s0 := (.nd (.nd (packN8 4 6 23 20 29 10 16 22) (packN8 3 17 19 25 5 21 18 0)) (.nd (packN8 2 11 0 24 9 27 12 28) (packN8 7 15 1 26 8 13 14 0))), v1 := (.nd (.nd (packN8 0 21 13 12 15 9 8 7) (packN8 26 29 28 27 10 23 5 0)) (.nd (packN8 1 25 3 2 11 24 4 6) (packN8 16 19 18 17 14 22 20 0))), v1Inv := (.nd (.nd (packN8 0 3 12 21 13 15 24 10) (packN8 25 11 6 2 29 23 7 0)) (.nd (packN8 1 27 20 17 14 16 8 18) (packN8 9 19 5 26 28 22 4 0))), s1 := (.nd (.nd (packN8 1 15 4 23 5 21 2 18) (packN8 27 8 14 16 0 12 13 0)) (.nd (packN8 26 7 24 29 20 25 3 19) (packN8 28 9 10 17 6 22 11 0))), v2 := (.nd (.nd (packN8 0 14 11 22 13 23 8 15) (packN8 16 28 6 1 18 20 3 0)) (.nd (packN8 10 24 21 7 19 29 9 25) (packN8 17 27 2 5 12 26 4 0))), v2Inv := (.nd (.nd (packN8 0 2 12 17 15 22 7 18) (packN8 11 6 1 23 10 24 16 0)) (.nd (packN8 26 3 13 29 27 9 4 21) (packN8 14 5 8 19 25 20 28 0))), s2 := (.nd (.nd (packN8 10 17 9 28 14 26 11 27) (packN8 8 12 16 22 2 7 24 0)) (.nd (packN8 5 13 3 0 15 6 19 20) (packN8 4 18 21 23 1 29 25 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false)) (.nd (.nd (.lf true) (packB2 true false)) (packB4 true false true false))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_15_5_o : TransverseLayerDecomp 3 10 (by decide) (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_15 sfTw_15_5 sfItw_15_5 sfC_15_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_15_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 sfTw_15_5 (by decide))) := extend_tree_nz (by decide) sfHor_15 sfTw_15_5 sfTr_15_5_e sfTr_15_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_15_all (t : Fin 10) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 10) (layeredAdj m 10 (by decide) (horAdjT 10 sfHor_15) (twistFnT 10 (sfTwOf_15 t) (by decide))) := by
  have ht : ∀ x : Fin 10, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_15_0 m (by simpa using hm)
  · exact sfExt_15_1 m (by simpa using hm)
  · exact sfExt_15_2 m (by simpa using hm)
  · exact sfExt_15_3 m (by simpa using hm)
  · exact sfExt_15_4 m (by simpa using hm)
  · exact sfExt_15_5 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_15 sfTw_15_4 sfTw_15_6 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_15_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_15 sfTw_15_3 sfTw_15_7 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_15_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_15 sfTw_15_2 sfTw_15_8 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_15_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_15 sfTw_15_1 sfTw_15_9 (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) (.nd (packN8 0 2 6 0 8 0 4 0) (packN8 9 1 5 0 7 0 3 0)) rfl rfl rfl rfl (sfExt_15_1 m (by simpa using hm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_24 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))) (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_1 : BTree Nat := (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_2 : BTree Nat := (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_3 : BTree Nat := (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_4 : BTree Nat := (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_5 : BTree Nat := (.nd (packN8 5 1 9 0 7 3 11 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_7 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_8 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_9 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_10 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_24_11 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_24 (t : Fin 12) : BTree Nat :=
  match t.val with
  | 0 => sfTw_24_0
  | 1 => sfTw_24_1
  | 2 => sfTw_24_2
  | 3 => sfTw_24_3
  | 4 => sfTw_24_4
  | 5 => sfTw_24_5
  | 6 => sfTw_24_6
  | 7 => sfTw_24_7
  | 8 => sfTw_24_8
  | 9 => sfTw_24_9
  | 10 => sfTw_24_10
  | _ => sfTw_24_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_24_0 : BTree Nat := (.nd (packN8 0 8 4 0 2 10 6 0) (packN8 1 9 5 0 3 11 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 15 27 0 41 28 7 0) (packN8 22 16 33 0 11 46 4 0)) (.nd (packN8 13 18 25 0 9 39 2 0) (packN8 30 24 44 0 35 37 20 0))) (.nd (.nd (packN8 1 14 26 0 5 40 6 0) (packN8 34 12 45 0 23 38 8 0)) (.nd (packN8 21 17 29 0 10 47 3 0) (packN8 42 32 43 0 31 36 19 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 39 36 0 29 41 38 0) (packN8 28 47 30 0 37 22 40 0)) (.nd (packN8 26 5 34 0 11 7 17 0) (packN8 25 45 4 0 33 44 6 0))) (.nd (.nd (packN8 1 20 35 0 10 8 18 0) (packN8 9 46 3 0 2 21 19 0)) (.nd (packN8 27 14 31 0 12 23 16 0) (packN8 24 42 13 0 32 43 15 0)))), s0 := (.nd (.nd (.nd (packN8 1 28 12 0 20 39 32 0) (packN8 8 0 19 0 24 43 40 0)) (.nd (packN8 3 30 17 0 11 41 25 0) (packN8 2 37 34 0 18 38 42 0))) (.nd (.nd (packN8 13 45 16 0 10 5 29 0) (packN8 9 36 22 0 21 44 33 0)) (.nd (packN8 4 31 15 0 23 7 26 0) (packN8 6 47 35 0 14 46 27 0)))), v1 := (.nd (.nd (.nd (packN8 0 11 24 0 20 18 10 0) (packN8 41 42 23 0 44 37 32 0)) (.nd (packN8 9 39 27 0 4 5 34 0) (packN8 17 26 14 0 47 13 19 0))) (.nd (.nd (packN8 8 3 28 0 16 6 46 0) (packN8 29 38 22 0 36 25 31 0)) (.nd (packN8 45 43 15 0 40 1 33 0) (packN8 21 30 2 0 35 12 7 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 28 9 0 1 11 16 0) (packN8 10 13 8 0 47 12 17 0)) (.nd (packN8 23 26 40 0 24 36 38 0) (packN8 41 37 21 0 22 25 39 0))) (.nd (.nd (packN8 43 27 6 0 2 4 45 0) (packN8 42 44 7 0 46 3 5 0)) (.nd (packN8 33 15 30 0 32 35 18 0) (packN8 31 34 20 0 19 14 29 0)))), s1 := (.nd (.nd (.nd (packN8 8 31 4 0 9 44 28 0) (packN8 40 47 16 0 0 36 27 0)) (.nd (packN8 10 33 6 0 46 38 30 0) (packN8 5 26 14 0 2 34 18 0))) (.nd (.nd (packN8 37 32 21 0 45 29 13 0) (packN8 1 25 20 0 12 41 17 0)) (.nd (packN8 39 24 7 0 3 42 15 0) (packN8 11 43 22 0 23 35 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 12 33 0 35 16 46 0) (packN8 13 8 40 0 2 31 22 0)) (.nd (packN8 5 32 24 0 39 29 6 0) (packN8 26 3 37 0 9 47 19 0))) (.nd (.nd (packN8 4 20 25 0 27 28 42 0) (packN8 14 7 41 0 1 43 18 0)) (.nd (packN8 17 44 36 0 38 30 10 0) (packN8 34 15 45 0 21 11 23 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 34 40 0 36 20 18 0) (packN8 1 19 33 0 32 35 41 0)) (.nd (packN8 12 7 29 0 27 25 6 0) (packN8 26 11 28 0 5 24 43 0))) (.nd (.nd (packN8 13 16 3 0 14 21 17 0) (packN8 2 22 15 0 4 23 42 0)) (.nd (packN8 38 8 30 0 47 45 9 0) (packN8 37 10 31 0 39 46 44 0)))), s2 := (.nd (.nd (.nd (packN8 4 44 28 0 7 41 36 0) (packN8 5 40 32 0 20 8 29 0)) (.nd (packN8 1 35 19 0 22 6 34 0) (packN8 10 2 18 0 26 42 31 0))) (.nd (.nd (packN8 9 25 13 0 21 37 24 0) (packN8 17 45 33 0 14 46 30 0)) (.nd (packN8 15 27 23 0 0 47 39 0) (packN8 3 38 12 0 16 11 43 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_0_e : TransverseLayerDecomp 4 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_0 sfItw_24_0 sfC_24_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 20 14 0 23 0 29 0) (packN8 21 0 15 0 11 0 32 0)) (.nd (packN8 5 28 2 0 34 0 25 0) (packN8 13 0 31 0 6 0 7 0))) (.nd (.nd (packN8 1 16 26 0 22 0 33 0) (packN8 17 0 27 0 10 0 8 0)) (.nd (packN8 9 4 3 0 35 0 24 0) (packN8 12 0 30 0 18 0 19 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 28 33 0 29 0 27 0) (packN8 35 0 32 0 7 0 34 0)) (.nd (packN8 18 10 15 0 13 0 17 0) (packN8 14 0 9 0 16 0 23 0))) (.nd (.nd (packN8 1 25 5 0 3 0 26 0) (packN8 2 0 4 0 6 0 24 0)) (.nd (packN8 19 11 31 0 12 0 21 0) (packN8 30 0 8 0 20 0 22 0)))), s0 := (.nd (.nd (.nd (packN8 1 8 28 0 7 0 32 0) (.nd (.nd (.lf 0) (packN2 16 0)) (packN4 23 0 4 0))) (.nd (packN8 3 35 14 0 6 0 2 0) (packN8 18 0 34 0 26 0 29 0))) (.nd (.nd (packN8 5 25 13 0 21 0 24 0) (packN8 9 0 17 0 12 0 33 0)) (.nd (packN8 15 11 20 0 10 0 31 0) (packN8 19 0 22 0 27 0 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 18 26 0 31 0 9 0) (packN8 29 0 20 0 11 0 14 0)) (.nd (packN8 4 16 33 0 15 0 25 0) (packN8 24 0 22 0 3 0 6 0))) (.nd (.nd (packN8 8 17 34 0 19 0 1 0) (packN8 28 0 21 0 7 0 2 0)) (.nd (packN8 5 12 32 0 23 0 13 0) (packN8 35 0 10 0 27 0 30 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 19 34 0 1 0 6 0) (packN8 2 0 20 0 35 0 5 0)) (.nd (packN8 29 17 32 0 23 0 16 0) (packN8 30 0 22 0 28 0 31 0))) (.nd (.nd (packN8 25 18 33 0 24 0 26 0) (packN8 3 0 21 0 27 0 4 0)) (.nd (packN8 14 7 9 0 12 0 15 0) (packN8 13 0 11 0 10 0 8 0)))), s1 := (.nd (.nd (.nd (packN8 8 20 12 0 4 0 35 0) (.nd (packN4 5 0 21 0) (.nd (.lf 0) (packN2 24 0)))) (.nd (packN8 6 33 17 0 9 0 34 0) (packN8 30 0 10 0 2 0 18 0))) (.nd (.nd (packN8 25 32 16 0 1 0 13 0) (packN8 29 0 22 0 14 0 28 0)) (.nd (packN8 27 31 15 0 7 0 26 0) (packN8 3 0 11 0 23 0 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 8 7 0 18 0 34 0) (packN8 16 0 29 0 27 0 13 0)) (.nd (packN8 3 12 5 0 23 0 2 0) (packN8 14 0 26 0 32 0 33 0))) (.nd (.nd (packN8 11 20 6 0 19 0 10 0) (packN8 15 0 25 0 28 0 21 0)) (.nd (packN8 4 24 17 0 35 0 1 0) (packN8 22 0 30 0 31 0 9 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 14 4 0 32 0 35 0) (packN8 3 0 33 0 34 0 13 0)) (.nd (packN8 26 24 8 0 25 0 22 0) (packN8 17 0 7 0 6 0 23 0))) (.nd (.nd (packN8 27 30 19 0 31 0 21 0) (packN8 18 0 29 0 28 0 20 0)) (.nd (packN8 2 11 9 0 1 0 12 0) (packN8 16 0 10 0 5 0 15 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 11 31 15 0) (.nd (packN2 20 0) (.lf 0))) (packN8 16 0 12 0 24 0 32 0)) (.nd (packN8 1 10 19 0 2 0 30 0) (packN8 5 0 18 0 22 0 34 0))) (.nd (.nd (packN8 13 9 29 0 8 0 26 0) (packN8 17 0 33 0 21 0 25 0)) (.nd (packN8 4 27 23 0 3 0 28 0) (packN8 6 0 35 0 14 0 7 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_0_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_0 sfItw_24_0 sfC_24_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_24_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_0 (by decide))) := extend_tree_zero (by decide) sfHor_24 sfTw_24_0 sfTr_24_0_e sfTr_24_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_24_1 : BTree Nat := (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 14 0 8 5 15 0) (packN8 9 16 3 0 7 10 22 0)) (.nd (packN8 1 12 2 0 19 6 23 0) (packN8 20 17 4 0 18 11 21 0))), v0Inv := (.nd (.nd (packN8 0 18 4 0 11 3 17 0) (packN8 9 7 22 0 21 14 8 0)) (.nd (packN8 1 19 2 0 20 15 16 0) (packN8 10 5 23 0 6 13 12 0))), s0 := (.nd (.nd (packN8 1 17 19 0 15 8 16 0) (packN8 3 14 11 0 10 21 2 0)) (.nd (packN8 9 5 20 0 6 13 12 0) (.nd (.nd (packN2 4 7) (.lf 0)) (packN4 18 22 23 0)))), v1 := (.nd (.nd (packN8 0 15 6 0 12 10 18 0) (packN8 5 14 13 0 11 9 20 0)) (.nd (packN8 4 3 2 0 23 21 19 0) (packN8 1 22 17 0 7 8 16 0))), v1Inv := (.nd (.nd (packN8 0 15 23 0 1 14 4 0) (packN8 9 12 20 0 8 19 18 0)) (.nd (packN8 3 11 22 0 2 21 10 0) (packN8 17 13 6 0 7 5 16 0))), s1 := (.nd (.nd (.nd (.nd (packN2 4 15) (.lf 0)) (packN4 5 16 23 0)) (packN8 13 19 21 0 2 10 22 0)) (.nd (packN8 12 18 8 0 1 9 17 0) (packN8 14 20 7 0 6 11 3 0))), v2 := (.nd (.nd (packN8 0 10 11 0 17 14 4 0) (packN8 20 1 7 0 18 19 5 0)) (.nd (packN8 12 2 3 0 6 15 16 0) (packN8 21 13 8 0 22 23 9 0))), v2Inv := (.nd (.nd (packN8 0 13 11 0 12 2 1 0) (packN8 17 6 16 0 5 7 20 0)) (.nd (packN8 18 4 15 0 14 3 19 0) (packN8 9 22 8 0 10 23 21 0))), s2 := (.nd (.nd (packN8 12 5 4 0 16 21 20 0) (packN8 1 22 2 0 18 11 15 0)) (.nd (packN8 13 6 10 0 9 17 14 0) (packN8 7 23 3 0 8 0 19 0))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_1_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_1 sfItw_24_1 sfC_24_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 34 4 0 6 0 13 0) (packN8 14 0 33 0 30 0 24 0)) (.nd (packN8 3 23 9 0 8 0 2 0) (packN8 19 0 20 0 17 0 27 0))) (.nd (.nd (packN8 11 22 5 0 7 0 1 0) (packN8 15 0 32 0 29 0 28 0)) (.nd (packN8 26 12 10 0 31 0 25 0) (packN8 18 0 21 0 16 0 35 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 21 15 0 10 0 28 0) (packN8 16 0 22 0 35 0 29 0)) (.nd (packN8 26 32 7 0 19 0 3 0) (packN8 8 0 33 0 4 0 12 0))) (.nd (.nd (packN8 25 20 14 0 18 0 27 0) (packN8 17 0 23 0 24 0 13 0)) (.nd (packN8 2 31 6 0 1 0 30 0) (packN8 9 0 34 0 5 0 11 0)))), s0 := (.nd (.nd (.nd (packN8 11 20 4 0 31 0 28 0) (.nd (packN4 5 0 21 0) (.nd (.lf 0) (packN2 27 0)))) (.nd (packN8 25 22 6 0 33 0 14 0) (packN8 7 0 23 0 15 0 29 0))) (.nd (.nd (packN8 2 32 16 0 10 0 24 0) (packN8 9 0 13 0 1 0 17 0)) (.nd (packN8 26 34 18 0 3 0 35 0) (packN8 8 0 12 0 19 0 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 28 2 0 17 0 15 0) (packN8 21 0 23 0 1 0 34 0)) (.nd (packN8 8 31 7 0 12 0 26 0) (packN8 14 0 20 0 6 0 25 0))) (.nd (.nd (packN8 4 32 3 0 13 0 27 0) (packN8 22 0 19 0 5 0 33 0)) (.nd (packN8 9 35 11 0 24 0 30 0) (packN8 18 0 16 0 10 0 29 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 33 23 0 2 0 11 0) (packN8 1 0 22 0 10 0 32 0)) (.nd (packN8 16 28 7 0 15 0 26 0) (packN8 14 0 5 0 6 0 27 0))) (.nd (.nd (packN8 12 29 8 0 3 0 30 0) (packN8 13 0 4 0 9 0 31 0)) (.nd (packN8 17 35 21 0 19 0 25 0) (packN8 18 0 20 0 24 0 34 0)))), s1 := (.nd (.nd (.nd (packN8 4 31 15 0 9 0 1 0) (packN8 8 0 16 0 24 0 32 0)) (.nd (packN8 3 33 17 0 2 0 30 0) (packN8 10 0 14 0 18 0 34 0))) (.nd (.nd (packN8 5 25 13 0 21 0 29 0) (packN8 6 0 22 0 12 0 28 0)) (.nd (packN8 7 0 20 0 23 0 26 0) (packN8 11 0 19 0 27 0 35 0)))), v2 := (.nd (.nd (.nd (packN8 0 16 22 0 3 0 2 0) (packN8 24 0 26 0 19 0 21 0)) (.nd (packN8 9 20 11 0 27 0 29 0) (packN8 23 0 13 0 30 0 5 0))) (.nd (.nd (packN8 1 12 10 0 4 0 6 0) (packN8 35 0 25 0 7 0 17 0)) (.nd (packN8 32 8 34 0 31 0 33 0) (packN8 15 0 14 0 18 0 28 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 3 32 0 35 0 4 0) (packN8 9 0 34 0 33 0 31 0)) (.nd (packN8 24 19 15 0 17 0 20 0) (packN8 25 0 16 0 23 0 14 0))) (.nd (.nd (packN8 1 27 29 0 2 0 21 0) (packN8 30 0 28 0 22 0 26 0)) (.nd (packN8 8 5 12 0 18 0 10 0) (packN8 13 0 6 0 7 0 11 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 1 24 12 0) (.nd (.lf 0) (packN2 35 0))) (packN8 27 0 8 0 20 0 16 0)) (.nd (packN8 6 26 22 0 11 0 25 0) (packN8 29 0 10 0 2 0 18 0))) (.nd (.nd (packN8 9 21 5 0 32 0 13 0) (packN8 28 0 17 0 14 0 33 0)) (.nd (packN8 4 23 7 0 34 0 31 0) (packN8 30 0 15 0 3 0 19 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_1_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_1 sfItw_24_1 sfC_24_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_24_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_1 (by decide))) := extend_tree_nz (by decide) sfHor_24 sfTw_24_1 sfTr_24_1_e sfTr_24_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_24_2 : BTree Nat := (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 11 0 20 19 3 0) (packN8 9 16 1 0 6 14 5 0)) (.nd (packN8 8 12 23 0 10 18 4 0) (packN8 21 15 2 0 7 22 17 0))), v0Inv := (.nd (.nd (packN8 0 18 1 0 13 4 17 0) (packN8 11 21 5 0 6 23 22 0)) (.nd (packN8 10 15 2 0 14 3 16 0) (packN8 12 20 8 0 7 9 19 0))), s0 := (.nd (.nd (packN8 8 15 9 0 5 10 16 0) (packN8 3 14 6 0 7 0 22 0)) (.nd (packN8 2 13 21 0 17 20 12 0) (packN8 4 18 23 0 11 1 19 0))), v1 := (.nd (.nd (packN8 0 6 19 0 11 13 8 0) (packN8 9 15 16 0 22 2 17 0)) (.nd (packN8 1 5 20 0 21 14 7 0) (packN8 10 3 4 0 23 12 18 0))), v1Inv := (.nd (.nd (packN8 0 10 12 0 11 9 23 0) (packN8 22 15 3 0 16 6 21 0)) (.nd (packN8 1 14 2 0 17 5 20 0) (packN8 19 8 4 0 13 7 18 0))), s1 := (.nd (.nd (.nd (packN4 1 4 7 0) (.nd (packN2 8 16) (.lf 0))) (packN8 12 6 11 0 5 23 2 0)) (.nd (packN8 9 18 10 0 15 22 14 0) (packN8 13 20 21 0 17 19 3 0))), v2 := (.nd (.nd (packN8 0 13 18 0 23 19 6 0) (packN8 14 5 10 0 20 3 17 0)) (.nd (packN8 4 1 22 0 12 7 16 0) (packN8 15 9 2 0 8 11 21 0))), v2Inv := (.nd (.nd (packN8 0 13 7 0 1 6 5 0) (packN8 11 8 10 0 12 9 2 0)) (.nd (packN8 17 14 19 0 18 15 16 0) (packN8 22 20 23 0 21 4 3 0))), s2 := (.nd (.nd (packN8 4 17 18 0 14 8 20 0) (packN8 6 22 2 0 16 10 15 0)) (.nd (packN8 5 21 19 0 9 13 1 0) (.nd (.nd (packN2 11 7) (.lf 0)) (packN4 3 12 23 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_2_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_2 sfItw_24_2 sfC_24_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 24 27 0 31 0 25 0) (packN8 8 0 17 0 10 0 21 0)) (.nd (packN8 5 20 14 0 23 0 34 0) (packN8 29 0 15 0 6 0 1 0))) (.nd (.nd (packN8 4 32 26 0 19 0 33 0) (packN8 7 0 16 0 2 0 13 0)) (.nd (packN8 9 12 18 0 11 0 22 0) (packN8 30 0 3 0 28 0 35 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 33 21 0 4 0 32 0) (packN8 1 0 34 0 35 0 15 0)) (.nd (packN8 13 26 19 0 12 0 17 0) (packN8 14 0 27 0 18 0 7 0))) (.nd (.nd (packN8 30 25 20 0 3 0 24 0) (packN8 2 0 28 0 29 0 6 0)) (.nd (packN8 23 31 9 0 11 0 16 0) (packN8 5 0 10 0 22 0 8 0)))), s0 := (.nd (.nd (.nd (packN8 4 20 15 0 7 0 32 0) (.nd (packN4 5 0 12 0) (.nd (.lf 0) (packN2 27 0)))) (.nd (packN8 6 22 17 0 2 0 14 0) (packN8 28 0 21 0 18 0 31 0))) (.nd (.nd (packN8 35 34 16 0 8 0 33 0) (packN8 9 0 13 0 1 0 30 0)) (.nd (packN8 25 24 23 0 10 0 26 0) (packN8 29 0 11 0 3 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 35 33 0 5 0 26 0) (packN8 22 0 2 0 20 0 24 0)) (.nd (packN8 9 30 7 0 18 0 16 0) (packN8 15 0 13 0 17 0 32 0))) (.nd (.nd (packN8 1 34 11 0 6 0 4 0) (packN8 23 0 14 0 21 0 28 0)) (.nd (packN8 10 8 3 0 19 0 12 0) (packN8 27 0 25 0 29 0 31 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 30 26 0 35 0 28 0) (packN8 25 0 12 0 27 0 29 0)) (.nd (packN8 20 33 10 0 3 0 24 0) (packN8 9 0 4 0 21 0 34 0))) (.nd (.nd (packN8 1 16 14 0 2 0 23 0) (packN8 8 0 13 0 22 0 15 0)) (.nd (packN8 19 32 11 0 17 0 7 0) (packN8 18 0 5 0 6 0 31 0)))), s1 := (.nd (.nd (.nd (.nd (packN4 1 31 12 0) (.nd (.lf 0) (packN2 28 0))) (packN8 16 0 21 0 24 0 32 0)) (.nd (packN8 14 30 19 0 22 0 4 0) (packN8 18 0 23 0 13 0 8 0))) (.nd (.nd (packN8 9 11 29 0 10 0 26 0) (packN8 6 0 17 0 25 0 33 0)) (.nd (packN8 2 34 20 0 7 0 5 0) (packN8 3 0 15 0 27 0 35 0)))), v2 := (.nd (.nd (.nd (packN8 0 18 12 0 29 0 32 0) (packN8 8 0 31 0 1 0 19 0)) (.nd (packN8 3 26 35 0 24 0 6 0) (packN8 16 0 21 0 17 0 14 0))) (.nd (.nd (packN8 11 30 23 0 25 0 10 0) (packN8 20 0 9 0 5 0 15 0)) (.nd (packN8 4 34 27 0 2 0 7 0) (packN8 28 0 33 0 13 0 22 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 24 6 0 4 0 10 0) (packN8 3 0 5 0 16 0 7 0)) (.nd (packN8 11 35 32 0 25 0 34 0) (packN8 26 0 31 0 30 0 33 0))) (.nd (.nd (packN8 12 23 14 0 21 0 9 0) (packN8 13 0 22 0 15 0 8 0)) (.nd (packN8 2 18 28 0 1 0 19 0) (packN8 27 0 17 0 29 0 20 0)))), s2 := (.nd (.nd (.nd (packN8 11 10 28 0 20 0 2 0) (packN8 8 0 16 0 23 0 29 0)) (.nd (packN8 1 0 30 0 6 0 34 0) (packN8 7 0 18 0 22 0 26 0))) (.nd (.nd (packN8 5 32 13 0 21 0 24 0) (packN8 17 0 33 0 12 0 25 0)) (.nd (packN8 4 27 15 0 3 0 31 0) (packN8 19 0 35 0 14 0 9 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_2_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_2 sfItw_24_2 sfC_24_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_24_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_2 (by decide))) := extend_tree_nz (by decide) sfHor_24 sfTw_24_2 sfTr_24_2_e sfTr_24_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_24_3 : BTree Nat := (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_3_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 10 20 0 14 19 16 0) (packN8 9 15 13 0 3 8 18 0)) (.nd (packN8 1 6 21 0 2 7 17 0) (packN8 5 23 12 0 11 4 22 0))), v0Inv := (.nd (.nd (packN8 0 12 22 0 23 8 11 0) (packN8 5 14 16 0 17 15 4 0)) (.nd (packN8 1 13 2 0 3 9 10 0) (packN8 6 20 7 0 21 19 18 0))), s0 := (.nd (.nd (packN8 1 17 4 0 0 21 16 0) (packN8 3 22 6 0 15 10 2 0)) (.nd (packN8 9 18 5 0 14 13 12 0) (packN8 11 7 20 0 8 19 23 0))), v1 := (.nd (.nd (packN8 0 20 14 0 3 2 4 0) (packN8 23 7 1 0 19 9 17 0)) (.nd (packN8 11 16 22 0 15 10 5 0) (packN8 12 6 13 0 18 21 8 0))), v1Inv := (.nd (.nd (packN8 0 17 15 0 12 16 3 0) (packN8 20 7 21 0 19 9 8 0)) (.nd (packN8 10 14 22 0 13 23 11 0) (packN8 4 6 1 0 18 2 5 0))), s1 := (.nd (.nd (packN8 11 7 20 0 5 16 3 0) (packN8 10 14 9 0 2 1 22 0)) (.nd (packN8 13 8 21 0 17 0 4 0) (packN8 15 18 23 0 6 12 19 0))), v2 := (.nd (.nd (packN8 0 4 23 0 6 10 13 0) (packN8 9 7 21 0 1 20 15 0)) (.nd (packN8 8 3 22 0 5 19 14 0) (packN8 18 11 17 0 2 12 16 0))), v2Inv := (.nd (.nd (packN8 0 15 1 0 16 22 23 0) (packN8 7 3 20 0 4 9 13 0)) (.nd (packN8 6 11 2 0 5 10 12 0) (packN8 17 21 19 0 18 8 14 0))), s2 := (.nd (.nd (.nd (packN4 8 4 9 0) (.nd (packN2 3 12) (.lf 0))) (packN8 23 6 19 0 5 21 15 0)) (.nd (packN8 2 13 18 0 1 17 14 0) (packN8 7 20 10 0 11 22 16 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_3_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_3 sfItw_24_3 sfC_24_3_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_3_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 18 3 0 11 0 14 0) (packN8 4 0 10 0 28 0 9 0)) (.nd (packN8 24 29 19 0 15 0 34 0) (packN8 20 0 21 0 35 0 5 0))) (.nd (.nd (packN8 12 17 7 0 23 0 26 0) (packN8 8 0 22 0 27 0 1 0)) (.nd (packN8 25 33 31 0 16 0 30 0) (packN8 32 0 13 0 2 0 6 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 7 11 0 5 0 2 0) (packN8 4 0 6 0 1 0 12 0)) (.nd (packN8 15 26 32 0 20 0 25 0) (packN8 31 0 21 0 24 0 27 0))) (.nd (.nd (packN8 29 35 33 0 28 0 3 0) (packN8 30 0 22 0 23 0 34 0)) (.nd (packN8 16 14 18 0 8 0 13 0) (packN8 17 0 9 0 10 0 19 0)))), s0 := (.nd (.nd (.nd (packN8 12 11 28 0 20 0 25 0) (packN8 8 0 32 0 24 0 27 0)) (.nd (packN8 3 30 17 0 22 0 34 0) (packN8 18 0 21 0 26 0 9 0))) (.nd (.nd (packN8 5 0 29 0 1 0 4 0) (packN8 6 0 13 0 14 0 33 0)) (.nd (packN8 7 2 31 0 23 0 35 0) (packN8 19 0 15 0 16 0 10 0)))), v1 := (.nd (.nd (.nd (packN8 0 27 8 0 23 0 7 0) (packN8 30 0 1 0 16 0 34 0)) (.nd (packN8 5 3 25 0 20 0 24 0) (packN8 14 0 10 0 21 0 32 0))) (.nd (.nd (packN8 4 15 29 0 19 0 28 0) (packN8 18 0 2 0 17 0 33 0)) (.nd (packN8 26 11 13 0 12 0 35 0) (packN8 22 0 6 0 9 0 31 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 30 12 0 16 0 26 0) (packN8 1 0 10 0 11 0 25 0)) (.nd (packN8 21 28 5 0 22 0 3 0) (packN8 23 0 7 0 6 0 4 0))) (.nd (.nd (packN8 20 29 13 0 15 0 18 0) (packN8 2 0 14 0 19 0 17 0)) (.nd (packN8 34 27 9 0 35 0 32 0) (packN8 24 0 8 0 33 0 31 0)))), s1 := (.nd (.nd (.nd (packN8 4 31 17 0 29 0 35 0) (packN8 5 0 12 0 16 0 24 0)) (.nd (packN8 10 33 14 0 6 0 30 0) (packN8 7 0 23 0 22 0 18 0))) (.nd (.nd (packN8 2 32 21 0 8 0 13 0) (packN8 26 0 9 0 1 0 25 0)) (.nd (.nd (packN4 11 34 20 0) (.nd (.lf 0) (packN2 15 0))) (packN8 28 0 19 0 3 0 27 0)))), v2 := (.nd (.nd (.nd (packN8 0 10 16 0 2 0 31 0) (packN8 18 0 32 0 25 0 13 0)) (.nd (packN8 34 7 3 0 27 0 23 0) (packN8 15 0 29 0 21 0 5 0))) (.nd (.nd (packN8 1 11 4 0 6 0 35 0) (packN8 19 0 28 0 33 0 17 0)) (.nd (packN8 22 8 24 0 26 0 12 0) (packN8 14 0 30 0 20 0 9 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 20 16 0 35 0 19 0) (packN8 17 0 15 0 27 0 21 0)) (.nd (packN8 8 2 4 0 32 0 11 0) (packN8 9 0 3 0 7 0 23 0))) (.nd (.nd (packN8 1 13 29 0 31 0 12 0) (packN8 30 0 14 0 28 0 22 0)) (.nd (packN8 18 25 5 0 33 0 10 0) (packN8 34 0 26 0 6 0 24 0)))), s2 := (.nd (.nd (.nd (.nd (packN4 1 28 4 0) (.nd (.lf 0) (packN2 32 0))) (packN8 3 0 16 0 13 0 29 0)) (.nd (packN8 6 22 19 0 11 0 25 0) (packN8 27 0 18 0 2 0 31 0))) (.nd (.nd (packN8 34 21 5 0 10 0 33 0) (packN8 9 0 20 0 17 0 30 0)) (.nd (packN8 24 23 15 0 7 0 26 0) (packN8 8 0 12 0 14 0 35 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_3_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_3 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_3 sfItw_24_3 sfC_24_3_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_24_3 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_3 (by decide))) := extend_tree_nz (by decide) sfHor_24 sfTw_24_3 sfTr_24_3_e sfTr_24_3_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_24_4 : BTree Nat := (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_4_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 7 10 0 1 4 21 0) (packN8 3 23 18 0 17 8 14 0)) (.nd (packN8 11 19 6 0 5 16 13 0) (packN8 2 12 22 0 9 20 15 0))), v0Inv := (.nd (.nd (packN8 0 21 22 0 20 23 19 0) (packN8 3 10 8 0 9 11 14 0)) (.nd (packN8 4 6 7 0 5 12 13 0) (packN8 2 17 1 0 16 18 15 0))), s0 := (.nd (.nd (packN8 11 8 20 0 16 0 4 0) (packN8 1 22 6 0 18 21 15 0)) (.nd (packN8 5 9 10 0 17 13 14 0) (packN8 2 23 3 0 19 12 7 0))), v1 := (.nd (.nd (packN8 0 9 18 0 14 16 23 0) (packN8 5 21 15 0 22 13 7 0)) (.nd (packN8 4 1 19 0 2 17 11 0) (packN8 6 20 3 0 10 12 8 0))), v1Inv := (.nd (.nd (packN8 0 20 15 0 1 19 23 0) (packN8 5 8 7 0 3 6 4 0)) (.nd (packN8 17 21 16 0 2 18 22 0) (packN8 11 9 13 0 14 12 10 0))), s1 := (.nd (.nd (.nd (packN4 4 17 9 0) (.nd (packN2 5 16) (.lf 0))) (packN8 22 19 18 0 14 10 2 0)) (.nd (packN8 21 13 1 0 6 20 12 0) (packN8 23 15 7 0 8 11 3 0))), v2 := (.nd (.nd (packN8 0 11 14 0 9 7 16 0) (packN8 13 2 23 0 17 4 20 0)) (.nd (packN8 1 10 22 0 21 3 12 0) (packN8 5 6 15 0 18 8 19 0))), v2Inv := (.nd (.nd (packN8 0 12 23 0 22 14 13 0) (packN8 18 7 17 0 19 9 8 0)) (.nd (packN8 1 6 4 0 3 5 2 0) (packN8 21 15 16 0 20 10 11 0))), s2 := (.nd (.nd (.nd (.nd (packN2 1 12) (.lf 0)) (packN4 8 19 20 0)) (packN8 6 14 2 0 7 23 22 0)) (.nd (packN8 13 18 21 0 9 17 5 0) (packN8 4 11 10 0 3 15 16 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_4_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_4 sfItw_24_4 sfC_24_4_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_4_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 18 32 0 15 0 6 0) (packN8 26 0 10 0 24 0 12 0)) (.nd (packN8 13 31 8 0 23 0 4 0) (packN8 7 0 34 0 29 0 21 0))) (.nd (.nd (packN8 1 30 28 0 19 0 5 0) (packN8 27 0 22 0 25 0 20 0)) (.nd (packN8 14 11 9 0 35 0 16 0) (packN8 3 0 2 0 33 0 17 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 16 27 0 18 0 12 0) (packN8 26 0 29 0 28 0 17 0)) (.nd (packN8 23 22 32 0 20 0 4 0) (packN8 24 0 21 0 3 0 33 0))) (.nd (.nd (packN8 1 15 31 0 19 0 13 0) (packN8 25 0 30 0 2 0 14 0)) (.nd (packN8 7 11 9 0 35 0 5 0) (packN8 6 0 10 0 8 0 34 0)))), s0 := (.nd (.nd (.nd (packN8 1 28 12 0 9 0 25 0) (packN8 16 0 21 0 20 0 8 0)) (.nd (packN8 6 2 30 0 22 0 27 0) (packN8 5 0 34 0 26 0 31 0))) (.nd (.nd (packN8 13 32 18 0 10 0 29 0) (packN8 4 0 17 0 14 0 33 0)) (.nd (.nd (packN4 15 24 23 0) (.nd (.lf 0) (packN2 7 0))) (packN8 3 0 35 0 19 0 11 0)))), v1 := (.nd (.nd (.nd (packN8 0 20 9 0 17 0 6 0) (packN8 31 0 21 0 11 0 29 0)) (.nd (packN8 3 7 25 0 12 0 34 0) (packN8 15 0 14 0 2 0 24 0))) (.nd (.nd (packN8 4 19 5 0 13 0 26 0) (packN8 27 0 22 0 10 0 28 0)) (.nd (packN8 35 8 33 0 23 0 30 0) (packN8 16 0 18 0 1 0 32 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 31 7 0 35 0 30 0) (packN8 1 0 32 0 10 0 29 0)) (.nd (packN8 14 26 23 0 13 0 25 0) (packN8 24 0 21 0 22 0 27 0))) (.nd (.nd (packN8 15 19 8 0 16 0 18 0) (packN8 17 0 20 0 9 0 28 0)) (.nd (packN8 2 3 33 0 12 0 5 0) (packN8 34 0 11 0 6 0 4 0)))), s1 := (.nd (.nd (.nd (.nd (packN4 4 20 17 0) (.nd (.lf 0) (packN2 32 0))) (packN8 3 0 19 0 23 0 24 0)) (.nd (packN8 1 30 6 0 2 0 34 0) (packN8 26 0 14 0 18 0 29 0))) (.nd (.nd (packN8 9 21 13 0 5 0 33 0) (packN8 25 0 22 0 12 0 28 0)) (.nd (packN8 35 31 7 0 10 0 15 0) (packN8 8 0 11 0 16 0 27 0)))), v2 := (.nd (.nd (.nd (packN8 0 18 9 0 27 0 7 0) (packN8 8 0 26 0 1 0 14 0)) (.nd (packN8 24 31 13 0 34 0 3 0) (packN8 16 0 10 0 17 0 23 0))) (.nd (.nd (packN8 12 19 21 0 35 0 11 0) (packN8 20 0 30 0 5 0 15 0)) (.nd (packN8 4 32 25 0 33 0 2 0) (packN8 28 0 6 0 29 0 22 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 35 6 0 4 0 2 0) (packN8 3 0 5 0 1 0 7 0)) (.nd (packN8 27 10 32 0 22 0 20 0) (packN8 23 0 31 0 28 0 21 0))) (.nd (.nd (packN8 12 11 14 0 16 0 19 0) (packN8 13 0 17 0 18 0 15 0)) (.nd (packN8 26 9 33 0 25 0 8 0) (packN8 24 0 30 0 29 0 34 0)))), s2 := (.nd (.nd (.nd (packN8 12 0 28 0 20 0 4 0) (packN8 8 0 16 0 24 0 27 0)) (.nd (packN8 14 33 19 0 6 0 30 0) (packN8 7 0 18 0 15 0 10 0))) (.nd (.nd (packN8 5 1 29 0 21 0 26 0) (packN8 17 0 13 0 25 0 9 0)) (.nd (packN8 2 34 31 0 3 0 35 0) (packN8 11 0 22 0 23 0 32 0)))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_4_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_4 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_4 sfItw_24_4 sfC_24_4_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_24_4 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_4 (by decide))) := extend_tree_nz (by decide) sfHor_24 sfTw_24_4 sfTr_24_4_e sfTr_24_4_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_24_5 : BTree Nat := (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 21 0 8 23 16 0) (packN8 3 10 14 0 1 18 5 0)) (.nd (packN8 4 6 2 0 20 19 12 0) (packN8 7 22 15 0 9 11 17 0))), v0Inv := (.nd (.nd (packN8 0 12 4 0 1 5 13 0) (packN8 9 22 18 0 17 19 10 0)) (.nd (packN8 6 15 7 0 14 8 16 0) (packN8 2 21 23 0 3 20 11 0))), s0 := (.nd (.nd (packN8 4 12 20 0 3 1 5 0) (packN8 14 11 22 0 10 23 15 0)) (.nd (packN8 9 13 21 0 17 2 6 0) (.nd (.nd (packN2 7 18) (.lf 0)) (packN4 8 19 16 0)))), v1 := (.nd (.nd (packN8 0 18 16 0 8 22 3 0) (packN8 5 7 23 0 19 13 10 0)) (.nd (packN8 1 6 4 0 15 21 2 0) (packN8 9 14 11 0 20 12 17 0))), v1Inv := (.nd (.nd (packN8 0 8 4 0 9 7 23 0) (packN8 13 16 14 0 17 20 19 0)) (.nd (packN8 1 15 3 0 2 21 22 0) (packN8 12 6 11 0 18 10 5 0))), s1 := (.nd (.nd (.nd (packN4 1 4 15 0) (.nd (packN2 23 16) (.lf 0))) (packN8 10 6 17 0 7 21 22 0)) (.nd (packN8 5 18 8 0 9 13 12 0) (packN8 2 20 3 0 14 11 19 0))), v2 := (.nd (.nd (packN8 0 21 14 0 6 10 15 0) (packN8 4 16 22 0 1 7 12 0)) (.nd (packN8 8 17 18 0 2 11 23 0) (packN8 5 9 3 0 13 19 20 0))), v2Inv := (.nd (.nd (packN8 0 18 1 0 2 15 14 0) (packN8 5 9 20 0 4 10 8 0)) (.nd (packN8 6 17 19 0 3 16 7 0) (packN8 11 23 21 0 22 13 12 0))), s2 := (.nd (.nd (packN8 8 9 4 0 5 21 20 0) (packN8 1 22 11 0 2 3 18 0)) (.nd (packN8 13 16 10 0 6 17 14 0) (packN8 15 0 7 0 19 12 23 0))), d0 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_5_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_5 sfItw_24_5 sfC_24_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_5_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 4 6 0 15 0 32 0) (packN8 19 0 13 0 10 0 28 0)) (.nd (packN8 27 23 33 0 34 0 21 0) (packN8 26 0 5 0 30 0 12 0))) (.nd (.nd (packN8 8 35 2 0 3 0 20 0) (packN8 7 0 17 0 29 0 24 0)) (.nd (packN8 31 11 25 0 22 0 9 0) (packN8 14 0 1 0 18 0 16 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 24 31 0 1 0 29 0) (packN8 32 0 25 0 30 0 28 0)) (.nd (packN8 17 10 15 0 12 0 6 0) (packN8 16 0 11 0 7 0 14 0))) (.nd (.nd (packN8 23 18 21 0 27 0 19 0) (packN8 22 0 26 0 20 0 13 0)) (.nd (packN8 9 33 4 0 35 0 2 0) (packN8 5 0 34 0 8 0 3 0)))), s0 := (.nd (.nd (.nd (packN8 8 20 4 0 27 0 12 0) (packN8 35 0 21 0 16 0 24 0)) (.nd (packN8 33 22 6 0 29 0 14 0) (packN8 2 0 10 0 15 0 18 0))) (.nd (.nd (packN8 32 25 5 0 28 0 13 0) (packN8 1 0 9 0 17 0 30 0)) (.nd (.nd (packN4 34 23 7 0) (.nd (.lf 0) (packN2 31 0))) (packN8 26 0 11 0 3 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 21 17 0 2 0 34 0) (packN8 6 0 35 0 23 0 8 0)) (.nd (packN8 9 32 28 0 18 0 11 0) (packN8 4 0 25 0 15 0 12 0))) (.nd (.nd (packN8 1 33 29 0 14 0 30 0) (packN8 5 0 24 0 19 0 20 0)) (.nd (packN8 10 31 27 0 22 0 7 0) (packN8 3 0 26 0 16 0 13 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 34 15 0 28 0 21 0) (packN8 6 0 29 0 30 0 18 0)) (.nd (packN8 8 24 10 0 3 0 23 0) (packN8 4 0 11 0 9 0 25 0))) (.nd (.nd (packN8 1 33 16 0 2 0 22 0) (packN8 5 0 32 0 31 0 17 0)) (.nd (packN8 7 20 13 0 26 0 19 0) (packN8 27 0 12 0 14 0 35 0)))), s1 := (.nd (.nd (.nd (packN8 1 31 17 0 20 0 25 0) (packN8 3 0 12 0 13 0 27 0)) (.nd (packN8 14 30 22 0 6 0 34 0) (packN8 5 0 23 0 18 0 11 0))) (.nd (.nd (packN8 9 32 29 0 10 0 26 0) (packN8 4 0 33 0 21 0 28 0)) (.nd (packN8 2 24 15 0 7 0 35 0) (.nd (packN4 8 0 19 0) (.nd (packN2 16 0) (.lf 0)))))), v2 := (.nd (.nd (.nd (packN8 0 27 13 0 16 0 25 0) (packN8 5 0 11 0 17 0 35 0)) (.nd (packN8 8 23 2 0 19 0 33 0) (packN8 32 0 7 0 22 0 30 0))) (.nd (.nd (packN8 4 15 1 0 20 0 29 0) (packN8 24 0 3 0 21 0 31 0)) (.nd (packN8 9 12 10 0 18 0 34 0) (packN8 28 0 6 0 14 0 26 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 6 8 0 2 0 5 0) (packN8 1 0 9 0 35 0 7 0)) (.nd (packN8 18 27 11 0 19 0 31 0) (packN8 23 0 14 0 15 0 30 0))) (.nd (.nd (packN8 17 26 12 0 3 0 24 0) (packN8 4 0 13 0 16 0 25 0)) (.nd (packN8 21 28 10 0 20 0 32 0) (packN8 22 0 34 0 33 0 29 0)))), s2 := (.nd (.nd (.nd (packN8 4 28 20 0 9 0 32 0) (.nd (packN4 8 0 19 0) (.nd (.lf 0) (packN2 16 0)))) (.nd (packN8 10 35 17 0 11 0 27 0) (packN8 25 0 14 0 13 0 26 0))) (.nd (.nd (packN8 2 34 21 0 5 0 29 0) (packN8 24 0 22 0 1 0 33 0)) (.nd (packN8 7 31 18 0 3 0 15 0) (packN8 6 0 12 0 23 0 30 0)))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_5_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_5 sfItw_24_5 sfC_24_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_24_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_5 (by decide))) := extend_tree_nz (by decide) sfHor_24 sfTw_24_5 sfTr_24_5_e sfTr_24_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_24_6 : BTree Nat := (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_6_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 22 11 0 13 20 14 0) (packN8 19 6 9 0 5 4 3 0)) (.nd (packN8 1 18 10 0 17 16 2 0) (packN8 7 12 15 0 23 8 21 0))), v0Inv := (.nd (.nd (packN8 0 21 23 0 22 20 19 0) (packN8 13 17 9 0 18 16 12 0)) (.nd (packN8 1 5 10 0 6 15 4 0) (packN8 14 2 8 0 3 7 11 0))), s0 := (.nd (.nd (.nd (.nd (packN2 1 4) (.lf 0)) (packN4 8 16 20 0)) (packN8 3 6 9 0 12 18 2 0)) (.nd (packN8 19 5 15 0 23 22 17 0) (packN8 21 7 10 0 13 11 14 0))), v1 := (.nd (.nd (packN8 0 20 9 0 10 12 15 0) (packN8 7 1 4 0 14 19 17 0)) (.nd (packN8 11 2 5 0 22 23 16 0) (packN8 6 13 3 0 8 18 21 0))), v1Inv := (.nd (.nd (packN8 0 13 7 0 10 16 20 0) (packN8 17 23 4 0 3 5 6 0)) (.nd (packN8 18 14 8 0 9 15 19 0) (packN8 11 22 1 0 2 21 12 0))), s1 := (.nd (.nd (packN8 11 17 9 0 3 2 23 0) (packN8 1 0 22 0 10 14 8 0)) (.nd (packN8 13 21 5 0 4 20 12 0) (packN8 15 18 7 0 6 19 16 0))), v2 := (.nd (.nd (packN8 0 9 7 0 15 2 18 0) (packN8 22 5 11 0 20 16 13 0)) (.nd (packN8 4 1 3 0 19 10 14 0) (packN8 23 6 17 0 8 12 21 0))), v2Inv := (.nd (.nd (packN8 0 22 7 0 1 6 23 0) (packN8 20 12 21 0 19 2 13 0)) (.nd (packN8 17 11 16 0 18 15 14 0) (packN8 9 5 10 0 8 3 4 0))), s2 := (.nd (.nd (.nd (packN4 4 12 7 0) (.nd (packN2 22 8) (.lf 0))) (packN8 10 14 16 0 2 23 13 0)) (.nd (packN8 5 18 1 0 6 9 21 0) (packN8 11 20 17 0 3 15 19 0))), d0 := (.lf false), d1 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_6_e : TransverseLayerDecomp 2 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_6 sfItw_24_6 sfC_24_6_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_24_6_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 34 18 0 25 0 1 0) (packN8 9 0 3 0 26 0 16 0)) (.nd (packN8 7 23 14 0 28 0 32 0) (packN8 6 0 21 0 31 0 5 0))) (.nd (.nd (packN8 11 35 22 0 29 0 2 0) (packN8 10 0 33 0 30 0 17 0)) (.nd (packN8 8 12 15 0 27 0 20 0) (packN8 24 0 13 0 19 0 4 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 26 28 0 3 0 7 0) (packN8 31 0 27 0 35 0 10 0)) (.nd (packN8 25 32 16 0 5 0 12 0) (packN8 6 0 17 0 18 0 13 0))) (.nd (.nd (packN8 24 21 29 0 4 0 8 0) (packN8 30 0 22 0 23 0 9 0)) (.nd (packN8 20 33 15 0 1 0 11 0) (packN8 2 0 34 0 19 0 14 0)))), s0 := (.nd (.nd (.nd (packN8 11 20 17 0 9 0 25 0) (.nd (packN4 34 0 16 0) (.nd (.lf 0) (packN2 27 0)))) (.nd (packN8 32 35 22 0 6 0 30 0) (packN8 24 0 14 0 15 0 31 0))) (.nd (.nd (packN8 2 21 5 0 10 0 29 0) (packN8 4 0 13 0 1 0 28 0)) (.nd (packN8 33 23 18 0 7 0 26 0) (packN8 8 0 12 0 3 0 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 28 19 0 30 0 29 0) (packN8 24 0 14 0 9 0 20 0)) (.nd (packN8 31 4 25 0 6 0 13 0) (packN8 33 0 3 0 15 0 22 0))) (.nd (.nd (packN8 1 16 7 0 18 0 17 0) (packN8 32 0 2 0 27 0 21 0)) (.nd (packN8 35 8 26 0 5 0 12 0) (packN8 34 0 11 0 23 0 10 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 5 33 0 35 0 4 0) (packN8 34 0 28 0 27 0 32 0)) (.nd (packN8 21 7 9 0 31 0 19 0) (packN8 10 0 30 0 20 0 8 0))) (.nd (.nd (packN8 1 6 25 0 12 0 18 0) (packN8 11 0 29 0 26 0 24 0)) (.nd (packN8 22 3 16 0 23 0 13 0) (packN8 17 0 15 0 14 0 2 0)))), s1 := (.nd (.nd (.nd (.nd (packN4 1 33 4 0) (.nd (.lf 0) (packN2 32 0))) (packN8 8 0 21 0 20 0 16 0)) (.nd (packN8 3 30 6 0 28 0 14 0) (packN8 5 0 10 0 2 0 18 0))) (.nd (.nd (packN8 31 34 13 0 27 0 26 0) (packN8 9 0 22 0 12 0 17 0)) (.nd (packN8 11 24 7 0 29 0 15 0) (packN8 25 0 19 0 23 0 35 0)))), v2 := (.nd (.nd (.nd (packN8 0 25 16 0 23 0 5 0) (packN8 6 0 32 0 8 0 17 0)) (.nd (packN8 3 29 24 0 34 0 9 0) (packN8 10 0 27 0 19 0 14 0))) (.nd (.nd (packN8 4 33 12 0 22 0 1 0) (packN8 2 0 31 0 20 0 18 0)) (.nd (packN8 7 30 28 0 26 0 21 0) (packN8 11 0 35 0 15 0 13 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 20 16 0 12 0 18 0) (packN8 1 0 13 0 17 0 19 0)) (.nd (packN8 5 10 29 0 6 0 11 0) (packN8 4 0 9 0 30 0 35 0))) (.nd (.nd (packN8 25 33 28 0 26 0 32 0) (packN8 24 0 27 0 31 0 34 0)) (.nd (packN8 2 23 14 0 7 0 22 0) (packN8 3 0 8 0 15 0 21 0)))), s2 := (.nd (.nd (.nd (packN8 4 31 12 0 20 0 28 0) (packN8 3 0 19 0 24 0 32 0)) (.nd (packN8 10 26 14 0 11 0 8 0) (.nd (packN4 2 0 34 0) (.nd (packN2 13 0) (.lf 0))))) (.nd (.nd (packN8 9 29 18 0 21 0 33 0) (packN8 1 0 17 0 25 0 30 0)) (.nd (packN8 7 5 15 0 23 0 35 0) (packN8 6 0 22 0 16 0 27 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.nd (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false))) (.nd (.nd (.lf true) (packB2 true false)) (.nd (.lf true) (packB2 true false)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_24_6_o : TransverseLayerDecomp 3 12 (by decide) (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_24 sfTw_24_6 sfItw_24_6 sfC_24_6_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_24_6 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 sfTw_24_6 (by decide))) := extend_tree_nz (by decide) sfHor_24 sfTw_24_6 sfTr_24_6_e sfTr_24_6_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_24_all (t : Fin 12) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 12) (layeredAdj m 12 (by decide) (horAdjT 12 sfHor_24) (twistFnT 12 (sfTwOf_24 t) (by decide))) := by
  have ht : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_24_0 m (by simpa using hm)
  · exact sfExt_24_1 m (by simpa using hm)
  · exact sfExt_24_2 m (by simpa using hm)
  · exact sfExt_24_3 m (by simpa using hm)
  · exact sfExt_24_4 m (by simpa using hm)
  · exact sfExt_24_5 m (by simpa using hm)
  · exact sfExt_24_6 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_24 sfTw_24_5 sfTw_24_7 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_24_5 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_24 sfTw_24_4 sfTw_24_8 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_24_4 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_24 sfTw_24_3 sfTw_24_9 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_24_3 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_24 sfTw_24_2 sfTw_24_10 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_24_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_24 sfTw_24_1 sfTw_24_11 (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) (.nd (packN8 0 4 8 0 10 2 6 0) (packN8 11 3 7 0 9 1 5 0)) rfl rfl rfl rfl (sfExt_24_1 m (by simpa using hm))

end AlspachSixReg
