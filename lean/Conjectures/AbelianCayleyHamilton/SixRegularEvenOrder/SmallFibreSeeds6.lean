import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreSeeds6Part1

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfHor_47 : BTree Nat := (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 0 8 4 12)) (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3))) (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_0 : BTree Nat := (.nd (packN8 0 8 4 12 2 10 6 14) (packN8 1 9 5 13 3 11 7 15))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_1 : BTree Nat := (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 0 8 4 12))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_2 : BTree Nat := (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_3 : BTree Nat := (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_4 : BTree Nat := (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_5 : BTree Nat := (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 6 14 10 2 4 12 8 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_6 : BTree Nat := (.nd (packN8 6 14 10 2 4 12 8 0) (packN8 7 15 11 3 5 13 9 1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_7 : BTree Nat := (.nd (packN8 7 15 11 3 5 13 9 1) (packN8 4 12 8 0 6 14 10 2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_8 : BTree Nat := (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_9 : BTree Nat := (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 10 2 14 6 8 0 12 4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_10 : BTree Nat := (.nd (packN8 10 2 14 6 8 0 12 4) (packN8 11 3 15 7 9 1 13 5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_11 : BTree Nat := (.nd (packN8 11 3 15 7 9 1 13 5) (packN8 8 0 12 4 10 2 14 6))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_12 : BTree Nat := (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_13 : BTree Nat := (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 14 6 2 10 12 4 0 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_14 : BTree Nat := (.nd (packN8 14 6 2 10 12 4 0 8) (packN8 15 7 3 11 13 5 1 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTw_47_15 : BTree Nat := (.nd (packN8 15 7 3 11 13 5 1 9) (packN8 12 4 0 8 14 6 2 10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sfTwOf_47 (t : Fin 16) : BTree Nat :=
  match t.val with
  | 0 => sfTw_47_0
  | 1 => sfTw_47_1
  | 2 => sfTw_47_2
  | 3 => sfTw_47_3
  | 4 => sfTw_47_4
  | 5 => sfTw_47_5
  | 6 => sfTw_47_6
  | 7 => sfTw_47_7
  | 8 => sfTw_47_8
  | 9 => sfTw_47_9
  | 10 => sfTw_47_10
  | 11 => sfTw_47_11
  | 12 => sfTw_47_12
  | 13 => sfTw_47_13
  | 14 => sfTw_47_14
  | _ => sfTw_47_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_47_0 : BTree Nat := (.nd (packN8 0 8 4 12 2 10 6 14) (packN8 1 9 5 13 3 11 7 15))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_0_e : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 30 49 13 47 39 15 54) (packN8 52 59 22 57 2 25 32 20)) (.nd (packN8 7 10 17 8 34 40 60 37) (packN8 51 42 27 62 5 28 45 19))) (.nd (.nd (packN8 3 14 33 9 46 43 63 53) (packN8 55 58 26 61 6 24 44 23)) (.nd (packN8 4 11 21 56 18 41 48 36) (packN8 35 38 31 50 1 12 29 16)))), v0Inv := (.nd (.nd (.nd (packN8 0 28 63 27 50 42 45 51) (packN8 3 59 60 4 47 29 46 26)) (.nd (packN8 12 10 11 55 34 38 21 37) (packN8 13 39 20 56 33 9 32 54))) (.nd (.nd (packN8 15 17 18 16 49 43 44 52) (packN8 14 58 19 57 48 30 31 53)) (.nd (packN8 1 7 62 6 35 41 22 36) (packN8 2 40 61 5 24 8 23 25)))), s0 := (.nd (.nd (.nd (packN8 3 44 0 32 56 41 28 57) (packN8 52 20 23 55 13 45 12 48)) (.nd (packN8 6 18 2 54 11 38 27 42) (packN8 5 39 26 53 10 34 14 50))) (.nd (.nd (packN8 49 17 21 33 8 25 24 61) (packN8 1 36 22 37 9 29 30 62)) (.nd (packN8 7 47 16 35 59 40 31 58) (packN8 4 43 19 51 63 46 15 60)))), v1 := (.nd (.nd (.nd (packN8 0 10 27 54 25 28 59 32) (packN8 34 49 51 42 62 22 19 20)) (.nd (packN8 2 5 15 57 13 17 39 40) (packN8 37 60 52 45 47 7 30 8))) (.nd (.nd (packN8 1 9 11 58 29 16 55 36) (packN8 38 61 48 46 63 23 31 4)) (.nd (packN8 50 53 3 41 14 18 35 24) (packN8 21 44 56 33 43 6 26 12)))), v1Inv := (.nd (.nd (.nd (packN8 0 56 41 21 62 58 59 23) (packN8 61 57 60 22 63 39 40 38)) (.nd (packN8 2 4 43 3 32 52 31 49) (packN8 47 5 44 48 11 53 30 12))) (.nd (.nd (packN8 1 55 42 36 33 51 8 50) (packN8 34 6 7 35 10 54 9 37)) (.nd (packN8 19 27 28 20 17 15 16 24) (packN8 46 26 45 25 18 14 29 13)))), s1 := (.nd (.nd (.nd (packN8 1 36 17 52 12 24 20 59) (packN8 8 40 4 56 0 28 16 44)) (.nd (packN8 50 38 22 34 9 46 10 57) (packN8 54 37 23 58 62 45 26 63))) (.nd (.nd (packN8 2 32 18 61 5 42 29 41) (packN8 53 21 25 49 14 33 13 60)) (.nd (packN8 51 19 31 48 15 27 11 55) (packN8 6 35 7 39 3 43 30 47)))), v2 := (.nd (.nd (.nd (packN8 0 30 17 39 34 54 60 42) (packN8 20 10 47 57 45 8 2 51)) (.nd (packN8 5 62 28 52 37 7 15 59) (packN8 32 22 40 25 13 27 19 49))) (.nd (.nd (packN8 4 46 29 36 33 55 12 43) (packN8 16 6 44 9 61 24 3 50)) (.nd (packN8 21 58 31 53 41 11 14 63) (packN8 35 38 56 26 1 23 18 48)))), v2Inv := (.nd (.nd (.nd (packN8 0 6 5 63 44 22 45 23) (packN8 1 49 4 50 25 21 18 24)) (.nd (packN8 28 8 31 61 36 56 55 35) (packN8 37 39 38 40 27 33 32 34))) (.nd (.nd (packN8 15 9 16 62 53 11 54 52) (packN8 2 10 3 51 14 12 17 13)) (.nd (packN8 29 7 30 60 43 57 46 58) (packN8 42 48 47 41 26 20 19 59)))), s2 := (.nd (.nd (.nd (packN8 4 35 32 0 24 56 27 60) (packN8 5 52 16 53 15 40 31 12)) (.nd (packN8 3 33 30 49 6 43 42 10) (packN8 22 54 38 55 2 62 46 58))) (.nd (.nd (packN8 17 37 29 48 25 45 26 9) (packN8 21 41 20 57 1 61 28 13)) (.nd (packN8 19 34 18 50 8 59 23 63) (packN8 11 36 39 7 14 44 47 51)))), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_0_e : TransverseLayerDecomp 4 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_0 sfItw_47_0 sfC_47_0_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_0_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 37 35 0 34 16 10 0) (packN8 25 9 7 0 18 41 30 0)) (.nd (packN8 13 4 43 0 6 24 27 0) (packN8 17 12 15 0 23 44 42 0))) (.nd (.nd (packN8 1 36 47 0 2 20 26 0) (packN8 21 8 3 0 19 45 46 0)) (.nd (packN8 29 5 11 0 22 40 31 0) (packN8 33 28 14 0 39 32 38 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 47 40 0 37 43 42 0) (packN8 34 33 41 0 38 46 39 0)) (.nd (packN8 9 8 12 0 24 30 25 0) (packN8 10 31 11 0 23 29 28 0))) (.nd (.nd (packN8 1 7 6 0 36 44 4 0) (packN8 35 32 5 0 2 45 3 0)) (.nd (packN8 21 16 13 0 19 18 26 0) (packN8 20 15 14 0 22 17 27 0)))), s0 := (.nd (.nd (.nd (packN8 1 0 20 0 12 41 40 0) (packN8 5 4 24 0 28 32 16 0)) (.nd (packN8 6 2 19 0 26 38 27 0) (packN8 22 37 18 0 10 42 46 0))) (.nd (.nd (packN8 13 34 33 0 8 45 21 0) (packN8 9 36 17 0 29 44 25 0)) (.nd (packN8 15 47 23 0 7 11 31 0) (packN8 3 35 39 0 14 43 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 39 22 0 14 18 31 0) (packN8 17 32 40 0 41 10 15 0)) (.nd (packN8 19 34 20 0 9 26 44 0) (packN8 45 1 24 0 5 7 27 0))) (.nd (.nd (packN8 3 38 23 0 13 30 47 0) (packN8 29 33 8 0 37 6 11 0)) (.nd (packN8 16 35 36 0 25 42 12 0) (packN8 46 2 28 0 21 4 43 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 36 3 0 21 20 22 0) (packN8 47 19 18 0 27 26 23 0)) (.nd (packN8 39 34 40 0 44 43 42 0) (packN8 45 33 16 0 8 7 41 0))) (.nd (.nd (packN8 38 37 4 0 10 12 11 0) (packN8 14 13 15 0 9 6 5 0)) (.nd (packN8 1 35 2 0 29 31 30 0) (packN8 46 32 17 0 28 25 24 0)))), s1 := (.nd (.nd (.nd (packN8 3 33 17 0 24 8 28 0) (packN8 0 40 36 0 15 12 31 0)) (.nd (packN8 18 35 30 0 6 10 42 0) (packN8 7 34 23 0 13 14 26 0))) (.nd (.nd (packN8 2 1 29 0 25 37 41 0) (packN8 21 5 22 0 9 46 45 0)) (.nd (packN8 19 32 16 0 27 39 43 0) (packN8 4 38 20 0 11 44 47 0)))), v2 := (.nd (.nd (.nd (packN8 0 17 40 0 4 24 35 0) (packN8 33 38 30 0 9 39 47 0)) (.nd (packN8 13 5 28 0 11 23 31 0) (packN8 21 26 2 0 42 32 34 0))) (.nd (.nd (packN8 12 1 44 0 8 27 19 0) (packN8 37 22 14 0 41 36 46 0)) (.nd (packN8 45 6 29 0 10 7 15 0) (packN8 20 25 3 0 43 16 18 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 46 47 0 9 16 40 0) (packN8 8 45 7 0 1 17 18 0)) (.nd (packN8 22 30 31 0 11 14 38 0) (packN8 35 36 37 0 21 29 20 0))) (.nd (.nd (packN8 33 4 32 0 12 13 39 0) (packN8 34 5 6 0 2 3 19 0)) (.nd (packN8 23 24 25 0 10 15 41 0) (packN8 43 44 42 0 27 28 26 0)))), s2 := (.nd (.nd (.nd (.nd (.nd (packN2 12 16) (.lf 0)) (packN4 11 44 27 0)) (packN8 8 32 4 0 13 28 29 0)) (.nd (packN8 3 18 17 0 9 43 25 0) (packN8 38 22 26 0 2 34 14 0))) (.nd (.nd (packN8 5 37 1 0 41 42 24 0) (packN8 6 21 20 0 45 33 30 0)) (.nd (packN8 35 19 31 0 10 40 23 0) (packN8 39 36 7 0 47 46 15 0)))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_0_o : TransverseLayerDecomp 3 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_0 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_0 sfItw_47_0 sfC_47_0_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_47_0 (m : Nat) (hm : 3 ≤ m) : HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_0 (by decide))) := extend_tree_zero (by decide) sfHor_47 sfTw_47_0 sfTr_47_0_e sfTr_47_0_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_47_1 : BTree Nat := (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_1_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 13 27 26 21 8 9 18) (packN8 2 15 10 31 20 7 28 1)) (.nd (packN8 3 14 11 30 5 4 24 17) (packN8 6 12 25 19 23 22 29 16))), v0Inv := (.nd (.nd (packN8 0 31 20 13 21 6 19 14) (packN8 2 28 10 24 3 23 17 25)) (.nd (packN8 30 29 12 11 5 4 16 15) (packN8 1 27 9 8 22 7 18 26))), s0 := (.nd (.nd (packN8 3 0 4 28 7 23 8 29) (packN8 6 17 25 30 21 26 15 31)) (.nd (packN8 16 1 24 9 20 5 14 13) (packN8 2 18 10 11 22 27 12 19))), v1 := (.nd (.nd (packN8 0 20 11 12 10 14 5 2) (packN8 13 25 23 16 27 15 22 3)) (.nd (packN8 1 24 7 28 26 30 6 18) (packN8 9 29 4 17 8 31 21 19))), v1Inv := (.nd (.nd (packN8 0 26 7 17 11 16 24 25) (packN8 28 29 4 5 13 14 20 21)) (.nd (packN8 1 27 3 18 12 15 2 19) (packN8 30 31 8 6 9 10 22 23))), s1 := (.nd (.nd (packN8 1 17 11 25 5 24 28 16) (packN8 18 3 26 27 22 21 30 15)) (.nd (packN8 13 2 10 29 6 20 9 14) (packN8 19 0 7 8 23 4 31 12))), v2 := (.nd (.nd (packN8 0 3 30 9 19 14 25 31) (packN8 20 6 17 24 22 1 11 13)) (.nd (packN8 4 7 29 8 23 2 26 28) (packN8 16 10 21 27 18 5 15 12))), v2Inv := (.nd (.nd (packN8 0 3 25 26 1 2 31 29) (packN8 21 7 19 13 18 6 20 8)) (.nd (packN8 22 10 24 12 23 11 30 9) (packN8 16 4 14 27 17 5 15 28))), s2 := (.nd (.nd (packN8 4 19 24 27 20 16 0 13) (packN8 1 30 14 11 10 18 2 29)) (.nd (packN8 5 21 8 26 9 25 12 17) (packN8 7 23 15 31 6 22 3 28))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_1_e : TransverseLayerDecomp 2 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_1 sfItw_47_1 sfC_47_1_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_1_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 32 40 0 2 30 39 0) (packN8 10 42 34 0 5 27 28 0)) (.nd (packN8 7 37 45 0 17 22 20 0) (packN8 15 25 47 0 8 19 13 0))) (.nd (.nd (packN8 3 36 44 0 33 18 23 0) (packN8 11 41 35 0 4 31 12 0)) (.nd (packN8 6 38 46 0 21 26 24 0) (packN8 14 29 43 0 9 16 1 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 32 47 0 14 16 27 0) (packN8 13 33 26 0 29 17 28 0)) (.nd (packN8 8 20 41 0 4 36 43 0) (packN8 3 35 42 0 7 19 40 0))) (.nd (.nd (packN8 31 9 10 0 15 37 38 0) (packN8 12 34 11 0 30 18 39 0)) (.nd (packN8 1 21 46 0 5 23 44 0) (packN8 2 24 25 0 6 22 45 0)))), s0 := (.nd (.nd (.nd (.nd (.nd (packN2 3 36) (.lf 0)) (packN4 9 44 28 0)) (packN8 8 37 24 0 13 45 12 0)) (.nd (packN8 33 35 22 0 11 41 27 0) (packN8 10 42 26 0 2 34 18 0))) (.nd (.nd (packN8 32 17 21 0 40 25 29 0) (packN8 4 38 5 0 1 46 30 0)) (.nd (packN8 7 47 16 0 15 39 31 0) (packN8 6 23 20 0 14 43 19 0)))), v1 := (.nd (.nd (.nd (packN8 0 22 47 0 37 20 45 0) (packN8 17 42 28 0 10 34 8 0)) (.nd (packN8 2 25 15 0 5 39 40 0) (packN8 32 7 13 0 30 19 27 0))) (.nd (.nd (packN8 1 21 12 0 6 36 41 0) (packN8 16 11 44 0 14 3 24 0)) (.nd (packN8 18 26 31 0 9 38 43 0) (packN8 33 4 29 0 46 35 23 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 6 5 0 28 26 29 0) (packN8 39 41 40 0 17 21 20 0)) (.nd (packN8 2 44 3 0 12 36 35 0) (packN8 9 43 32 0 13 15 14 0))) (.nd (.nd (packN8 1 7 4 0 11 25 34 0) (packN8 10 8 33 0 22 24 23 0)) (.nd (packN8 45 47 46 0 37 27 30 0) (packN8 38 42 31 0 18 16 19 0)))), s1 := (.nd (.nd (.nd (packN8 1 33 32 0 24 43 27 0) (packN8 20 39 36 0 15 13 44 0)) (.nd (packN8 18 3 17 0 14 11 42 0) (packN8 5 34 21 0 30 47 46 0))) (.nd (.nd (packN8 2 37 16 0 10 40 26 0) (packN8 9 6 25 0 29 41 45 0)) (.nd (packN8 19 0 35 0 7 8 23 0) (packN8 4 38 22 0 31 12 28 0)))), v2 := (.nd (.nd (.nd (packN8 0 19 28 0 30 15 25 0) (packN8 32 22 5 0 37 27 45 0)) (.nd (packN8 39 7 17 0 10 42 13 0) (packN8 47 2 40 0 20 8 34 0))) (.nd (.nd (packN8 4 23 29 0 26 46 9 0) (packN8 44 6 36 0 21 11 33 0)) (.nd (packN8 35 38 1 0 41 43 14 0) (packN8 31 3 24 0 16 12 18 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 4 15 0 46 22 23 0) (packN8 1 21 14 0 47 5 16 0)) (.nd (packN8 38 30 31 0 10 42 9 0) (packN8 37 35 36 0 27 41 8 0))) (.nd (.nd (packN8 19 29 18 0 25 11 24 0) (packN8 20 12 13 0 26 28 17 0)) (.nd (packN8 39 3 32 0 45 43 44 0) (packN8 34 2 33 0 40 6 7 0)))), s2 := (.nd (.nd (.nd (packN8 4 44 28 0 12 24 25 0) (packN8 39 40 16 0 0 47 29 0)) (.nd (packN8 3 18 19 0 41 43 10 0) (packN8 2 22 6 0 45 42 26 0))) (.nd (.nd (packN8 5 34 1 0 13 37 9 0) (packN8 36 21 20 0 14 33 17 0)) (.nd (packN8 15 32 23 0 8 27 11 0) (packN8 38 35 7 0 46 31 30 0)))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_1_o : TransverseLayerDecomp 3 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_1 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_1 sfItw_47_1 sfC_47_1_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_47_1 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_1 (by decide))) := extend_tree_nz (by decide) sfHor_47 sfTw_47_1 sfTr_47_1_e sfTr_47_1_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_47_2 : BTree Nat := (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_2_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 25 27 2 17 7 20 15) (packN8 19 8 5 30 22 10 28 13)) (.nd (packN8 3 26 9 18 21 6 16 31) (packN8 1 11 4 29 23 14 24 12))), v0Inv := (.nd (.nd (packN8 0 13 18 15 11 12 31 14) (packN8 24 25 22 17 21 6 23 26)) (.nd (packN8 3 4 9 16 10 5 30 27) (packN8 1 2 19 8 20 7 28 29))), s0 := (.nd (.nd (packN8 3 28 11 25 20 16 0 24) (packN8 18 30 14 8 10 23 2 29)) (.nd (packN8 17 21 5 26 4 22 12 15) (packN8 19 1 7 9 6 27 31 13))), v1 := (.nd (.nd (packN8 0 7 15 8 13 20 28 27) (packN8 2 5 30 10 25 22 17 19)) (.nd (packN8 16 23 14 24 9 6 29 31) (packN8 1 21 12 26 11 4 3 18))), v1Inv := (.nd (.nd (packN8 0 1 24 25 23 20 11 12) (packN8 2 31 26 27 21 22 9 10)) (.nd (packN8 3 14 5 6 18 19 4 13) (packN8 15 30 7 28 16 17 8 29))), s1 := (.nd (.nd (packN8 16 2 24 10 8 6 28 29) (packN8 1 0 26 27 22 4 30 12)) (.nd (packN8 13 3 25 11 21 20 9 17) (packN8 7 18 15 31 23 5 14 19))), v2 := (.nd (.nd (packN8 0 19 8 28 2 22 27 25) (packN8 5 17 10 13 15 30 20 7)) (.nd (packN8 1 16 9 14 3 26 24 21) (packN8 6 18 11 29 12 31 23 4))), v2Inv := (.nd (.nd (packN8 0 17 8 13 31 14 7 24) (packN8 4 19 10 21 3 20 25 22)) (.nd (packN8 1 18 9 28 2 29 26 27) (packN8 5 16 11 12 30 15 6 23))), s2 := (.nd (.nd (packN8 1 17 9 20 0 23 8 14) (packN8 3 22 11 30 2 26 13 31)) (.nd (packN8 5 18 10 21 6 7 29 25) (packN8 15 16 27 24 4 19 12 28))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_2_e : TransverseLayerDecomp 2 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_2 sfItw_47_2 sfC_47_2_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_2_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 32 22 0 11 31 24 0) (packN8 30 1 47 0 21 41 13 0)) (.nd (packN8 17 6 39 0 4 26 10 0) (packN8 12 3 9 0 7 33 28 0))) (.nd (.nd (packN8 16 36 38 0 8 27 40 0) (packN8 46 2 43 0 37 45 29 0)) (.nd (packN8 18 5 35 0 20 42 14 0) (packN8 15 19 25 0 23 34 44 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 32 1 0 9 25 24 0) (packN8 10 33 11 0 6 31 30 0)) (.nd (packN8 37 47 3 0 26 43 42 0) (packN8 34 17 16 0 27 5 4 0))) (.nd (.nd (packN8 36 46 2 0 22 44 23 0) (packN8 35 13 12 0 28 45 29 0)) (.nd (packN8 38 19 39 0 8 21 41 0) (packN8 14 18 15 0 7 20 40 0)))), s0 := (.nd (.nd (.nd (packN8 16 36 17 0 4 10 40 0) (packN8 20 6 21 0 15 32 44 0)) (.nd (packN8 3 0 30 0 14 41 42 0) (packN8 5 39 38 0 13 12 46 0))) (.nd (.nd (packN8 2 34 18 0 25 45 24 0) (packN8 1 7 37 0 29 33 28 0)) (.nd (packN8 19 47 31 0 8 9 26 0) (packN8 23 35 22 0 11 43 27 0)))), v1 := (.nd (.nd (.nd (packN8 0 37 9 0 45 23 41 0) (packN8 30 21 24 0 34 2 25 0)) (.nd (packN8 15 39 12 0 42 16 10 0) (packN8 47 18 43 0 1 7 17 0))) (.nd (.nd (packN8 3 36 8 0 46 20 11 0) (packN8 31 22 27 0 35 6 29 0)) (.nd (packN8 14 5 28 0 38 32 26 0) (packN8 44 19 40 0 13 4 33 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 43 42 0 17 23 20 0) (packN8 47 33 41 0 18 7 19 0)) (.nd (packN8 44 12 38 0 26 10 27 0) (packN8 45 11 37 0 3 9 4 0))) (.nd (.nd (packN8 14 31 30 0 16 24 28 0) (packN8 35 32 36 0 15 8 29 0)) (.nd (packN8 1 13 39 0 25 22 21 0) (packN8 46 34 40 0 2 6 5 0)))), s1 := (.nd (.nd (.nd (packN8 3 2 32 0 12 41 27 0) (packN8 0 39 16 0 28 45 24 0)) (.nd (packN8 6 35 19 0 26 38 25 0) (packN8 7 34 18 0 30 42 31 0))) (.nd (.nd (packN8 13 37 33 0 8 11 29 0) (packN8 21 36 22 0 9 46 17 0)) (.nd (packN8 15 1 23 0 10 40 43 0) (packN8 4 5 20 0 14 44 47 0)))), v2 := (.nd (.nd (.nd (packN8 0 43 29 0 4 14 32 0) (packN8 25 20 28 0 6 46 11 0)) (.nd (packN8 17 8 15 0 9 18 3 0) (packN8 37 40 19 0 26 13 23 0))) (.nd (.nd (packN8 1 42 45 0 5 2 33 0) (packN8 41 36 16 0 22 47 27 0)) (.nd (packN8 21 24 31 0 10 34 7 0) (packN8 38 44 35 0 30 12 39 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 24 21 0 34 38 35 0) (packN8 8 37 36 0 47 39 20 0)) (.nd (packN8 41 43 42 0 11 33 14 0) (packN8 12 7 13 0 40 44 15 0))) (.nd (.nd (packN8 1 25 2 0 10 5 4 0) (packN8 9 6 3 0 46 17 16 0)) (.nd (packN8 26 23 22 0 28 32 29 0) (packN8 27 31 30 0 18 45 19 0)))), s2 := (.nd (.nd (.nd (packN8 1 33 19 0 24 44 20 0) (packN8 5 40 36 0 0 14 16 0)) (.nd (packN8 18 46 34 0 6 8 30 0) (packN8 22 4 26 0 2 47 29 0))) (.nd (.nd (packN8 17 3 21 0 10 37 41 0) (packN8 9 38 25 0 12 15 45 0)) (.nd (packN8 7 32 35 0 27 42 23 0) (packN8 11 43 39 0 31 13 28 0)))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_2_o : TransverseLayerDecomp 3 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_2 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_2 sfItw_47_2 sfC_47_2_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_47_2 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_2 (by decide))) := extend_tree_nz (by decide) sfHor_47 sfTw_47_2 sfTr_47_2_e sfTr_47_2_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_47_5 : BTree Nat := (.nd (packN8 15 7 3 11 13 5 1 9) (packN8 12 4 0 8 14 6 2 10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_5_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 20 7 22 28 17 2 27) (packN8 15 13 10 25 5 30 19 8)) (.nd (packN8 3 9 11 21 16 29 18 12) (packN8 31 1 14 24 6 26 23 4))), v0Inv := (.nd (.nd (packN8 0 5 30 27 31 16 29 4) (packN8 12 13 10 23 7 24 11 22)) (.nd (packN8 19 20 17 26 6 25 18 21) (packN8 1 14 9 28 8 15 2 3))), s0 := (.nd (.nd (packN8 3 5 4 27 0 9 8 16) (packN8 18 19 14 22 7 21 2 26)) (.nd (packN8 17 29 13 24 6 25 1 30) (packN8 15 23 10 12 11 20 31 28))), v1 := (.nd (.nd (packN8 0 30 13 5 7 20 25 22) (packN8 17 19 28 2 8 10 15 27)) (.nd (packN8 16 3 12 1 23 21 26 11) (packN8 18 4 29 6 24 9 14 31))), v1Inv := (.nd (.nd (packN8 0 1 6 7 19 20 9 10) (packN8 26 3 22 13 27 28 15 16)) (.nd (packN8 25 2 23 12 24 21 8 11) (packN8 17 18 29 30 4 5 14 31))), s1 := (.nd (.nd (packN8 16 17 24 13 20 21 28 29) (packN8 6 7 9 15 22 11 30 3)) (.nd (packN8 2 18 5 26 1 10 12 25) (packN8 19 4 27 31 23 8 14 0))), v2 := (.nd (.nd (packN8 0 17 30 13 20 7 27 8) (packN8 28 5 22 25 19 2 10 15)) (.nd (packN8 1 21 18 14 16 3 26 11) (packN8 24 4 23 9 31 29 6 12))), v2Inv := (.nd (.nd (packN8 0 5 28 3 19 4 31 2) (packN8 22 9 14 13 15 10 25 8)) (.nd (packN8 1 16 27 26 18 17 24 23) (packN8 21 6 29 12 20 11 30 7))), s2 := (.nd (.nd (packN8 1 19 11 20 7 16 0 24) (packN8 29 22 6 10 17 23 25 18)) (.nd (packN8 28 21 8 9 4 5 14 13) (packN8 2 31 15 26 3 27 12 30))), d0 := (.lf true), d1 := (.lf true), d2 := (.lf false) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_5_e : TransverseLayerDecomp 2 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_5 sfItw_47_5 sfC_47_5_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_5_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 21 32 0 3 22 13 0) (packN8 2 33 9 0 7 11 47 0)) (.nd (packN8 5 41 39 0 18 42 28 0) (packN8 30 10 24 0 20 43 1 0))) (.nd (.nd (packN8 4 25 35 0 19 38 29 0) (packN8 14 37 8 0 23 27 44 0)) (.nd (packN8 6 45 36 0 34 15 31 0) (packN8 46 26 40 0 16 12 17 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 16 15 0 21 23 22 0) (packN8 1 19 14 0 47 29 26 0)) (.nd (packN8 4 11 10 0 38 42 39 0) (packN8 3 41 40 0 5 7 6 0))) (.nd (.nd (packN8 30 36 31 0 20 34 33 0) (packN8 2 37 32 0 24 35 25 0)) (.nd (packN8 8 17 9 0 44 46 45 0) (packN8 12 18 13 0 43 28 27 0)))), s0 := (.nd (.nd (.nd (packN8 4 35 32 0 24 13 40 0) (packN8 5 9 16 0 0 1 31 0)) (.nd (packN8 14 7 34 0 26 15 22 0) (packN8 2 42 38 0 30 3 46 0))) (.nd (.nd (packN8 17 37 21 0 8 45 41 0) (packN8 6 10 25 0 29 33 28 0)) (.nd (packN8 19 39 18 0 27 12 43 0) (packN8 23 36 20 0 11 44 47 0)))), v1 := (.nd (.nd (.nd (packN8 0 43 45 0 21 24 8 0) (packN8 44 33 10 0 26 19 41 0)) (.nd (packN8 5 38 25 0 23 4 13 0) (packN8 36 16 7 0 18 15 46 0))) (.nd (.nd (packN8 1 39 29 0 22 20 12 0) (packN8 40 17 6 0 30 31 42 0)) (.nd (packN8 32 34 9 0 27 35 14 0) (packN8 37 28 11 0 2 3 47 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 3 38 0 24 5 40 0) (packN8 42 6 41 0 25 4 39 0)) (.nd (packN8 15 35 14 0 20 29 12 0) (packN8 21 34 9 0 27 30 13 0))) (.nd (.nd (packN8 1 36 37 0 19 28 18 0) (packN8 2 7 8 0 26 16 17 0)) (.nd (packN8 47 43 44 0 23 32 11 0) (packN8 22 33 10 0 46 31 45 0)))), s1 := (.nd (.nd (.nd (packN8 1 44 28 0 12 36 20 0) (packN8 35 37 4 0 13 40 24 0)) (.nd (packN8 45 33 2 0 6 46 30 0) (packN8 7 34 23 0 41 47 18 0))) (.nd (.nd (packN8 5 17 16 0 10 42 9 0) (packN8 32 21 22 0 14 29 25 0)) (.nd (packN8 0 19 31 0 8 39 26 0) (packN8 11 38 27 0 3 43 15 0)))), v2 := (.nd (.nd (.nd (packN8 0 40 36 0 3 12 30 0) (packN8 39 11 22 0 9 46 25 0)) (.nd (packN8 19 37 33 0 1 44 27 0) (packN8 4 14 17 0 21 35 42 0))) (.nd (.nd (packN8 16 41 32 0 2 28 31 0) (packN8 8 10 18 0 5 34 26 0)) (.nd (packN8 23 38 6 0 13 45 24 0) (packN8 7 15 29 0 20 47 43 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 17 1 0 5 32 27 0) (packN8 6 16 15 0 40 42 41 0)) (.nd (packN8 9 45 21 0 37 30 29 0) (packN8 19 35 20 0 38 44 24 0))) (.nd (.nd (packN8 10 18 22 0 12 33 28 0) (packN8 13 34 14 0 11 43 23 0)) (.nd (packN8 8 46 2 0 36 31 26 0) (packN8 7 4 3 0 39 47 25 0)))), s2 := (.nd (.nd (.nd (packN8 16 33 19 0 4 41 25 0) (packN8 7 32 36 0 28 45 44 0)) (.nd (packN8 1 35 17 0 14 43 42 0) (packN8 22 11 18 0 15 34 31 0))) (.nd (.nd (packN8 13 6 29 0 5 37 26 0) (packN8 21 38 20 0 9 46 30 0)) (.nd (packN8 2 47 23 0 10 40 24 0) (packN8 3 8 39 0 12 0 27 0)))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_5_o : TransverseLayerDecomp 3 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_5 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_5 sfItw_47_5 sfC_47_5_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_47_5 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_5 (by decide))) := extend_tree_nz (by decide) sfHor_47 sfTw_47_5 sfTr_47_5_e sfTr_47_5_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_47_6 : BTree Nat := (.nd (packN8 14 6 2 10 12 4 0 8) (packN8 15 7 3 11 13 5 1 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_6_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 4 31 21 13 22 12 14) (packN8 2 19 11 29 23 7 10 28)) (.nd (packN8 3 5 15 25 9 6 26 24) (packN8 1 18 8 30 27 17 20 16))), v0Inv := (.nd (.nd (packN8 0 31 11 29 16 15 12 30) (packN8 2 19 14 13 21 20 28 27)) (.nd (packN8 3 23 5 25 17 24 4 26) (packN8 1 18 10 7 22 6 9 8))), s0 := (.nd (.nd (packN8 3 0 12 28 5 4 26 16) (packN8 1 22 20 10 7 6 24 14)) (.nd (packN8 13 21 23 29 19 25 9 30) (packN8 2 18 8 31 17 27 11 15))), v1 := (.nd (.nd (packN8 0 31 22 2 19 8 27 7) (packN8 17 18 25 10 20 5 29 15)) (.nd (packN8 1 30 26 14 23 9 13 3) (packN8 16 4 24 11 21 6 28 12))), v1Inv := (.nd (.nd (packN8 0 3 20 11 19 6 31 15) (packN8 24 18 26 9 23 8 25 17)) (.nd (packN8 1 2 21 10 22 7 13 14) (packN8 29 4 27 12 28 5 30 16))), s1 := (.nd (.nd (packN8 1 19 9 27 8 21 0 31) (packN8 14 4 11 25 2 26 10 18)) (.nd (packN8 17 16 5 24 6 22 29 28) (packN8 15 23 7 13 3 20 12 30))), v2 := (.nd (.nd (packN8 0 12 16 31 22 17 25 11) (packN8 7 2 10 5 24 3 14 26)) (.nd (packN8 4 28 6 1 8 29 15 27) (packN8 23 18 9 21 20 19 13 30))), v2Inv := (.nd (.nd (packN8 0 8 5 6 1 7 16 17) (packN8 18 19 10 30 9 4 14 31)) (.nd (packN8 25 20 11 12 26 27 15 21) (packN8 22 23 28 29 2 3 13 24))), s2 := (.nd (.nd (packN8 4 6 24 20 7 16 28 2) (packN8 18 17 9 30 10 8 13 0)) (.nd (packN8 5 29 25 15 21 11 12 3) (packN8 19 31 27 26 23 22 14 1))), d0 := (.lf false), d1 := (.lf true), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_6_e : TransverseLayerDecomp 2 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_6 sfItw_47_6 sfC_47_6_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_6_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 47 45 0 40 27 5 0) (packN8 22 13 32 0 30 34 8 0)) (.nd (packN8 17 39 19 0 10 42 37 0) (packN8 20 15 2 0 25 7 28 0))) (.nd (.nd (packN8 1 35 3 0 36 43 21 0) (packN8 23 14 44 0 29 33 12 0)) (.nd (packN8 18 9 16 0 26 46 38 0) (packN8 24 11 6 0 41 4 31 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 20 19 0 28 8 7 0) (packN8 47 9 6 0 29 21 30 0)) (.nd (packN8 22 44 3 0 10 42 11 0) (packN8 23 27 4 0 37 43 12 0))) (.nd (.nd (packN8 1 45 2 0 35 15 14 0) (packN8 24 26 25 0 36 16 13 0)) (.nd (packN8 17 33 18 0 39 41 40 0) (packN8 46 34 5 0 38 32 31 0)))), s0 := (.nd (.nd (.nd (packN8 1 44 32 0 12 36 40 0) (packN8 0 10 24 0 28 2 31 0)) (.nd (packN8 6 33 22 0 26 46 30 0) (packN8 5 8 23 0 15 34 29 0))) (.nd (.nd (packN8 17 7 18 0 13 45 41 0) (packN8 21 38 37 0 14 3 25 0)) (.nd (packN8 19 39 16 0 27 42 43 0) (packN8 4 9 20 0 11 35 47 0)))), v1 := (.nd (.nd (.nd (packN8 0 22 25 0 30 19 37 0) (packN8 32 13 10 0 42 47 5 0)) (.nd (packN8 7 17 8 0 15 2 20 0) (packN8 45 39 40 0 27 28 34 0))) (.nd (.nd (packN8 3 21 9 0 31 18 36 0) (packN8 33 43 14 0 26 44 35 0)) (.nd (packN8 6 29 11 0 12 1 4 0) (packN8 46 23 41 0 24 16 38 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 4 47 0 18 22 15 0) (packN8 27 25 26 0 11 45 46 0)) (.nd (packN8 42 30 41 0 20 12 13 0) (packN8 3 31 32 0 21 7 8 0))) (.nd (.nd (packN8 43 5 34 0 17 23 16 0) (packN8 28 24 33 0 36 6 35 0)) (.nd (packN8 1 29 40 0 19 37 14 0) (packN8 2 38 39 0 10 44 9 0)))), s1 := (.nd (.nd (.nd (.nd (.nd (packN2 3 33) (.lf 0)) (packN4 11 41 25 0)) (packN8 5 20 4 0 42 28 16 0)) (.nd (packN8 1 38 2 0 14 26 27 0) (packN8 32 22 21 0 40 30 31 0))) (.nd (.nd (packN8 47 45 29 0 8 37 9 0) (packN8 35 36 17 0 43 46 13 0)) (.nd (packN8 7 34 18 0 10 39 24 0) (packN8 6 23 19 0 12 44 15 0)))), v2 := (.nd (.nd (.nd (packN8 0 2 37 0 22 28 32 0) (packN8 5 34 27 0 20 40 42 0)) (.nd (packN8 13 30 7 0 25 45 39 0) (packN8 10 8 19 0 17 47 15 0))) (.nd (.nd (packN8 12 14 11 0 26 29 36 0) (packN8 9 4 31 0 16 43 41 0)) (.nd (packN8 1 18 23 0 21 44 38 0) (packN8 6 24 35 0 33 46 3 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 24 13 0 38 44 39 0) (packN8 37 25 12 0 1 43 40 0)) (.nd (packN8 32 36 35 0 6 28 9 0) (packN8 7 27 8 0 33 47 34 0))) (.nd (.nd (packN8 3 15 14 0 5 29 10 0) (packN8 4 16 11 0 2 42 41 0)) (.nd (packN8 31 23 22 0 17 45 20 0) (packN8 18 26 19 0 30 46 21 0)))), s2 := (.nd (.nd (.nd (packN8 12 36 17 0 24 43 28 0) (packN8 8 39 16 0 13 40 29 0)) (.nd (packN8 14 4 34 0 6 41 25 0) (packN8 22 42 26 0 30 0 18 0))) (.nd (.nd (packN8 5 37 33 0 10 15 21 0) (packN8 9 11 20 0 1 44 45 0)) (.nd (packN8 2 32 35 0 7 47 31 0) (packN8 23 38 27 0 3 46 19 0)))), d0 := (.lf true), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_6_o : TransverseLayerDecomp 3 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_6 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_6 sfItw_47_6 sfC_47_6_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_47_6 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_6 (by decide))) := extend_tree_nz (by decide) sfHor_47 sfTw_47_6 sfTr_47_6_e sfTr_47_6_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfItw_47_10 : BTree Nat := (.nd (packN8 10 2 14 6 8 0 12 4) (packN8 11 3 15 7 9 1 13 5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_10_e : TreeLayerCert := { v0 := (.nd (.nd (packN8 0 5 19 7 22 17 25 20) (packN8 8 27 15 2 30 13 10 28)) (.nd (packN8 4 1 3 6 18 29 26 24) (packN8 12 11 21 14 31 23 9 16))), v0Inv := (.nd (.nd (packN8 0 31 2 29 1 28 3 30) (packN8 26 5 14 13 25 4 27 6)) (.nd (packN8 17 20 15 12 16 11 22 21) (packN8 9 8 19 18 24 23 10 7))), s0 := (.nd (.nd (packN8 4 0 12 28 8 24 22 16) (packN8 14 30 9 10 2 18 20 31)) (.nd (packN8 27 29 5 26 1 25 23 13) (packN8 15 3 17 11 6 7 21 19))), v1 := (.nd (.nd (packN8 0 8 17 5 19 13 30 7) (packN8 25 2 20 15 22 10 27 28)) (.nd (packN8 3 18 16 31 23 14 26 29) (packN8 9 1 4 11 21 6 24 12))), v1Inv := (.nd (.nd (packN8 0 9 16 15 11 10 31 30) (packN8 18 17 22 13 23 6 21 12)) (.nd (packN8 19 8 3 2 24 7 20 29) (packN8 1 4 27 14 28 5 26 25))), s1 := (.nd (.nd (packN8 3 20 18 8 30 4 0 12) (packN8 1 2 6 27 5 21 10 26)) (.nd (packN8 13 16 19 9 31 17 14 28) (packN8 25 23 7 24 29 22 11 15))), v2 := (.nd (.nd (packN8 0 25 8 20 19 7 15 28) (packN8 17 2 13 27 10 5 30 22)) (.nd (packN8 1 24 9 23 16 4 14 6) (packN8 18 3 12 31 11 21 29 26))), v2Inv := (.nd (.nd (packN8 0 5 8 17 21 24 11 28) (packN8 18 3 6 31 29 30 13 14)) (.nd (packN8 1 2 9 16 22 23 10 15) (packN8 19 4 7 26 20 25 12 27))), s2 := (.nd (.nd (packN8 1 10 9 2 5 23 15 6) (packN8 3 19 11 0 22 26 30 29)) (.nd (packN8 17 18 13 24 21 20 12 25) (packN8 7 16 8 31 4 27 14 28))), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_10_e : TransverseLayerDecomp 2 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_10 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_10 sfItw_47_10 sfC_47_10_e rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sfC_47_10_o : TreeLayerCert := { v0 := (.nd (.nd (.nd (packN8 0 18 11 0 31 47 46 0) (packN8 41 24 28 0 1 39 21 0)) (.nd (packN8 15 29 45 0 14 32 26 0) (packN8 43 9 38 0 6 7 16 0))) (.nd (.nd (packN8 3 17 33 0 30 35 42 0) (packN8 40 8 12 0 2 23 20 0)) (.nd (packN8 37 25 44 0 13 36 22 0) (packN8 27 5 34 0 10 4 19 0)))), v0Inv := (.nd (.nd (.nd (packN8 0 42 30 0 37 5 36 0) (packN8 47 43 29 0 21 19 20 0)) (.nd (packN8 13 23 32 0 15 25 26 0) (packN8 14 22 27 0 10 24 9 0))) (.nd (.nd (packN8 12 17 33 0 38 4 35 0) (packN8 39 3 28 0 11 18 34 0)) (.nd (packN8 1 41 31 0 16 6 7 0) (packN8 46 44 45 0 2 40 8 0)))), s0 := (.nd (.nd (.nd (packN8 3 36 19 0 9 43 8 0) (packN8 0 39 16 0 38 28 12 0)) (.nd (packN8 6 46 17 0 11 26 22 0) (packN8 10 34 21 0 13 42 14 0))) (.nd (.nd (packN8 2 45 29 0 5 40 24 0) (packN8 47 41 20 0 1 44 25 0)) (.nd (packN8 15 32 18 0 33 27 31 0) (packN8 4 23 7 0 37 35 30 0)))), v1 := (.nd (.nd (.nd (packN8 0 33 20 0 41 6 8 0) (packN8 46 26 19 0 39 40 10 0)) (.nd (packN8 5 21 28 0 29 3 15 0) (packN8 43 18 27 0 37 32 35 0))) (.nd (.nd (packN8 1 17 24 0 45 7 12 0) (packN8 47 30 23 0 38 44 9 0)) (.nd (packN8 4 25 31 0 13 2 14 0) (packN8 42 22 11 0 36 16 34 0)))), v1Inv := (.nd (.nd (.nd (packN8 0 46 47 0 24 44 17 0) (packN8 3 15 16 0 25 45 18 0)) (.nd (packN8 43 31 38 0 28 7 36 0) (packN8 40 13 39 0 27 4 37 0))) (.nd (.nd (packN8 1 32 33 0 29 8 35 0) (packN8 2 14 34 0 11 9 10 0)) (.nd (packN8 42 30 20 0 23 6 22 0) (packN8 41 12 21 0 26 5 19 0)))), s1 := (.nd (.nd (.nd (.nd (.nd (packN2 1 16) (.lf 0)) (packN4 12 44 28 0)) (packN8 46 20 24 0 15 32 31 0)) (.nd (packN8 40 33 22 0 9 41 30 0) (packN8 7 37 6 0 10 47 18 0))) (.nd (.nd (packN8 5 17 21 0 35 45 26 0) (packN8 4 36 25 0 39 29 13 0)) (.nd (packN8 2 34 23 0 8 42 11 0) (packN8 3 38 27 0 14 43 19 0)))), v2 := (.nd (.nd (.nd (packN8 0 26 30 0 35 34 44 0) (packN8 25 36 11 0 17 23 37 0)) (.nd (packN8 13 24 45 0 43 4 5 0) (packN8 3 2 31 0 28 38 32 0))) (.nd (.nd (packN8 12 27 46 0 39 8 6 0) (packN8 41 14 15 0 16 22 33 0)) (.nd (packN8 9 40 7 0 1 20 21 0) (packN8 19 18 47 0 29 42 10 0)))), v2Inv := (.nd (.nd (.nd (packN8 0 30 13 0 41 35 34 0) (packN8 42 36 43 0 1 24 14 0)) (.nd (packN8 38 40 39 0 31 47 32 0) (packN8 25 46 45 0 37 17 16 0))) (.nd (.nd (packN8 11 29 12 0 3 5 4 0) (packN8 26 28 27 0 2 18 15 0)) (.nd (packN8 6 8 7 0 20 10 33 0) (packN8 19 9 44 0 21 23 22 0)))), s2 := (.nd (.nd (.nd (packN8 12 10 28 0 4 36 40 0) (packN8 20 14 23 0 13 6 29 0)) (.nd (packN8 18 8 34 0 26 0 27 0) (packN8 5 42 38 0 2 45 46 0))) (.nd (.nd (packN8 17 32 16 0 25 3 41 0) (packN8 21 33 37 0 9 7 30 0)) (.nd (packN8 19 39 35 0 15 1 24 0) (packN8 11 43 22 0 31 44 47 0)))), d0 := (.lf false), d1 := (.lf false), d2 := (.lf true) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfTr_47_10_o : TransverseLayerDecomp 3 16 (by decide) (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_10 (by decide)) := fastCheckTreeLayer_sound (by decide) (by decide) sfHor_47 sfTw_47_10 sfItw_47_10 sfC_47_10_o rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sfExt_47_10 (m : Nat) (hm : 2 ≤ m) : HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 sfTw_47_10 (by decide))) := extend_tree_nz (by decide) sfHor_47 sfTw_47_10 sfTr_47_10_e sfTr_47_10_o m hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sfFibre_47_all (t : Fin 16) (m : Nat) (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16) (layeredAdj m 16 (by decide) (horAdjT 16 sfHor_47) (twistFnT 16 (sfTwOf_47 t) (by decide))) := by
  have ht : ∀ x : Fin 16, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by decide
  rcases ht t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sfExt_47_0 m (by simpa using hm)
  · exact sfExt_47_1 m (by simpa using hm)
  · exact sfExt_47_2 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_1 sfTw_47_3 (.nd (packN8 0 8 4 12 2 10 6 14) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 0 8 4 12 2 10 6 14) (packN8 3 11 7 15 1 9 5 13)) rfl rfl rfl rfl (sfExt_47_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_1 sfTw_47_4 (.nd (packN8 0 2 1 3 8 10 9 11) (packN8 4 6 5 7 12 14 13 15)) (.nd (packN8 0 2 1 3 8 10 9 11) (packN8 4 6 5 7 12 14 13 15)) rfl rfl rfl rfl (sfExt_47_1 m (by simpa using hm))
  · exact sfExt_47_5 m (by simpa using hm)
  · exact sfExt_47_6 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_5 sfTw_47_7 (.nd (packN8 0 8 4 12 2 10 6 14) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 0 8 4 12 2 10 6 14) (packN8 3 11 7 15 1 9 5 13)) rfl rfl rfl rfl (sfExt_47_5 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_2 sfTw_47_8 (.nd (packN8 0 2 1 3 8 10 9 11) (packN8 4 6 5 7 12 14 13 15)) (.nd (packN8 0 2 1 3 8 10 9 11) (packN8 4 6 5 7 12 14 13 15)) rfl rfl rfl rfl (sfExt_47_2 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_6 sfTw_47_9 (.nd (packN8 0 2 1 3 8 10 9 11) (packN8 4 6 5 7 12 14 13 15)) (.nd (packN8 0 2 1 3 8 10 9 11) (packN8 4 6 5 7 12 14 13 15)) rfl rfl rfl rfl (sfExt_47_6 m (by simpa using hm))
  · exact sfExt_47_10 m (by simpa using hm)
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_6 sfTw_47_11 (.nd (packN8 0 2 3 1 8 10 11 9) (packN8 4 6 7 5 12 14 15 13)) (.nd (packN8 0 2 1 3 8 10 9 11) (packN8 12 14 13 15 4 6 5 7)) rfl rfl rfl rfl (sfExt_47_6 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_1 sfTw_47_12 (.nd (packN8 0 2 1 3 8 10 9 11) (packN8 12 14 13 15 4 6 5 7)) (.nd (packN8 0 2 3 1 8 10 11 9) (packN8 4 6 7 5 12 14 15 13)) rfl rfl rfl rfl (sfExt_47_1 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_5 sfTw_47_13 (.nd (packN8 0 8 12 4 2 10 14 6) (packN8 1 9 13 5 3 11 15 7)) (.nd (packN8 0 8 12 4 2 10 14 6) (packN8 1 9 13 5 3 11 15 7)) rfl rfl rfl rfl (sfExt_47_5 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_6 sfTw_47_14 (.nd (packN8 0 8 12 4 2 10 14 6) (packN8 1 9 13 5 3 11 15 7)) (.nd (packN8 0 8 12 4 2 10 14 6) (packN8 1 9 13 5 3 11 15 7)) rfl rfl rfl rfl (sfExt_47_6 m (by simpa using hm))
  · exact transport_tree_orbit (by decide) sfHor_47 sfTw_47_5 sfTw_47_15 (.nd (packN8 0 8 12 4 2 10 14 6) (packN8 3 11 15 7 1 9 13 5)) (.nd (packN8 0 8 12 4 2 10 14 6) (packN8 3 11 15 7 1 9 13 5)) rfl rfl rfl rfl (sfExt_47_5 m (by simpa using hm))

end AlspachSixReg
