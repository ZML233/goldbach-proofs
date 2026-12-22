import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreDispatchCore
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreSeeds0
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreSeeds1
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreSeeds2
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreSeeds3
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreSeeds4
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreSeeds5
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreSeeds6
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SmallFibreSeeds7

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

namespace SmallDispatch

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def reps_z14 : List Nat := [1, 2, 3, 4, 5, 6, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def autF_z14 : Nat → BTree Nat
  | 0 => (.nd (.nd (packN4 0 8 4 12) (.nd (packN2 2 10) (.lf 6))) (.nd (packN4 1 9 5 13) (.nd (packN2 3 11) (.lf 7))))
  | 1 => (.nd (.nd (packN4 0 12 6 4) (.nd (packN2 10 8) (.lf 2))) (.nd (packN4 5 3 11 9) (.nd (packN2 1 13) (.lf 7))))
  | _ + 2 => (.nd (.nd (packN4 0 10 12 8) (.nd (packN2 6 2) (.lf 4))) (.nd (packN4 3 13 1 11) (.nd (packN2 9 5) (.lf 7))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def autG_z14 : Nat → BTree Nat
  | 0 => (.nd (.nd (packN4 0 8 4 12) (.nd (packN2 2 10) (.lf 6))) (.nd (packN4 1 9 5 13) (.nd (packN2 3 11) (.lf 7))))
  | 1 => (.nd (.nd (packN4 0 10 12 8) (.nd (packN2 6 2) (.lf 4))) (.nd (packN4 3 13 1 11) (.nd (packN2 9 5) (.lf 7))))
  | _ + 2 => (.nd (.nd (packN4 0 12 6 4) (.nd (packN2 10 8) (.lf 2))) (.nd (packN4 5 3 11 9) (.nd (packN2 1 13) (.lf 7))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem auts_ok_z14 : ∀ a, validModelAut .z14 (autF_z14 a) (autG_z14 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z14, autG_z14]; rfl
  | 1 => dsimp only [autF_z14, autG_z14]; rfl
  | _ + 2 => dsimp only [autF_z14, autG_z14]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def horOf_z14 : Nat → BTree Nat
  | 0 => sfHor_31
  | 1 => sfHor_32
  | 2 => sfHor_33
  | _ + 3 => sfHor_34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def twOf_z14 : Nat → Fin 14 → BTree Nat
  | 0 => sfTwOf_31
  | 1 => sfTwOf_32
  | 2 => sfTwOf_33
  | _ + 3 => sfTwOf_34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def cmask4_z14 : Nat → Nat
  | 0 => 12294
  | 1 => 10250
  | 2 => 9234
  | _ + 3 => 8514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem hor_ok_z14 : ∀ slot, horMatchesMask .z14 (horOf_z14 slot) (cmask4_z14 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_z14, cmask4_z14]; rfl
  | 1 => dsimp only [horOf_z14, cmask4_z14]; rfl
  | 2 => dsimp only [horOf_z14, cmask4_z14]; rfl
  | _ + 3 => dsimp only [horOf_z14, cmask4_z14]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem tw_ok_z14 : ∀ slot (t' : Fin 14), allLt 14 (fun x => Nat.beq ((twOf_z14 slot t').get x % 14) (SmallModel.z14.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 14, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 := by decide
  match slot with
  | 0 => dsimp only [twOf_z14]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 1 => dsimp only [twOf_z14]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 2 => dsimp only [twOf_z14]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 3 => dsimp only [twOf_z14]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem base4_z14 : ∀ slot (t' : Fin 14) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 14) (layeredAdj m' 14 SmallModel.z14.order_pos (horAdjT 14 (horOf_z14 slot)) (twistFnT 14 (twOf_z14 slot t') SmallModel.z14.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_31_all t' m' hm'
  | 1 => exact sfFibre_32_all t' m' hm'
  | 2 => exact sfFibre_33_all t' m' hm'
  | _ + 3 => exact sfFibre_34_all t' m' hm'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def entries4_z14 : List FastEntry := [⟨12294, 0, 0⟩, ⟨10250, 1, 0⟩, ⟨6156, 2, 1⟩, ⟨9234, 2, 0⟩, ⟨3096, 3, 1⟩, ⟨8738, 1, 2⟩, ⟨4644, 3, 2⟩, ⟨2600, 1, 1⟩, ⟨1584, 0, 2⟩, ⟨8514, 3, 0⟩, ⟨2376, 0, 1⟩, ⟨864, 2, 2⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem dispatch4_z14 (mask : Nat) (t : Fin 14) (m : Nat)
    (h_inv : isInvClosedMask .z14 mask = true)
    (h_val : isValidMask .z14 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 14)
      (layeredAdj m 14 SmallModel.z14.order_pos (maskAdj .z14 mask) (fun x => SmallModel.z14.add x t)) :=
  dispatch4_fast .z14 reps_z14 horOf_z14 twOf_z14 cmask4_z14 autF_z14 autG_z14 entries4_z14 rfl rfl auts_ok_z14 hor_ok_z14 rfl rfl tw_ok_z14 base4_z14 mask t m h_inv h_val hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def nbrOf_z14 : Nat → BTree Nat
  | 0 => soNbr_29
  | 1 => soNbr_30
  | 2 => soNbr_31
  | 3 => soNbr_32
  | 4 => soNbr_33
  | 5 => soNbr_34
  | _ + 6 => soNbr_35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def cmask6_z14 : Nat → Nat
  | 0 => 14350
  | 1 => 13334
  | 2 => 12838
  | 3 => 12614
  | 4 => 11290
  | 5 => 10794
  | _ + 6 => 9554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem nbr_ok_z14 : ∀ slot, sexticMatchesMask .z14 (nbrOf_z14 slot) (cmask6_z14 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_z14, cmask6_z14]; rfl
  | 1 => dsimp only [nbrOf_z14, cmask6_z14]; rfl
  | 2 => dsimp only [nbrOf_z14, cmask6_z14]; rfl
  | 3 => dsimp only [nbrOf_z14, cmask6_z14]; rfl
  | 4 => dsimp only [nbrOf_z14, cmask6_z14]; rfl
  | 5 => dsimp only [nbrOf_z14, cmask6_z14]; rfl
  | _ + 6 => dsimp only [nbrOf_z14, cmask6_z14]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem base6_z14 : ∀ slot, HasSimpleThreeDecomp 14 (sexticAdjT 14 (nbrOf_z14 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_29
  | 1 => exact soDecomp_30
  | 2 => exact soDecomp_31
  | 3 => exact soDecomp_32
  | 4 => exact soDecomp_33
  | 5 => exact soDecomp_34
  | _ + 6 => exact soDecomp_35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def entries6_z14 : List FastEntry := [⟨14350, 0, 0⟩, ⟨13334, 1, 0⟩, ⟨11290, 4, 0⟩, ⟨7196, 6, 1⟩, ⟨12838, 2, 0⟩, ⟨10794, 5, 0⟩, ⟨6700, 4, 1⟩, ⟨9778, 0, 2⟩, ⟨5684, 3, 2⟩, ⟨3640, 2, 2⟩, ⟨12614, 3, 0⟩, ⟨10570, 2, 1⟩, ⟨6476, 1, 1⟩, ⟨9554, 6, 0⟩, ⟨3416, 3, 1⟩, ⟨9058, 4, 2⟩, ⟨4964, 6, 2⟩, ⟨2920, 0, 1⟩, ⟨1904, 1, 2⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem dispatch6_z14 (mask : Nat)
    (h_inv : isInvClosedMask .z14 mask = true)
    (h_val : isValidMask .z14 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z14.order (maskAdj .z14 mask) :=
  dispatch6_fast .z14 reps_z14 nbrOf_z14 cmask6_z14 autF_z14 autG_z14 entries6_z14 rfl rfl auts_ok_z14 nbr_ok_z14 rfl rfl base6_z14 mask h_inv h_val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def reps_z15 : List Nat := [1, 2, 3, 4, 5, 6, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def autF_z15 : Nat → BTree Nat
  | 0 => (.nd (packN8 0 8 4 12 2 10 6 14) (.nd (packN4 1 9 5 13) (.nd (packN2 3 11) (.lf 7))))
  | 1 => (.nd (packN8 0 11 13 9 14 10 12 8) (.nd (packN4 7 3 5 1) (.nd (packN2 6 2) (.lf 4))))
  | 2 => (.nd (packN8 0 2 1 3 8 10 9 11) (.nd (packN4 4 6 5 7) (.nd (packN2 12 14) (.lf 13))))
  | _ + 3 => (.nd (packN8 0 1 8 9 4 5 12 13) (.nd (packN4 2 3 10 11) (.nd (packN2 6 7) (.lf 14))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def autG_z15 : Nat → BTree Nat
  | 0 => (.nd (packN8 0 8 4 12 2 10 6 14) (.nd (packN4 1 9 5 13) (.nd (packN2 3 11) (.lf 7))))
  | 1 => (.nd (packN8 0 14 7 6 11 10 3 2) (.nd (packN4 13 12 5 4) (.nd (packN2 9 8) (.lf 1))))
  | 2 => (.nd (packN8 0 2 1 3 8 10 9 11) (.nd (packN4 4 6 5 7) (.nd (packN2 12 14) (.lf 13))))
  | _ + 3 => (.nd (packN8 0 4 2 6 1 5 3 7) (.nd (packN4 8 12 10 14) (.nd (packN2 9 13) (.lf 11))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem auts_ok_z15 : ∀ a, validModelAut .z15 (autF_z15 a) (autG_z15 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z15, autG_z15]; rfl
  | 1 => dsimp only [autF_z15, autG_z15]; rfl
  | 2 => dsimp only [autF_z15, autG_z15]; rfl
  | _ + 3 => dsimp only [autF_z15, autG_z15]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def horOf_z15 : Nat → BTree Nat
  | 0 => sfHor_35
  | 1 => sfHor_36
  | 2 => sfHor_37
  | 3 => sfHor_38
  | 4 => sfHor_39
  | _ + 5 => sfHor_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def twOf_z15 : Nat → Fin 15 → BTree Nat
  | 0 => sfTwOf_35
  | 1 => sfTwOf_36
  | 2 => sfTwOf_37
  | 3 => sfTwOf_38
  | 4 => sfTwOf_39
  | _ + 5 => sfTwOf_40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def cmask4_z15 : Nat → Nat
  | 0 => 24582
  | 1 => 20490
  | 2 => 18450
  | 3 => 17442
  | 4 => 16962
  | _ + 5 => 5160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem hor_ok_z15 : ∀ slot, horMatchesMask .z15 (horOf_z15 slot) (cmask4_z15 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_z15, cmask4_z15]; rfl
  | 1 => dsimp only [horOf_z15, cmask4_z15]; rfl
  | 2 => dsimp only [horOf_z15, cmask4_z15]; rfl
  | 3 => dsimp only [horOf_z15, cmask4_z15]; rfl
  | 4 => dsimp only [horOf_z15, cmask4_z15]; rfl
  | _ + 5 => dsimp only [horOf_z15, cmask4_z15]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem tw_ok_z15 : ∀ slot (t' : Fin 15), allLt 15 (fun x => Nat.beq ((twOf_z15 slot t').get x % 15) (SmallModel.z15.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 15, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 := by decide
  match slot with
  | 0 => dsimp only [twOf_z15]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 1 => dsimp only [twOf_z15]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 2 => dsimp only [twOf_z15]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 3 => dsimp only [twOf_z15]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 4 => dsimp only [twOf_z15]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 5 => dsimp only [twOf_z15]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem base4_z15 : ∀ slot (t' : Fin 15) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 15) (layeredAdj m' 15 SmallModel.z15.order_pos (horAdjT 15 (horOf_z15 slot)) (twistFnT 15 (twOf_z15 slot t') SmallModel.z15.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_35_all t' m' hm'
  | 1 => exact sfFibre_36_all t' m' hm'
  | 2 => exact sfFibre_37_all t' m' hm'
  | 3 => exact sfFibre_38_all t' m' hm'
  | 4 => exact sfFibre_39_all t' m' hm'
  | _ + 5 => exact sfFibre_40_all t' m' hm'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def entries4_z15 : List FastEntry := [⟨24582, 0, 0⟩, ⟨20490, 1, 0⟩, ⟨12300, 4, 1⟩, ⟨18450, 2, 0⟩, ⟨10260, 0, 1⟩, ⟨6168, 1, 2⟩, ⟨17442, 3, 0⟩, ⟨9252, 3, 1⟩, ⟨5160, 5, 0⟩, ⟨3120, 3, 2⟩, ⟨16962, 4, 0⟩, ⟨8772, 1, 1⟩, ⟨2640, 4, 2⟩, ⟨1632, 5, 3⟩, ⟨16770, 0, 3⟩, ⟨8580, 2, 3⟩, ⟨4488, 4, 3⟩, ⟨2448, 0, 2⟩, ⟨1440, 3, 3⟩, ⟨960, 1, 3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem dispatch4_z15 (mask : Nat) (t : Fin 15) (m : Nat)
    (h_inv : isInvClosedMask .z15 mask = true)
    (h_val : isValidMask .z15 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 15)
      (layeredAdj m 15 SmallModel.z15.order_pos (maskAdj .z15 mask) (fun x => SmallModel.z15.add x t)) :=
  dispatch4_fast .z15 reps_z15 horOf_z15 twOf_z15 cmask4_z15 autF_z15 autG_z15 entries4_z15 rfl rfl auts_ok_z15 hor_ok_z15 rfl rfl tw_ok_z15 base4_z15 mask t m h_inv h_val hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def nbrOf_z15 : Nat → BTree Nat
  | 0 => soNbr_36
  | 1 => soNbr_37
  | 2 => soNbr_38
  | 3 => soNbr_39
  | 4 => soNbr_40
  | 5 => soNbr_41
  | 6 => soNbr_42
  | 7 => soNbr_43
  | 8 => soNbr_44
  | 9 => soNbr_45
  | _ + 10 => soNbr_46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def cmask6_z15 : Nat → Nat
  | 0 => 28686
  | 1 => 26646
  | 2 => 25638
  | 3 => 25158
  | 4 => 22554
  | 5 => 21546
  | 6 => 21066
  | 7 => 19506
  | 8 => 19026
  | 9 => 18018
  | _ + 10 => 5736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem nbr_ok_z15 : ∀ slot, sexticMatchesMask .z15 (nbrOf_z15 slot) (cmask6_z15 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | 1 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | 2 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | 3 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | 4 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | 5 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | 6 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | 7 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | 8 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | 9 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
  | _ + 10 => dsimp only [nbrOf_z15, cmask6_z15]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem base6_z15 : ∀ slot, HasSimpleThreeDecomp 15 (sexticAdjT 15 (nbrOf_z15 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_36
  | 1 => exact soDecomp_37
  | 2 => exact soDecomp_38
  | 3 => exact soDecomp_39
  | 4 => exact soDecomp_40
  | 5 => exact soDecomp_41
  | 6 => exact soDecomp_42
  | 7 => exact soDecomp_43
  | 8 => exact soDecomp_44
  | 9 => exact soDecomp_45
  | _ + 10 => exact soDecomp_46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def entries6_z15 : List FastEntry := [⟨28686, 0, 0⟩, ⟨26646, 1, 0⟩, ⟨22554, 4, 0⟩, ⟨14364, 3, 1⟩, ⟨25638, 2, 0⟩, ⟨21546, 5, 0⟩, ⟨13356, 9, 1⟩, ⟨19506, 7, 0⟩, ⟨11316, 2, 1⟩, ⟨7224, 5, 2⟩, ⟨25158, 3, 0⟩, ⟨21066, 6, 0⟩, ⟨12876, 6, 1⟩, ⟨19026, 8, 0⟩, ⟨10836, 0, 1⟩, ⟨6744, 6, 2⟩, ⟨18018, 9, 0⟩, ⟨9828, 5, 1⟩, ⟨5736, 10, 0⟩, ⟨3696, 9, 2⟩, ⟨24966, 1, 3⟩, ⟨20874, 3, 3⟩, ⟨12684, 8, 3⟩, ⟨18834, 1, 2⟩, ⟨10644, 1, 1⟩, ⟨6552, 0, 2⟩, ⟨17826, 2, 3⟩, ⟨9636, 7, 3⟩, ⟨5544, 9, 3⟩, ⟨3504, 2, 2⟩, ⟨17346, 0, 3⟩, ⟨9156, 4, 3⟩, ⟨5064, 6, 3⟩, ⟨3024, 3, 2⟩, ⟨2016, 5, 3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem dispatch6_z15 (mask : Nat)
    (h_inv : isInvClosedMask .z15 mask = true)
    (h_val : isValidMask .z15 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z15.order (maskAdj .z15 mask) :=
  dispatch6_fast .z15 reps_z15 nbrOf_z15 cmask6_z15 autF_z15 autG_z15 entries6_z15 rfl rfl auts_ok_z15 nbr_ok_z15 rfl rfl base6_z15 mask h_inv h_val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def reps_z16 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def autF_z16 : Nat → BTree Nat
  | 0 => (.nd (packN8 0 8 4 12 2 10 6 14) (packN8 1 9 5 13 3 11 7 15))
  | 1 => (.nd (packN8 0 8 4 12 10 2 14 6) (packN8 5 13 9 1 15 7 3 11))
  | 2 => (.nd (packN8 0 8 12 4 6 14 2 10) (packN8 3 11 15 7 9 1 5 13))
  | _ + 3 => (.nd (packN8 0 8 12 4 14 6 10 2) (packN8 7 15 3 11 5 13 1 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def autG_z16 : Nat → BTree Nat
  | 0 => (.nd (packN8 0 8 4 12 2 10 6 14) (packN8 1 9 5 13 3 11 7 15))
  | 1 => (.nd (packN8 0 8 4 12 10 2 14 6) (packN8 13 5 1 9 7 15 11 3))
  | 2 => (.nd (packN8 0 8 12 4 6 14 2 10) (packN8 11 3 7 15 1 9 13 5))
  | _ + 3 => (.nd (packN8 0 8 12 4 14 6 10 2) (packN8 7 15 3 11 5 13 1 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem auts_ok_z16 : ∀ a, validModelAut .z16 (autF_z16 a) (autG_z16 a) = true := by
  intro a; match a with
  | 0 => dsimp only [autF_z16, autG_z16]; rfl
  | 1 => dsimp only [autF_z16, autG_z16]; rfl
  | 2 => dsimp only [autF_z16, autG_z16]; rfl
  | _ + 3 => dsimp only [autF_z16, autG_z16]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def horOf_z16 : Nat → BTree Nat
  | 0 => sfHor_48
  | 1 => sfHor_49
  | 2 => sfHor_50
  | 3 => sfHor_51
  | _ + 4 => sfHor_52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def twOf_z16 : Nat → Fin 16 → BTree Nat
  | 0 => sfTwOf_48
  | 1 => sfTwOf_49
  | 2 => sfTwOf_50
  | 3 => sfTwOf_51
  | _ + 4 => sfTwOf_52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def cmask4_z16 : Nat → Nat
  | 0 => 49158
  | 1 => 40970
  | 2 => 36882
  | 3 => 33858
  | _ + 4 => 33410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem hor_ok_z16 : ∀ slot, horMatchesMask .z16 (horOf_z16 slot) (cmask4_z16 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [horOf_z16, cmask4_z16]; rfl
  | 1 => dsimp only [horOf_z16, cmask4_z16]; rfl
  | 2 => dsimp only [horOf_z16, cmask4_z16]; rfl
  | 3 => dsimp only [horOf_z16, cmask4_z16]; rfl
  | _ + 4 => dsimp only [horOf_z16, cmask4_z16]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem tw_ok_z16 : ∀ slot (t' : Fin 16), allLt 16 (fun x => Nat.beq ((twOf_z16 slot t').get x % 16) (SmallModel.z16.addNat x t'.val)) = true := by
  intro slot t'
  have ht : ∀ y : Fin 16, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 := by decide
  match slot with
  | 0 => dsimp only [twOf_z16]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 1 => dsimp only [twOf_z16]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 2 => dsimp only [twOf_z16]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | 3 => dsimp only [twOf_z16]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 4 => dsimp only [twOf_z16]; rcases ht t' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem base4_z16 : ∀ slot (t' : Fin 16) (m' : Nat), (if t'.val = 0 then 3 ≤ m' else 2 ≤ m') →
    HasSimpleThreeDecomp (m' * 16) (layeredAdj m' 16 SmallModel.z16.order_pos (horAdjT 16 (horOf_z16 slot)) (twistFnT 16 (twOf_z16 slot t') SmallModel.z16.order_pos)) := by
  intro slot t' m' hm'
  match slot with
  | 0 => exact sfFibre_48_all t' m' hm'
  | 1 => exact sfFibre_49_all t' m' hm'
  | 2 => exact sfFibre_50_all t' m' hm'
  | 3 => exact sfFibre_51_all t' m' hm'
  | _ + 4 => exact sfFibre_52_all t' m' hm'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def entries4_z16 : List FastEntry := [⟨49158, 0, 0⟩, ⟨40970, 1, 0⟩, ⟨24588, 3, 1⟩, ⟨36882, 2, 0⟩, ⟨12312, 2, 1⟩, ⟨34850, 1, 2⟩, ⟨18468, 3, 2⟩, ⟨10280, 4, 2⟩, ⟨6192, 2, 2⟩, ⟨33858, 3, 0⟩, ⟨9288, 0, 1⟩, ⟨3168, 0, 2⟩, ⟨33410, 4, 0⟩, ⟨17028, 0, 3⟩, ⟨8840, 1, 1⟩, ⟨4752, 2, 3⟩, ⟨2720, 1, 3⟩, ⟨1728, 3, 3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem dispatch4_z16 (mask : Nat) (t : Fin 16) (m : Nat)
    (h_inv : isInvClosedMask .z16 mask = true)
    (h_val : isValidMask .z16 4 mask = true)
    (hm : if t.val = 0 then 3 ≤ m else 2 ≤ m) :
    HasSimpleThreeDecomp (m * 16)
      (layeredAdj m 16 SmallModel.z16.order_pos (maskAdj .z16 mask) (fun x => SmallModel.z16.add x t)) :=
  dispatch4_fast .z16 reps_z16 horOf_z16 twOf_z16 cmask4_z16 autF_z16 autG_z16 entries4_z16 rfl rfl auts_ok_z16 hor_ok_z16 rfl rfl tw_ok_z16 base4_z16 mask t m h_inv h_val hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def nbrOf_z16 : Nat → BTree Nat
  | 0 => soNbr_79
  | 1 => soNbr_80
  | 2 => soNbr_81
  | 3 => soNbr_82
  | 4 => soNbr_83
  | 5 => soNbr_84
  | 6 => soNbr_85
  | 7 => soNbr_86
  | 8 => soNbr_87
  | _ + 9 => soNbr_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def cmask6_z16 : Nat → Nat
  | 0 => 57358
  | 1 => 53270
  | 2 => 51238
  | 3 => 50246
  | 4 => 49798
  | 5 => 45082
  | 6 => 43050
  | 7 => 37970
  | 8 => 37522
  | _ + 9 => 34498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem nbr_ok_z16 : ∀ slot, sexticMatchesMask .z16 (nbrOf_z16 slot) (cmask6_z16 slot) = true := by
  intro slot; match slot with
  | 0 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
  | 1 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
  | 2 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
  | 3 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
  | 4 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
  | 5 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
  | 6 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
  | 7 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
  | 8 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
  | _ + 9 => dsimp only [nbrOf_z16, cmask6_z16]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem base6_z16 : ∀ slot, HasSimpleThreeDecomp 16 (sexticAdjT 16 (nbrOf_z16 slot)) := by
  intro slot
  match slot with
  | 0 => exact soDecomp_79
  | 1 => exact soDecomp_80
  | 2 => exact soDecomp_81
  | 3 => exact soDecomp_82
  | 4 => exact soDecomp_83
  | 5 => exact soDecomp_84
  | 6 => exact soDecomp_85
  | 7 => exact soDecomp_86
  | 8 => exact soDecomp_87
  | _ + 9 => exact soDecomp_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def entries6_z16 : List FastEntry := [⟨57358, 0, 0⟩, ⟨53270, 1, 0⟩, ⟨45082, 5, 0⟩, ⟨28700, 7, 1⟩, ⟨51238, 2, 0⟩, ⟨43050, 6, 0⟩, ⟨26668, 9, 2⟩, ⟨38962, 5, 2⟩, ⟨22580, 7, 2⟩, ⟨14392, 8, 2⟩, ⟨50246, 3, 0⟩, ⟨42058, 2, 1⟩, ⟨25676, 3, 1⟩, ⟨37970, 7, 0⟩, ⟨13400, 1, 1⟩, ⟨35938, 0, 2⟩, ⟨19556, 3, 2⟩, ⟨11368, 4, 2⟩, ⟨7280, 1, 2⟩, ⟨49798, 4, 0⟩, ⟨41610, 6, 1⟩, ⟨25228, 2, 3⟩, ⟨37522, 8, 0⟩, ⟨21140, 1, 3⟩, ⟨12952, 5, 1⟩, ⟨35490, 6, 2⟩, ⟨19108, 0, 3⟩, ⟨10920, 6, 3⟩, ⟨6832, 5, 3⟩, ⟨34498, 9, 0⟩, ⟨18116, 3, 3⟩, ⟨9928, 0, 1⟩, ⟨5840, 7, 3⟩, ⟨3808, 2, 2⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem dispatch6_z16 (mask : Nat)
    (h_inv : isInvClosedMask .z16 mask = true)
    (h_val : isValidMask .z16 6 mask = true) :
    HasSimpleThreeDecomp SmallModel.z16.order (maskAdj .z16 mask) :=
  dispatch6_fast .z16 reps_z16 nbrOf_z16 cmask6_z16 autF_z16 autG_z16 entries6_z16 rfl rfl auts_ok_z16 nbr_ok_z16 rfl rfl base6_z16 mask h_inv h_val

end SmallDispatch
end AlspachSixReg
