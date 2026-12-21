import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Inv0
import Conjectures.Erdos.Oai14OrderWitness.Inv1
import Conjectures.Erdos.Oai14OrderWitness.Inv3
/-
SPDX-License-Identifier: Apache-2.0

Checked intervals for tags 0 and 3, marked sum.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def z261TagCode := markedList 1 220 225 0 59 library1 [0x1bab01bab020690206901e7101e71022660226601e0a01e0a00836003f300835003f202c5c02c5c02c5c02c5c00c2b00c2b0004600046000ea000ea001df001df000ab000ab000000000000000000000000000000000000000000cca0000000cc900000,0x1cb601cb602e0d02e0d02ce302ce302ecc02ecc02ddf02ddf00cba0083600cb90083502c5c02c5c02c5c02c5c0107c0107c001e4001e4002520025200441004410015e0015e000000000000000000000000000000000000000001a5600cca01a5500cc9,0x1dd401dd40383803838037a9037a90374f0374f037e7037e70118200cba0118200cb902c5c02c5c02c5c02c5c016e0016e00070300703007620076200a1500a150061f0061f0020700207002070020700000000000000000000028b001a56028af01a55,0x1ef601ef603e1c03e1c03e0e03e0e03dc603dc603ca003ca00119b011820119b0118202c5c02c5c02c5c02c5c01fdc01fdc0103201032010e1010e1012400124000f4900f4900558005580055800558004f900000004f900000037e4028b0037e4028af,0x2b1602b1601db101db101ec801ec801f1501f1501b0f01b0f008dc008dc008dc008dc00a58004f900a57004f9037e4037e4037e4037e4008a8008a8000980009800330003300007900079002c9002c900c2b00c2b0000000000000000000000000000000000000000000000000000000000000101c000000101c00000]
set_option maxRecDepth 32000 in
def z261Tag : Cache z261TagCode := fromSum (Eq.refl (1+z261TagCode))

def z261M : Nat := 0x3eb00002000000003cd00002000000003a90000200000000378000020000000035005c32000200003340569200020000303053a2000200002e804f02000200002c404be20002000000004900000200000000453000020000000042b00002000000003eb00002000000003cd00002000000003a9000020000000037800002000000003500000200000000334000020000000030300002000000002e800002000000002c40000200000000298000020000000028e0000200000000277000020000000024b0000200000000239000020000000021d000020000000020f00002000000001e300002000000001df00002000000001c300002000000001a600002000000001a80000200000000189000020000000017f000020000000016700002000000001600000200000000140000020000000013d00002000000001360000200000000115000020000000011a000020000000010a00002000000000fa00002000000000f100002000000000e800002000000000dd00002000000000ce00002000000000c300002000000000c500002000000000ac00002000000000bc00002000000000a400002000000000a9000020000000009500002000000000920000200000000084000020000000008c000020000000007e00002000000000780000200000000079000020000000006e00002000000000690000200000000062000020000000006400002000000000610000200000000057000020000000004d0000200000000054000020000000004c00002000000000480000200000000046000020000000004f0000200000000038000020000000003c000020000000003a000020000000003a0000200000000032000020000000003600002000000000320000200000000030000020000000002b000020000000002a000020000000002900002000000000260000200000000028000020000000001d0000200000000027000020000000001c000020000000001f000020000000001c000020000000002200002000000000180000200000000014000020000000001a000020000000001600002000000000190000200000000014000020000000001500002000000000120000200000000013000020000000001100002000000000130000200000000010000020000000000f000020000000000c00002000000000130000200000000009000020000000000c000020000000000d000020000000000c000020000000000a000020000000000a000020000000000c00002000000000080000200000000009000020000000000800002000000000080000200000000009000020000000000600002000000000060000200000000009000020000000000700002000000000060000200000000008000020000000000700002000000000030000200000000007000020000000000400002000000000020000200000000005000020000000000600002000000000030000200000000003000020000000000500002000000000020000200000000004000020000000000400002000000000030000200000000001000020000000000500002000000000030000200000000003000020000000000400002000000000010000200000000001000020000000000300002000000000010000200000000002000020000000000200002000000000040000200000000000000020000000000100002000000000010000200000000001000020000000000200002000000000010000200000000002000020000000000000002000000000030000200000000000000020000000000200002000000000010000200000000000000020000000000000002000000000010000200000000000000020000000000100002000000000020000200000000002000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000020000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000100002000
def z261R : Nat := 0x1ae006d001b8006e801ba006e001b6d16d351b2d6
def z261TCode := makeCrate false 27827 16 2 z261Tag.val
set_option maxRecDepth 32000 in
def z261T : Cache z261TCode := fromSum (Eq.refl (1+z261TCode))

def z261UCode := makeCrate true 27827 16 7 (fetch false z261M shelves0)
set_option maxRecDepth 32000 in
def z261U : Cache z261UCode := fromSum (Eq.refl (1+z261UCode))

def z261VCode := makeCrate true 27827 13 4 (fetch true z261M shelves3)
set_option maxRecDepth 32000 in
def z261V : Cache z261VCode := fromSum (Eq.refl (1+z261VCode))

def z261B : Bundle := ⟨27827,2,7,4,z261T.val,z261U.val,z261V.val⟩

def z261J := schedule true z261B
set_option maxRecDepth 32000 in
theorem z261P : patrol ⟨0,3,true⟩ ⟨220,225,0,59,0,260⟩ z261M z261R z261B 1243532976 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C0 : intervalOK 27827 z261J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C1 : intervalOK 27827 z261J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C2 : intervalOK 27827 z261J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C3 : intervalOK 27827 z261J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C4 : intervalOK 27827 z261J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C5 : intervalOK 27827 z261J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C6 : intervalOK 27827 z261J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C7 : intervalOK 27827 z261J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C8 : intervalOK 27827 z261J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C9 : intervalOK 27827 z261J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C10 : intervalOK 27827 z261J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C11 : intervalOK 27827 z261J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C12 : intervalOK 27827 z261J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C13 : intervalOK 27827 z261J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C14 : intervalOK 27827 z261J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C15 : intervalOK 27827 z261J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C16 : intervalOK 27827 z261J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C17 : intervalOK 27827 z261J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C18 : intervalOK 27827 z261J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C19 : intervalOK 27827 z261J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C20 : intervalOK 27827 z261J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C21 : intervalOK 27827 z261J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C22 : intervalOK 27827 z261J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C23 : intervalOK 27827 z261J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C24 : intervalOK 27827 z261J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C25 : intervalOK 27827 z261J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C26 : intervalOK 27827 z261J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C27 : intervalOK 27827 z261J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C28 : intervalOK 27827 z261J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C29 : intervalOK 27827 z261J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C30 : intervalOK 27827 z261J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C31 : intervalOK 27827 z261J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C32 : intervalOK 27827 z261J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C33 : intervalOK 27827 z261J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C34 : intervalOK 27827 z261J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C35 : intervalOK 27827 z261J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C36 : intervalOK 27827 z261J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C37 : intervalOK 27827 z261J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C38 : intervalOK 27827 z261J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C39 : intervalOK 27827 z261J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C40 : intervalOK 27827 z261J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C41 : intervalOK 27827 z261J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C42 : intervalOK 27827 z261J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C43 : intervalOK 27827 z261J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C44 : intervalOK 27827 z261J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C45 : intervalOK 27827 z261J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C46 : intervalOK 27827 z261J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C47 : intervalOK 27827 z261J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C48 : intervalOK 27827 z261J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C49 : intervalOK 27827 z261J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C50 : intervalOK 27827 z261J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C51 : intervalOK 27827 z261J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C52 : intervalOK 27827 z261J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C53 : intervalOK 27827 z261J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C54 : intervalOK 27827 z261J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C55 : intervalOK 27827 z261J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C56 : intervalOK 27827 z261J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C57 : intervalOK 27827 z261J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C58 : intervalOK 27827 z261J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C59 : intervalOK 27827 z261J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C60 : intervalOK 27827 z261J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C61 : intervalOK 27827 z261J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C62 : intervalOK 27827 z261J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C63 : intervalOK 27827 z261J 1134000000 1152000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C64 : intervalOK 27827 z261J 1152000000 1170000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C65 : intervalOK 27827 z261J 1170000000 1188000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C66 : intervalOK 27827 z261J 1188000000 1206000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C67 : intervalOK 27827 z261J 1206000000 1224000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C68 : intervalOK 27827 z261J 1224000000 1242000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z261C69 : intervalOK 27827 z261J 1242000000 1243532976 = true := by decide +kernel

theorem z261Part0 : Scan 27827 z261J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z261C0) (Scan.part z261C1)) (Scan.join (Scan.part z261C2) (Scan.part z261C3))) (Scan.join (Scan.join (Scan.part z261C4) (Scan.part z261C5)) (Scan.join (Scan.part z261C6) (Scan.part z261C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z261C8) (Scan.part z261C9)) (Scan.join (Scan.part z261C10) (Scan.part z261C11))) (Scan.join (Scan.join (Scan.part z261C12) (Scan.part z261C13)) (Scan.join (Scan.part z261C14) (Scan.part z261C15)))))
theorem z261Part16 : Scan 27827 z261J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z261C16) (Scan.part z261C17)) (Scan.join (Scan.part z261C18) (Scan.part z261C19))) (Scan.join (Scan.join (Scan.part z261C20) (Scan.part z261C21)) (Scan.join (Scan.part z261C22) (Scan.part z261C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z261C24) (Scan.part z261C25)) (Scan.join (Scan.part z261C26) (Scan.part z261C27))) (Scan.join (Scan.join (Scan.part z261C28) (Scan.part z261C29)) (Scan.join (Scan.part z261C30) (Scan.part z261C31)))))
theorem z261Part32 : Scan 27827 z261J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z261C32) (Scan.part z261C33)) (Scan.join (Scan.part z261C34) (Scan.part z261C35))) (Scan.join (Scan.join (Scan.part z261C36) (Scan.part z261C37)) (Scan.join (Scan.part z261C38) (Scan.part z261C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z261C40) (Scan.part z261C41)) (Scan.join (Scan.part z261C42) (Scan.part z261C43))) (Scan.join (Scan.join (Scan.part z261C44) (Scan.part z261C45)) (Scan.join (Scan.part z261C46) (Scan.part z261C47)))))
theorem z261Part48 : Scan 27827 z261J 864000000 1152000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z261C48) (Scan.part z261C49)) (Scan.join (Scan.part z261C50) (Scan.part z261C51))) (Scan.join (Scan.join (Scan.part z261C52) (Scan.part z261C53)) (Scan.join (Scan.part z261C54) (Scan.part z261C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z261C56) (Scan.part z261C57)) (Scan.join (Scan.part z261C58) (Scan.part z261C59))) (Scan.join (Scan.join (Scan.part z261C60) (Scan.part z261C61)) (Scan.join (Scan.part z261C62) (Scan.part z261C63)))))
theorem z261Part64 : Scan 27827 z261J 1152000000 1243532976 :=
  (Scan.join (Scan.join (Scan.part z261C64) (Scan.join (Scan.part z261C65) (Scan.part z261C66))) (Scan.join (Scan.part z261C67) (Scan.join (Scan.part z261C68) (Scan.part z261C69))))
theorem z261Passed : Scan 27827 z261J 0 1243532976 :=
  (Scan.join (Scan.join z261Part0 z261Part16) (Scan.join z261Part32 (Scan.join z261Part48 z261Part64)))

theorem z262Tail : beyond ⟨0,3,true⟩ ⟨220,225,59,8192,0,260⟩ = true := by decide +kernel

end
end OrderTriple.Witness
