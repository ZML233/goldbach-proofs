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

def z259TagCode := markedList 1 214 220 0 85 library1 [0x37b8037b8037740377403ac7034c001bf201bf201bf201bf200dff00dff006df006df009bd009100137500c7c00000000000000000000019a101097019a101096,0x3da203da203de403de403ddf03dc001bf201bf201bf201bf2012b7012b700fb500fb5012b6011ff01dd1016700032200000003220000002335019a102335019a1,0x18350183501d2a01d2a01ffe01f4c02a0c02248006840032200684003220233502335023350233500e7f00e7f003e2003e20009a0009a00454004340020a0020a0000000000000000000000a260000000a2600000,0x1b6501b6502b9202b9202ccd02ccd032a90308a00a1a0068400a1900684023350233502335023350118e0118e0054c0054c0020c0020c00840006a4007670020a00000000000000000000014e700a26014e600a26,0x1db301db30365303653036f5036f50393c0393c00de600a1a00de500a1902335023350233502335014b6014b600a3800a380072e0072e00e9b00ce800f5500767000000000000000000000204b014e70204b014e6,0x1f1d01f1d03d8b03d8b03db203db203d5103d5100df900de600df900de5023350233502335023350180f0180f0135a0135a010a0010a00175d0158f01a2b011c4003f300000003f20000002c5c0204b02c5c0204b]
set_option maxRecDepth 32000 in
def z259Tag : Cache z259TagCode := fromSum (Eq.refl (1+z259TagCode))

def z259M : Nat := 0x334000020000000030300002000000002e800002000000002c40000200000000298049020002000028e0453200020000277042b20002000024b03eb20002000023903cd20002000021d03a9200020000000037800002000000003500000200000000334000020000000030300002000000002e800002000000002c40000200000000298000020000000028e0000200000000277000020000000024b0000200000000239000020000000021d000020000000020f00002000000001e300002000000001df00002000000001c300002000000001a600002000000001a80000200000000189000020000000017f000020000000016700002000000001600000200000000140000020000000013d00002000000001360000200000000115000020000000011a000020000000010a00002000000000fa00002000000000f100002000000000e800002000000000dd00002000000000ce00002000000000c300002000000000c500002000000000ac00002000000000bc00002000000000a400002000000000a9000020000000009500002000000000920000200000000084000020000000008c000020000000007e00002000000000780000200000000079000020000000006e00002000000000690000200000000062000020000000006400002000000000610000200000000057000020000000004d0000200000000054000020000000004c00002000000000480000200000000046000020000000004f0000200000000038000020000000003c000020000000003a000020000000003a0000200000000032000020000000003600002000000000320000200000000030000020000000002b000020000000002a000020000000002900002000000000260000200000000028000020000000001d0000200000000027000020000000001c000020000000001f000020000000001c000020000000002200002000000000180000200000000014000020000000001a000020000000001600002000000000190000200000000014000020000000001500002000000000120000200000000013000020000000001100002000000000130000200000000010000020000000000f000020000000000c00002000000000130000200000000009000020000000000c000020000000000d000020000000000c000020000000000a000020000000000a000020000000000c00002000000000080000200000000009000020000000000800002000000000080000200000000009000020000000000600002000000000060000200000000009000020000000000700002000000000060000200000000008000020000000000700002000000000030000200000000007000020000000000400002000000000020000200000000005000020000000000600002000000000030000200000000003000020000000000500002000000000020000200000000004000020000000000400002000000000030000200000000001000020000000000500002000000000030000200000000003000020000000000400002000000000010000200000000001000020000000000300002000000000010000200000000002000020000000000200002000000000040000200000000000000020000000000100002000000000010000200000000001000020000000000200002000000000010000200000000002000020000000000000002000000000030000200000000000000020000000000200002000000000010000200000000000000020000000000000002000000000010000200000000000000020000000000100002000000000020000200000000002000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000020000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000100002000
def z259R : Nat := 0x69001aa006b801b0006c001ae006b001aacb6a339a6d0
def z259TCode := makeCrate false 24203 16 5 z259Tag.val
set_option maxRecDepth 32000 in
def z259T : Cache z259TCode := fromSum (Eq.refl (1+z259TCode))

def z259UCode := makeCrate true 24203 15 7 (fetch false z259M shelves0)
set_option maxRecDepth 32000 in
def z259U : Cache z259UCode := fromSum (Eq.refl (1+z259UCode))

def z259VCode := makeCrate true 24203 13 4 (fetch true z259M shelves3)
set_option maxRecDepth 32000 in
def z259V : Cache z259VCode := fromSum (Eq.refl (1+z259VCode))

def z259B : Bundle := ⟨24203,5,7,4,z259T.val,z259U.val,z259V.val⟩

def z259J := schedule true z259B
set_option maxRecDepth 32000 in
theorem z259P : patrol ⟨0,3,true⟩ ⟨214,220,0,85,0,260⟩ z259M z259R z259B 1589919273 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C0 : intervalOK 24203 z259J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C1 : intervalOK 24203 z259J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C2 : intervalOK 24203 z259J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C3 : intervalOK 24203 z259J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C4 : intervalOK 24203 z259J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C5 : intervalOK 24203 z259J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C6 : intervalOK 24203 z259J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C7 : intervalOK 24203 z259J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C8 : intervalOK 24203 z259J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C9 : intervalOK 24203 z259J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C10 : intervalOK 24203 z259J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C11 : intervalOK 24203 z259J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C12 : intervalOK 24203 z259J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C13 : intervalOK 24203 z259J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C14 : intervalOK 24203 z259J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C15 : intervalOK 24203 z259J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C16 : intervalOK 24203 z259J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C17 : intervalOK 24203 z259J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C18 : intervalOK 24203 z259J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C19 : intervalOK 24203 z259J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C20 : intervalOK 24203 z259J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C21 : intervalOK 24203 z259J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C22 : intervalOK 24203 z259J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C23 : intervalOK 24203 z259J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C24 : intervalOK 24203 z259J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C25 : intervalOK 24203 z259J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C26 : intervalOK 24203 z259J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C27 : intervalOK 24203 z259J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C28 : intervalOK 24203 z259J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C29 : intervalOK 24203 z259J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C30 : intervalOK 24203 z259J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C31 : intervalOK 24203 z259J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C32 : intervalOK 24203 z259J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C33 : intervalOK 24203 z259J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C34 : intervalOK 24203 z259J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C35 : intervalOK 24203 z259J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C36 : intervalOK 24203 z259J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C37 : intervalOK 24203 z259J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C38 : intervalOK 24203 z259J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C39 : intervalOK 24203 z259J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C40 : intervalOK 24203 z259J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C41 : intervalOK 24203 z259J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C42 : intervalOK 24203 z259J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C43 : intervalOK 24203 z259J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C44 : intervalOK 24203 z259J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C45 : intervalOK 24203 z259J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C46 : intervalOK 24203 z259J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C47 : intervalOK 24203 z259J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C48 : intervalOK 24203 z259J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C49 : intervalOK 24203 z259J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C50 : intervalOK 24203 z259J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C51 : intervalOK 24203 z259J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C52 : intervalOK 24203 z259J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C53 : intervalOK 24203 z259J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C54 : intervalOK 24203 z259J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C55 : intervalOK 24203 z259J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C56 : intervalOK 24203 z259J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C57 : intervalOK 24203 z259J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C58 : intervalOK 24203 z259J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C59 : intervalOK 24203 z259J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C60 : intervalOK 24203 z259J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C61 : intervalOK 24203 z259J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C62 : intervalOK 24203 z259J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C63 : intervalOK 24203 z259J 1134000000 1152000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C64 : intervalOK 24203 z259J 1152000000 1170000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C65 : intervalOK 24203 z259J 1170000000 1188000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C66 : intervalOK 24203 z259J 1188000000 1206000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C67 : intervalOK 24203 z259J 1206000000 1224000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C68 : intervalOK 24203 z259J 1224000000 1242000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C69 : intervalOK 24203 z259J 1242000000 1260000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C70 : intervalOK 24203 z259J 1260000000 1278000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C71 : intervalOK 24203 z259J 1278000000 1296000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C72 : intervalOK 24203 z259J 1296000000 1314000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C73 : intervalOK 24203 z259J 1314000000 1332000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C74 : intervalOK 24203 z259J 1332000000 1350000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C75 : intervalOK 24203 z259J 1350000000 1368000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C76 : intervalOK 24203 z259J 1368000000 1386000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C77 : intervalOK 24203 z259J 1386000000 1404000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C78 : intervalOK 24203 z259J 1404000000 1422000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C79 : intervalOK 24203 z259J 1422000000 1440000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C80 : intervalOK 24203 z259J 1440000000 1458000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C81 : intervalOK 24203 z259J 1458000000 1476000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C82 : intervalOK 24203 z259J 1476000000 1494000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C83 : intervalOK 24203 z259J 1494000000 1512000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C84 : intervalOK 24203 z259J 1512000000 1530000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C85 : intervalOK 24203 z259J 1530000000 1548000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C86 : intervalOK 24203 z259J 1548000000 1566000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C87 : intervalOK 24203 z259J 1566000000 1584000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z259C88 : intervalOK 24203 z259J 1584000000 1589919273 = true := by decide +kernel

theorem z259Part0 : Scan 24203 z259J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z259C0) (Scan.part z259C1)) (Scan.join (Scan.part z259C2) (Scan.part z259C3))) (Scan.join (Scan.join (Scan.part z259C4) (Scan.part z259C5)) (Scan.join (Scan.part z259C6) (Scan.part z259C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z259C8) (Scan.part z259C9)) (Scan.join (Scan.part z259C10) (Scan.part z259C11))) (Scan.join (Scan.join (Scan.part z259C12) (Scan.part z259C13)) (Scan.join (Scan.part z259C14) (Scan.part z259C15)))))
theorem z259Part16 : Scan 24203 z259J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z259C16) (Scan.part z259C17)) (Scan.join (Scan.part z259C18) (Scan.part z259C19))) (Scan.join (Scan.join (Scan.part z259C20) (Scan.part z259C21)) (Scan.join (Scan.part z259C22) (Scan.part z259C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z259C24) (Scan.part z259C25)) (Scan.join (Scan.part z259C26) (Scan.part z259C27))) (Scan.join (Scan.join (Scan.part z259C28) (Scan.part z259C29)) (Scan.join (Scan.part z259C30) (Scan.part z259C31)))))
theorem z259Part32 : Scan 24203 z259J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z259C32) (Scan.part z259C33)) (Scan.join (Scan.part z259C34) (Scan.part z259C35))) (Scan.join (Scan.join (Scan.part z259C36) (Scan.part z259C37)) (Scan.join (Scan.part z259C38) (Scan.part z259C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z259C40) (Scan.part z259C41)) (Scan.join (Scan.part z259C42) (Scan.part z259C43))) (Scan.join (Scan.join (Scan.part z259C44) (Scan.part z259C45)) (Scan.join (Scan.part z259C46) (Scan.part z259C47)))))
theorem z259Part48 : Scan 24203 z259J 864000000 1152000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z259C48) (Scan.part z259C49)) (Scan.join (Scan.part z259C50) (Scan.part z259C51))) (Scan.join (Scan.join (Scan.part z259C52) (Scan.part z259C53)) (Scan.join (Scan.part z259C54) (Scan.part z259C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z259C56) (Scan.part z259C57)) (Scan.join (Scan.part z259C58) (Scan.part z259C59))) (Scan.join (Scan.join (Scan.part z259C60) (Scan.part z259C61)) (Scan.join (Scan.part z259C62) (Scan.part z259C63)))))
theorem z259Part64 : Scan 24203 z259J 1152000000 1440000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z259C64) (Scan.part z259C65)) (Scan.join (Scan.part z259C66) (Scan.part z259C67))) (Scan.join (Scan.join (Scan.part z259C68) (Scan.part z259C69)) (Scan.join (Scan.part z259C70) (Scan.part z259C71)))) (Scan.join (Scan.join (Scan.join (Scan.part z259C72) (Scan.part z259C73)) (Scan.join (Scan.part z259C74) (Scan.part z259C75))) (Scan.join (Scan.join (Scan.part z259C76) (Scan.part z259C77)) (Scan.join (Scan.part z259C78) (Scan.part z259C79)))))
theorem z259Part80 : Scan 24203 z259J 1440000000 1589919273 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z259C80) (Scan.part z259C81)) (Scan.join (Scan.part z259C82) (Scan.part z259C83))) (Scan.join (Scan.join (Scan.part z259C84) (Scan.part z259C85)) (Scan.join (Scan.part z259C86) (Scan.join (Scan.part z259C87) (Scan.part z259C88)))))
theorem z259Passed : Scan 24203 z259J 0 1589919273 :=
  (Scan.join (Scan.join z259Part0 (Scan.join z259Part16 z259Part32)) (Scan.join z259Part48 (Scan.join z259Part64 z259Part80)))

theorem z260Tail : beyond ⟨0,3,true⟩ ⟨214,220,85,8192,0,260⟩ = true := by decide +kernel

end
end OrderTriple.Witness
