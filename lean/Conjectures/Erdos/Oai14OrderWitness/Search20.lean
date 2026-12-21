import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Inv0
import Conjectures.Erdos.Oai14OrderWitness.Inv1
import Conjectures.Erdos.Oai14OrderWitness.Inv3
/-
SPDX-License-Identifier: Apache-2.0

Checked intervals for tags 3 and 0, marked sum.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def z144TagCode := markedList 1 215 220 0 81 library1 [0x3da203da203de403de403ddf03dc001bf201bf201bf201bf2012b7012b700fb500fb5011ff011ff01d1a016700032200000003220000002335019a102335019a1,0x18350183501d2a01d2a01f4c01f4c0295a02248006840032200684003220233502335023350233500e7f00e7f003e2003e20009a0009a00434004340020a0020a0000000000000000000000a260000000a2600000,0x1b6501b6502b9202b9202ccd02ccd032a90308a00a1a0068400a1900684023350233502335023350118e0118e0054c0054c0020c0020c006a4006a4007670020a00000000000000000000014e700a26014e600a26,0x1db301db30365303653036f5036f50393c0393c00de600a1a00de500a1902335023350233502335014b6014b600a3800a380072e0072e00ce800ce800f5500767000000000000000000000204b014e70204b014e6,0x1f1d01f1d03d8b03d8b03db203db203d5103d5100df900de600df900de5023350233502335023350180f0180f0135a0135a010a0010a00158f0158f01a2b011c4003f300000003f20000002c5c0204b02c5c0204b]
set_option maxRecDepth 32000 in
def z144Tag : Cache z144TagCode := fromSum (Eq.refl (1+z144TagCode))

def z144M : Nat := 0x569000020000000053a00002000000004f000002000000004be00002000000004900298200020000453028e20002000042b02772000200003eb024b2000200003cd0239200020000000021d000020000000020f00002000000001e300002000000001df00002000000001c300002000000001a600002000000001a80000200000000189000020000000017f000020000000016700002000000001600000200000000140000020000000013d00002000000001360000200000000115000020000000011a000020000000010a00002000000000fa00002000000000f100002000000000e800002000000000dd00002000000000ce00002000000000c300002000000000c500002000000000ac00002000000000bc00002000000000a400002000000000a9000020000000009500002000000000920000200000000084000020000000008c000020000000007e00002000000000780000200000000079000020000000006e00002000000000690000200000000062000020000000006400002000000000610000200000000057000020000000004d0000200000000054000020000000004c00002000000000480000200000000046000020000000004f0000200000000038000020000000003c000020000000003a000020000000003a0000200000000032000020000000003600002000000000320000200000000030000020000000002b000020000000002a000020000000002900002000000000260000200000000028000020000000001d0000200000000027000020000000001c000020000000001f000020000000001c000020000000002200002000000000180000200000000014000020000000001a000020000000001600002000000000190000200000000014000020000000001500002000000000120000200000000013000020000000001100002000000000130000200000000010000020000000000f000020000000000c00002000000000130000200000000009000020000000000c000020000000000d000020000000000c000020000000000a000020000000000a000020000000000c00002000000000080000200000000009000020000000000800002000000000080000200000000009000020000000000600002000000000060000200000000009000020000000000700002000000000060000200000000008000020000000000700002000000000030000200000000007000020000000000400002000000000020000200000000005000020000000000600002000000000030000200000000003000020000000000500002000000000020000200000000004000020000000000400002000000000030000200000000001000020000000000500002000000000030000200000000003000020000000000400002000000000010000200000000001000020000000000300002000000000010000200000000002000020000000000200002000000000040000200000000000000020000000000100002000000000010000200000000001000020000000000200002000000000010000200000000002000020000000000000002000000000030000200000000000000020000000000200002000000000010000200000000000000020000000000000002000000000010000200000000000000020000000000100002000000000020000200000000002000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000020000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000100002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000
def z144R : Nat := 0x1a4006a801ae006c001b0006b801accc6ab3da8d1
def z144TCode := makeCrate false 22367 16 4 z144Tag.val
set_option maxRecDepth 32000 in
def z144T : Cache z144TCode := fromSum (Eq.refl (1+z144TCode))

def z144UCode := makeCrate true 22367 14 5 (fetch false z144M shelves3)
set_option maxRecDepth 32000 in
def z144U : Cache z144UCode := fromSum (Eq.refl (1+z144UCode))

def z144VCode := makeCrate true 22367 14 5 (fetch true z144M shelves0)
set_option maxRecDepth 32000 in
def z144V : Cache z144VCode := fromSum (Eq.refl (1+z144VCode))

def z144B : Bundle := ⟨22367,4,5,5,z144T.val,z144U.val,z144V.val⟩

def z144J := schedule true z144B
set_option maxRecDepth 32000 in
theorem z144P : patrol ⟨3,0,true⟩ ⟨215,220,0,81,0,260⟩ z144M z144R z144B 1266576109 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C0 : intervalOK 22367 z144J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C1 : intervalOK 22367 z144J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C2 : intervalOK 22367 z144J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C3 : intervalOK 22367 z144J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C4 : intervalOK 22367 z144J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C5 : intervalOK 22367 z144J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C6 : intervalOK 22367 z144J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C7 : intervalOK 22367 z144J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C8 : intervalOK 22367 z144J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C9 : intervalOK 22367 z144J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C10 : intervalOK 22367 z144J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C11 : intervalOK 22367 z144J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C12 : intervalOK 22367 z144J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C13 : intervalOK 22367 z144J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C14 : intervalOK 22367 z144J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C15 : intervalOK 22367 z144J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C16 : intervalOK 22367 z144J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C17 : intervalOK 22367 z144J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C18 : intervalOK 22367 z144J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C19 : intervalOK 22367 z144J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C20 : intervalOK 22367 z144J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C21 : intervalOK 22367 z144J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C22 : intervalOK 22367 z144J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C23 : intervalOK 22367 z144J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C24 : intervalOK 22367 z144J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C25 : intervalOK 22367 z144J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C26 : intervalOK 22367 z144J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C27 : intervalOK 22367 z144J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C28 : intervalOK 22367 z144J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C29 : intervalOK 22367 z144J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C30 : intervalOK 22367 z144J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C31 : intervalOK 22367 z144J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C32 : intervalOK 22367 z144J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C33 : intervalOK 22367 z144J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C34 : intervalOK 22367 z144J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C35 : intervalOK 22367 z144J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C36 : intervalOK 22367 z144J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C37 : intervalOK 22367 z144J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C38 : intervalOK 22367 z144J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C39 : intervalOK 22367 z144J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C40 : intervalOK 22367 z144J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C41 : intervalOK 22367 z144J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C42 : intervalOK 22367 z144J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C43 : intervalOK 22367 z144J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C44 : intervalOK 22367 z144J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C45 : intervalOK 22367 z144J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C46 : intervalOK 22367 z144J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C47 : intervalOK 22367 z144J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C48 : intervalOK 22367 z144J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C49 : intervalOK 22367 z144J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C50 : intervalOK 22367 z144J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C51 : intervalOK 22367 z144J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C52 : intervalOK 22367 z144J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C53 : intervalOK 22367 z144J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C54 : intervalOK 22367 z144J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C55 : intervalOK 22367 z144J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C56 : intervalOK 22367 z144J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C57 : intervalOK 22367 z144J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C58 : intervalOK 22367 z144J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C59 : intervalOK 22367 z144J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C60 : intervalOK 22367 z144J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C61 : intervalOK 22367 z144J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C62 : intervalOK 22367 z144J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C63 : intervalOK 22367 z144J 1134000000 1152000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C64 : intervalOK 22367 z144J 1152000000 1170000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C65 : intervalOK 22367 z144J 1170000000 1188000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C66 : intervalOK 22367 z144J 1188000000 1206000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C67 : intervalOK 22367 z144J 1206000000 1224000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C68 : intervalOK 22367 z144J 1224000000 1242000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C69 : intervalOK 22367 z144J 1242000000 1260000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z144C70 : intervalOK 22367 z144J 1260000000 1266576109 = true := by decide +kernel

theorem z144Part0 : Scan 22367 z144J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z144C0) (Scan.part z144C1)) (Scan.join (Scan.part z144C2) (Scan.part z144C3))) (Scan.join (Scan.join (Scan.part z144C4) (Scan.part z144C5)) (Scan.join (Scan.part z144C6) (Scan.part z144C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z144C8) (Scan.part z144C9)) (Scan.join (Scan.part z144C10) (Scan.part z144C11))) (Scan.join (Scan.join (Scan.part z144C12) (Scan.part z144C13)) (Scan.join (Scan.part z144C14) (Scan.part z144C15)))))
theorem z144Part16 : Scan 22367 z144J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z144C16) (Scan.part z144C17)) (Scan.join (Scan.part z144C18) (Scan.part z144C19))) (Scan.join (Scan.join (Scan.part z144C20) (Scan.part z144C21)) (Scan.join (Scan.part z144C22) (Scan.part z144C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z144C24) (Scan.part z144C25)) (Scan.join (Scan.part z144C26) (Scan.part z144C27))) (Scan.join (Scan.join (Scan.part z144C28) (Scan.part z144C29)) (Scan.join (Scan.part z144C30) (Scan.part z144C31)))))
theorem z144Part32 : Scan 22367 z144J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z144C32) (Scan.part z144C33)) (Scan.join (Scan.part z144C34) (Scan.part z144C35))) (Scan.join (Scan.join (Scan.part z144C36) (Scan.part z144C37)) (Scan.join (Scan.part z144C38) (Scan.part z144C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z144C40) (Scan.part z144C41)) (Scan.join (Scan.part z144C42) (Scan.part z144C43))) (Scan.join (Scan.join (Scan.part z144C44) (Scan.part z144C45)) (Scan.join (Scan.part z144C46) (Scan.part z144C47)))))
theorem z144Part48 : Scan 22367 z144J 864000000 1152000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z144C48) (Scan.part z144C49)) (Scan.join (Scan.part z144C50) (Scan.part z144C51))) (Scan.join (Scan.join (Scan.part z144C52) (Scan.part z144C53)) (Scan.join (Scan.part z144C54) (Scan.part z144C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z144C56) (Scan.part z144C57)) (Scan.join (Scan.part z144C58) (Scan.part z144C59))) (Scan.join (Scan.join (Scan.part z144C60) (Scan.part z144C61)) (Scan.join (Scan.part z144C62) (Scan.part z144C63)))))
theorem z144Part64 : Scan 22367 z144J 1152000000 1266576109 :=
  (Scan.join (Scan.join (Scan.part z144C64) (Scan.join (Scan.part z144C65) (Scan.part z144C66))) (Scan.join (Scan.join (Scan.part z144C67) (Scan.part z144C68)) (Scan.join (Scan.part z144C69) (Scan.part z144C70))))
theorem z144Passed : Scan 22367 z144J 0 1266576109 :=
  (Scan.join (Scan.join z144Part0 z144Part16) (Scan.join z144Part32 (Scan.join z144Part48 z144Part64)))

theorem z145Tail : beyond ⟨3,0,true⟩ ⟨215,220,81,8192,0,260⟩ = true := by decide +kernel

end
end OrderTriple.Witness
