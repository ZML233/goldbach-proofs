import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Inv0
import Conjectures.Erdos.Oai14OrderWitness.Inv1
import Conjectures.Erdos.Oai14OrderWitness.Inv4
/-
SPDX-License-Identifier: Apache-2.0

Checked intervals for tags 0 and 4, marked addend.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def z334TagCode := markedList 1 200 205 56 141 library1 [0x12cc012cc0268201e9e00df900df900df900df900964009500026a001b500407004070040700407,0x183801838032b902d8d00df900df900df900df900bf600bd50068e002af0084c0084c0084b0084b,0x1c5b01c5b03bd6038d800df900df900df900df90116b0113300dce0074a00cd100cd100cd100cd1,0x1ef101ef103f8003dd700df900df900df900df901a04019be01a55011f90119b0119b0119b0119b,0x25cd0259a0291001f530119b0119b0119b0119b00acc00acc000be000500019c0010f00513005130051300513]
set_option maxRecDepth 32000 in
def z334Tag : Cache z334TagCode := fromSum (Eq.refl (1+z334TagCode))

def z334M : Nat := (0x840000000e000001120000003c0000017e014200740072021c017000c2008a0204018800c400ca0206019800c800e4021a01be00cc0122020a01ba00ce013c01f001e000d2017c00000248000001ba00000234000001c000000222000001c200000204000001c600000200000001ca000001e0000001cc000001d8000001d0000001ba000001d <<< 12419)
def z334R : Nat := 0x71389c2e170381bedf6f379badd6e371b6db6d369b2d96c361aed76ab55a8d469b4da2d168341a2ce68b35a0ca67b1d9ac66631594c46430d8cc2
def z334TCode := makeCrate true 4523 14 8 z334Tag.val
set_option maxRecDepth 32000 in
def z334T : Cache z334TCode := fromSum (Eq.refl (1+z334TCode))

def z334UCode := makeCrate true 4523 12 4 (fetch false z334M shelves0)
set_option maxRecDepth 32000 in
def z334U : Cache z334UCode := fromSum (Eq.refl (1+z334UCode))

def z334VCode := makeCrate false 4523 11 3 (fetch true z334M shelves4)
set_option maxRecDepth 32000 in
def z334V : Cache z334VCode := fromSum (Eq.refl (1+z334VCode))

def z334B : Bundle := ⟨4523,8,4,3,z334T.val,z334U.val,z334V.val⟩

def z334J := schedule false z334B
set_option maxRecDepth 32000 in
theorem z334P : patrol ⟨0,4,false⟩ ⟨200,205,56,141,0,228⟩ z334M z334R z334B 71870470 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z334C0 : intervalOK 4523 z334J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z334C1 : intervalOK 4523 z334J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z334C2 : intervalOK 4523 z334J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z334C3 : intervalOK 4523 z334J 54000000 71870470 = true := by decide +kernel

theorem z334Part0 : Scan 4523 z334J 0 71870470 :=
  (Scan.join (Scan.join (Scan.part z334C0) (Scan.part z334C1)) (Scan.join (Scan.part z334C2) (Scan.part z334C3)))
theorem z334Passed : Scan 4523 z334J 0 71870470 :=
  z334Part0

def z335R : Nat := 0x71389c2e170381bedf6f379badd6e371b6db6d369b2d96c361aed76ab55a8d469b4da2d1683419ecf673399acd6633196cb
set_option maxRecDepth 12000 in
theorem z335None : profileOK ⟨0,4,false⟩ ⟨200,205,141,8192,0,228⟩ 0 z335R = true := by decide +kernel

def z336TagCode := markedList 1 205 208 0 56 library1 [0x30a5030a502e1f02a890119b0119b0119b0119b00cd200cd200217002170019c0019c00a730051300a7300513,0x38f5038f5039460357a0119b0119b0119b0119b00fab00fab0078500785005ed005ed0102500a730102500a73,0x3e1f03e1f03dc903db50119b0119b0119b0119b013650136501087010870116500d730162e010250162e01025]
set_option maxRecDepth 32000 in
def z336Tag : Cache z336TagCode := fromSum (Eq.refl (1+z336TagCode))

def z336M : Nat := 0x4c000000020000006000000019000000d9000000360000012700d0005c004101d300c90098006009be00e80acc006d094b00fd0ac1008c08d700f70ab5009a087b01040aaa00b900000118000000d800000147000000e700000155000001060000015b000001250000016300000144000001660000015700000163000001730000016b0000019200000164000001b100000183000001d10000016a000001f00000016d0000020f000001690000022e000001620000024d000001630000026d000001510000028c00000151000002ab0000013b000002ca00000137000002ea0000013100000309000001140000032800000117000003470000010a00000367000000fa00000386000000f1000003a5000000e8000003c4000000dd000003e3000000ce00000403000000c300000422000000c500000441000000ac00000460000000bc00000480000000a40000049f000000a9000004be00000095000004dd00000092000004fc000000840000051c0000008c0000053b0000007e0000055a000000780000057900000079000005990000006e000005b800000069000005d700000062000005f60000006400000616000000610000063500000057000006540000004d0000067300000054000006920000004c000006b200000048000006d100000046000006f00000004f0000070f000000380000072f0000003c0000074e0000003a0000076d0000003a0000078c00000032000007ac00000036000007cb00000032000007ea00000030000008090000002b000008280000002a000008480000002900000867000000260000088600000028000008a50000001d000008c500000027000008e40000001c000009030000001f000009220000001c0000094200000022000009610000001800000980000000140000099f0000001a000009be00000016000009de00000019000009fd0000001400000a1c0000001500000a3b0000001200000a5b0000001300000a7a0000001100000a990000001300000ab80000001000000ad80000000f00000af70000000c00000b160000001300000b350000000900000b540000000c00000b740000000d00000b930000000c00000bb20000000a00000bd10000000a00000bf10000000c00000c100000000800000c2f0000000900000c4e0000000800000c6d0000000800000c8d0000000900000cac0000000600000ccb0000000600000cea0000000900000d0a0000000700000d290000000600000d480000000800000d670000000700000d870000000300000da60000000700000dc50000000400000de40000000200000e030000000500000e230000000600000e420000000300000e610000000300000e800000000500000ea00000000200000ebf0000000400000ede0000000400000efd0000000300000f1d0000000100000f3c0000000500000f5b0000000300000f7a0000000300000f990000000400000fb90000000100000fd80000000100000ff70000000300001016000000010000103600000002000010550000000200001074000000040000109300000000000010b300000001000010d200000001000010f10000000100001110000000020000112f000000010000114f000000020000116e000000000000118d00000003000011ac00000000000011cc00000002000011eb000000010000120a000000000000122900000000000012490000000100001268000000000000128700000001000012a600000002000012c500000002000012e50000000000001304000000000000132300000000000013420000000000001362000000010000138100000000000013a000000000000013bf00000000000013de00000001000013fe000000000000141d000000020000143c000000000000145b000000000000147b000000000000149a00000000000014b900000000000014d800000001000014f80000000100001517000000000000153600000000000015550000000000001574000000000000159400000000000015b300000001000015d200000000000015f100000000000016110000000000001630000000000000164f000000000000166e000000010000168e00000000000016ad00000000000016cc00000000000016eb000000000000170a000000000000172a00000001000017490000000000001768000000000000178700000000000017a700000000000017c600000000000017e50000000000001804000000000000182400000000000018430000000000001862000000000000188100000000000018a000000000000018c000000000000018df00000000000018fe000000000000191d000000000000193d000000000000195c000000000000197b000000010000199a
def z336R : Nat := 0x1c4e270b85c0e06fb7dbcde6eb75b8dc6db6db4da6c361aed76b359a8d469b4da6d169b41a4cd68b299ec6668019600640018800
def z336TCode := makeCrate true 13883 14 1 z336Tag.val
set_option maxRecDepth 32000 in
def z336T : Cache z336TCode := fromSum (Eq.refl (1+z336TCode))

def z336UCode := makeCrate true 13883 14 6 (fetch false z336M shelves0)
set_option maxRecDepth 32000 in
def z336U : Cache z336UCode := fromSum (Eq.refl (1+z336UCode))

def z336VCode := makeCrate false 13883 14 5 (fetch true z336M shelves4)
set_option maxRecDepth 32000 in
def z336V : Cache z336VCode := fromSum (Eq.refl (1+z336VCode))

def z336B : Bundle := ⟨13883,1,6,5,z336T.val,z336U.val,z336V.val⟩

def z336J := schedule false z336B
set_option maxRecDepth 32000 in
theorem z336P : patrol ⟨0,4,false⟩ ⟨205,208,0,56,0,228⟩ z336M z336R z336B 302760464 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C0 : intervalOK 13883 z336J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C1 : intervalOK 13883 z336J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C2 : intervalOK 13883 z336J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C3 : intervalOK 13883 z336J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C4 : intervalOK 13883 z336J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C5 : intervalOK 13883 z336J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C6 : intervalOK 13883 z336J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C7 : intervalOK 13883 z336J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C8 : intervalOK 13883 z336J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C9 : intervalOK 13883 z336J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C10 : intervalOK 13883 z336J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C11 : intervalOK 13883 z336J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C12 : intervalOK 13883 z336J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C13 : intervalOK 13883 z336J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C14 : intervalOK 13883 z336J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C15 : intervalOK 13883 z336J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z336C16 : intervalOK 13883 z336J 288000000 302760464 = true := by decide +kernel

theorem z336Part0 : Scan 13883 z336J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z336C0) (Scan.part z336C1)) (Scan.join (Scan.part z336C2) (Scan.part z336C3))) (Scan.join (Scan.join (Scan.part z336C4) (Scan.part z336C5)) (Scan.join (Scan.part z336C6) (Scan.part z336C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z336C8) (Scan.part z336C9)) (Scan.join (Scan.part z336C10) (Scan.part z336C11))) (Scan.join (Scan.join (Scan.part z336C12) (Scan.part z336C13)) (Scan.join (Scan.part z336C14) (Scan.part z336C15)))))
theorem z336Part16 : Scan 13883 z336J 288000000 302760464 :=
  (Scan.part z336C16)
theorem z336Passed : Scan 13883 z336J 0 302760464 :=
  (Scan.join z336Part0 z336Part16)

def z337TagCode := markedList 1 205 208 56 120 library1 [0x30a5030a50334302e1f0119b0119b0119b0119b00cd200cd2002a900217005190019c00a7300a7300a7300a73,0x38f5038f503c43039460119b0119b0119b0119b00fab00fab008390078500bf5005ed01025010250102501025,0x3e1f03e1f03fa703dc90119b0119b0119b0119b0136501365011c60108701897011650162e0162e0162e0162e]
set_option maxRecDepth 32000 in
def z337Tag : Cache z337TagCode := fromSum (Eq.refl (1+z337TagCode))

def z337M : Nat := (0x4c000000020000006000000019000000d900000036000000d000d00037004100c800c90039006000bf00e8003a006d000000fd0000008c000000f700000092000000eb00000094000000e200000096000000d800000097000000d100000097 <<< 12928)
def z337R : Nat := 0x71389c2e170381bedf6f379badd6e371b6db6d369b0d86bb5dacd66a351a6d369b45a6d069335a2cc67b2d9aca
def z337TCode := makeCrate true 2963 13 6 z337Tag.val
set_option maxRecDepth 32000 in
def z337T : Cache z337TCode := fromSum (Eq.refl (1+z337TCode))

def z337UCode := makeCrate true 2963 11 4 (fetch false z337M shelves0)
set_option maxRecDepth 32000 in
def z337U : Cache z337UCode := fromSum (Eq.refl (1+z337UCode))

def z337VCode := makeCrate false 2963 10 3 (fetch true z337M shelves4)
set_option maxRecDepth 32000 in
def z337V : Cache z337VCode := fromSum (Eq.refl (1+z337VCode))

def z337B : Bundle := ⟨2963,6,4,3,z337T.val,z337U.val,z337V.val⟩

def z337J := schedule false z337B
set_option maxRecDepth 32000 in
theorem z337P : patrol ⟨0,4,false⟩ ⟨205,208,56,120,0,228⟩ z337M z337R z337B 21579529 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z337C0 : intervalOK 2963 z337J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z337C1 : intervalOK 2963 z337J 18000000 21579529 = true := by decide +kernel

theorem z337Part0 : Scan 2963 z337J 0 21579529 :=
  (Scan.join (Scan.part z337C0) (Scan.part z337C1))
theorem z337Passed : Scan 2963 z337J 0 21579529 :=
  z337Part0

def z338R : Nat := 0x1c4e270b85c0e06fb7dbcde6eb75b8dc6db6db4da6c361aed76b359a8d469b4da4d268b45a0d0
set_option maxRecDepth 12000 in
theorem z338None : profileOK ⟨0,4,false⟩ ⟨205,208,120,8192,0,228⟩ 0 z338R = true := by decide +kernel

def z339TagCode := markedList 1 208 210 0 107 library1 [0x18110181101e4401dec026e401afe0162e0162e0162e0162e000c1000c100224001a5002ca002ca00665000000066400000,0x1b2201b2202c5902c120328902a3c0162e0162e0162e0162e003fd003fd00553003c90062b002ca00d2b0066500d2a00664]
set_option maxRecDepth 32000 in
def z339Tag : Cache z339TagCode := fromSum (Eq.refl (1+z339TagCode))

def z339M : Nat := (0x6900000016000000b9000000320000014000e40058003d01ec00dc0095005c01e300ea0097006901d30102009800890000010d000000960000011c000000b500000131000000d500000160000000e30000016800000102000001750000012200000179000001410000018100000154000001750000015600000166000001570000015100000157 <<< 12672)
def z339R : Nat := 0x1c4e270b85c0e06fb7dbcde6eb75b8dc6d369b2d96c361acd66ab55a6d36ab49a8cf69331a0c86731d96c6
def z339TCode := makeCrate true 5387 14 6 z339Tag.val
set_option maxRecDepth 32000 in
def z339T : Cache z339TCode := fromSum (Eq.refl (1+z339TCode))

def z339UCode := makeCrate true 5387 13 5 (fetch false z339M shelves0)
set_option maxRecDepth 32000 in
def z339U : Cache z339UCode := fromSum (Eq.refl (1+z339UCode))

def z339VCode := makeCrate false 5387 12 3 (fetch true z339M shelves4)
set_option maxRecDepth 32000 in
def z339V : Cache z339VCode := fromSum (Eq.refl (1+z339VCode))

def z339B : Bundle := ⟨5387,6,5,3,z339T.val,z339U.val,z339V.val⟩

def z339J := schedule false z339B
set_option maxRecDepth 32000 in
theorem z339P : patrol ⟨0,4,false⟩ ⟨208,210,0,107,0,228⟩ z339M z339R z339B 90970269 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z339C0 : intervalOK 5387 z339J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z339C1 : intervalOK 5387 z339J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z339C2 : intervalOK 5387 z339J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z339C3 : intervalOK 5387 z339J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z339C4 : intervalOK 5387 z339J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z339C5 : intervalOK 5387 z339J 90000000 90970269 = true := by decide +kernel

theorem z339Part0 : Scan 5387 z339J 0 90970269 :=
  (Scan.join (Scan.join (Scan.part z339C0) (Scan.join (Scan.part z339C1) (Scan.part z339C2))) (Scan.join (Scan.part z339C3) (Scan.join (Scan.part z339C4) (Scan.part z339C5))))
theorem z339Passed : Scan 5387 z339J 0 90970269 :=
  z339Part0

def z340R : Nat := 0x71389c2e170381bedf6f379badd6e371b4da6cb65b0d86b359aad56a351a6d3
set_option maxRecDepth 12000 in
theorem z340None : profileOK ⟨0,4,false⟩ ⟨208,210,107,8192,0,228⟩ 0 z340R = true := by decide +kernel

def z341TagCode := markedList 1 210 213 0 55 library1 [0x1d9801d98036810368103a7a035b10162e0162e0162e0162e00a7500a75009b2009b20062b0062b0145800d2b0145700d2a,0x1f2e01f2e03d6f03d6f03e3303e1b0162e0162e0162e0162e0146f0146f012eb012eb011aa00cb101bf20145801bf201457,0x220602206020750207501ec40196501bf201bf201bf201bf200783007830005b0005b001a6001a60067f0067f000000000000000000000080e000000080e00000]
set_option maxRecDepth 32000 in
def z341Tag : Cache z341TagCode := fromSum (Eq.refl (1+z341TagCode))

def z341M : Nat := (0x160000000440000034c000000b4000005680368015000e0088803e402400160084004280248019007f00498024c021007b004b802540244000004d4000002c000000558000003400000063c0000037800000658000003f40000068800000474000006c4000004f0000006b00000053c000006880000054400000638000005480000060400000550000005c40000055 <<< 12802)
def z341R : Nat := 0x1c4e270b85c0e06fb7dbadd6e371b6db6cb65b0d86b359b0d56bb49accf6a32da4ca683259ac8
def z341TCode := makeCrate true 18803 14 1 z341Tag.val
set_option maxRecDepth 32000 in
def z341T : Cache z341TCode := fromSum (Eq.refl (1+z341TCode))

def z341UCode := makeCrate true 18803 13 4 (fetch false z341M shelves0)
set_option maxRecDepth 32000 in
def z341U : Cache z341UCode := fromSum (Eq.refl (1+z341UCode))

def z341VCode := makeCrate false 18803 12 2 (fetch true z341M shelves4)
set_option maxRecDepth 32000 in
def z341V : Cache z341VCode := fromSum (Eq.refl (1+z341VCode))

def z341B : Bundle := ⟨18803,1,4,2,z341T.val,z341U.val,z341V.val⟩

def z341J := schedule false z341B
set_option maxRecDepth 32000 in
theorem z341P : patrol ⟨0,4,false⟩ ⟨210,213,0,55,0,228⟩ z341M z341R z341B 67596785 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z341C0 : intervalOK 18803 z341J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z341C1 : intervalOK 18803 z341J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z341C2 : intervalOK 18803 z341J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z341C3 : intervalOK 18803 z341J 54000000 67596785 = true := by decide +kernel

theorem z341Part0 : Scan 18803 z341J 0 67596785 :=
  (Scan.join (Scan.join (Scan.part z341C0) (Scan.part z341C1)) (Scan.join (Scan.part z341C2) (Scan.part z341C3)))
theorem z341Passed : Scan 18803 z341J 0 67596785 :=
  z341Part0

def z342TagCode := markedList 1 210 213 55 77 library1 [0x1d9801d98036810368103a7a03a7a0162e0162e0162e0162e00a7500a75009b2009b200b290062b01458014580145701457,0x1f2e01f2e03d6f03d6f03e3303e330162e0162e0162e0162e0146f0146f012eb012eb016f5011aa01bf201bf201bf201bf2,0x22060220602075020750246001ec401bf201bf201bf201bf200783007830005b0005b001a6001a60067f0067f000000000000000000000080e0080e0080e0080e]
set_option maxRecDepth 32000 in
def z342Tag : Cache z342TagCode := fromSum (Eq.refl (1+z342TagCode))

def z342M : Nat := (0x160000000440000015800000048000001b00368005000e001a403e400580160000003b800000164000003900000016c00000370000001700000034000000170000003240000017 <<< 13378)
def z342R : Nat := 0x71389c2e170381bedf6eb75b8dc6db6db2d96c361acd66c355aed36b349a8d1
def z342TCode := makeCrate true 1607 12 4 z342Tag.val
set_option maxRecDepth 32000 in
def z342T : Cache z342TCode := fromSum (Eq.refl (1+z342TCode))

def z342UCode := makeCrate true 1607 11 3 (fetch false z342M shelves0)
set_option maxRecDepth 32000 in
def z342U : Cache z342UCode := fromSum (Eq.refl (1+z342UCode))

def z342VCode := makeCrate false 1607 9 1 (fetch true z342M shelves4)
set_option maxRecDepth 32000 in
def z342V : Cache z342VCode := fromSum (Eq.refl (1+z342VCode))

def z342B : Bundle := ⟨1607,4,3,1,z342T.val,z342U.val,z342V.val⟩

def z342J := schedule false z342B
set_option maxRecDepth 32000 in
theorem z342P : patrol ⟨0,4,false⟩ ⟨210,213,55,77,0,228⟩ z342M z342R z342B 4941525 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z342C0 : intervalOK 1607 z342J 0 4941525 = true := by decide +kernel

theorem z342Part0 : Scan 1607 z342J 0 4941525 :=
  (Scan.part z342C0)
theorem z342Passed : Scan 1607 z342J 0 4941525 :=
  z342Part0

def z343R : Nat := 0x1c4e270b85c0e06fb7dbadd6e371b6db6cb65b0d86b359aad56a351a6d3
set_option maxRecDepth 12000 in
theorem z343None : profileOK ⟨0,4,false⟩ ⟨210,213,77,8192,0,228⟩ 0 z343R = true := by decide +kernel

def z344TagCode := markedList 1 213 214 0 64 library1 [0x2e6402e6402dd502dd502fd3028bf01bf201bf201bf201bf200a4400a44001da001da003a8003a80097d006f000000000000000000000010970080e010960080e]
set_option maxRecDepth 32000 in
def z344Tag : Cache z344TagCode := fromSum (Eq.refl (1+z344TagCode))

def z344M : Nat := (0x2f000000078000006100000016000000b680720029001b80ad0081802a002b0000007c8000003180000099000000410000009d80000048000000a180000057800000b280000067000000ab00000068800000a4000000690000009c00000069 <<< 13249)
def z344R : Nat := 0x1c4e270b85c0e06f379badd6e371b4da6cb65aed76cb59aed36ab41a6cf
def z344TCode := makeCrate true 3803 13 3 z344Tag.val
set_option maxRecDepth 32000 in
def z344T : Cache z344TCode := fromSum (Eq.refl (1+z344TCode))

def z344UCode := makeCrate true 3803 12 4 (fetch false z344M shelves0)
set_option maxRecDepth 32000 in
def z344U : Cache z344UCode := fromSum (Eq.refl (1+z344UCode))

def z344VCode := makeCrate false 3803 10 3 (fetch true z344M shelves4)
set_option maxRecDepth 32000 in
def z344V : Cache z344VCode := fromSum (Eq.refl (1+z344VCode))

def z344B : Bundle := ⟨3803,3,4,3,z344T.val,z344U.val,z344V.val⟩

def z344J := schedule false z344B
set_option maxRecDepth 32000 in
theorem z344P : patrol ⟨0,4,false⟩ ⟨213,214,0,64,0,228⟩ z344M z344R z344B 21372860 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z344C0 : intervalOK 3803 z344J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z344C1 : intervalOK 3803 z344J 18000000 21372860 = true := by decide +kernel

theorem z344Part0 : Scan 3803 z344J 0 21372860 :=
  (Scan.join (Scan.part z344C0) (Scan.part z344C1))
theorem z344Passed : Scan 3803 z344J 0 21372860 :=
  z344Part0

def z345R : Nat := 0x71389c2e170381bcde6eb75b8dc6d369b2d96bb5dacd6
set_option maxRecDepth 12000 in
theorem z345None : profileOK ⟨0,4,false⟩ ⟨213,214,64,8192,0,228⟩ 0 z345R = true := by decide +kernel

def z346TagCode := markedList 1 214 216 0 60 library1 [0x37b8037b8037740377403ac7034c001bf201bf201bf201bf200dff00dff006df006df009100091000c7c00c7c00000000000000000000019a101097019a101096,0x3da203da203de403de403ddf03dc001bf201bf201bf201bf2012b7012b700fb500fb5011ff011ff01670016700032200000003220000002335019a102335019a1]
set_option maxRecDepth 32000 in
def z346Tag : Cache z346TagCode := fromSum (Eq.refl (1+z346TagCode))

def z346M : Nat := (0x660000000c000000d3000000280000018d0000004f0000017a011c00500053016d010f0052005f0000014d0000007f0000015a0000008c00000160000000ac0000017c000000cb00000175000000ce00000165000000cf00000156000000d100000148000000d1 <<< 13312)
def z346R : Nat := 0x71389c0e06fb7dbcde6e371b6db6cb65b4d86d355b0d26b345a8d0
def z346TCode := makeCrate true 7187 14 2 z346Tag.val
set_option maxRecDepth 32000 in
def z346T : Cache z346TCode := fromSum (Eq.refl (1+z346TCode))

def z346UCode := makeCrate true 7187 12 4 (fetch false z346M shelves0)
set_option maxRecDepth 32000 in
def z346U : Cache z346UCode := fromSum (Eq.refl (1+z346UCode))

def z346VCode := makeCrate false 7187 11 2 (fetch true z346M shelves4)
set_option maxRecDepth 32000 in
def z346V : Cache z346VCode := fromSum (Eq.refl (1+z346VCode))

def z346B : Bundle := ⟨7187,2,4,2,z346T.val,z346U.val,z346V.val⟩

def z346J := schedule false z346B
set_option maxRecDepth 32000 in
theorem z346P : patrol ⟨0,4,false⟩ ⟨214,216,0,60,0,228⟩ z346M z346R z346B 31249076 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z346C0 : intervalOK 7187 z346J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z346C1 : intervalOK 7187 z346J 18000000 31249076 = true := by decide +kernel

theorem z346Part0 : Scan 7187 z346J 0 31249076 :=
  (Scan.join (Scan.part z346C0) (Scan.part z346C1))
theorem z346Passed : Scan 7187 z346J 0 31249076 :=
  z346Part0

def z347R : Nat := 0x1c4e270381bedf6f379b8dc6db6db2d96c361aed7
set_option maxRecDepth 12000 in
theorem z347None : profileOK ⟨0,4,false⟩ ⟨214,216,60,8192,0,228⟩ 0 z347R = true := by decide +kernel

def z348TagCode := markedList 1 216 218 0 51 library1 [0x18350183501d2a01d2a01f4c01f4c0224802248006840032200684003220233502335023350233500e7f00e7f003e2003e20009a0009a00434004340020a0020a0000000000000000000000a260000000a2600000,0x1b6501b6502b9202b9202ccd02ccd0308a0308a00a1a0068400a1900684023350233502335023350118e0118e0054c0054c0020c0020c006a4006a40020a0020a00000000000000000000014e700a26014e600a26]
set_option maxRecDepth 32000 in
def z348Tag : Cache z348TagCode := fromSum (Eq.refl (1+z348TagCode))

def z348M : Nat := (0x37800000040000007300000012800000ba80000025800000cd009a8026802780c680940027802e000000ab8000003d800000ae80000044800000bc00000054000000d080000063800000c780000065000000be00000066000000ba80000067000000b280000067 <<< 13441)
def z348R : Nat := 0x70b85c0e06f379badd6db6db8da6e35db4d46c34dacd2
def z348TCode := makeCrate true 8387 14 2 z348Tag.val
set_option maxRecDepth 32000 in
def z348T : Cache z348TCode := fromSum (Eq.refl (1+z348TCode))

def z348UCode := makeCrate true 8387 12 4 (fetch false z348M shelves0)
set_option maxRecDepth 32000 in
def z348U : Cache z348UCode := fromSum (Eq.refl (1+z348UCode))

def z348VCode := makeCrate false 8387 11 2 (fetch true z348M shelves4)
set_option maxRecDepth 32000 in
def z348V : Cache z348VCode := fromSum (Eq.refl (1+z348VCode))

def z348B : Bundle := ⟨8387,2,4,2,z348T.val,z348U.val,z348V.val⟩

def z348J := schedule false z348B
set_option maxRecDepth 32000 in
theorem z348P : patrol ⟨0,4,false⟩ ⟨216,218,0,51,0,228⟩ z348M z348R z348B 35309270 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z348C0 : intervalOK 8387 z348J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z348C1 : intervalOK 8387 z348J 18000000 35309270 = true := by decide +kernel

theorem z348Part0 : Scan 8387 z348J 0 35309270 :=
  (Scan.join (Scan.part z348C0) (Scan.part z348C1))
theorem z348Passed : Scan 8387 z348J 0 35309270 :=
  z348Part0

def z349R : Nat := 0x1c2e170381bcde6eb75b6db6d369b2d9
set_option maxRecDepth 12000 in
theorem z349None : profileOK ⟨0,4,false⟩ ⟨216,218,51,8192,0,228⟩ 0 z349R = true := by decide +kernel

def z350TagCode := markedList 1 218 220 0 42 library1 [0x1db301db30365303653036f5036f50393c0393c00de600a1a00de500a1902335023350233502335014b6014b600a3800a380072e0072e00ce800ce80076700767000000000000000000000204b014e70204b014e6,0x1f1d01f1d03d8b03d8b03db203db203d5103d5100df900de600df900de5023350233502335023350180f0180f0135a0135a010a0010a00158f0158f011c4011c4003f300000003f20000002c5c0204b02c5c0204b]
set_option maxRecDepth 32000 in
def z350Tag : Cache z350TagCode := fromSum (Eq.refl (1+z350TagCode))

def z350M : Nat := (0x3c000000028000007e0000001100000078800000118000007300a800128026000000a18000002c800000ba0000003c000000be8000003f800000b780000040000000ae80000041000000a680000041 <<< 13761)
def z350R : Nat := 0x1c0e06fb7dbadd6f371bcd96e361b4d7
def z350TCode := makeCrate true 5003 14 4 z350Tag.val
set_option maxRecDepth 32000 in
def z350T : Cache z350TCode := fromSum (Eq.refl (1+z350TCode))

def z350UCode := makeCrate true 5003 12 3 (fetch false z350M shelves0)
set_option maxRecDepth 32000 in
def z350U : Cache z350UCode := fromSum (Eq.refl (1+z350UCode))

def z350VCode := makeCrate false 5003 10 1 (fetch true z350M shelves4)
set_option maxRecDepth 32000 in
def z350V : Cache z350VCode := fromSum (Eq.refl (1+z350VCode))

def z350B : Bundle := ⟨5003,4,3,1,z350T.val,z350U.val,z350V.val⟩

def z350J := schedule false z350B
set_option maxRecDepth 32000 in
theorem z350P : patrol ⟨0,4,false⟩ ⟨218,220,0,42,0,228⟩ z350M z350R z350B 24754844 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z350C0 : intervalOK 5003 z350J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z350C1 : intervalOK 5003 z350J 18000000 24754844 = true := by decide +kernel

theorem z350Part0 : Scan 5003 z350J 0 24754844 :=
  (Scan.join (Scan.part z350C0) (Scan.part z350C1))
theorem z350Passed : Scan 5003 z350J 0 24754844 :=
  z350Part0

def z351R : Nat := 0x1c0e06fb7dbadd6e371b6db
set_option maxRecDepth 12000 in
theorem z351None : profileOK ⟨0,4,false⟩ ⟨218,220,42,8192,0,228⟩ 0 z351R = true := by decide +kernel

def z352TagCode := markedList 1 220 223 0 34 library1 [0x1bab01bab020690206901e7101e71022660226601e0a01e0a003f3003f3003f2003f202c5c02c5c02c5c02c5c00c2b00c2b0004600046000ea000ea001df001df000ab000ab000000000000000000000000000000000000000000cca0000000cc900000,0x1cb601cb602e0d02e0d02ce302ce302ecc02ecc02ddf02ddf0083600836008350083502c5c02c5c02c5c02c5c0107c0107c001e4001e4002520025200441004410015e0015e000000000000000000000000000000000000000001a5600cca01a5500cc9,0x1dd401dd40383803838037a9037a90374f0374f037e7037e700cba00cba00cb900cb902c5c02c5c02c5c02c5c016e0016e00070300703007620076200a1500a150061f0061f0020700207002070020700000000000000000000028b001a56028af01a55]
set_option maxRecDepth 32000 in
def z352Tag : Cache z352TagCode := fromSum (Eq.refl (1+z352TagCode))

def z352M : Nat := (0x11e0000001d000001130000001e0000010700000020000000fc016f00220054000001a800000073000001960000007a000001850000007b000001740000007d0000017d0000007f0000016f0000007f <<< 13888)
def z352R : Nat := 0x1bedf70371c0db6f369b8d9
def z352TCode := makeCrate true 5483 15 4 z352Tag.val
set_option maxRecDepth 32000 in
def z352T : Cache z352TCode := fromSum (Eq.refl (1+z352TCode))

def z352UCode := makeCrate true 5483 12 3 (fetch false z352M shelves0)
set_option maxRecDepth 32000 in
def z352U : Cache z352UCode := fromSum (Eq.refl (1+z352UCode))

def z352VCode := makeCrate false 5483 11 1 (fetch true z352M shelves4)
set_option maxRecDepth 32000 in
def z352V : Cache z352VCode := fromSum (Eq.refl (1+z352VCode))

def z352B : Bundle := ⟨5483,4,3,1,z352T.val,z352U.val,z352V.val⟩

def z352J := schedule false z352B
set_option maxRecDepth 32000 in
theorem z352P : patrol ⟨0,4,false⟩ ⟨220,223,0,34,0,228⟩ z352M z352R z352B 32876068 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z352C0 : intervalOK 5483 z352J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z352C1 : intervalOK 5483 z352J 18000000 32876068 = true := by decide +kernel

theorem z352Part0 : Scan 5483 z352J 0 32876068 :=
  (Scan.join (Scan.part z352C0) (Scan.part z352C1))
theorem z352Passed : Scan 5483 z352J 0 32876068 :=
  z352Part0

def z353R : Nat := 0x1bedf6f379badd
set_option maxRecDepth 12000 in
theorem z353None : profileOK ⟨0,4,false⟩ ⟨220,223,34,8192,0,228⟩ 0 z353R = true := by decide +kernel

def z354R : Nat := 0x1bcde
set_option maxRecDepth 12000 in
theorem z354None : profileOK ⟨0,4,false⟩ ⟨223,224,0,8192,0,228⟩ 0 z354R = true := by decide +kernel

theorem z355Tail : beyond ⟨0,4,false⟩ ⟨224,228,0,8192,0,228⟩ = true := by decide +kernel

end
end OrderTriple.Witness
