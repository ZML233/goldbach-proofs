import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Inv0
import Conjectures.Erdos.Oai14OrderWitness.Inv1
import Conjectures.Erdos.Oai14OrderWitness.Inv4
/-
SPDX-License-Identifier: Apache-2.0

Checked intervals for tags 4 and 0, marked addend.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def z284TagCode := markedList 1 202 208 0 47 library1 [0x1c5b01c5b038d8035d500df900df900df900df901133011330074a0074a00cd10084c00cd10084b,0x1ef101ef103dd703dc700df900df900df900df9019be019be011f900ed80119b00cd10119b00cd1,0x259a0259a01f5301bf10119b0119b0119b0119b00acc00acc00050000500010f0010f00513000000051300000,0x30a5030a502e1f02a890119b0119b0119b0119b00cd200cd200217002170019c0019c00a730051300a7300513,0x38f5038f5039460357a0119b0119b0119b0119b00fab00fab0078500785005ed005ed0102500a730102500a73,0x3e1f03e1f03dc903db50119b0119b0119b0119b013650136501087010870116500d730162e010250162e01025]
set_option maxRecDepth 32000 in
def z284Tag : Cache z284TagCode := fromSum (Eq.refl (1+z284TagCode))

def z284M : Nat := 0xc000000017000000b800000034000000d000e1005a004201180126009700610350014a0aca006e033401930abf008d030301a80ab4009b02e801ea0aa800ba02c402370a9d00da029802440a9100e8028e02890a860107000002cf00000127000003040000014600000319000001590000032300000174000003460000019400000375000001b300000390000001d200000399000001f1000003b000000211000003b000000230000003b00000024f0000039e0000026e000003a20000028e0000038f000002ad0000037e000002cc00000359000002eb0000033f0000030a000003390000032a0000030400000349000002e800000368000002bf00000387000002c3000003a700000285000003c600000275000003e500000250000004040000024c0000042400000217000004430000020c00000462000001ee00000481000001e8000004a0000001b7000004c0000001b5000004df000001a1000004fe000001940000051d0000016b0000053d0000016d0000055c0000015b0000057b000001450000059a00000133000005ba00000131000005d900000121000005f80000010b000006170000010100000636000000fb00000656000000ef00000675000000db00000694000000d6000006b3000000d1000006d3000000c6000006f2000000b500000711000000ae00000730000000b40000074f0000009f0000076f000000990000078e0000008f000007ad00000098000007cc0000007d000007ec000000810000080b0000007b0000082a0000007e000008490000006700000869000000680000088800000067000008a700000069000008c600000055000008e5000000550000090500000056000009240000005600000943000000450000096200000046000009820000004a000009a100000043000009c00000003c000009df0000003a000009ff0000003d00000a1e0000003700000a3d0000003200000a5c0000003000000a7b0000003100000a9b0000002f00000aba0000002900000ad90000002800000af80000002900000b180000002600000b370000002300000b560000002200000b750000002000000b950000001f00000bb40000001d00000bd30000001a00000bf20000001900000c110000001c00000c310000001600000c500000001600000c6f0000001700000c8e0000001700000cae0000001000000ccd0000001300000cec0000001400000d0b0000001200000d2b0000000e00000d4a0000000f00000d690000001000000d880000000f00000da70000000d00000dc70000000a00000de60000000d00000e050000000c00000e240000000900000e440000000900000e630000000c00000e820000000900000ea10000000800000ec00000000700000ee00000000a00000eff0000000500000f1e0000000800000f3d0000000600000f5d0000000900000f7c0000000400000f9b0000000600000fba0000000500000fda0000000700000ff90000000400001018000000030000103700000005000010560000000500001076000000030000109500000003000010b400000005000010d300000004000010f30000000300001112000000020000113100000003000011500000000200001170000000030000118f00000002000011ae00000003000011cd00000002000011ec000000020000120c000000020000122b000000030000124a0000000200001269000000010000128900000002000012a800000001000012c700000002000012e60000000100001306000000020000132500000001000013440000000200001363000000000000138200000001000013a200000001000013c100000002000013e000000000000013ff000000010000141f000000010000143e000000010000145d000000000000147c000000010000149c00000001000014bb00000001000014da00000000000014f90000000000001518000000010000153800000001000015570000000000001576000000000000159500000001000015b500000000000015d400000000000015f30000000000001612000000010000163100000000000016510000000000001670000000000000168f00000001000016ae00000000000016ce00000000000016ed000000000000170c000000010000172b000000000000174b000000000000176a000000000000178900000001000017a800000000000017c700000000000017e70000000000001806000000000000182500000000000018440000000000001864000000000000188300000000000018a200000000000018c100000000000018e10000000000001900000000000000191f000000000000193e000000000000195d000000000000197d000000000000199c
def z284R : Nat := 0x71389c2e170381bedf6f379badd6e371b6db6d369b0d86bb5dacd66a351a6d368b45a6d069b35a4ca68b199e00670019800650019000628018200
def z284TCode := makeCrate true 24203 15 1 z284Tag.val
set_option maxRecDepth 32000 in
def z284T : Cache z284TCode := fromSum (Eq.refl (1+z284TCode))

def z284UCode := makeCrate true 24203 16 7 (fetch false z284M shelves4)
set_option maxRecDepth 32000 in
def z284U : Cache z284UCode := fromSum (Eq.refl (1+z284UCode))

def z284VCode := makeCrate false 24203 13 4 (fetch true z284M shelves0)
set_option maxRecDepth 32000 in
def z284V : Cache z284VCode := fromSum (Eq.refl (1+z284VCode))

def z284B : Bundle := ⟨24203,1,7,4,z284T.val,z284U.val,z284V.val⟩

def z284J := schedule false z284B
set_option maxRecDepth 32000 in
theorem z284P : patrol ⟨4,0,false⟩ ⟨202,208,0,47,0,228⟩ z284M z284R z284B 493015110 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C0 : intervalOK 24203 z284J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C1 : intervalOK 24203 z284J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C2 : intervalOK 24203 z284J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C3 : intervalOK 24203 z284J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C4 : intervalOK 24203 z284J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C5 : intervalOK 24203 z284J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C6 : intervalOK 24203 z284J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C7 : intervalOK 24203 z284J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C8 : intervalOK 24203 z284J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C9 : intervalOK 24203 z284J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C10 : intervalOK 24203 z284J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C11 : intervalOK 24203 z284J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C12 : intervalOK 24203 z284J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C13 : intervalOK 24203 z284J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C14 : intervalOK 24203 z284J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C15 : intervalOK 24203 z284J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C16 : intervalOK 24203 z284J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C17 : intervalOK 24203 z284J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C18 : intervalOK 24203 z284J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C19 : intervalOK 24203 z284J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C20 : intervalOK 24203 z284J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C21 : intervalOK 24203 z284J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C22 : intervalOK 24203 z284J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C23 : intervalOK 24203 z284J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C24 : intervalOK 24203 z284J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C25 : intervalOK 24203 z284J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C26 : intervalOK 24203 z284J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z284C27 : intervalOK 24203 z284J 486000000 493015110 = true := by decide +kernel

theorem z284Part0 : Scan 24203 z284J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z284C0) (Scan.part z284C1)) (Scan.join (Scan.part z284C2) (Scan.part z284C3))) (Scan.join (Scan.join (Scan.part z284C4) (Scan.part z284C5)) (Scan.join (Scan.part z284C6) (Scan.part z284C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z284C8) (Scan.part z284C9)) (Scan.join (Scan.part z284C10) (Scan.part z284C11))) (Scan.join (Scan.join (Scan.part z284C12) (Scan.part z284C13)) (Scan.join (Scan.part z284C14) (Scan.part z284C15)))))
theorem z284Part16 : Scan 24203 z284J 288000000 493015110 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z284C16) (Scan.join (Scan.part z284C17) (Scan.part z284C18))) (Scan.join (Scan.part z284C19) (Scan.join (Scan.part z284C20) (Scan.part z284C21)))) (Scan.join (Scan.join (Scan.part z284C22) (Scan.join (Scan.part z284C23) (Scan.part z284C24))) (Scan.join (Scan.part z284C25) (Scan.join (Scan.part z284C26) (Scan.part z284C27)))))
theorem z284Passed : Scan 24203 z284J 0 493015110 :=
  (Scan.join z284Part0 z284Part16)

def z285TagCode := markedList 1 202 208 47 132 library1 [0x1c5b01c5b03bcb038d800df900df900df900df9011330113300d1c0074a00cd100cd100cd100cd1,0x1ef101ef103f8003dd700df900df900df900df9019be019be01998011f90119b0119b0119b0119b,0x259a0259a028c501f530119b0119b0119b0119b00acc00acc000a5000500011f0010f00513005130051300513,0x30a5030a50348102e1f0119b0119b0119b0119b00cd200cd2002a900217005190019c00a7300a7300a7300a73,0x38f5038f503cfa039460119b0119b0119b0119b00fab00fab008610078500c66005ed01025010250102501025,0x3e1f03e1f03fe103dc90119b0119b0119b0119b01365013650121c010870196a011650162e0162e0162e0162e]
set_option maxRecDepth 32000 in
def z285Tag : Cache z285TagCode := fromSum (Eq.refl (1+z285TagCode))

def z285M : Nat := (0x600000000b8000005c0000001a000000680070802d002100648093002e0030806000a5002e8037005c00c9802f8046805780d40030804d805480f50031005d005a811b8032006d000001100000006e000001080000006f0000010000000070000000f300000070800000ee00000071800000e800000072800000df80000073000000d600000073 <<< 12545)
def z285R : Nat := 0x71389c2e170381bedf6f379badd6e371b6db6d369b0d86bb5dacd66a351a6d368b45a6d069b35a4ca68b259ec86731d98c66531590c4
def z285TCode := makeCrate true 5099 14 8 z285Tag.val
set_option maxRecDepth 32000 in
def z285T : Cache z285TCode := fromSum (Eq.refl (1+z285TCode))

def z285UCode := makeCrate true 5099 13 6 (fetch false z285M shelves4)
set_option maxRecDepth 32000 in
def z285U : Cache z285UCode := fromSum (Eq.refl (1+z285UCode))

def z285VCode := makeCrate false 5099 11 2 (fetch true z285M shelves0)
set_option maxRecDepth 32000 in
def z285V : Cache z285VCode := fromSum (Eq.refl (1+z285VCode))

def z285B : Bundle := ⟨5099,8,6,2,z285T.val,z285U.val,z285V.val⟩

def z285J := schedule false z285B
set_option maxRecDepth 32000 in
theorem z285P : patrol ⟨4,0,false⟩ ⟨202,208,47,132,0,228⟩ z285M z285R z285B 114518441 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z285C0 : intervalOK 5099 z285J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z285C1 : intervalOK 5099 z285J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z285C2 : intervalOK 5099 z285J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z285C3 : intervalOK 5099 z285J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z285C4 : intervalOK 5099 z285J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z285C5 : intervalOK 5099 z285J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z285C6 : intervalOK 5099 z285J 108000000 114518441 = true := by decide +kernel

theorem z285Part0 : Scan 5099 z285J 0 114518441 :=
  (Scan.join (Scan.join (Scan.part z285C0) (Scan.join (Scan.part z285C1) (Scan.part z285C2))) (Scan.join (Scan.join (Scan.part z285C3) (Scan.part z285C4)) (Scan.join (Scan.part z285C5) (Scan.part z285C6))))
theorem z285Passed : Scan 5099 z285J 0 114518441 :=
  z285Part0

def z286R : Nat := 0x71389c2e170381bedf6f379badd6e371b6db6d369b0d86bb5dacd66a351a6d369349a2d1683419ecf673399acd
set_option maxRecDepth 12000 in
theorem z286None : profileOK ⟨4,0,false⟩ ⟨202,208,132,8192,0,228⟩ 0 z286R = true := by decide +kernel

def z287TagCode := markedList 1 208 213 0 43 library1 [0x18110181101dec01dec01f4101afe0162e0162e0162e0162e000c1000c1001a5001a5002ca002ca00665000000066400000,0x1b2201b2202c1202c1202ec002a3c0162e0162e0162e0162e003fd003fd003c9003c9002ca002ca00d2b0066500d2a00664,0x1d9801d98036810368103a7a035b10162e0162e0162e0162e00a7500a75009b2009b20062b0062b0145800d2b0145700d2a,0x1f2e01f2e03d6f03d6f03e3303e1b0162e0162e0162e0162e0146f0146f012eb012eb011aa00cb101bf20145801bf201457,0x220602206020750207501ec40196501bf201bf201bf201bf200783007830005b0005b001a6001a60067f0067f000000000000000000000080e000000080e00000]
set_option maxRecDepth 32000 in
def z287Tag : Cache z287TagCode := fromSum (Eq.refl (1+z287TagCode))

def z287M : Nat := (0xb20000000f000000e40000002c0000010301010052003a015a015d008e00590148019400900066013f01db00920085013201ec0093009301260242009500b201180291009700d1000002b7000000e000000311000000ff000003510000011e000003970000013e000003b4000001510000038d00000152000003670000015400000348000001560000032b000001570000031900000159000002e600000159 <<< 12672)
def z287R : Nat := 0x1c4e270b85c0e06fb7dbadd6e371b6db6cb65b0d86b359b0d56c349aecf6ab2da8ca69325a0c86731d96c6
def z287TCode := makeCrate true 13883 15 2 z287Tag.val
set_option maxRecDepth 32000 in
def z287T : Cache z287TCode := fromSum (Eq.refl (1+z287TCode))

def z287UCode := makeCrate true 13883 14 5 (fetch false z287M shelves4)
set_option maxRecDepth 32000 in
def z287U : Cache z287UCode := fromSum (Eq.refl (1+z287UCode))

def z287VCode := makeCrate false 13883 12 3 (fetch true z287M shelves0)
set_option maxRecDepth 32000 in
def z287V : Cache z287VCode := fromSum (Eq.refl (1+z287VCode))

def z287B : Bundle := ⟨13883,2,5,3,z287T.val,z287U.val,z287V.val⟩

def z287J := schedule false z287B
set_option maxRecDepth 32000 in
theorem z287P : patrol ⟨4,0,false⟩ ⟨208,213,0,43,0,228⟩ z287M z287R z287B 168095364 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C0 : intervalOK 13883 z287J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C1 : intervalOK 13883 z287J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C2 : intervalOK 13883 z287J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C3 : intervalOK 13883 z287J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C4 : intervalOK 13883 z287J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C5 : intervalOK 13883 z287J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C6 : intervalOK 13883 z287J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C7 : intervalOK 13883 z287J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C8 : intervalOK 13883 z287J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z287C9 : intervalOK 13883 z287J 162000000 168095364 = true := by decide +kernel

theorem z287Part0 : Scan 13883 z287J 0 168095364 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z287C0) (Scan.part z287C1)) (Scan.join (Scan.part z287C2) (Scan.join (Scan.part z287C3) (Scan.part z287C4)))) (Scan.join (Scan.join (Scan.part z287C5) (Scan.part z287C6)) (Scan.join (Scan.part z287C7) (Scan.join (Scan.part z287C8) (Scan.part z287C9)))))
theorem z287Passed : Scan 13883 z287J 0 168095364 :=
  z287Part0

def z288TagCode := markedList 1 208 213 43 85 library1 [0x18110181101dec01dec0249401f410162e0162e0162e0162e000c1000c1001b9001a5002ca002ca00665006650066400664,0x1b2201b2202c1202c120301702ec00162e0162e0162e0162e003fd003fd004cc003c90062b002ca00d2b00d2b00d2a00d2a,0x1d9801d98036810368103a7a03a7a0162e0162e0162e0162e00a7500a7500ac5009b200b290062b01458014580145701457,0x1f2e01f2e03d6f03d6f03e3303e330162e0162e0162e0162e0146f0146f0140d012eb016f5011aa01bf201bf201bf201bf2,0x2206022060218f020750246001ec401bf201bf201bf201bf200783007830005b0005b001b3001a60068c0067f000000000000000000000080e0080e0080e0080e]
set_option maxRecDepth 32000 in
def z288Tag : Cache z288TagCode := fromSum (Eq.refl (1+z288TagCode))

def z288M : Nat := (0x2c80000003c00000390000000b000000368040400b400e80344057400bc01640320065000c401980300076c00c8021402e0078400d002300000072400000234000006e00000023c000006900000024400000654000002480000062000000250000005f40000025 <<< 13122)
def z288R : Nat := 0x1c4e270b85c0e06fb7dbadd6e371b6db6cb65b0d86b359b0d56c349aed16ab41a8cf69339a0cd
def z288TCode := makeCrate true 6491 13 3 z288Tag.val
set_option maxRecDepth 32000 in
def z288T : Cache z288TCode := fromSum (Eq.refl (1+z288TCode))

def z288UCode := makeCrate true 6491 13 4 (fetch false z288M shelves4)
set_option maxRecDepth 32000 in
def z288U : Cache z288UCode := fromSum (Eq.refl (1+z288UCode))

def z288VCode := makeCrate false 6491 11 1 (fetch true z288M shelves0)
set_option maxRecDepth 32000 in
def z288V : Cache z288VCode := fromSum (Eq.refl (1+z288VCode))

def z288B : Bundle := ⟨6491,3,4,1,z288T.val,z288U.val,z288V.val⟩

def z288J := schedule false z288B
set_option maxRecDepth 32000 in
theorem z288P : patrol ⟨4,0,false⟩ ⟨208,213,43,85,0,228⟩ z288M z288R z288B 35505770 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z288C0 : intervalOK 6491 z288J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z288C1 : intervalOK 6491 z288J 18000000 35505770 = true := by decide +kernel

theorem z288Part0 : Scan 6491 z288J 0 35505770 :=
  (Scan.join (Scan.part z288C0) (Scan.part z288C1))
theorem z288Passed : Scan 6491 z288J 0 35505770 :=
  z288Part0

def z289R : Nat := 0x1c4e270b85c0e06fb7dbadd6e371b6db6cb65b0d86b359aad56a351a6d369349a2d1
set_option maxRecDepth 12000 in
theorem z289None : profileOK ⟨4,0,false⟩ ⟨208,213,85,8192,0,228⟩ 0 z289R = true := by decide +kernel

def z290TagCode := markedList 1 213 214 0 64 library1 [0x2e6402e6402dd502dd502fd3028bf01bf201bf201bf201bf200a4400a44001da001da003a8003a80097d006f000000000000000000000010970080e010960080e]
set_option maxRecDepth 32000 in
def z290Tag : Cache z290TagCode := fromSum (Eq.refl (1+z290TagCode))

def z290M : Nat := (0x2ec00000034000003b8000000a80000043c000001400000040c05ac0148015c000005f000000190000007d800000210000007c00000024400000924000002c000000a8c0000034000000a4400000348000009fc00000350000009800000035 <<< 13250)
def z290R : Nat := 0x1c4e270b85c0e06f379badd6e371b4da6cb65aed76c359aed36ab41a6cf
def z290TCode := makeCrate true 3539 13 3 z290Tag.val
set_option maxRecDepth 32000 in
def z290T : Cache z290TCode := fromSum (Eq.refl (1+z290TCode))

def z290UCode := makeCrate true 3539 13 5 (fetch false z290M shelves4)
set_option maxRecDepth 32000 in
def z290U : Cache z290UCode := fromSum (Eq.refl (1+z290UCode))

def z290VCode := makeCrate false 3539 10 2 (fetch true z290M shelves0)
set_option maxRecDepth 32000 in
def z290V : Cache z290VCode := fromSum (Eq.refl (1+z290VCode))

def z290B : Bundle := ⟨3539,3,5,2,z290T.val,z290U.val,z290V.val⟩

def z290J := schedule false z290B
set_option maxRecDepth 32000 in
theorem z290P : patrol ⟨4,0,false⟩ ⟨213,214,0,64,0,228⟩ z290M z290R z290B 26662826 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z290C0 : intervalOK 3539 z290J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z290C1 : intervalOK 3539 z290J 18000000 26662826 = true := by decide +kernel

theorem z290Part0 : Scan 3539 z290J 0 26662826 :=
  (Scan.join (Scan.part z290C0) (Scan.part z290C1))
theorem z290Passed : Scan 3539 z290J 0 26662826 :=
  z290Part0

def z291R : Nat := 0x71389c2e170381bcde6eb75b8dc6d369b2d96bb5dacd6
set_option maxRecDepth 12000 in
theorem z291None : profileOK ⟨4,0,false⟩ ⟨213,214,64,8192,0,228⟩ 0 z291R = true := by decide +kernel

def z292TagCode := markedList 1 214 218 0 60 library1 [0x37b8037b8037740377403ac7034c001bf201bf201bf201bf200dff00dff006df006df009100091000c7c00c7c00000000000000000000019a101097019a101096,0x3da203da203de403de403ddf03dc001bf201bf201bf201bf2012b7012b700fb500fb5011ff011ff01670016700032200000003220000002335019a102335019a1,0x18350183501d2a01d2a01f4c01f4c0224802248006840032200684003220233502335023350233500e7f00e7f003e2003e20009a0009a00434004340020a0020a0000000000000000000000a260000000a2600000,0x1b6501b6502b9202b9202ccd02ccd0308a0308a00a1a0068400a1900684023350233502335023350118e0118e0054c0054c0020c0020c006a4006a40020a0020a00000000000000000000014e700a26014e600a26]
set_option maxRecDepth 32000 in
def z292Tag : Cache z292TagCode := fromSum (Eq.refl (1+z292TagCode))

def z292M : Nat := (0x6f000000038000008d00000011800000a1800000250000009a80cd00258028809400d00026802f008e01040027803e80878123802800458000014f0000005500000178000000648000017f000000660000016a800000668000016500000067800001518000006880000148800000690000013a00000069 <<< 13313)
def z292R : Nat := 0x70b85c0e06f379badd6db6db8da6e35db6d46d34db0d26b345a8d0
def z292TCode := makeCrate true 15731 15 2 z292Tag.val
set_option maxRecDepth 32000 in
def z292T : Cache z292TCode := fromSum (Eq.refl (1+z292TCode))

def z292UCode := makeCrate true 15731 13 4 (fetch false z292M shelves4)
set_option maxRecDepth 32000 in
def z292U : Cache z292UCode := fromSum (Eq.refl (1+z292UCode))

def z292VCode := makeCrate false 15731 11 2 (fetch true z292M shelves0)
set_option maxRecDepth 32000 in
def z292V : Cache z292VCode := fromSum (Eq.refl (1+z292VCode))

def z292B : Bundle := ⟨15731,2,4,2,z292T.val,z292U.val,z292V.val⟩

def z292J := schedule false z292B
set_option maxRecDepth 32000 in
theorem z292P : patrol ⟨4,0,false⟩ ⟨214,218,0,60,0,228⟩ z292M z292R z292B 104327992 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z292C0 : intervalOK 15731 z292J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z292C1 : intervalOK 15731 z292J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z292C2 : intervalOK 15731 z292J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z292C3 : intervalOK 15731 z292J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z292C4 : intervalOK 15731 z292J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z292C5 : intervalOK 15731 z292J 90000000 104327992 = true := by decide +kernel

theorem z292Part0 : Scan 15731 z292J 0 104327992 :=
  (Scan.join (Scan.join (Scan.part z292C0) (Scan.join (Scan.part z292C1) (Scan.part z292C2))) (Scan.join (Scan.part z292C3) (Scan.join (Scan.part z292C4) (Scan.part z292C5))))
theorem z292Passed : Scan 15731 z292J 0 104327992 :=
  z292Part0

def z293R : Nat := 0x1c2e170381bcde6eb75b6db6d369b2d96c361aed7
set_option maxRecDepth 12000 in
theorem z293None : profileOK ⟨4,0,false⟩ ⟨214,218,60,8192,0,228⟩ 0 z293R = true := by decide +kernel

def z294TagCode := markedList 1 218 220 0 42 library1 [0x1db301db30365303653036f5036f50393c0393c00de600a1a00de500a1902335023350233502335014b6014b600a3800a380072e0072e00ce800ce80076700767000000000000000000000204b014e70204b014e6,0x1f1d01f1d03d8b03d8b03db203db203d5103d5100df900de600df900de5023350233502335023350180f0180f0135a0135a010a0010a00158f0158f011c4011c4003f300000003f20000002c5c0204b02c5c0204b]
set_option maxRecDepth 32000 in
def z294Tag : Cache z294TagCode := fromSum (Eq.refl (1+z294TagCode))

def z294M : Nat := (0x3c80000000c000004d400000080000004a00000008800000468070c008c01380000072000000168000008d0000001e800000990000002000000092000000208000008ec00000210000008740000021 <<< 13762)
def z294R : Nat := 0x1c0e06fb7dbadd6f371bcd96e361b4d7
def z294TCode := makeCrate true 6131 14 3 z294Tag.val
set_option maxRecDepth 32000 in
def z294T : Cache z294TCode := fromSum (Eq.refl (1+z294TCode))

def z294UCode := makeCrate true 6131 12 4 (fetch false z294M shelves4)
set_option maxRecDepth 32000 in
def z294U : Cache z294UCode := fromSum (Eq.refl (1+z294UCode))

def z294VCode := makeCrate false 6131 11 1 (fetch true z294M shelves0)
set_option maxRecDepth 32000 in
def z294V : Cache z294VCode := fromSum (Eq.refl (1+z294VCode))

def z294B : Bundle := ⟨6131,3,4,1,z294T.val,z294U.val,z294V.val⟩

def z294J := schedule false z294B
set_option maxRecDepth 32000 in
theorem z294P : patrol ⟨4,0,false⟩ ⟨218,220,0,42,0,228⟩ z294M z294R z294B 37282611 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z294C0 : intervalOK 6131 z294J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z294C1 : intervalOK 6131 z294J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z294C2 : intervalOK 6131 z294J 36000000 37282611 = true := by decide +kernel

theorem z294Part0 : Scan 6131 z294J 0 37282611 :=
  (Scan.join (Scan.part z294C0) (Scan.join (Scan.part z294C1) (Scan.part z294C2)))
theorem z294Passed : Scan 6131 z294J 0 37282611 :=
  z294Part0

def z295R : Nat := 0x1c0e06fb7dbadd6e371b6db
set_option maxRecDepth 12000 in
theorem z295None : profileOK ⟨4,0,false⟩ ⟨218,220,42,8192,0,228⟩ 0 z295R = true := by decide +kernel

def z296TagCode := markedList 1 220 222 0 34 library1 [0x1bab01bab020690206901e7101e71022660226601e0a01e0a003f3003f3003f2003f202c5c02c5c02c5c02c5c00c2b00c2b0004600046000ea000ea001df001df000ab000ab000000000000000000000000000000000000000000cca0000000cc900000,0x1cb601cb602e0d02e0d02ce302ce302ecc02ecc02ddf02ddf0083600836008350083502c5c02c5c02c5c02c5c0107c0107c001e4001e4002520025200441004410015e0015e000000000000000000000000000000000000000001a5600cca01a5500cc9]
set_option maxRecDepth 32000 in
def z296Tag : Cache z296TagCode := fromSum (Eq.refl (1+z296TagCode))

def z296M : Nat := (0x2a00000003a000002840000003c0000026a000000400000000003de000000ae000004b4000000ec000004a4000000fa000004f2000000fe000004c80000010000000490000001 <<< 13895)
def z296R : Nat := 0x1bedf6f379bedb6f369b8d9
def z296TCode := makeCrate true 5099 14 3 z296Tag.val
set_option maxRecDepth 32000 in
def z296T : Cache z296TCode := fromSum (Eq.refl (1+z296TCode))

def z296UCode := makeCrate true 5099 12 4 (fetch false z296M shelves4)
set_option maxRecDepth 32000 in
def z296U : Cache z296UCode := fromSum (Eq.refl (1+z296UCode))

def z296VCode := makeCrate false 5099 10 1 (fetch true z296M shelves0)
set_option maxRecDepth 32000 in
def z296V : Cache z296VCode := fromSum (Eq.refl (1+z296VCode))

def z296B : Bundle := ⟨5099,3,4,1,z296T.val,z296U.val,z296V.val⟩

def z296J := schedule false z296B
set_option maxRecDepth 32000 in
theorem z296P : patrol ⟨4,0,false⟩ ⟨220,222,0,34,0,228⟩ z296M z296R z296B 26846235 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z296C0 : intervalOK 5099 z296J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z296C1 : intervalOK 5099 z296J 18000000 26846235 = true := by decide +kernel

theorem z296Part0 : Scan 5099 z296J 0 26846235 :=
  (Scan.join (Scan.part z296C0) (Scan.part z296C1))
theorem z296Passed : Scan 5099 z296J 0 26846235 :=
  z296Part0

def z297R : Nat := 0x1bedf6f379badd
set_option maxRecDepth 12000 in
theorem z297None : profileOK ⟨4,0,false⟩ ⟨220,222,34,8192,0,228⟩ 0 z297R = true := by decide +kernel

def z298TagCode := markedList 1 222 223 0 25 library1 [0x1dd401dd40383803838037a9037a90374f0374f037e7037e700cba00cba00cb900cb902c5c02c5c02c5c02c5c016e0016e00070300703007620076200a1500a150061f0061f0020700207002070020700000000000000000000028b001a56028af01a55]
set_option maxRecDepth 32000 in
def z298Tag : Cache z298TagCode := fromSum (Eq.refl (1+z298TagCode))

def z298M : Nat := (0x1600000001b000001500000001d00000000000000000000000002010000005600000273000000750000026c0000007b000002520000007d000002340000007d <<< 14016)
def z298R : Nat := 0x1bedf70371bcdb
def z298TCode := makeCrate true 3947 13 2 z298Tag.val
set_option maxRecDepth 32000 in
def z298T : Cache z298TCode := fromSum (Eq.refl (1+z298TCode))

def z298UCode := makeCrate true 3947 12 4 (fetch false z298M shelves4)
set_option maxRecDepth 32000 in
def z298U : Cache z298UCode := fromSum (Eq.refl (1+z298UCode))

def z298VCode := makeCrate false 3947 10 1 (fetch true z298M shelves0)
set_option maxRecDepth 32000 in
def z298V : Cache z298VCode := fromSum (Eq.refl (1+z298VCode))

def z298B : Bundle := ⟨3947,2,4,1,z298T.val,z298U.val,z298V.val⟩

def z298J := schedule false z298B
set_option maxRecDepth 32000 in
theorem z298P : patrol ⟨4,0,false⟩ ⟨222,223,0,25,0,228⟩ z298M z298R z298B 10933190 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z298C0 : intervalOK 3947 z298J 0 10933190 = true := by decide +kernel

theorem z298Part0 : Scan 3947 z298J 0 10933190 :=
  (Scan.part z298C0)
theorem z298Passed : Scan 3947 z298J 0 10933190 :=
  z298Part0

def z299R : Nat := 0x1bedf
set_option maxRecDepth 12000 in
theorem z299None : profileOK ⟨4,0,false⟩ ⟨222,223,25,8192,0,228⟩ 0 z299R = true := by decide +kernel

def z300R : Nat := 0x1bcde
set_option maxRecDepth 12000 in
theorem z300None : profileOK ⟨4,0,false⟩ ⟨223,224,0,8192,0,228⟩ 0 z300R = true := by decide +kernel

theorem z301Tail : beyond ⟨4,0,false⟩ ⟨224,228,0,8192,0,228⟩ = true := by decide +kernel

end
end OrderTriple.Witness
