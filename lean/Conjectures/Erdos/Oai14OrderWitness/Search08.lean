import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Inv0
import Conjectures.Erdos.Oai14OrderWitness.Inv1
import Conjectures.Erdos.Oai14OrderWitness.Inv3
/-
SPDX-License-Identifier: Apache-2.0

Checked intervals for tags 3 and 0, marked addend.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def z84TagCode := markedList 1 215 219 119 183 library1 [0x3daf03da203f5703ebd040000400001bf201bf201bf201bf2012b7012b70116100fb501bfa0148102248020e30032200322003220032202335023350233502335,0x18350183501eb701d2a02911022200308a02f8e006840068400684006840233502335023350233500e7f00e7f003e2003e20014f0009a006a4004fc0020a0020a0000000000000000000000a2600a2600a2600a26,0x1b6501b6502cb402b920346d02eea0393c0387f00a1a00a1a00a1900a19023350233502335023350118e0118e0054c0054c004250020c00c2800917007670076700000000000000000000014e7014e7014e6014e6,0x1db301db3037230365303c750393403d5103cfb00de600de600de500de502335023350233502335014b6014b600a3800a3800ad40072e014b700f7e011c4011c4000000000000000000000204b0204b0204b0204b]
set_option maxRecDepth 32000 in
def z84Tag : Cache z84TagCode := fromSum (Eq.refl (1+z84TagCode))

def z84M : Nat := (0xe7000000050000012800000022000001500000004800000143010d004a009501350105004b00a201280128004d00c1011c011e004f00cf0000015e000000ee000001610000010d0000015c000001100000014e000001120000013d00000113000001350000011500000122000001170000011c00000117 <<< 13376)
def z84R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f479bcde4f278bc5e0f077bbddcee76bb5d8ec75badd4ea74ba5d0e873b9dcce672b95c6e371389c2e16fb7dbcde6e371badb6eb61b8d56db51b2d36bb49aad1
def z84TCode := makeCrate true 5483 14 8 z84Tag.val
set_option maxRecDepth 32000 in
def z84T : Cache z84TCode := fromSum (Eq.refl (1+z84TCode))

def z84UCode := makeCrate true 5483 12 5 (fetch false z84M shelves3)
set_option maxRecDepth 32000 in
def z84U : Cache z84UCode := fromSum (Eq.refl (1+z84UCode))

def z84VCode := makeCrate false 5483 12 2 (fetch true z84M shelves0)
set_option maxRecDepth 32000 in
def z84V : Cache z84VCode := fromSum (Eq.refl (1+z84VCode))

def z84B : Bundle := ⟨5483,8,5,2,z84T.val,z84U.val,z84V.val⟩

def z84J := schedule false z84B
set_option maxRecDepth 32000 in
theorem z84P : patrol ⟨3,0,false⟩ ⟨215,219,119,183,0,260⟩ z84M z84R z84B 84811044 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z84C0 : intervalOK 5483 z84J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z84C1 : intervalOK 5483 z84J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z84C2 : intervalOK 5483 z84J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z84C3 : intervalOK 5483 z84J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z84C4 : intervalOK 5483 z84J 72000000 84811044 = true := by decide +kernel

theorem z84Part0 : Scan 5483 z84J 0 84811044 :=
  (Scan.join (Scan.join (Scan.part z84C0) (Scan.part z84C1)) (Scan.join (Scan.part z84C2) (Scan.join (Scan.part z84C3) (Scan.part z84C4))))
theorem z84Passed : Scan 5483 z84J 0 84811044 :=
  z84Part0

def z85R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9daed763b1d6eb753a9d2e9743a1cee773399cae571b8dc4e270b85bedf6f379b8dc6db6db4da6cb65b0d8
set_option maxRecDepth 12000 in
theorem z85None : profileOK ⟨3,0,false⟩ ⟨215,219,183,8192,0,260⟩ 0 z85R = true := by decide +kernel

def z86TagCode := markedList 1 219 224 0 81 library1 [0x1f1d01f1d03d8b03d8b03db203db203d5103d5100df900de600df900de5023350233502335023350180f0180f0135a0135a010a0010a00158f0158f01a2b011c4003f300000003f20000002c5c0204b02c5c0204b,0x1bab01bab020690206901e7101e710226602266026f001e0a00836003f300835003f202c5c02c5c02c5c02c5c00c2b00c2b0004600046000ea000ea001df001df000ab000ab000000000000000000000000000000000000000000cca0000000cc900000,0x1cb601cb602e0d02e0d02ce302ce302ecc02ecc0308c02ddf00cba0083600cb90083502c5c02c5c02c5c02c5c0107c0107c001e4001e400252002520044100441004110015e002070000000207000000000000000000000000001a5600cca01a5500cc9,0x1dd401dd40383803838037a9037a90374f0374f037e7037e70118200cba0118200cb902c5c02c5c02c5c02c5c016e0016e00070300703007620076200a1500a150097b0061f0055800207005580020700000000000000000000028b001a56028af01a55,0x1ef601ef603e1c03e1c03e0e03e0e03dc603dc603ca003ca00119b011820119b0118202c5c02c5c02c5c02c5c01fdc01fdc0103201032010e1010e10124001240012d700f49008dc00558008dc00558004f900000004f900000037e4028b0037e4028af]
set_option maxRecDepth 32000 in
def z86Tag : Cache z86TagCode := fromSum (Eq.refl (1+z86TagCode))

def z86M : Nat := 0x1700000001a000001a200000040000001e30000007c000006d3013f0b81009a067701550b7600b9063d015e0b6b00c705d201ad0b5f00e605c301b70b540105056901ae0b480114000001be00000133000001ce00000152000001c900000171000001cd00000184000001c8000001a0000001d1000001bf000001d9000001de000001da000001fe000001d00000021d000001cd0000023c000001b90000025b000001c00000027b000001a30000029a0000019b000002b90000019a000002d800000183000002f7000001780000031700000164000003360000015e000003550000013f000003740000013d0000039400000136000003b300000115000003d200000119000003f10000010a00000411000000fa00000430000000f10000044f000000e80000046e000000dd0000048d000000ce000004ad000000c3000004cc000000c5000004eb000000ac0000050a000000bc0000052a000000a400000549000000a900000568000000950000058700000092000005a700000084000005c60000008c000005e50000007e00000604000000780000062300000079000006430000006e00000662000000690000068100000062000006a000000064000006c000000061000006df00000057000006fe0000004d0000071d000000540000073c0000004c0000075c000000480000077b000000460000079a0000004f000007b900000038000007d90000003c000007f80000003a000008170000003a0000083600000032000008560000003600000875000000320000089400000030000008b30000002b000008d20000002a000008f200000029000009110000002600000930000000280000094f0000001d0000096f000000270000098e0000001c000009ad0000001f000009cc0000001c000009ec0000002200000a0b0000001800000a2a0000001400000a490000001a00000a680000001600000a880000001900000aa70000001400000ac60000001500000ae50000001200000b050000001300000b240000001100000b430000001300000b620000001000000b820000000f00000ba10000000c00000bc00000001300000bdf0000000900000bfe0000000c00000c1e0000000d00000c3d0000000c00000c5c0000000a00000c7b0000000a00000c9b0000000c00000cba0000000800000cd90000000900000cf80000000800000d180000000800000d370000000900000d560000000600000d750000000600000d940000000900000db40000000700000dd30000000600000df20000000800000e110000000700000e310000000300000e500000000700000e6f0000000400000e8e0000000200000ead0000000500000ecd0000000600000eec0000000300000f0b0000000300000f2a0000000500000f4a0000000200000f690000000400000f880000000400000fa70000000300000fc70000000100000fe60000000500001005000000030000102400000003000010430000000400001063000000010000108200000001000010a100000003000010c000000001000010e000000002000010ff000000020000111e000000040000113d000000000000115d000000010000117c000000010000119b00000001000011ba00000002000011d900000001000011f90000000200001218000000000000123700000003000012560000000000001276000000020000129500000001000012b400000000000012d300000000000012f3000000010000131200000000000013310000000100001350000000020000136f000000020000138f00000000000013ae00000000000013cd00000000000013ec000000000000140c000000010000142b000000000000144a0000000000001469000000000000148900000001000014a800000000000014c700000002000014e60000000000001505000000000000152500000000000015440000000000001563000000000000158200000001000015a200000001000015c100000000000015e000000000000015ff000000000000161e000000000000163e000000000000165d000000010000167c000000000000169b00000000000016bb00000000000016da00000000000016f90000000000001718000000010000173800000000000017570000000000001776000000000000179500000000000017b400000000000017d400000001000017f30000000000001812000000000000183100000000000018510000000000001870000000000000188f00000000000018ae00000000000018ce00000000000018ed000000000000190c000000000000192b000000000000194a000000000000196a000000000000198900000000000019a800000000000019c700000000000019e70000000000001a060000000000001a250000000100001a440000000000001a640000000000001a830000000000001aa20000000000001ac10000000000001ae00000000000001b000000000000001b1f0000000000001b3e0000000000001b5d0000000000001b7d0000000000001b9c0000000000001bbb
def z86R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f479bcde4f278bc5e0f077bbddcee76bb5d8ec75badd4ea743a1cee773399c8e471b8dc2e170381c2dd70b69c0d66f801ba006d801b2006b001a400
def z86TCode := makeCrate true 25523 16 5 z86Tag.val
set_option maxRecDepth 32000 in
def z86T : Cache z86TCode := fromSum (Eq.refl (1+z86TCode))

def z86UCode := makeCrate true 25523 15 5 (fetch false z86M shelves3)
set_option maxRecDepth 32000 in
def z86U : Cache z86UCode := fromSum (Eq.refl (1+z86UCode))

def z86VCode := makeCrate false 25523 14 5 (fetch true z86M shelves0)
set_option maxRecDepth 32000 in
def z86V : Cache z86VCode := fromSum (Eq.refl (1+z86VCode))

def z86B : Bundle := ⟨25523,5,5,5,z86T.val,z86U.val,z86V.val⟩

def z86J := schedule false z86B
set_option maxRecDepth 32000 in
theorem z86P : patrol ⟨3,0,false⟩ ⟨219,224,0,81,0,260⟩ z86M z86R z86B 1669127631 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C0 : intervalOK 25523 z86J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C1 : intervalOK 25523 z86J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C2 : intervalOK 25523 z86J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C3 : intervalOK 25523 z86J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C4 : intervalOK 25523 z86J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C5 : intervalOK 25523 z86J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C6 : intervalOK 25523 z86J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C7 : intervalOK 25523 z86J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C8 : intervalOK 25523 z86J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C9 : intervalOK 25523 z86J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C10 : intervalOK 25523 z86J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C11 : intervalOK 25523 z86J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C12 : intervalOK 25523 z86J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C13 : intervalOK 25523 z86J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C14 : intervalOK 25523 z86J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C15 : intervalOK 25523 z86J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C16 : intervalOK 25523 z86J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C17 : intervalOK 25523 z86J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C18 : intervalOK 25523 z86J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C19 : intervalOK 25523 z86J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C20 : intervalOK 25523 z86J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C21 : intervalOK 25523 z86J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C22 : intervalOK 25523 z86J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C23 : intervalOK 25523 z86J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C24 : intervalOK 25523 z86J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C25 : intervalOK 25523 z86J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C26 : intervalOK 25523 z86J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C27 : intervalOK 25523 z86J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C28 : intervalOK 25523 z86J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C29 : intervalOK 25523 z86J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C30 : intervalOK 25523 z86J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C31 : intervalOK 25523 z86J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C32 : intervalOK 25523 z86J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C33 : intervalOK 25523 z86J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C34 : intervalOK 25523 z86J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C35 : intervalOK 25523 z86J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C36 : intervalOK 25523 z86J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C37 : intervalOK 25523 z86J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C38 : intervalOK 25523 z86J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C39 : intervalOK 25523 z86J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C40 : intervalOK 25523 z86J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C41 : intervalOK 25523 z86J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C42 : intervalOK 25523 z86J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C43 : intervalOK 25523 z86J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C44 : intervalOK 25523 z86J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C45 : intervalOK 25523 z86J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C46 : intervalOK 25523 z86J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C47 : intervalOK 25523 z86J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C48 : intervalOK 25523 z86J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C49 : intervalOK 25523 z86J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C50 : intervalOK 25523 z86J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C51 : intervalOK 25523 z86J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C52 : intervalOK 25523 z86J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C53 : intervalOK 25523 z86J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C54 : intervalOK 25523 z86J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C55 : intervalOK 25523 z86J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C56 : intervalOK 25523 z86J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C57 : intervalOK 25523 z86J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C58 : intervalOK 25523 z86J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C59 : intervalOK 25523 z86J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C60 : intervalOK 25523 z86J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C61 : intervalOK 25523 z86J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C62 : intervalOK 25523 z86J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C63 : intervalOK 25523 z86J 1134000000 1152000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C64 : intervalOK 25523 z86J 1152000000 1170000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C65 : intervalOK 25523 z86J 1170000000 1188000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C66 : intervalOK 25523 z86J 1188000000 1206000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C67 : intervalOK 25523 z86J 1206000000 1224000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C68 : intervalOK 25523 z86J 1224000000 1242000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C69 : intervalOK 25523 z86J 1242000000 1260000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C70 : intervalOK 25523 z86J 1260000000 1278000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C71 : intervalOK 25523 z86J 1278000000 1296000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C72 : intervalOK 25523 z86J 1296000000 1314000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C73 : intervalOK 25523 z86J 1314000000 1332000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C74 : intervalOK 25523 z86J 1332000000 1350000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C75 : intervalOK 25523 z86J 1350000000 1368000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C76 : intervalOK 25523 z86J 1368000000 1386000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C77 : intervalOK 25523 z86J 1386000000 1404000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C78 : intervalOK 25523 z86J 1404000000 1422000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C79 : intervalOK 25523 z86J 1422000000 1440000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C80 : intervalOK 25523 z86J 1440000000 1458000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C81 : intervalOK 25523 z86J 1458000000 1476000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C82 : intervalOK 25523 z86J 1476000000 1494000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C83 : intervalOK 25523 z86J 1494000000 1512000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C84 : intervalOK 25523 z86J 1512000000 1530000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C85 : intervalOK 25523 z86J 1530000000 1548000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C86 : intervalOK 25523 z86J 1548000000 1566000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C87 : intervalOK 25523 z86J 1566000000 1584000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C88 : intervalOK 25523 z86J 1584000000 1602000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C89 : intervalOK 25523 z86J 1602000000 1620000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C90 : intervalOK 25523 z86J 1620000000 1638000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C91 : intervalOK 25523 z86J 1638000000 1656000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z86C92 : intervalOK 25523 z86J 1656000000 1669127631 = true := by decide +kernel

theorem z86Part0 : Scan 25523 z86J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z86C0) (Scan.part z86C1)) (Scan.join (Scan.part z86C2) (Scan.part z86C3))) (Scan.join (Scan.join (Scan.part z86C4) (Scan.part z86C5)) (Scan.join (Scan.part z86C6) (Scan.part z86C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z86C8) (Scan.part z86C9)) (Scan.join (Scan.part z86C10) (Scan.part z86C11))) (Scan.join (Scan.join (Scan.part z86C12) (Scan.part z86C13)) (Scan.join (Scan.part z86C14) (Scan.part z86C15)))))
theorem z86Part16 : Scan 25523 z86J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z86C16) (Scan.part z86C17)) (Scan.join (Scan.part z86C18) (Scan.part z86C19))) (Scan.join (Scan.join (Scan.part z86C20) (Scan.part z86C21)) (Scan.join (Scan.part z86C22) (Scan.part z86C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z86C24) (Scan.part z86C25)) (Scan.join (Scan.part z86C26) (Scan.part z86C27))) (Scan.join (Scan.join (Scan.part z86C28) (Scan.part z86C29)) (Scan.join (Scan.part z86C30) (Scan.part z86C31)))))
theorem z86Part32 : Scan 25523 z86J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z86C32) (Scan.part z86C33)) (Scan.join (Scan.part z86C34) (Scan.part z86C35))) (Scan.join (Scan.join (Scan.part z86C36) (Scan.part z86C37)) (Scan.join (Scan.part z86C38) (Scan.part z86C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z86C40) (Scan.part z86C41)) (Scan.join (Scan.part z86C42) (Scan.part z86C43))) (Scan.join (Scan.join (Scan.part z86C44) (Scan.part z86C45)) (Scan.join (Scan.part z86C46) (Scan.part z86C47)))))
theorem z86Part48 : Scan 25523 z86J 864000000 1152000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z86C48) (Scan.part z86C49)) (Scan.join (Scan.part z86C50) (Scan.part z86C51))) (Scan.join (Scan.join (Scan.part z86C52) (Scan.part z86C53)) (Scan.join (Scan.part z86C54) (Scan.part z86C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z86C56) (Scan.part z86C57)) (Scan.join (Scan.part z86C58) (Scan.part z86C59))) (Scan.join (Scan.join (Scan.part z86C60) (Scan.part z86C61)) (Scan.join (Scan.part z86C62) (Scan.part z86C63)))))
theorem z86Part64 : Scan 25523 z86J 1152000000 1440000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z86C64) (Scan.part z86C65)) (Scan.join (Scan.part z86C66) (Scan.part z86C67))) (Scan.join (Scan.join (Scan.part z86C68) (Scan.part z86C69)) (Scan.join (Scan.part z86C70) (Scan.part z86C71)))) (Scan.join (Scan.join (Scan.join (Scan.part z86C72) (Scan.part z86C73)) (Scan.join (Scan.part z86C74) (Scan.part z86C75))) (Scan.join (Scan.join (Scan.part z86C76) (Scan.part z86C77)) (Scan.join (Scan.part z86C78) (Scan.part z86C79)))))
theorem z86Part80 : Scan 25523 z86J 1440000000 1669127631 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z86C80) (Scan.join (Scan.part z86C81) (Scan.part z86C82))) (Scan.join (Scan.part z86C83) (Scan.join (Scan.part z86C84) (Scan.part z86C85)))) (Scan.join (Scan.join (Scan.part z86C86) (Scan.join (Scan.part z86C87) (Scan.part z86C88))) (Scan.join (Scan.join (Scan.part z86C89) (Scan.part z86C90)) (Scan.join (Scan.part z86C91) (Scan.part z86C92)))))
theorem z86Passed : Scan 25523 z86J 0 1669127631 :=
  (Scan.join (Scan.join z86Part0 (Scan.join z86Part16 z86Part32)) (Scan.join z86Part48 (Scan.join z86Part64 z86Part80)))

end
end OrderTriple.Witness
