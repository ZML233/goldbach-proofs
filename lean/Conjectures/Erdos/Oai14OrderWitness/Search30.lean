import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Inv0
import Conjectures.Erdos.Oai14OrderWitness.Inv1
import Conjectures.Erdos.Oai14OrderWitness.Inv3
/-
SPDX-License-Identifier: Apache-2.0

Checked intervals for tags 0 and 3, marked addend.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def z181TagCode := markedList 1 216 220 115 221 library1 [0x1835018350213501d2a02c3f0219e0308a02f8e006840068400684006840233502335023350233500e7f00e7f00404003e2001950009a006a4004fc0020a0020a0000000000000000000000a2600a2600a2600a26,0x1b6501b6502e7e02b920368002e620393c0387f00a1a00a1a00a1900a19023350233502335023350118e0118e005b60054c005960020c00ce800917007670076700000000000000000000014e7014e7014e6014e6,0x1db301db3038590365303d9d038a203d5103cfb00de600de600de500de502335023350233502335014b6014b600ae600a3800dc80072e0158f00f7e011c4011c4000000000000000000000204b0204b0204b0204b,0x1f1d01f1d03e1603d8b0400003e33040000400000df900df900df900df9023350233502335023350180f0180f014560135a01a65010a0022660199401e0a01e0a003f3003f3003f2003f202c5c02c5c02c5c02c5c]
set_option maxRecDepth 32000 in
def z181Tag : Cache z181TagCode := fromSum (Eq.refl (1+z181TagCode))

def z181M : Nat := (0x6880000010000000640000001a00000072007900258003007b009a803400108091009400470016808a00a800478026008500a18048802c808000ba0049803c007b80be804a0043000000cb80000052800000e280000062000000d880000063800000d080000064800000c780000065000000be00000066000000ba80000067000000b280000067 <<< 13441)
def z181R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9daed763b1d6eb753a9d2e9743a1cee773399c8e471b8dc4e270381c2df70b75c0dc6fb65bad66e355b4d46c34dacd2
def z181TCode := makeCrate true 8387 15 9 z181Tag.val
set_option maxRecDepth 32000 in
def z181T : Cache z181TCode := fromSum (Eq.refl (1+z181TCode))

def z181UCode := makeCrate true 8387 13 4 (fetch false z181M shelves0)
set_option maxRecDepth 32000 in
def z181U : Cache z181UCode := fromSum (Eq.refl (1+z181UCode))

def z181VCode := makeCrate false 8387 12 4 (fetch true z181M shelves3)
set_option maxRecDepth 32000 in
def z181V : Cache z181VCode := fromSum (Eq.refl (1+z181VCode))

def z181B : Bundle := ⟨8387,9,4,4,z181T.val,z181U.val,z181V.val⟩

def z181J := schedule false z181B
set_option maxRecDepth 32000 in
theorem z181P : patrol ⟨0,3,false⟩ ⟨216,220,115,221,0,260⟩ z181M z181R z181B 173065745 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C0 : intervalOK 8387 z181J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C1 : intervalOK 8387 z181J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C2 : intervalOK 8387 z181J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C3 : intervalOK 8387 z181J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C4 : intervalOK 8387 z181J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C5 : intervalOK 8387 z181J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C6 : intervalOK 8387 z181J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C7 : intervalOK 8387 z181J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C8 : intervalOK 8387 z181J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z181C9 : intervalOK 8387 z181J 162000000 173065745 = true := by decide +kernel

theorem z181Part0 : Scan 8387 z181J 0 173065745 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z181C0) (Scan.part z181C1)) (Scan.join (Scan.part z181C2) (Scan.join (Scan.part z181C3) (Scan.part z181C4)))) (Scan.join (Scan.join (Scan.part z181C5) (Scan.part z181C6)) (Scan.join (Scan.part z181C7) (Scan.join (Scan.part z181C8) (Scan.part z181C9)))))
theorem z181Passed : Scan 8387 z181J 0 173065745 :=
  z181Part0

def z182R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f479bcde4f278bc5e0f077bbddcee76bb5d8ec75badd4ea74ba5d0e873b9dcce672391c6e371389c0e06fb7dbcde6eb75b8dc
set_option maxRecDepth 12000 in
theorem z182None : profileOK ⟨0,3,false⟩ ⟨216,220,221,8192,0,260⟩ 0 z182R = true := by decide +kernel

def z183TagCode := markedList 1 220 224 0 76 library1 [0x1bab01bab020690206901e7101e710226602266026f001e0a00836003f300835003f202c5c02c5c02c5c02c5c00c2b00c2b0004600046000ea000ea001df001df000ab000ab000000000000000000000000000000000000000000cca0000000cc900000,0x1cb601cb602e0d02e0d02ce302ce302ecc02ecc0308c02ddf00cba0083600cb90083502c5c02c5c02c5c02c5c0107c0107c001e4001e400252002520044100441004110015e002070000000207000000000000000000000000001a5600cca01a5500cc9,0x1dd401dd40383803838037a9037a90374f0374f037e7037e70118200cba0118200cb902c5c02c5c02c5c02c5c016e0016e00070300703007620076200a1500a150097b0061f0055800207005580020700000000000000000000028b001a56028af01a55,0x1ef601ef603e1c03e1c03e0e03e0e03dc603dc603ca003ca00119b011820119b0118202c5c02c5c02c5c02c5c01fdc01fdc0103201032010e1010e10124001240012d700f49008dc00558008dc00558004f900000004f900000037e4028b0037e4028af]
set_option maxRecDepth 32000 in
def z183Tag : Cache z183TagCode := fromSum (Eq.refl (1+z183TagCode))

def z183M : Nat := 0xee0000002d0000010f000000440000010301700061001a0143016000870026018f019000c4004503eb01800bc9005203cd01bb0bbd007103a901c50bb2007f037801e20ba7009e035002060b9b00be00000205000000cc00000279000000eb000002890000010b0000029f0000012a000002950000013d000002be00000158000002ad00000178000002bf00000197000002ba000001b6000002c7000001d5000002c8000001f5000002c500000214000002bd00000233000002aa00000252000002a400000272000002900000029100000276000002b000000270000002cf0000025f000002ee000002400000030e000002310000032d000002180000034c0000020e0000036b000001e20000038b000001de000003aa000001c3000003c9000001a6000003e8000001a80000040800000189000004270000017f000004460000016700000465000001600000048400000140000004a40000013d000004c300000136000004e200000115000005010000011a000005210000010a00000540000000fa0000055f000000f10000057e000000e80000059d000000dd000005bd000000ce000005dc000000c3000005fb000000c50000061a000000ac0000063a000000bc00000659000000a400000678000000a90000069700000095000006b700000092000006d600000084000006f50000008c000007140000007e00000733000000780000075300000079000007720000006e0000079100000069000007b000000062000007d000000064000007ef000000610000080e000000570000082d0000004d0000084d000000540000086c0000004c0000088b00000048000008aa00000046000008c90000004f000008e900000038000009080000003c000009270000003a000009460000003a00000966000000320000098500000036000009a400000032000009c300000030000009e30000002b00000a020000002a00000a210000002900000a400000002600000a5f0000002800000a7f0000001d00000a9e0000002700000abd0000001c00000adc0000001f00000afc0000001c00000b1b0000002200000b3a0000001800000b590000001400000b790000001a00000b980000001600000bb70000001900000bd60000001400000bf50000001500000c150000001200000c340000001300000c530000001100000c720000001300000c920000001000000cb10000000f00000cd00000000c00000cef0000001300000d0e0000000900000d2e0000000c00000d4d0000000d00000d6c0000000c00000d8b0000000a00000dab0000000a00000dca0000000c00000de90000000800000e080000000900000e280000000800000e470000000800000e660000000900000e850000000600000ea40000000600000ec40000000900000ee30000000700000f020000000600000f210000000800000f410000000700000f600000000300000f7f0000000700000f9e0000000400000fbe0000000200000fdd0000000500000ffc000000060000101b000000030000103a000000030000105a0000000500001079000000020000109800000004000010b700000004000010d700000003000010f60000000100001115000000050000113400000003000011540000000300001173000000040000119200000001000011b100000001000011d000000003000011f0000000010000120f000000020000122e000000020000124d000000040000126d000000000000128c00000001000012ab00000001000012ca00000001000012ea0000000200001309000000010000132800000002000013470000000000001366000000030000138600000000000013a500000002000013c400000001000013e30000000000001403000000000000142200000001000014410000000000001460000000010000147f000000020000149f00000002000014be00000000000014dd00000000000014fc000000000000151c000000000000153b000000010000155a0000000000001579000000000000159900000000000015b800000001000015d700000000000015f60000000200001615000000000000163500000000000016540000000000001673000000000000169200000000000016b200000001000016d100000001000016f0000000000000170f000000000000172f000000000000174e000000000000176d000000000000178c00000001000017ab00000000000017cb00000000000017ea0000000000001809000000000000182800000000000018480000000100001867000000000000188600000000000018a500000000000018c500000000000018e400000000000019030000000100001922000000000000194100000000000019610000000000001980000000000000199f00000000000019be00000000000019de00000000000019fd0000000000001a1c0000000000001a3b0000000000001a5a0000000000001a7a0000000000001a990000000000001ab80000000000001ad70000000000001af70000000000001b160000000000001b350000000000001b540000000100001b74
def z183R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9daed763b1d6eb753a9d0e873b9dcce672391c6e372385c8e071b75c2da70359bc006e001b4006b801a600
def z183TCode := makeCrate true 21767 16 4 z183Tag.val
set_option maxRecDepth 32000 in
def z183T : Cache z183TCode := fromSum (Eq.refl (1+z183TCode))

def z183UCode := makeCrate true 21767 15 8 (fetch false z183M shelves0)
set_option maxRecDepth 32000 in
def z183U : Cache z183UCode := fromSum (Eq.refl (1+z183UCode))

def z183VCode := makeCrate false 21767 13 4 (fetch true z183M shelves3)
set_option maxRecDepth 32000 in
def z183V : Cache z183VCode := fromSum (Eq.refl (1+z183VCode))

def z183B : Bundle := ⟨21767,4,8,4,z183T.val,z183U.val,z183V.val⟩

def z183J := schedule false z183B
set_option maxRecDepth 32000 in
theorem z183P : patrol ⟨0,3,false⟩ ⟨220,224,0,76,0,260⟩ z183M z183R z183B 1344395221 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C0 : intervalOK 21767 z183J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C1 : intervalOK 21767 z183J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C2 : intervalOK 21767 z183J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C3 : intervalOK 21767 z183J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C4 : intervalOK 21767 z183J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C5 : intervalOK 21767 z183J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C6 : intervalOK 21767 z183J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C7 : intervalOK 21767 z183J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C8 : intervalOK 21767 z183J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C9 : intervalOK 21767 z183J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C10 : intervalOK 21767 z183J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C11 : intervalOK 21767 z183J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C12 : intervalOK 21767 z183J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C13 : intervalOK 21767 z183J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C14 : intervalOK 21767 z183J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C15 : intervalOK 21767 z183J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C16 : intervalOK 21767 z183J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C17 : intervalOK 21767 z183J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C18 : intervalOK 21767 z183J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C19 : intervalOK 21767 z183J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C20 : intervalOK 21767 z183J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C21 : intervalOK 21767 z183J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C22 : intervalOK 21767 z183J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C23 : intervalOK 21767 z183J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C24 : intervalOK 21767 z183J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C25 : intervalOK 21767 z183J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C26 : intervalOK 21767 z183J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C27 : intervalOK 21767 z183J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C28 : intervalOK 21767 z183J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C29 : intervalOK 21767 z183J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C30 : intervalOK 21767 z183J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C31 : intervalOK 21767 z183J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C32 : intervalOK 21767 z183J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C33 : intervalOK 21767 z183J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C34 : intervalOK 21767 z183J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C35 : intervalOK 21767 z183J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C36 : intervalOK 21767 z183J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C37 : intervalOK 21767 z183J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C38 : intervalOK 21767 z183J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C39 : intervalOK 21767 z183J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C40 : intervalOK 21767 z183J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C41 : intervalOK 21767 z183J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C42 : intervalOK 21767 z183J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C43 : intervalOK 21767 z183J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C44 : intervalOK 21767 z183J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C45 : intervalOK 21767 z183J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C46 : intervalOK 21767 z183J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C47 : intervalOK 21767 z183J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C48 : intervalOK 21767 z183J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C49 : intervalOK 21767 z183J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C50 : intervalOK 21767 z183J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C51 : intervalOK 21767 z183J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C52 : intervalOK 21767 z183J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C53 : intervalOK 21767 z183J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C54 : intervalOK 21767 z183J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C55 : intervalOK 21767 z183J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C56 : intervalOK 21767 z183J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C57 : intervalOK 21767 z183J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C58 : intervalOK 21767 z183J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C59 : intervalOK 21767 z183J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C60 : intervalOK 21767 z183J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C61 : intervalOK 21767 z183J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C62 : intervalOK 21767 z183J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C63 : intervalOK 21767 z183J 1134000000 1152000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C64 : intervalOK 21767 z183J 1152000000 1170000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C65 : intervalOK 21767 z183J 1170000000 1188000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C66 : intervalOK 21767 z183J 1188000000 1206000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C67 : intervalOK 21767 z183J 1206000000 1224000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C68 : intervalOK 21767 z183J 1224000000 1242000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C69 : intervalOK 21767 z183J 1242000000 1260000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C70 : intervalOK 21767 z183J 1260000000 1278000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C71 : intervalOK 21767 z183J 1278000000 1296000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C72 : intervalOK 21767 z183J 1296000000 1314000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C73 : intervalOK 21767 z183J 1314000000 1332000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z183C74 : intervalOK 21767 z183J 1332000000 1344395221 = true := by decide +kernel

theorem z183Part0 : Scan 21767 z183J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z183C0) (Scan.part z183C1)) (Scan.join (Scan.part z183C2) (Scan.part z183C3))) (Scan.join (Scan.join (Scan.part z183C4) (Scan.part z183C5)) (Scan.join (Scan.part z183C6) (Scan.part z183C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z183C8) (Scan.part z183C9)) (Scan.join (Scan.part z183C10) (Scan.part z183C11))) (Scan.join (Scan.join (Scan.part z183C12) (Scan.part z183C13)) (Scan.join (Scan.part z183C14) (Scan.part z183C15)))))
theorem z183Part16 : Scan 21767 z183J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z183C16) (Scan.part z183C17)) (Scan.join (Scan.part z183C18) (Scan.part z183C19))) (Scan.join (Scan.join (Scan.part z183C20) (Scan.part z183C21)) (Scan.join (Scan.part z183C22) (Scan.part z183C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z183C24) (Scan.part z183C25)) (Scan.join (Scan.part z183C26) (Scan.part z183C27))) (Scan.join (Scan.join (Scan.part z183C28) (Scan.part z183C29)) (Scan.join (Scan.part z183C30) (Scan.part z183C31)))))
theorem z183Part32 : Scan 21767 z183J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z183C32) (Scan.part z183C33)) (Scan.join (Scan.part z183C34) (Scan.part z183C35))) (Scan.join (Scan.join (Scan.part z183C36) (Scan.part z183C37)) (Scan.join (Scan.part z183C38) (Scan.part z183C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z183C40) (Scan.part z183C41)) (Scan.join (Scan.part z183C42) (Scan.part z183C43))) (Scan.join (Scan.join (Scan.part z183C44) (Scan.part z183C45)) (Scan.join (Scan.part z183C46) (Scan.part z183C47)))))
theorem z183Part48 : Scan 21767 z183J 864000000 1152000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z183C48) (Scan.part z183C49)) (Scan.join (Scan.part z183C50) (Scan.part z183C51))) (Scan.join (Scan.join (Scan.part z183C52) (Scan.part z183C53)) (Scan.join (Scan.part z183C54) (Scan.part z183C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z183C56) (Scan.part z183C57)) (Scan.join (Scan.part z183C58) (Scan.part z183C59))) (Scan.join (Scan.join (Scan.part z183C60) (Scan.part z183C61)) (Scan.join (Scan.part z183C62) (Scan.part z183C63)))))
theorem z183Part64 : Scan 21767 z183J 1152000000 1344395221 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z183C64) (Scan.part z183C65)) (Scan.join (Scan.part z183C66) (Scan.join (Scan.part z183C67) (Scan.part z183C68)))) (Scan.join (Scan.join (Scan.part z183C69) (Scan.join (Scan.part z183C70) (Scan.part z183C71))) (Scan.join (Scan.part z183C72) (Scan.join (Scan.part z183C73) (Scan.part z183C74)))))
theorem z183Passed : Scan 21767 z183J 0 1344395221 :=
  (Scan.join (Scan.join z183Part0 z183Part16) (Scan.join z183Part32 (Scan.join z183Part48 z183Part64)))

end
end OrderTriple.Witness
