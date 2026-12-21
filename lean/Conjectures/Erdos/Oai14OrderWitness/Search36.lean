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

def z200TagCode := markedList 1 234 236 59 80 library1 [0x3c4803c48036a6036a60375d0375d0367703677039b0039b0035b8035b8038ea038ea03fc203fc2009a1009a1009a0009a00162e0162e0162e0162e02304023040230402304058b8058b8058b8058b8013e2013e200e1300e130072c0072c0073b0073b008670086700a2400a2400a7d00a7d009bb009bb00f3900f390143b00d840000000000000000000000ab00040e00ab00040d000000000000000000000515f0515f0515e0515e,0x3e3c03e3c03db903db903dcf03dcf03db003db003e9f03e9f03c6903c6903f2403f24040000400000e3a00e3a00e3a00e3a0162e0162e0162e0162e02335023350233502335058b8058b8058b8058b8019cb019cb01577015770105d0105d010500105001116011160135f0135f0127201272011280112801a9b01a9b0217b01a5e00000000000000000000011b700ab0011b700ab0009f2009f2009f2009f206fc806fc806fc806fc8]
set_option maxRecDepth 32000 in
def z200Tag : Cache z200TagCode := fromSum (Eq.refl (1+z200TagCode))

def z200M : Nat := (0x32200000032000002fe000000620000036c03a0009a000c03440376009e00240320046e00a000640000050a0000007c000004d2000000bc00000530000000c8000004f6000000cc000004c0000000d000000490000000d <<< 14787)
def z200R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67a3d1e6f3793c9e0f077bbde0ed77bb1dce9763a1d4e7
def z200TCode := makeCrate true 10979 14 2 z200Tag.val
set_option maxRecDepth 32000 in
def z200T : Cache z200TCode := fromSum (Eq.refl (1+z200TCode))

def z200UCode := makeCrate true 10979 13 3 (fetch false z200M shelves0)
set_option maxRecDepth 32000 in
def z200U : Cache z200UCode := fromSum (Eq.refl (1+z200UCode))

def z200VCode := makeCrate false 10979 11 2 (fetch true z200M shelves3)
set_option maxRecDepth 32000 in
def z200V : Cache z200VCode := fromSum (Eq.refl (1+z200VCode))

def z200B : Bundle := ⟨10979,2,3,2,z200T.val,z200U.val,z200V.val⟩

def z200J := schedule false z200B
set_option maxRecDepth 32000 in
theorem z200P : patrol ⟨0,3,false⟩ ⟨234,236,59,80,0,260⟩ z200M z200R z200B 61328694 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z200C0 : intervalOK 10979 z200J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z200C1 : intervalOK 10979 z200J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z200C2 : intervalOK 10979 z200J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z200C3 : intervalOK 10979 z200J 54000000 61328694 = true := by decide +kernel

theorem z200Part0 : Scan 10979 z200J 0 61328694 :=
  (Scan.join (Scan.join (Scan.part z200C0) (Scan.part z200C1)) (Scan.join (Scan.part z200C2) (Scan.part z200C3)))
theorem z200Passed : Scan 10979 z200J 0 61328694 :=
  z200Part0

def z201TagCode := markedList 1 234 236 80 123 library1 [0x3c4803c48036a6036a60375d0375d0367703677039b0039b003906035b803b42038ea0400003fc200e3a009a100e3a009a00162e0162e0162e0162e02304023040230402304058b8058b8058b8058b8013e2013e200e1300e130072c0072c0073b0073b008670086700a2400a2400bcd00a7d00bf8009bb0138300f3901a5e0143b0000000000000000000000ab000ab000ab000ab0000000000000000000000515f0515f0515e0515e,0x3e3c03e3c03db903db903dcf03dcf03db003db003e9f03e9f03e3b03c690400003f2404000040000119b00e3a0119b00e3a0162e0162e0162e0162e02335023350233502335058b8058b8058b8058b8019cb019cb01577015770105d0105d010500105001116011160135f0135f013e401272016ca0112801f2501a9b0283d0217b0017f000000017e00000011b7011b7011b7011b7009f2009f2009f2009f206fc806fc806fc806fc8]
set_option maxRecDepth 32000 in
def z201Tag : Cache z201TagCode := fromSum (Eq.refl (1+z201TagCode))

def z201M : Nat := (0x191000000190000017f000000310000017001d000320006016001bb0034001200000237000000320000021e000000330000020700000035000001f100000035000001dc00000035 <<< 14912)
def z201R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9e8f479bcde4f2783c1deef783b5deec773a9d8e9
def z201TCode := makeCrate true 8039 14 6 z201Tag.val
set_option maxRecDepth 32000 in
def z201T : Cache z201TCode := fromSum (Eq.refl (1+z201TCode))

def z201UCode := makeCrate true 8039 12 2 (fetch false z201M shelves0)
set_option maxRecDepth 32000 in
def z201U : Cache z201UCode := fromSum (Eq.refl (1+z201UCode))

def z201VCode := makeCrate false 8039 11 1 (fetch true z201M shelves3)
set_option maxRecDepth 32000 in
def z201V : Cache z201VCode := fromSum (Eq.refl (1+z201VCode))

def z201B : Bundle := ⟨8039,6,2,1,z201T.val,z201U.val,z201V.val⟩

def z201J := schedule false z201B
set_option maxRecDepth 32000 in
theorem z201P : patrol ⟨0,3,false⟩ ⟨234,236,80,123,0,260⟩ z201M z201R z201B 45460545 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z201C0 : intervalOK 8039 z201J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z201C1 : intervalOK 8039 z201J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z201C2 : intervalOK 8039 z201J 36000000 45460545 = true := by decide +kernel

theorem z201Part0 : Scan 8039 z201J 0 45460545 :=
  (Scan.join (Scan.part z201C0) (Scan.join (Scan.part z201C1) (Scan.part z201C2)))
theorem z201Passed : Scan 8039 z201J 0 45460545 :=
  z201Part0

def z202R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9e8f479bcde4f2783c1deef773b9daed
set_option maxRecDepth 12000 in
theorem z202None : profileOK ⟨0,3,false⟩ ⟨234,236,123,8192,0,260⟩ 0 z202R = true := by decide +kernel

def z203TagCode := markedList 1 236 238 0 50 library1 [0x2000020000202d0202d01ded01ded01dc701dc701e6a01e6a020ef020ef01d2501d2501e5601e560299e0299e0283d0283d0017f0017f0017e0017e011b7011b7011b7011b7014af009f2014af009f206fc806fc806fc806fc8005fc005fc001b0001b00044a0044a001e1001e10052a0052a00093000930073000730002c4002c400ca800ca8006240062401ebb01ebb01cca01cca01cca01cca00000000000000000000000000000000000000000000000000000000000002038000000203800000,0x20000200002cf002cf002c3502c3502bd902bd902ccd02ccd02e3402e3402b4202b4202a7902a79035fe035fe036f0036f0006a9006a9006a8006a80192a0192a019290192902010014af02010014af06fc806fc806fc806fc800ac300ac30032700327005fa005fa0038f0038f00638006380020200202008ee008ee002dc002dc010e7010e7007e7007e70207e0207e01cca01cca01cca01cca0000000000000000000000000000000000000000000000000000000000000425b020380425a02038]
set_option maxRecDepth 32000 in
def z203Tag : Cache z203TagCode := fromSum (Eq.refl (1+z203TagCode))

def z203M : Nat := 0x1b500000016000001a10000002d000001dd01f9004a0003022501e30070000f0287026a00ad002e0776024f0c69003b071102a30c5e005a06d302d40c5200680000031a000000870000035c000000a700000373000000b50000039e000000d400000465000000f400000497000001130000048e000001260000049100000141000004cd00000161000004d900000180000004e60000019f000004e1000001be000004ef000001de0000050f000001fd000004c60000021c000004e60000023b000004c00000025a000004b30000027a00000482000002990000046b000002b80000045b000002d70000042f000002f70000040700000316000003df00000335000003bf00000354000003a50000037400000372000003930000034e000003b200000332000003d100000303000003f0000002e800000410000002c40000042f000002980000044e0000028d0000046d000002770000048d0000024b000004ac00000239000004cb0000021d000004ea0000020f00000509000001e300000529000001df00000548000001c300000567000001a600000586000001a8000005a600000189000005c50000017f000005e40000016700000603000001600000062300000140000006420000013d000006610000013600000680000001150000069f0000011a000006bf0000010a000006de000000fa000006fd000000f10000071c000000e80000073c000000dd0000075b000000ce0000077a000000c300000799000000c5000007b9000000ac000007d8000000bc000007f7000000a400000816000000a9000008350000009500000855000000920000087400000084000008930000008c000008b20000007e000008d200000078000008f100000079000009100000006e0000092f000000690000094f000000620000096e000000640000098d00000061000009ac00000057000009cb0000004d000009eb0000005400000a0a0000004c00000a290000004800000a480000004600000a680000004f00000a870000003800000aa60000003c00000ac50000003a00000ae50000003a00000b040000003200000b230000003600000b420000003200000b610000003000000b810000002b00000ba00000002a00000bbf0000002900000bde0000002600000bfe0000002800000c1d0000001d00000c3c0000002700000c5b0000001c00000c7a0000001f00000c9a0000001c00000cb90000002200000cd80000001800000cf70000001400000d170000001a00000d360000001600000d550000001900000d740000001400000d940000001500000db30000001200000dd20000001300000df10000001100000e100000001300000e300000001000000e4f0000000f00000e6e0000000c00000e8d0000001300000ead0000000900000ecc0000000c00000eeb0000000d00000f0a0000000c00000f2a0000000a00000f490000000a00000f680000000c00000f870000000800000fa60000000900000fc60000000800000fe50000000800001004000000090000102300000006000010430000000600001062000000090000108100000007000010a000000006000010c000000008000010df00000007000010fe000000030000111d000000070000113c000000040000115c000000020000117b000000050000119a00000006000011b900000003000011d900000003000011f80000000500001217000000020000123600000004000012560000000400001275000000030000129400000001000012b300000005000012d200000003000012f200000003000013110000000400001330000000010000134f000000010000136f000000030000138e00000001000013ad00000002000013cc00000002000013eb000000040000140b000000000000142a00000001000014490000000100001468000000010000148800000002000014a700000001000014c600000002000014e50000000000001505000000030000152400000000000015430000000200001562000000010000158100000000000015a100000000000015c000000001000015df00000000000015fe000000010000161e000000020000163d000000020000165c000000000000167b000000000000169b00000000000016ba00000000000016d900000001000016f80000000000001717000000000000173700000000000017560000000100001775000000000000179400000002000017b400000000000017d300000000000017f2000000000000181100000000000018310000000000001850000000010000186f000000010000188e00000000000018ad00000000000018cd00000000000018ec000000000000190b000000000000192a000000010000194a0000000000001969000000000000198800000000000019a700000000000019c700000000000019e60000000100001a050000000000001a240000000000001a430000000000001a630000000000001a820000000000001aa10000000100001ac00000000000001ae00000000000001aff0000000000001b1e0000000000001b3d0000000000001b5c0000000000001b7c0000000000001b9b0000000000001bba0000000000001bd90000000000001bf90000000000001c180000000000001c370000000000001c560000000000001c760000000000001c950000000000001cb40000000000001cd30000000000001cf20000000100001d12
def z203R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1ecf67abd5e8f4793c9e2f1793bde2ee783addce876391d40073801c600
def z203TCode := makeCrate true 52067 16 1 z203Tag.val
set_option maxRecDepth 32000 in
def z203T : Cache z203TCode := fromSum (Eq.refl (1+z203TCode))

def z203UCode := makeCrate true 52067 16 6 (fetch false z203M shelves0)
set_option maxRecDepth 32000 in
def z203U : Cache z203UCode := fromSum (Eq.refl (1+z203UCode))

def z203VCode := makeCrate false 52067 13 4 (fetch true z203M shelves3)
set_option maxRecDepth 32000 in
def z203V : Cache z203VCode := fromSum (Eq.refl (1+z203VCode))

def z203B : Bundle := ⟨52067,1,6,4,z203T.val,z203U.val,z203V.val⟩

def z203J := schedule false z203B
set_option maxRecDepth 32000 in
theorem z203P : patrol ⟨0,3,false⟩ ⟨236,238,0,50,0,260⟩ z203M z203R z203B 1149118690 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C0 : intervalOK 52067 z203J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C1 : intervalOK 52067 z203J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C2 : intervalOK 52067 z203J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C3 : intervalOK 52067 z203J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C4 : intervalOK 52067 z203J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C5 : intervalOK 52067 z203J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C6 : intervalOK 52067 z203J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C7 : intervalOK 52067 z203J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C8 : intervalOK 52067 z203J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C9 : intervalOK 52067 z203J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C10 : intervalOK 52067 z203J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C11 : intervalOK 52067 z203J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C12 : intervalOK 52067 z203J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C13 : intervalOK 52067 z203J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C14 : intervalOK 52067 z203J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C15 : intervalOK 52067 z203J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C16 : intervalOK 52067 z203J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C17 : intervalOK 52067 z203J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C18 : intervalOK 52067 z203J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C19 : intervalOK 52067 z203J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C20 : intervalOK 52067 z203J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C21 : intervalOK 52067 z203J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C22 : intervalOK 52067 z203J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C23 : intervalOK 52067 z203J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C24 : intervalOK 52067 z203J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C25 : intervalOK 52067 z203J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C26 : intervalOK 52067 z203J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C27 : intervalOK 52067 z203J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C28 : intervalOK 52067 z203J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C29 : intervalOK 52067 z203J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C30 : intervalOK 52067 z203J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C31 : intervalOK 52067 z203J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C32 : intervalOK 52067 z203J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C33 : intervalOK 52067 z203J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C34 : intervalOK 52067 z203J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C35 : intervalOK 52067 z203J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C36 : intervalOK 52067 z203J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C37 : intervalOK 52067 z203J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C38 : intervalOK 52067 z203J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C39 : intervalOK 52067 z203J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C40 : intervalOK 52067 z203J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C41 : intervalOK 52067 z203J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C42 : intervalOK 52067 z203J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C43 : intervalOK 52067 z203J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C44 : intervalOK 52067 z203J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C45 : intervalOK 52067 z203J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C46 : intervalOK 52067 z203J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C47 : intervalOK 52067 z203J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C48 : intervalOK 52067 z203J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C49 : intervalOK 52067 z203J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C50 : intervalOK 52067 z203J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C51 : intervalOK 52067 z203J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C52 : intervalOK 52067 z203J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C53 : intervalOK 52067 z203J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C54 : intervalOK 52067 z203J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C55 : intervalOK 52067 z203J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C56 : intervalOK 52067 z203J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C57 : intervalOK 52067 z203J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C58 : intervalOK 52067 z203J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C59 : intervalOK 52067 z203J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C60 : intervalOK 52067 z203J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C61 : intervalOK 52067 z203J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C62 : intervalOK 52067 z203J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z203C63 : intervalOK 52067 z203J 1134000000 1149118690 = true := by decide +kernel

theorem z203Part0 : Scan 52067 z203J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z203C0) (Scan.part z203C1)) (Scan.join (Scan.part z203C2) (Scan.part z203C3))) (Scan.join (Scan.join (Scan.part z203C4) (Scan.part z203C5)) (Scan.join (Scan.part z203C6) (Scan.part z203C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z203C8) (Scan.part z203C9)) (Scan.join (Scan.part z203C10) (Scan.part z203C11))) (Scan.join (Scan.join (Scan.part z203C12) (Scan.part z203C13)) (Scan.join (Scan.part z203C14) (Scan.part z203C15)))))
theorem z203Part16 : Scan 52067 z203J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z203C16) (Scan.part z203C17)) (Scan.join (Scan.part z203C18) (Scan.part z203C19))) (Scan.join (Scan.join (Scan.part z203C20) (Scan.part z203C21)) (Scan.join (Scan.part z203C22) (Scan.part z203C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z203C24) (Scan.part z203C25)) (Scan.join (Scan.part z203C26) (Scan.part z203C27))) (Scan.join (Scan.join (Scan.part z203C28) (Scan.part z203C29)) (Scan.join (Scan.part z203C30) (Scan.part z203C31)))))
theorem z203Part32 : Scan 52067 z203J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z203C32) (Scan.part z203C33)) (Scan.join (Scan.part z203C34) (Scan.part z203C35))) (Scan.join (Scan.join (Scan.part z203C36) (Scan.part z203C37)) (Scan.join (Scan.part z203C38) (Scan.part z203C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z203C40) (Scan.part z203C41)) (Scan.join (Scan.part z203C42) (Scan.part z203C43))) (Scan.join (Scan.join (Scan.part z203C44) (Scan.part z203C45)) (Scan.join (Scan.part z203C46) (Scan.part z203C47)))))
theorem z203Part48 : Scan 52067 z203J 864000000 1149118690 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z203C48) (Scan.part z203C49)) (Scan.join (Scan.part z203C50) (Scan.part z203C51))) (Scan.join (Scan.join (Scan.part z203C52) (Scan.part z203C53)) (Scan.join (Scan.part z203C54) (Scan.part z203C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z203C56) (Scan.part z203C57)) (Scan.join (Scan.part z203C58) (Scan.part z203C59))) (Scan.join (Scan.join (Scan.part z203C60) (Scan.part z203C61)) (Scan.join (Scan.part z203C62) (Scan.part z203C63)))))
theorem z203Passed : Scan 52067 z203J 0 1149118690 :=
  (Scan.join (Scan.join z203Part0 z203Part16) (Scan.join z203Part32 z203Part48))

end
end OrderTriple.Witness
