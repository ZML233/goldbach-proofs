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

def z102TagCode := markedList 1 234 236 59 80 library1 [0x3c4803c48036a6036a60375d0375d0367703677039b0039b0035b8035b8038ea038ea03fc203fc2009a1009a1009a0009a00162e0162e0162e0162e02304023040230402304058b8058b8058b8058b8013e2013e200e1300e130072c0072c0073b0073b008670086700a2400a2400a7d00a7d009bb009bb00f3900f390143b00d840000000000000000000000ab00040e00ab00040d000000000000000000000515f0515f0515e0515e,0x3e3c03e3c03db903db903dcf03dcf03db003db003e9f03e9f03c6903c6903f2403f24040000400000e3a00e3a00e3a00e3a0162e0162e0162e0162e02335023350233502335058b8058b8058b8058b8019cb019cb01577015770105d0105d010500105001116011160135f0135f0127201272011280112801a9b01a9b0217b01a5e00000000000000000000011b700ab0011b700ab0009f2009f2009f2009f206fc806fc806fc806fc8]
set_option maxRecDepth 32000 in
def z102Tag : Cache z102TagCode := fromSum (Eq.refl (1+z102TagCode))

def z102M : Nat := (0x1d000000006000001bb00000007000001a900000009000000000000000000000000020e000000a500000208000000ac000001f1000000ad000001de000000af000001c8000000af <<< 14784)
def z102R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67a3d1e6f3793c9e0f077bbddaed763b1d8e975ba1d4e7
def z102TCode := makeCrate true 4127 14 4 z102Tag.val
set_option maxRecDepth 32000 in
def z102T : Cache z102TCode := fromSum (Eq.refl (1+z102TCode))

def z102UCode := makeCrate true 4127 12 4 (fetch false z102M shelves3)
set_option maxRecDepth 32000 in
def z102U : Cache z102UCode := fromSum (Eq.refl (1+z102UCode))

def z102VCode := makeCrate false 4127 11 2 (fetch true z102M shelves0)
set_option maxRecDepth 32000 in
def z102V : Cache z102VCode := fromSum (Eq.refl (1+z102VCode))

def z102B : Bundle := ⟨4127,4,4,2,z102T.val,z102U.val,z102V.val⟩

def z102J := schedule false z102B
set_option maxRecDepth 32000 in
theorem z102P : patrol ⟨3,0,false⟩ ⟨234,236,59,80,0,260⟩ z102M z102R z102B 25971211 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z102C0 : intervalOK 4127 z102J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z102C1 : intervalOK 4127 z102J 18000000 25971211 = true := by decide +kernel

theorem z102Part0 : Scan 4127 z102J 0 25971211 :=
  (Scan.join (Scan.part z102C0) (Scan.part z102C1))
theorem z102Passed : Scan 4127 z102J 0 25971211 :=
  z102Part0

def z103R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9e8f479bcde4f2783c1deef76bb5d8ec753a9d2e9
set_option maxRecDepth 12000 in
theorem z103None : profileOK ⟨3,0,false⟩ ⟨234,236,80,8192,0,260⟩ 0 z103R = true := by decide +kernel

def z104TagCode := markedList 1 236 238 0 50 library1 [0x2000020000202d0202d01ded01ded01dc701dc701e6a01e6a020ef020ef01d2501d2501e5601e560299e0299e0283d0283d0017f0017f0017e0017e011b7011b7011b7011b7014af009f2014af009f206fc806fc806fc806fc8005fc005fc001b0001b00044a0044a001e1001e10052a0052a00093000930073000730002c4002c400ca800ca8006240062401ebb01ebb01cca01cca01cca01cca00000000000000000000000000000000000000000000000000000000000002038000000203800000,0x20000200002cf002cf002c3502c3502bd902bd902ccd02ccd02e3402e3402b4202b4202a7902a79035fe035fe036f0036f0006a9006a9006a8006a80192a0192a019290192902010014af02010014af06fc806fc806fc806fc800ac300ac30032700327005fa005fa0038f0038f00638006380020200202008ee008ee002dc002dc010e7010e7007e7007e70207e0207e01cca01cca01cca01cca0000000000000000000000000000000000000000000000000000000000000425b020380425a02038]
set_option maxRecDepth 32000 in
def z104Tag : Cache z104TagCode := fromSum (Eq.refl (1+z104TagCode))

def z104M : Nat := 0x1f9000000020000028400000029000003390000006500000cb400000c2200000c3100000c1600000b8702370c0b00b000000273000000cf000002f7000000ee000002ec000000fd000002f90000011c000003170000013b000003380000015a000003250000016d0000032b0000018900000339000001a80000034a000001c700000339000001e70000033f00000206000003370000022500000330000002440000031800000263000002fe00000283000002f9000002a2000002dc000002c1000002ce000002e0000002b2000003000000028f0000031f000002820000033e0000026f0000035d000002480000037d000002380000039c0000021b000003bb0000020f000003da000001e2000003f9000001df00000419000001c300000438000001a600000457000001a80000047600000189000004960000017f000004b500000167000004d400000160000004f300000140000005130000013d00000532000001360000055100000115000005700000011a0000058f0000010a000005af000000fa000005ce000000f1000005ed000000e80000060c000000dd0000062c000000ce0000064b000000c30000066a000000c500000689000000ac000006a8000000bc000006c8000000a4000006e7000000a9000007060000009500000725000000920000074500000084000007640000008c000007830000007e000007a200000078000007c200000079000007e10000006e00000800000000690000081f000000620000083e000000640000085e000000610000087d000000570000089c0000004d000008bb00000054000008db0000004c000008fa000000480000091900000046000009380000004f0000095800000038000009770000003c000009960000003a000009b50000003a000009d400000032000009f40000003600000a130000003200000a320000003000000a510000002b00000a710000002a00000a900000002900000aaf0000002600000ace0000002800000aee0000001d00000b0d0000002700000b2c0000001c00000b4b0000001f00000b6a0000001c00000b8a0000002200000ba90000001800000bc80000001400000be70000001a00000c070000001600000c260000001900000c450000001400000c640000001500000c840000001200000ca30000001300000cc20000001100000ce10000001300000d000000001000000d200000000f00000d3f0000000c00000d5e0000001300000d7d0000000900000d9d0000000c00000dbc0000000d00000ddb0000000c00000dfa0000000a00000e190000000a00000e390000000c00000e580000000800000e770000000900000e960000000800000eb60000000800000ed50000000900000ef40000000600000f130000000600000f330000000900000f520000000700000f710000000600000f900000000800000faf0000000700000fcf0000000300000fee000000070000100d000000040000102c000000020000104c000000050000106b000000060000108a00000003000010a900000003000010c900000005000010e80000000200001107000000040000112600000004000011450000000300001165000000010000118400000005000011a300000003000011c200000003000011e200000004000012010000000100001220000000010000123f000000030000125f000000010000127e000000020000129d00000002000012bc00000004000012db00000000000012fb000000010000131a000000010000133900000001000013580000000200001378000000010000139700000002000013b600000000000013d500000003000013f50000000000001414000000020000143300000001000014520000000000001471000000000000149100000001000014b000000000000014cf00000001000014ee000000020000150e000000020000152d000000000000154c000000000000156b000000000000158a00000000000015aa00000001000015c900000000000015e80000000000001607000000000000162700000001000016460000000000001665000000020000168400000000000016a400000000000016c300000000000016e2000000000000170100000000000017200000000100001740000000010000175f000000000000177e000000000000179d00000000000017bd00000000000017dc00000000000017fb000000010000181a000000000000183a00000000000018590000000000001878000000000000189700000000000018b600000001000018d600000000000018f50000000000001914000000000000193300000000000019530000000000001972000000010000199100000000000019b000000000000019d000000000000019ef0000000000001a0e0000000000001a2d0000000000001a4c0000000000001a6c0000000000001a8b0000000000001aaa0000000000001ac90000000000001ae90000000000001b080000000000001b270000000000001b460000000000001b650000000000001b850000000000001ba40000000000001bc30000000100001be20000000000001c020000000000001c210000000000001c400000000000001c5f0000000000001c7f0000000000001c9e0000000000001cbd0000000000001cdc0000000000001cfb0000000000001d1b0000000000001d3a0000000000001d59
def z104R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1ecf67abd5e8f4793c9e2f177bbddcee76baddae876391d40073801c600
def z104TCode := makeCrate true 53783 16 1 z104Tag.val
set_option maxRecDepth 32000 in
def z104T : Cache z104TCode := fromSum (Eq.refl (1+z104TCode))

def z104UCode := makeCrate true 53783 15 5 (fetch false z104M shelves3)
set_option maxRecDepth 32000 in
def z104U : Cache z104UCode := fromSum (Eq.refl (1+z104UCode))

def z104VCode := makeCrate false 53783 14 4 (fetch true z104M shelves0)
set_option maxRecDepth 32000 in
def z104V : Cache z104VCode := fromSum (Eq.refl (1+z104VCode))

def z104B : Bundle := ⟨53783,1,5,4,z104T.val,z104U.val,z104V.val⟩

def z104J := schedule false z104B
set_option maxRecDepth 32000 in
theorem z104P : patrol ⟨3,0,false⟩ ⟨236,238,0,50,0,260⟩ z104M z104R z104B 1136273441 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C0 : intervalOK 53783 z104J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C1 : intervalOK 53783 z104J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C2 : intervalOK 53783 z104J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C3 : intervalOK 53783 z104J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C4 : intervalOK 53783 z104J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C5 : intervalOK 53783 z104J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C6 : intervalOK 53783 z104J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C7 : intervalOK 53783 z104J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C8 : intervalOK 53783 z104J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C9 : intervalOK 53783 z104J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C10 : intervalOK 53783 z104J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C11 : intervalOK 53783 z104J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C12 : intervalOK 53783 z104J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C13 : intervalOK 53783 z104J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C14 : intervalOK 53783 z104J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C15 : intervalOK 53783 z104J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C16 : intervalOK 53783 z104J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C17 : intervalOK 53783 z104J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C18 : intervalOK 53783 z104J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C19 : intervalOK 53783 z104J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C20 : intervalOK 53783 z104J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C21 : intervalOK 53783 z104J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C22 : intervalOK 53783 z104J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C23 : intervalOK 53783 z104J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C24 : intervalOK 53783 z104J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C25 : intervalOK 53783 z104J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C26 : intervalOK 53783 z104J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C27 : intervalOK 53783 z104J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C28 : intervalOK 53783 z104J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C29 : intervalOK 53783 z104J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C30 : intervalOK 53783 z104J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C31 : intervalOK 53783 z104J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C32 : intervalOK 53783 z104J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C33 : intervalOK 53783 z104J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C34 : intervalOK 53783 z104J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C35 : intervalOK 53783 z104J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C36 : intervalOK 53783 z104J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C37 : intervalOK 53783 z104J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C38 : intervalOK 53783 z104J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C39 : intervalOK 53783 z104J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C40 : intervalOK 53783 z104J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C41 : intervalOK 53783 z104J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C42 : intervalOK 53783 z104J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C43 : intervalOK 53783 z104J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C44 : intervalOK 53783 z104J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C45 : intervalOK 53783 z104J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C46 : intervalOK 53783 z104J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C47 : intervalOK 53783 z104J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C48 : intervalOK 53783 z104J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C49 : intervalOK 53783 z104J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C50 : intervalOK 53783 z104J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C51 : intervalOK 53783 z104J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C52 : intervalOK 53783 z104J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C53 : intervalOK 53783 z104J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C54 : intervalOK 53783 z104J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C55 : intervalOK 53783 z104J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C56 : intervalOK 53783 z104J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C57 : intervalOK 53783 z104J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C58 : intervalOK 53783 z104J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C59 : intervalOK 53783 z104J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C60 : intervalOK 53783 z104J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C61 : intervalOK 53783 z104J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C62 : intervalOK 53783 z104J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z104C63 : intervalOK 53783 z104J 1134000000 1136273441 = true := by decide +kernel

theorem z104Part0 : Scan 53783 z104J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z104C0) (Scan.part z104C1)) (Scan.join (Scan.part z104C2) (Scan.part z104C3))) (Scan.join (Scan.join (Scan.part z104C4) (Scan.part z104C5)) (Scan.join (Scan.part z104C6) (Scan.part z104C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z104C8) (Scan.part z104C9)) (Scan.join (Scan.part z104C10) (Scan.part z104C11))) (Scan.join (Scan.join (Scan.part z104C12) (Scan.part z104C13)) (Scan.join (Scan.part z104C14) (Scan.part z104C15)))))
theorem z104Part16 : Scan 53783 z104J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z104C16) (Scan.part z104C17)) (Scan.join (Scan.part z104C18) (Scan.part z104C19))) (Scan.join (Scan.join (Scan.part z104C20) (Scan.part z104C21)) (Scan.join (Scan.part z104C22) (Scan.part z104C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z104C24) (Scan.part z104C25)) (Scan.join (Scan.part z104C26) (Scan.part z104C27))) (Scan.join (Scan.join (Scan.part z104C28) (Scan.part z104C29)) (Scan.join (Scan.part z104C30) (Scan.part z104C31)))))
theorem z104Part32 : Scan 53783 z104J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z104C32) (Scan.part z104C33)) (Scan.join (Scan.part z104C34) (Scan.part z104C35))) (Scan.join (Scan.join (Scan.part z104C36) (Scan.part z104C37)) (Scan.join (Scan.part z104C38) (Scan.part z104C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z104C40) (Scan.part z104C41)) (Scan.join (Scan.part z104C42) (Scan.part z104C43))) (Scan.join (Scan.join (Scan.part z104C44) (Scan.part z104C45)) (Scan.join (Scan.part z104C46) (Scan.part z104C47)))))
theorem z104Part48 : Scan 53783 z104J 864000000 1136273441 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z104C48) (Scan.part z104C49)) (Scan.join (Scan.part z104C50) (Scan.part z104C51))) (Scan.join (Scan.join (Scan.part z104C52) (Scan.part z104C53)) (Scan.join (Scan.part z104C54) (Scan.part z104C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z104C56) (Scan.part z104C57)) (Scan.join (Scan.part z104C58) (Scan.part z104C59))) (Scan.join (Scan.join (Scan.part z104C60) (Scan.part z104C61)) (Scan.join (Scan.part z104C62) (Scan.part z104C63)))))
theorem z104Passed : Scan 53783 z104J 0 1136273441 :=
  (Scan.join (Scan.join z104Part0 z104Part16) (Scan.join z104Part32 z104Part48))

end
end OrderTriple.Witness
