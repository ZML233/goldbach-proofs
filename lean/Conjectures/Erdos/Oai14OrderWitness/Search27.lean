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

def z171TagCode := markedList 1 204 208 188 294 library1 [0x2d500284502a89029e50119b0119b0119b0119b00ad400acc001f90015c0019c0019c00513005130051300513,0x366c0328b0357a0352f0119b0119b0119b0119b00cf700cd2006f50048f005ed005ed00a7300a7300a7300a73,0x3c7103a3003db503d6a0119b0119b0119b0119b00ff400fab00f9a00b4900d7300d7301025010250102501025,0x3f3203e780400003fe10119b0119b0119b0119b013e80136501c560162101afe01afe0162e0162e0162e0162e]
set_option maxRecDepth 32000 in
def z171Tag : Cache z171TagCode := fromSum (Eq.refl (1+z171TagCode))

def z171M : Nat := (0x81000000230000007d000000340000008c00960047000a008900c0005f001a009b00b8007b0034009500d0007d0041009c00c9007f0060009100e80080006d008d00fd0082008c000000f700000092000000eb00000094000000e200000096000000d800000097000000d100000099000000c300000099 <<< 12864)
def z171R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f479bcde4f278bc5e0f077bbddcee76bb5d8ec75badd4ea74ba5d0e873b9dcce672b95c8e471b8dc4e270b85c0e06fb7dbcde6eb75b8dc6db6db4da6c361aed76b359acd46b34daad16a341a6cd68b31a0cb6732998c9
def z171TCode := makeCrate true 3467 13 8 z171Tag.val
set_option maxRecDepth 32000 in
def z171T : Cache z171TCode := fromSum (Eq.refl (1+z171TCode))

def z171UCode := makeCrate true 3467 12 4 (fetch false z171M shelves0)
set_option maxRecDepth 32000 in
def z171U : Cache z171UCode := fromSum (Eq.refl (1+z171UCode))

def z171VCode := makeCrate false 3467 11 3 (fetch true z171M shelves3)
set_option maxRecDepth 32000 in
def z171V : Cache z171VCode := fromSum (Eq.refl (1+z171VCode))

def z171B : Bundle := ⟨3467,8,4,3,z171T.val,z171U.val,z171V.val⟩

def z171J := schedule false z171B
set_option maxRecDepth 32000 in
theorem z171P : patrol ⟨0,3,false⟩ ⟨204,208,188,294,0,260⟩ z171M z171R z171B 36067201 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z171C0 : intervalOK 3467 z171J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z171C1 : intervalOK 3467 z171J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z171C2 : intervalOK 3467 z171J 36000000 36067201 = true := by decide +kernel

theorem z171Part0 : Scan 3467 z171J 0 36067201 :=
  (Scan.join (Scan.part z171C0) (Scan.join (Scan.part z171C1) (Scan.part z171C2)))
theorem z171Passed : Scan 3467 z171J 0 36067201 :=
  z171Part0

def z172R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9daed763b1d6eb753a9d2e9743a1cee773399cae572391c6e371389c2e170381bedf6f379badd6e371b6db6d369b0d86bb5dacd66ab55a8d469b4da4d2
set_option maxRecDepth 12000 in
theorem z172None : profileOK ⟨0,3,false⟩ ⟨204,208,294,8192,0,260⟩ 0 z172R = true := by decide +kernel

def z173TagCode := markedList 1 208 213 0 192 library1 [0x181101811023df01dec02a3c01afe0162e0162e0162e0162e000e8000c10038c001a5002ca002ca00665000000066400000,0x1b2201b22030a302c12035b102a3c0162e0162e0162e0162e00478003fd00885003c90062b002ca00d2b0066500d2a00664,0x1d9801d98039d20368103e1b035b10162e0162e0162e0162e00b3800a75010c8009b200cb10062b0145800d2b0145700d2a,0x1f2e01f2e03ebb03d6f0400003e1b0162e0162e0162e0162e015780146f01d9f012eb0196500cb101bf20145801bf201457,0x230d0220602ac802075028bf0196501bf201bf201bf201bf20078300783000aa0005b00379001a6006f00067f000000000000000000000080e000000080e00000]
set_option maxRecDepth 32000 in
def z173Tag : Cache z173TagCode := fromSum (Eq.refl (1+z173TagCode))

def z173M : Nat := 0x9b0000002c000000af00bb003f000200a900b20056001200c300e40073002c00d800da00990038010200f900d600580277010a0b4b0064024b01260b4000840239012e0b340091021d01350b2900b0020f01560b1d00d001e3018f0b1200de00000196000000fd000001a20000011d000001b10000013c000001ac0000014f000001b60000016b000001bd0000018a000001c4000001a9000001c2000001c8000001c6000001e8000001c500000207000001c600000226000001b400000245000001b100000264000001a00000028400000198000002a300000196000002c200000181000002e1000001750000030100000161000003200000015e0000033f0000013f0000035e0000013d0000037d000001360000039d00000115000003bc00000119000003db0000010a000003fa000000fa0000041a000000f100000439000000e800000458000000dd00000477000000ce00000497000000c3000004b6000000c5000004d5000000ac000004f4000000bc00000513000000a400000533000000a9000005520000009500000571000000920000059000000084000005b00000008c000005cf0000007e000005ee000000780000060d000000790000062d0000006e0000064c000000690000066b000000620000068a00000064000006a900000061000006c900000057000006e80000004d0000070700000054000007260000004c00000746000000480000076500000046000007840000004f000007a300000038000007c30000003c000007e20000003a000008010000003a00000820000000320000083f000000360000085f000000320000087e000000300000089d0000002b000008bc0000002a000008dc00000029000008fb000000260000091a00000028000009390000001d0000095900000027000009780000001c000009970000001f000009b60000001c000009d500000022000009f50000001800000a140000001400000a330000001a00000a520000001600000a720000001900000a910000001400000ab00000001500000acf0000001200000aee0000001300000b0e0000001100000b2d0000001300000b4c0000001000000b6b0000000f00000b8b0000000c00000baa0000001300000bc90000000900000be80000000c00000c080000000d00000c270000000c00000c460000000a00000c650000000a00000c840000000c00000ca40000000800000cc30000000900000ce20000000800000d010000000800000d210000000900000d400000000600000d5f0000000600000d7e0000000900000d9e0000000700000dbd0000000600000ddc0000000800000dfb0000000700000e1a0000000300000e3a0000000700000e590000000400000e780000000200000e970000000500000eb70000000600000ed60000000300000ef50000000300000f140000000500000f340000000200000f530000000400000f720000000400000f910000000300000fb00000000100000fd00000000500000fef000000030000100e000000030000102d000000040000104d000000010000106c000000010000108b00000003000010aa00000001000010ca00000002000010e90000000200001108000000040000112700000000000011460000000100001166000000010000118500000001000011a400000002000011c300000001000011e3000000020000120200000000000012210000000300001240000000000000125f000000020000127f000000010000129e00000000000012bd00000000000012dc00000001000012fc000000000000131b000000010000133a00000002000013590000000200001379000000000000139800000000000013b700000000000013d600000000000013f50000000100001415000000000000143400000000000014530000000000001472000000010000149200000000000014b100000002000014d000000000000014ef000000000000150f000000000000152e000000000000154d000000000000156c000000010000158b00000001000015ab00000000000015ca00000000000015e90000000000001608000000000000162800000000000016470000000100001666000000000000168500000000000016a500000000000016c400000000000016e30000000000001702000000010000172100000000000017410000000000001760000000000000177f000000000000179e00000000000017be00000001000017dd00000000000017fc000000000000181b000000000000183b000000000000185a0000000000001879000000000000189800000000000018b700000000000018d700000000000018f60000000000001915000000000000193400000000000019540000000000001973000000000000199200000000000019b100000000000019d000000000000019f00000000000001a0f0000000100001a2e
def z173R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9daed763b1d6eb753a9d2e9743a1cee773399cae572391c6e371389c2e170381bedf6eb75b8dc6db6db2d96db61b4d66cb55b0d26bb3daacb6a001a400680019c00658018e00
def z173TCode := makeCrate true 16223 16 9 z173Tag.val
set_option maxRecDepth 32000 in
def z173T : Cache z173TCode := fromSum (Eq.refl (1+z173TCode))

def z173UCode := makeCrate true 16223 15 6 (fetch false z173M shelves0)
set_option maxRecDepth 32000 in
def z173U : Cache z173UCode := fromSum (Eq.refl (1+z173UCode))

def z173VCode := makeCrate false 16223 13 4 (fetch true z173M shelves3)
set_option maxRecDepth 32000 in
def z173V : Cache z173VCode := fromSum (Eq.refl (1+z173VCode))

def z173B : Bundle := ⟨16223,9,6,4,z173T.val,z173U.val,z173V.val⟩

def z173J := schedule false z173B
set_option maxRecDepth 32000 in
theorem z173P : patrol ⟨0,3,false⟩ ⟨208,213,0,192,0,260⟩ z173M z173R z173B 1049644323 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C0 : intervalOK 16223 z173J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C1 : intervalOK 16223 z173J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C2 : intervalOK 16223 z173J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C3 : intervalOK 16223 z173J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C4 : intervalOK 16223 z173J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C5 : intervalOK 16223 z173J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C6 : intervalOK 16223 z173J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C7 : intervalOK 16223 z173J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C8 : intervalOK 16223 z173J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C9 : intervalOK 16223 z173J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C10 : intervalOK 16223 z173J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C11 : intervalOK 16223 z173J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C12 : intervalOK 16223 z173J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C13 : intervalOK 16223 z173J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C14 : intervalOK 16223 z173J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C15 : intervalOK 16223 z173J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C16 : intervalOK 16223 z173J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C17 : intervalOK 16223 z173J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C18 : intervalOK 16223 z173J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C19 : intervalOK 16223 z173J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C20 : intervalOK 16223 z173J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C21 : intervalOK 16223 z173J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C22 : intervalOK 16223 z173J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C23 : intervalOK 16223 z173J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C24 : intervalOK 16223 z173J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C25 : intervalOK 16223 z173J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C26 : intervalOK 16223 z173J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C27 : intervalOK 16223 z173J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C28 : intervalOK 16223 z173J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C29 : intervalOK 16223 z173J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C30 : intervalOK 16223 z173J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C31 : intervalOK 16223 z173J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C32 : intervalOK 16223 z173J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C33 : intervalOK 16223 z173J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C34 : intervalOK 16223 z173J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C35 : intervalOK 16223 z173J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C36 : intervalOK 16223 z173J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C37 : intervalOK 16223 z173J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C38 : intervalOK 16223 z173J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C39 : intervalOK 16223 z173J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C40 : intervalOK 16223 z173J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C41 : intervalOK 16223 z173J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C42 : intervalOK 16223 z173J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C43 : intervalOK 16223 z173J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C44 : intervalOK 16223 z173J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C45 : intervalOK 16223 z173J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C46 : intervalOK 16223 z173J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C47 : intervalOK 16223 z173J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C48 : intervalOK 16223 z173J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C49 : intervalOK 16223 z173J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C50 : intervalOK 16223 z173J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C51 : intervalOK 16223 z173J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C52 : intervalOK 16223 z173J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C53 : intervalOK 16223 z173J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C54 : intervalOK 16223 z173J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C55 : intervalOK 16223 z173J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C56 : intervalOK 16223 z173J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C57 : intervalOK 16223 z173J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z173C58 : intervalOK 16223 z173J 1044000000 1049644323 = true := by decide +kernel

theorem z173Part0 : Scan 16223 z173J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z173C0) (Scan.part z173C1)) (Scan.join (Scan.part z173C2) (Scan.part z173C3))) (Scan.join (Scan.join (Scan.part z173C4) (Scan.part z173C5)) (Scan.join (Scan.part z173C6) (Scan.part z173C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z173C8) (Scan.part z173C9)) (Scan.join (Scan.part z173C10) (Scan.part z173C11))) (Scan.join (Scan.join (Scan.part z173C12) (Scan.part z173C13)) (Scan.join (Scan.part z173C14) (Scan.part z173C15)))))
theorem z173Part16 : Scan 16223 z173J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z173C16) (Scan.part z173C17)) (Scan.join (Scan.part z173C18) (Scan.part z173C19))) (Scan.join (Scan.join (Scan.part z173C20) (Scan.part z173C21)) (Scan.join (Scan.part z173C22) (Scan.part z173C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z173C24) (Scan.part z173C25)) (Scan.join (Scan.part z173C26) (Scan.part z173C27))) (Scan.join (Scan.join (Scan.part z173C28) (Scan.part z173C29)) (Scan.join (Scan.part z173C30) (Scan.part z173C31)))))
theorem z173Part32 : Scan 16223 z173J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z173C32) (Scan.part z173C33)) (Scan.join (Scan.part z173C34) (Scan.part z173C35))) (Scan.join (Scan.join (Scan.part z173C36) (Scan.part z173C37)) (Scan.join (Scan.part z173C38) (Scan.part z173C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z173C40) (Scan.part z173C41)) (Scan.join (Scan.part z173C42) (Scan.part z173C43))) (Scan.join (Scan.join (Scan.part z173C44) (Scan.part z173C45)) (Scan.join (Scan.part z173C46) (Scan.part z173C47)))))
theorem z173Part48 : Scan 16223 z173J 864000000 1049644323 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z173C48) (Scan.part z173C49)) (Scan.join (Scan.part z173C50) (Scan.join (Scan.part z173C51) (Scan.part z173C52)))) (Scan.join (Scan.join (Scan.part z173C53) (Scan.join (Scan.part z173C54) (Scan.part z173C55))) (Scan.join (Scan.part z173C56) (Scan.join (Scan.part z173C57) (Scan.part z173C58)))))
theorem z173Passed : Scan 16223 z173J 0 1049644323 :=
  (Scan.join (Scan.join z173Part0 z173Part16) (Scan.join z173Part32 z173Part48))

def z174TagCode := markedList 1 208 213 192 256 library1 [0x181101811028c8023df02a3c02a3c0162e0162e0162e0162e00131000e8003a20038c002ca002ca00665006650066400664,0x1b2201b2203426030a3035b1035b10162e0162e0162e0162e005a7004780097c008850062b0062b00d2b00d2b00d2a00d2a,0x1d9801d9803bd7039d203e1b03e1b0162e0162e0162e0162e00d4800b380129e010c800cb100cb101458014580145701457,0x1f2e01f2e03f9003ebb04000040000162e0162e0162e0162e0188c015780200f01d9f019650196501bf201bf201bf201bf2,0x266b0230d02d9a02ac8028bf028bf01bf201bf201bf201bf2007830078300124000aa0037900379006f0006f0000000000000000000000080e0080e0080e0080e]
set_option maxRecDepth 32000 in
def z174Tag : Cache z174TagCode := fromSum (Eq.refl (1+z174TagCode))

def z174M : Nat := (0x4d8000001600000057805d801f800100548059002b000900510072002c0016004c806d002d001c004a807c802d802c00460077002e802c80448072002f802d8000006e0000002e000000680000002f000000648000003000000060000000300000005c0000003 <<< 13253)
def z174R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9daed763b1d6eb753a9d2e9743a1cee773399cae572391c6e371389c2e170381bedf6eb75b8dc6db6db2d96db61b4d66cb55b0d36bb49aad16a341a4cf
def z174TCode := makeCrate true 2879 13 9 z174Tag.val
set_option maxRecDepth 32000 in
def z174T : Cache z174TCode := fromSum (Eq.refl (1+z174TCode))

def z174UCode := makeCrate true 2879 12 3 (fetch false z174M shelves0)
set_option maxRecDepth 32000 in
def z174U : Cache z174UCode := fromSum (Eq.refl (1+z174UCode))

def z174VCode := makeCrate false 2879 11 2 (fetch true z174M shelves3)
set_option maxRecDepth 32000 in
def z174V : Cache z174VCode := fromSum (Eq.refl (1+z174VCode))

def z174B : Bundle := ⟨2879,9,3,2,z174T.val,z174U.val,z174V.val⟩

def z174J := schedule false z174B
set_option maxRecDepth 32000 in
theorem z174P : patrol ⟨0,3,false⟩ ⟨208,213,192,256,0,260⟩ z174M z174R z174B 35794607 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z174C0 : intervalOK 2879 z174J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z174C1 : intervalOK 2879 z174J 18000000 35794607 = true := by decide +kernel

theorem z174Part0 : Scan 2879 z174J 0 35794607 :=
  (Scan.join (Scan.part z174C0) (Scan.part z174C1))
theorem z174Passed : Scan 2879 z174J 0 35794607 :=
  z174Part0

end
end OrderTriple.Witness
