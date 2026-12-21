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

def z180TagCode := markedList 1 216 220 0 115 library1 [0x18350183501d2a01d2a0219e01f4c02f8e02248006840032200684003220233502335023350233500e7f00e7f003e2003e20009a0009a004fc004340020a0020a0000000000000000000000a260000000a2600000,0x1b6501b6502b9202b9202e6202ccd0387f0308a00a1a0068400a1900684023350233502335023350118e0118e0054c0054c0020c0020c00917006a4007670020a00000000000000000000014e700a26014e600a26,0x1db301db30365303653038a2036f503cfb0393c00de600a1a00de500a1902335023350233502335014b6014b600a3800a380072e0072e00f7e00ce8011c400767000000000000000000000204b014e70204b014e6,0x1f1d01f1d03d8b03d8b03e3303db20400003d5100df900de600df900de5023350233502335023350180f0180f0135a0135a010a0010a0019940158f01e0a011c4003f300000003f20000002c5c0204b02c5c0204b]
set_option maxRecDepth 32000 in
def z180Tag : Cache z180TagCode := fromSum (Eq.refl (1+z180TagCode))

def z180M : Nat := 0xd100000020000000c800000034000000e400f2004b000600f601350068002101220128008e002d014e015000ca004c035001430b9b0059033401740b9000780303017d0b84008602e801970b7900a502c401c50b6d00c4000001bc000000d30000021c000000f20000022d0000011100000241000001300000023000000143000002540000015f000002460000017e000002630000019e0000024e000001bd00000260000001dc00000268000001fb000002540000021a0000024a0000023a0000023d0000025900000240000002780000022a0000029700000224000002b700000208000002d600000205000002f5000001da00000314000001d800000334000001c100000353000001a500000372000001a70000039100000189000003b00000017e000003d000000167000003ef000001600000040e000001400000042d0000013d0000044d000001360000046c000001150000048b0000011a000004aa0000010a000004c9000000fa000004e9000000f100000508000000e800000527000000dd00000546000000ce00000566000000c300000585000000c5000005a4000000ac000005c3000000bc000005e3000000a400000602000000a9000006210000009500000640000000920000065f000000840000067f0000008c0000069e0000007e000006bd00000078000006dc00000079000006fc0000006e0000071b000000690000073a00000062000007590000006400000779000000610000079800000057000007b70000004d000007d600000054000007f50000004c00000815000000480000083400000046000008530000004f0000087200000038000008920000003c000008b10000003a000008d00000003a000008ef000000320000090f000000360000092e000000320000094d000000300000096c0000002b0000098b0000002a000009ab00000029000009ca00000026000009e90000002800000a080000001d00000a280000002700000a470000001c00000a660000001f00000a850000001c00000aa40000002200000ac40000001800000ae30000001400000b020000001a00000b210000001600000b410000001900000b600000001400000b7f0000001500000b9e0000001200000bbe0000001300000bdd0000001100000bfc0000001300000c1b0000001000000c3a0000000f00000c5a0000000c00000c790000001300000c980000000900000cb70000000c00000cd70000000d00000cf60000000c00000d150000000a00000d340000000a00000d540000000c00000d730000000800000d920000000900000db10000000800000dd00000000800000df00000000900000e0f0000000600000e2e0000000600000e4d0000000900000e6d0000000700000e8c0000000600000eab0000000800000eca0000000700000eea0000000300000f090000000700000f280000000400000f470000000200000f660000000500000f860000000600000fa50000000300000fc40000000300000fe300000005000010030000000200001022000000040000104100000004000010600000000300001080000000010000109f00000005000010be00000003000010dd00000003000010fc000000040000111c000000010000113b000000010000115a0000000300001179000000010000119900000002000011b800000002000011d700000004000011f60000000000001215000000010000123500000001000012540000000100001273000000020000129200000001000012b200000002000012d100000000000012f0000000030000130f000000000000132f000000020000134e000000010000136d000000000000138c00000000000013ab00000001000013cb00000000000013ea0000000100001409000000020000142800000002000014480000000000001467000000000000148600000000000014a500000000000014c500000001000014e400000000000015030000000000001522000000000000154100000001000015610000000000001580000000020000159f00000000000015be00000000000015de00000000000015fd000000000000161c000000000000163b000000010000165b000000010000167a000000000000169900000000000016b800000000000016d700000000000016f70000000000001716000000010000173500000000000017540000000000001774000000000000179300000000000017b200000000000017d100000001000017f10000000000001810000000000000182f000000000000184e000000000000186d000000000000188d00000001000018ac00000000000018cb00000000000018ea000000000000190a000000000000192900000000000019480000000000001967000000000000198600000000000019a600000000000019c500000000000019e40000000000001a030000000000001a230000000000001a420000000000001a610000000000001a800000000000001aa00000000000001abf0000000000001ade0000000100001afd
def z180R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9daed763b1d6eb753a9d2e9743a1cee773399c8e471b8dc4e270381c2df70b75c0dc6fb65bad66e349b4006c001ac00698019e00
def z180TCode := makeCrate true 22367 16 6 z180Tag.val
set_option maxRecDepth 32000 in
def z180T : Cache z180TCode := fromSum (Eq.refl (1+z180TCode))

def z180UCode := makeCrate true 22367 15 6 (fetch false z180M shelves0)
set_option maxRecDepth 32000 in
def z180U : Cache z180UCode := fromSum (Eq.refl (1+z180UCode))

def z180VCode := makeCrate false 22367 13 4 (fetch true z180M shelves3)
set_option maxRecDepth 32000 in
def z180V : Cache z180VCode := fromSum (Eq.refl (1+z180VCode))

def z180B : Bundle := ⟨22367,6,6,4,z180T.val,z180U.val,z180V.val⟩

def z180J := schedule false z180B
set_option maxRecDepth 32000 in
theorem z180P : patrol ⟨0,3,false⟩ ⟨216,220,0,115,0,260⟩ z180M z180R z180B 1227389125 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C0 : intervalOK 22367 z180J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C1 : intervalOK 22367 z180J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C2 : intervalOK 22367 z180J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C3 : intervalOK 22367 z180J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C4 : intervalOK 22367 z180J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C5 : intervalOK 22367 z180J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C6 : intervalOK 22367 z180J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C7 : intervalOK 22367 z180J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C8 : intervalOK 22367 z180J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C9 : intervalOK 22367 z180J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C10 : intervalOK 22367 z180J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C11 : intervalOK 22367 z180J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C12 : intervalOK 22367 z180J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C13 : intervalOK 22367 z180J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C14 : intervalOK 22367 z180J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C15 : intervalOK 22367 z180J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C16 : intervalOK 22367 z180J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C17 : intervalOK 22367 z180J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C18 : intervalOK 22367 z180J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C19 : intervalOK 22367 z180J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C20 : intervalOK 22367 z180J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C21 : intervalOK 22367 z180J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C22 : intervalOK 22367 z180J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C23 : intervalOK 22367 z180J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C24 : intervalOK 22367 z180J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C25 : intervalOK 22367 z180J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C26 : intervalOK 22367 z180J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C27 : intervalOK 22367 z180J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C28 : intervalOK 22367 z180J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C29 : intervalOK 22367 z180J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C30 : intervalOK 22367 z180J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C31 : intervalOK 22367 z180J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C32 : intervalOK 22367 z180J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C33 : intervalOK 22367 z180J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C34 : intervalOK 22367 z180J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C35 : intervalOK 22367 z180J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C36 : intervalOK 22367 z180J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C37 : intervalOK 22367 z180J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C38 : intervalOK 22367 z180J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C39 : intervalOK 22367 z180J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C40 : intervalOK 22367 z180J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C41 : intervalOK 22367 z180J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C42 : intervalOK 22367 z180J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C43 : intervalOK 22367 z180J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C44 : intervalOK 22367 z180J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C45 : intervalOK 22367 z180J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C46 : intervalOK 22367 z180J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C47 : intervalOK 22367 z180J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C48 : intervalOK 22367 z180J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C49 : intervalOK 22367 z180J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C50 : intervalOK 22367 z180J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C51 : intervalOK 22367 z180J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C52 : intervalOK 22367 z180J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C53 : intervalOK 22367 z180J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C54 : intervalOK 22367 z180J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C55 : intervalOK 22367 z180J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C56 : intervalOK 22367 z180J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C57 : intervalOK 22367 z180J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C58 : intervalOK 22367 z180J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C59 : intervalOK 22367 z180J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C60 : intervalOK 22367 z180J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C61 : intervalOK 22367 z180J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C62 : intervalOK 22367 z180J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C63 : intervalOK 22367 z180J 1134000000 1152000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C64 : intervalOK 22367 z180J 1152000000 1170000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C65 : intervalOK 22367 z180J 1170000000 1188000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C66 : intervalOK 22367 z180J 1188000000 1206000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C67 : intervalOK 22367 z180J 1206000000 1224000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z180C68 : intervalOK 22367 z180J 1224000000 1227389125 = true := by decide +kernel

theorem z180Part0 : Scan 22367 z180J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z180C0) (Scan.part z180C1)) (Scan.join (Scan.part z180C2) (Scan.part z180C3))) (Scan.join (Scan.join (Scan.part z180C4) (Scan.part z180C5)) (Scan.join (Scan.part z180C6) (Scan.part z180C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z180C8) (Scan.part z180C9)) (Scan.join (Scan.part z180C10) (Scan.part z180C11))) (Scan.join (Scan.join (Scan.part z180C12) (Scan.part z180C13)) (Scan.join (Scan.part z180C14) (Scan.part z180C15)))))
theorem z180Part16 : Scan 22367 z180J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z180C16) (Scan.part z180C17)) (Scan.join (Scan.part z180C18) (Scan.part z180C19))) (Scan.join (Scan.join (Scan.part z180C20) (Scan.part z180C21)) (Scan.join (Scan.part z180C22) (Scan.part z180C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z180C24) (Scan.part z180C25)) (Scan.join (Scan.part z180C26) (Scan.part z180C27))) (Scan.join (Scan.join (Scan.part z180C28) (Scan.part z180C29)) (Scan.join (Scan.part z180C30) (Scan.part z180C31)))))
theorem z180Part32 : Scan 22367 z180J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z180C32) (Scan.part z180C33)) (Scan.join (Scan.part z180C34) (Scan.part z180C35))) (Scan.join (Scan.join (Scan.part z180C36) (Scan.part z180C37)) (Scan.join (Scan.part z180C38) (Scan.part z180C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z180C40) (Scan.part z180C41)) (Scan.join (Scan.part z180C42) (Scan.part z180C43))) (Scan.join (Scan.join (Scan.part z180C44) (Scan.part z180C45)) (Scan.join (Scan.part z180C46) (Scan.part z180C47)))))
theorem z180Part48 : Scan 22367 z180J 864000000 1152000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z180C48) (Scan.part z180C49)) (Scan.join (Scan.part z180C50) (Scan.part z180C51))) (Scan.join (Scan.join (Scan.part z180C52) (Scan.part z180C53)) (Scan.join (Scan.part z180C54) (Scan.part z180C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z180C56) (Scan.part z180C57)) (Scan.join (Scan.part z180C58) (Scan.part z180C59))) (Scan.join (Scan.join (Scan.part z180C60) (Scan.part z180C61)) (Scan.join (Scan.part z180C62) (Scan.part z180C63)))))
theorem z180Part64 : Scan 22367 z180J 1152000000 1227389125 :=
  (Scan.join (Scan.join (Scan.part z180C64) (Scan.part z180C65)) (Scan.join (Scan.part z180C66) (Scan.join (Scan.part z180C67) (Scan.part z180C68))))
theorem z180Passed : Scan 22367 z180J 0 1227389125 :=
  (Scan.join (Scan.join z180Part0 z180Part16) (Scan.join z180Part32 (Scan.join z180Part48 z180Part64)))

end
end OrderTriple.Witness
