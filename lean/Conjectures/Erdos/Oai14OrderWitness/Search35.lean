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

def z196TagCode := markedList 1 231 234 50 93 library1 [0x3ddc03ddc03d9e03d9e03dc403dc403d2e03d2e03e3203e32040000400000df900b4b00df900b4b0119b0119b0119b0119b01bf201bf201bf201bf20466b0466b0466b0466b02b1902b19010bb010bb01256012560108901089014a5014a5016d5016d5017e90144f027c7022220013000000001300000000e100087b00e0f0087b007e5007e5007e4007e4058b8058b8058b8058b8,0x34460344601d9f01d9f01f5801f5801dfa01dfa021c5021c502205022050264f022cf0332002d2400549001300054900130013f900e10013f800e0f0106b0106b0106a0106a058b8058b8058b8058b80089a0089a00958009580003b0003b0009800098001fa001fa0038b0038b00629006290003b0003b00487004350081c0081c00000000000000000000000000000000000000000000000000000000000001993019930199201992,0x38e2038e202bc402bc402ce602ce602c4902c4902f3e02f3e02d8502d850301903019039bd038cf009a100549009a0005490162e013f90162e013f801973019730197201972058b8058b8058b8058b800e2400e2400a2f00a2f001e8001e800251002510032d0032d00562005620068e0068e0039b0039b00b0c0070000d840081c000000000000000000000040e000000040d0000000000000000000000000034ab034ab034aa034aa]
set_option maxRecDepth 32000 in
def z196Tag : Cache z196TagCode := fromSum (Eq.refl (1+z196TagCode))

def z196M : Nat := (0x1700000001d00000160000000340000019001a90050000a01ce021e0077001601bb02070078003501a80250007a004201960236007c00610000028e0000006f000002d00000008e000002dd000000ad000002bf000000b0000002a8000000b10000028c000000b30000028b000000b500000270000000b5 <<< 14400)
def z196R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f4793c9e2f1783c1dcee76bb5dceb76ba9d8e775b91d2e373b89cae1
def z196TCode := makeCrate true 10103 15 5 z196Tag.val
set_option maxRecDepth 32000 in
def z196T : Cache z196TCode := fromSum (Eq.refl (1+z196TCode))

def z196UCode := makeCrate true 10103 13 4 (fetch false z196M shelves0)
set_option maxRecDepth 32000 in
def z196U : Cache z196UCode := fromSum (Eq.refl (1+z196UCode))

def z196VCode := makeCrate false 10103 12 3 (fetch true z196M shelves3)
set_option maxRecDepth 32000 in
def z196V : Cache z196VCode := fromSum (Eq.refl (1+z196VCode))

def z196B : Bundle := ⟨10103,5,4,3,z196T.val,z196U.val,z196V.val⟩

def z196J := schedule false z196B
set_option maxRecDepth 32000 in
theorem z196P : patrol ⟨0,3,false⟩ ⟨231,234,50,93,0,260⟩ z196M z196R z196B 222074043 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C0 : intervalOK 10103 z196J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C1 : intervalOK 10103 z196J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C2 : intervalOK 10103 z196J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C3 : intervalOK 10103 z196J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C4 : intervalOK 10103 z196J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C5 : intervalOK 10103 z196J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C6 : intervalOK 10103 z196J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C7 : intervalOK 10103 z196J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C8 : intervalOK 10103 z196J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C9 : intervalOK 10103 z196J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C10 : intervalOK 10103 z196J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C11 : intervalOK 10103 z196J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z196C12 : intervalOK 10103 z196J 216000000 222074043 = true := by decide +kernel

theorem z196Part0 : Scan 10103 z196J 0 222074043 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z196C0) (Scan.join (Scan.part z196C1) (Scan.part z196C2))) (Scan.join (Scan.part z196C3) (Scan.join (Scan.part z196C4) (Scan.part z196C5)))) (Scan.join (Scan.join (Scan.part z196C6) (Scan.join (Scan.part z196C7) (Scan.part z196C8))) (Scan.join (Scan.join (Scan.part z196C9) (Scan.part z196C10)) (Scan.join (Scan.part z196C11) (Scan.part z196C12)))))
theorem z196Passed : Scan 10103 z196J 0 222074043 :=
  z196Part0

def z197TagCode := markedList 1 231 234 93 136 library1 [0x3ddc03ddc03d9e03d9e03dc403dc403eaa03d2e03fc203e32040000400000df900df900df900df90119b0119b0119b0119b01bf201bf201bf201bf20466b0466b0466b0466b02b1902b19010bb010bb0125601256010890108901562014a501c7d016d501c83017e902d24027c70013000130001300013000e1000e1000e0f00e0f007e5007e5007e4007e4058b8058b8058b8058b8,0x34460344601d9f01d9f01f5801f5801dfa01dfa02210021c5028dc0220502be50264f038cf0332000549005490054900549013f9013f9013f8013f80106b0106b0106a0106a058b8058b8058b8058b80089a0089a00958009580003b0003b0009800098001fa001fa003ca0038b0066800629001e50003b00487004870081c0081c00000000000000000000000000000000000000000000000000000000000001993019930199201992,0x38e2038e202bc402bc402ce602ce602c4902c4902f3e02f3e033a902d85036050301903fc2039bd009a1009a1009a0009a00162e0162e0162e0162e01973019730197201972058b8058b8058b8058b800e2400e2400a2f00a2f001e8001e800251002510032d0032d005cc00562007b90068e005b80039b00b0c00b0c00d8400d84000000000000000000000040e0040e0040d0040d00000000000000000000034ab034ab034aa034aa]
set_option maxRecDepth 32000 in
def z197Tag : Cache z197TagCode := fromSum (Eq.refl (1+z197TagCode))

def z197M : Nat := (0xb80000000e800000b00000001a000000a800d4801a800500a1010f001b800b009a8103801c801a800000f88000001b800000ee0000001c000000e40000001d000000da8000001d000000d08000001d <<< 14721)
def z197R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f4793c9e2f1783c1dcee76bb5dceb76ba9d8e875b9dd2e6
def z197TCode := makeCrate true 7331 14 7 z197Tag.val
set_option maxRecDepth 32000 in
def z197T : Cache z197TCode := fromSum (Eq.refl (1+z197TCode))

def z197UCode := makeCrate true 7331 12 2 (fetch false z197M shelves0)
set_option maxRecDepth 32000 in
def z197U : Cache z197UCode := fromSum (Eq.refl (1+z197UCode))

def z197VCode := makeCrate false 7331 11 1 (fetch true z197M shelves3)
set_option maxRecDepth 32000 in
def z197V : Cache z197VCode := fromSum (Eq.refl (1+z197VCode))

def z197B : Bundle := ⟨7331,7,2,1,z197T.val,z197U.val,z197V.val⟩

def z197J := schedule false z197B
set_option maxRecDepth 32000 in
theorem z197P : patrol ⟨0,3,false⟩ ⟨231,234,93,136,0,260⟩ z197M z197R z197B 60986589 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z197C0 : intervalOK 7331 z197J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z197C1 : intervalOK 7331 z197J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z197C2 : intervalOK 7331 z197J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z197C3 : intervalOK 7331 z197J 54000000 60986589 = true := by decide +kernel

theorem z197Part0 : Scan 7331 z197J 0 60986589 :=
  (Scan.join (Scan.join (Scan.part z197C0) (Scan.part z197C1)) (Scan.join (Scan.part z197C2) (Scan.part z197C3)))
theorem z197Passed : Scan 7331 z197J 0 60986589 :=
  z197Part0

def z198R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f4793c9e2f1783c1dcee76bb5d8ec75badd4ea
set_option maxRecDepth 12000 in
theorem z198None : profileOK ⟨0,3,false⟩ ⟨231,234,136,8192,0,260⟩ 0 z198R = true := by decide +kernel

def z199TagCode := markedList 1 234 236 0 59 library1 [0x3c4803c48036a6036a60375d0375d0367703677039b0039b0035b8035b8038ea038ea03fc203fc2009a1009a1009a0009a00162e0162e0162e0162e02304019730230401972058b8058b8058b8058b8013e2013e200e1300e130072c0072c0073b0073b008670086700a2400a2400a7d00a7d009bb009bb00f3900f3900d8400d84000000000000000000000040e0040e0040d0040d000000000000000000000515f034ab0515e034aa,0x3e3c03e3c03db903db903dcf03dcf03db003db003e9f03e9f03c6903c6903f2403f24040000400000e3a00e3a00e3a00e3a0162e0162e0162e0162e02335023040233502304058b8058b8058b8058b8019cb019cb01577015770105d0105d010500105001116011160135f0135f0127201272011280112801a9b01a9b01a5e01a5e0000000000000000000000ab000ab000ab000ab0009f200000009f20000006fc80515f06fc80515e]
set_option maxRecDepth 32000 in
def z199Tag : Cache z199TagCode := fromSum (Eq.refl (1+z199TagCode))

def z199M : Nat := 0x191000000190000017f00000031000001b601d0004d000601f801bb007300120250023700b0003206d302850c52003e067702690c47005e063d02ca0c3b006b000002da0000008b00000323000000aa0000032b000000b80000035d000000d800000411000000f70000043500000116000004320000012900000451000001450000046e00000164000004740000018300000488000001a200000493000001c20000046b000001e10000049400000200000004830000021f0000047e0000023f0000045b0000025e000004460000027d0000043c0000029c00000419000002bb000003f2000002db000003d2000002fa000003b2000003190000039d000003380000036b000003580000034c00000377000003320000039600000301000003b5000002e6000003d4000002c3000003f400000298000004130000028d0000043200000277000004510000024b0000047100000239000004900000021d000004af0000020f000004ce000001e3000004ee000001df0000050d000001c30000052c000001a60000054b000001a80000056a000001890000058a0000017f000005a900000167000005c800000160000005e700000140000006070000013d00000626000001360000064500000115000006640000011a000006840000010a000006a3000000fa000006c2000000f1000006e1000000e800000700000000dd00000720000000ce0000073f000000c30000075e000000c50000077d000000ac0000079d000000bc000007bc000000a4000007db000000a9000007fa000000950000081a000000920000083900000084000008580000008c000008770000007e0000089600000078000008b600000079000008d50000006e000008f4000000690000091300000062000009330000006400000952000000610000097100000057000009900000004d000009b000000054000009cf0000004c000009ee0000004800000a0d0000004600000a2c0000004f00000a4c0000003800000a6b0000003c00000a8a0000003a00000aa90000003a00000ac90000003200000ae80000003600000b070000003200000b260000003000000b450000002b00000b650000002a00000b840000002900000ba30000002600000bc20000002800000be20000001d00000c010000002700000c200000001c00000c3f0000001f00000c5f0000001c00000c7e0000002200000c9d0000001800000cbc0000001400000cdb0000001a00000cfb0000001600000d1a0000001900000d390000001400000d580000001500000d780000001200000d970000001300000db60000001100000dd50000001300000df50000001000000e140000000f00000e330000000c00000e520000001300000e710000000900000e910000000c00000eb00000000d00000ecf0000000c00000eee0000000a00000f0e0000000a00000f2d0000000c00000f4c0000000800000f6b0000000900000f8b0000000800000faa0000000800000fc90000000900000fe80000000600001007000000060000102700000009000010460000000700001065000000060000108400000008000010a400000007000010c300000003000010e2000000070000110100000004000011210000000200001140000000050000115f000000060000117e000000030000119d00000003000011bd00000005000011dc00000002000011fb000000040000121a000000040000123a00000003000012590000000100001278000000050000129700000003000012b600000003000012d600000004000012f50000000100001314000000010000133300000003000013530000000100001372000000020000139100000002000013b000000004000013d000000000000013ef000000010000140e000000010000142d000000010000144c000000020000146c000000010000148b00000002000014aa00000000000014c900000003000014e90000000000001508000000020000152700000001000015460000000000001566000000000000158500000001000015a400000000000015c300000001000015e2000000020000160200000002000016210000000000001640000000000000165f000000000000167f000000000000169e00000001000016bd00000000000016dc00000000000016fc000000000000171b000000010000173a00000000000017590000000200001778000000000000179800000000000017b700000000000017d600000000000017f50000000000001815000000010000183400000001000018530000000000001872000000000000189200000000000018b100000000000018d000000000000018ef000000010000190e000000000000192e000000000000194d000000000000196c000000000000198b00000000000019ab00000001000019ca00000000000019e90000000000001a080000000000001a270000000000001a470000000000001a660000000100001a850000000000001aa40000000000001ac40000000000001ae30000000000001b020000000000001b210000000000001b410000000000001b600000000000001b7f0000000000001b9e0000000000001bbd0000000000001bdd0000000000001bfc0000000000001c1b0000000000001c3a0000000000001c5a0000000000001c790000000000001c980000000000001cb70000000100001cd7
def z199R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9e8f479bcde4f2783c1deef783b5deec773a5d8e675389d00072801c200
def z199TCode := makeCrate true 47807 16 1 z199Tag.val
set_option maxRecDepth 32000 in
def z199T : Cache z199TCode := fromSum (Eq.refl (1+z199TCode))

def z199UCode := makeCrate true 47807 16 7 (fetch false z199M shelves0)
set_option maxRecDepth 32000 in
def z199U : Cache z199UCode := fromSum (Eq.refl (1+z199UCode))

def z199VCode := makeCrate false 47807 13 3 (fetch true z199M shelves3)
set_option maxRecDepth 32000 in
def z199V : Cache z199VCode := fromSum (Eq.refl (1+z199VCode))

def z199B : Bundle := ⟨47807,1,7,3,z199T.val,z199U.val,z199V.val⟩

def z199J := schedule false z199B
set_option maxRecDepth 32000 in
theorem z199P : patrol ⟨0,3,false⟩ ⟨234,236,0,59,0,260⟩ z199M z199R z199B 981047447 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C0 : intervalOK 47807 z199J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C1 : intervalOK 47807 z199J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C2 : intervalOK 47807 z199J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C3 : intervalOK 47807 z199J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C4 : intervalOK 47807 z199J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C5 : intervalOK 47807 z199J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C6 : intervalOK 47807 z199J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C7 : intervalOK 47807 z199J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C8 : intervalOK 47807 z199J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C9 : intervalOK 47807 z199J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C10 : intervalOK 47807 z199J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C11 : intervalOK 47807 z199J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C12 : intervalOK 47807 z199J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C13 : intervalOK 47807 z199J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C14 : intervalOK 47807 z199J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C15 : intervalOK 47807 z199J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C16 : intervalOK 47807 z199J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C17 : intervalOK 47807 z199J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C18 : intervalOK 47807 z199J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C19 : intervalOK 47807 z199J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C20 : intervalOK 47807 z199J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C21 : intervalOK 47807 z199J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C22 : intervalOK 47807 z199J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C23 : intervalOK 47807 z199J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C24 : intervalOK 47807 z199J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C25 : intervalOK 47807 z199J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C26 : intervalOK 47807 z199J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C27 : intervalOK 47807 z199J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C28 : intervalOK 47807 z199J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C29 : intervalOK 47807 z199J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C30 : intervalOK 47807 z199J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C31 : intervalOK 47807 z199J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C32 : intervalOK 47807 z199J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C33 : intervalOK 47807 z199J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C34 : intervalOK 47807 z199J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C35 : intervalOK 47807 z199J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C36 : intervalOK 47807 z199J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C37 : intervalOK 47807 z199J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C38 : intervalOK 47807 z199J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C39 : intervalOK 47807 z199J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C40 : intervalOK 47807 z199J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C41 : intervalOK 47807 z199J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C42 : intervalOK 47807 z199J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C43 : intervalOK 47807 z199J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C44 : intervalOK 47807 z199J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C45 : intervalOK 47807 z199J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C46 : intervalOK 47807 z199J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C47 : intervalOK 47807 z199J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C48 : intervalOK 47807 z199J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C49 : intervalOK 47807 z199J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C50 : intervalOK 47807 z199J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C51 : intervalOK 47807 z199J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C52 : intervalOK 47807 z199J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C53 : intervalOK 47807 z199J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z199C54 : intervalOK 47807 z199J 972000000 981047447 = true := by decide +kernel

theorem z199Part0 : Scan 47807 z199J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z199C0) (Scan.part z199C1)) (Scan.join (Scan.part z199C2) (Scan.part z199C3))) (Scan.join (Scan.join (Scan.part z199C4) (Scan.part z199C5)) (Scan.join (Scan.part z199C6) (Scan.part z199C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z199C8) (Scan.part z199C9)) (Scan.join (Scan.part z199C10) (Scan.part z199C11))) (Scan.join (Scan.join (Scan.part z199C12) (Scan.part z199C13)) (Scan.join (Scan.part z199C14) (Scan.part z199C15)))))
theorem z199Part16 : Scan 47807 z199J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z199C16) (Scan.part z199C17)) (Scan.join (Scan.part z199C18) (Scan.part z199C19))) (Scan.join (Scan.join (Scan.part z199C20) (Scan.part z199C21)) (Scan.join (Scan.part z199C22) (Scan.part z199C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z199C24) (Scan.part z199C25)) (Scan.join (Scan.part z199C26) (Scan.part z199C27))) (Scan.join (Scan.join (Scan.part z199C28) (Scan.part z199C29)) (Scan.join (Scan.part z199C30) (Scan.part z199C31)))))
theorem z199Part32 : Scan 47807 z199J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z199C32) (Scan.part z199C33)) (Scan.join (Scan.part z199C34) (Scan.part z199C35))) (Scan.join (Scan.join (Scan.part z199C36) (Scan.part z199C37)) (Scan.join (Scan.part z199C38) (Scan.part z199C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z199C40) (Scan.part z199C41)) (Scan.join (Scan.part z199C42) (Scan.part z199C43))) (Scan.join (Scan.join (Scan.part z199C44) (Scan.part z199C45)) (Scan.join (Scan.part z199C46) (Scan.part z199C47)))))
theorem z199Part48 : Scan 47807 z199J 864000000 981047447 :=
  (Scan.join (Scan.join (Scan.part z199C48) (Scan.join (Scan.part z199C49) (Scan.part z199C50))) (Scan.join (Scan.join (Scan.part z199C51) (Scan.part z199C52)) (Scan.join (Scan.part z199C53) (Scan.part z199C54))))
theorem z199Passed : Scan 47807 z199J 0 981047447 :=
  (Scan.join (Scan.join z199Part0 z199Part16) (Scan.join z199Part32 z199Part48))

end
end OrderTriple.Witness
