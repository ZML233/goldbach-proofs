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

def z184TagCode := markedList 1 220 224 76 98 library1 [0x1bab01bab020690206901e7101e71024250226602b08026f00083600836008350083502c5c02c5c02c5c02c5c00c2b00c2b0004600046000ea000ea001f4001df000c0000ab000000000000000000000000000000000000000000cca00cca00cc900cc9,0x1cb601cb602e0d02e0d02ce302ce302ecc02ecc034e40308c00cba00cba00cb900cb902c5c02c5c02c5c02c5c0107c0107c001e4001e4002520025200544004410051400411002070020700207002070000000000000000000001a5601a5601a5501a55,0x1dd401dd40383803838037a9037a90374f0374f03c81037e70118201182011820118202c5c02c5c02c5c02c5c016e0016e00070300703007620076200b2700a1500a8d0097b0055800558005580055800000000000000000000028b0028b0028af028af,0x1ef601ef603e1c03e1c03e0e03e0e03dc603dc60400003ca00119b0119b0119b0119b02c5c02c5c02c5c02c5c01fdc01fdc0103201032010e1010e1013630124001579012d7008dc008dc008dc008dc004f9004f9004f9004f9037e4037e4037e4037e4]
set_option maxRecDepth 32000 in
def z184Tag : Cache z184TagCode := fromSum (Eq.refl (1+z184TagCode))

def z184M : Nat := (0xee0000002d0000010f000000440000010301700061001a0143016000870026018f019000c40045017c018000c50052016e01bb00c70071015e01c500c9007f014e01e200ca009e00000206000000be00000205000000cc00000279000000eb000002890000010b0000029f0000012a000002950000013d000002800000013e0000025c00000140000002530000014200000230000001430000022600000143 <<< 13440)
def z184R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f479bcde4f278bc5e0f077bbddcee76bb5d8ec75badd4ea743a1cee773399c8e471b8dc8e172381c6dd70b69c0d66f355b8d46d34daed2
def z184TCode := makeCrate true 7247 13 2 z184Tag.val
set_option maxRecDepth 32000 in
def z184T : Cache z184TCode := fromSum (Eq.refl (1+z184TCode))

def z184UCode := makeCrate true 7247 14 6 (fetch false z184M shelves0)
set_option maxRecDepth 32000 in
def z184U : Cache z184UCode := fromSum (Eq.refl (1+z184UCode))

def z184VCode := makeCrate false 7247 12 3 (fetch true z184M shelves3)
set_option maxRecDepth 32000 in
def z184V : Cache z184VCode := fromSum (Eq.refl (1+z184VCode))

def z184B : Bundle := ⟨7247,2,6,3,z184T.val,z184U.val,z184V.val⟩

def z184J := schedule false z184B
set_option maxRecDepth 32000 in
theorem z184P : patrol ⟨0,3,false⟩ ⟨220,224,76,98,0,260⟩ z184M z184R z184B 106480171 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z184C0 : intervalOK 7247 z184J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z184C1 : intervalOK 7247 z184J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z184C2 : intervalOK 7247 z184J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z184C3 : intervalOK 7247 z184J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z184C4 : intervalOK 7247 z184J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z184C5 : intervalOK 7247 z184J 90000000 106480171 = true := by decide +kernel

theorem z184Part0 : Scan 7247 z184J 0 106480171 :=
  (Scan.join (Scan.join (Scan.part z184C0) (Scan.join (Scan.part z184C1) (Scan.part z184C2))) (Scan.join (Scan.part z184C3) (Scan.join (Scan.part z184C4) (Scan.part z184C5))))
theorem z184Passed : Scan 7247 z184J 0 106480171 :=
  z184Part0

def z185TagCode := markedList 1 220 224 98 204 library1 [0x1bab01bab0209a02069026e701e7102e240242502ddf02b080083600836008350083502c5c02c5c02c5c02c5c00c2b00c2b0007e00046001c1000ea00441001f40015e000c0000000000000000000000000000000000000000000cca00cca00cc900cc9,0x1cb601cb602e2d02e0d0335302ce30369d02ecc037e7034e400cba00cba00cb900cb902c5c02c5c02c5c02c5c0107c0107c0029f001e4005530025200a15005440061f00514002070020700207002070000000000000000000001a5601a5601a5501a55,0x1dd401dd4038440383803bbe037a903d090374f03ca003c810118201182011820118202c5c02c5c02c5c02c5c016e0016e0008480070300ce6007620124000b2700f4900a8d0055800558005580055800000000000000000000028b0028b0028af028af,0x1ef601ef603e1c03e1c03f1203e0e03fb103dc604000040000119b0119b0119b0119b02c5c02c5c02c5c02c5c01fdc01fdc011f701032019ab010e101e9c0136301b0f01579008dc008dc008dc008dc004f9004f9004f9004f9037e4037e4037e4037e4]
set_option maxRecDepth 32000 in
def z185Tag : Cache z185TagCode := fromSum (Eq.refl (1+z185TagCode))

def z185M : Nat := (0xee0000002d0000010f000000440000010301700061001a0143016000870026013201900089004501260180008b0052012e01bb008c0071012201c5008e007f000001e20000009e00000206000000be000001f3000000c0000001ec000000c2000001dc000000c4000001c5000000c5000001b1000000c7000001a1000000c7 <<< 13696)
def z185R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9daed763b1d6eb753a9d0e873b9dcce672391c6e372385c8e071b75c2da70365bcd86e35db4d6
def z185TCode := makeCrate true 6287 15 11 z185Tag.val
set_option maxRecDepth 32000 in
def z185T : Cache z185TCode := fromSum (Eq.refl (1+z185TCode))

def z185UCode := makeCrate true 6287 13 5 (fetch false z185M shelves0)
set_option maxRecDepth 32000 in
def z185U : Cache z185UCode := fromSum (Eq.refl (1+z185UCode))

def z185VCode := makeCrate false 6287 12 3 (fetch true z185M shelves3)
set_option maxRecDepth 32000 in
def z185V : Cache z185VCode := fromSum (Eq.refl (1+z185VCode))

def z185B : Bundle := ⟨6287,11,5,3,z185T.val,z185U.val,z185V.val⟩

def z185J := schedule false z185B
set_option maxRecDepth 32000 in
theorem z185P : patrol ⟨0,3,false⟩ ⟨220,224,98,204,0,260⟩ z185M z185R z185B 246048032 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C0 : intervalOK 6287 z185J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C1 : intervalOK 6287 z185J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C2 : intervalOK 6287 z185J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C3 : intervalOK 6287 z185J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C4 : intervalOK 6287 z185J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C5 : intervalOK 6287 z185J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C6 : intervalOK 6287 z185J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C7 : intervalOK 6287 z185J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C8 : intervalOK 6287 z185J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C9 : intervalOK 6287 z185J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C10 : intervalOK 6287 z185J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C11 : intervalOK 6287 z185J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C12 : intervalOK 6287 z185J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z185C13 : intervalOK 6287 z185J 234000000 246048032 = true := by decide +kernel

theorem z185Part0 : Scan 6287 z185J 0 246048032 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z185C0) (Scan.join (Scan.part z185C1) (Scan.part z185C2))) (Scan.join (Scan.join (Scan.part z185C3) (Scan.part z185C4)) (Scan.join (Scan.part z185C5) (Scan.part z185C6)))) (Scan.join (Scan.join (Scan.part z185C7) (Scan.join (Scan.part z185C8) (Scan.part z185C9))) (Scan.join (Scan.join (Scan.part z185C10) (Scan.part z185C11)) (Scan.join (Scan.part z185C12) (Scan.part z185C13)))))
theorem z185Passed : Scan 6287 z185J 0 246048032 :=
  z185Part0

def z186R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f479bcde4f278bc5e0f077bbddcee76bb5d8ec75badd4ea743a1cee773399c8e471b8dc4e270b85c0e0
set_option maxRecDepth 12000 in
theorem z186None : profileOK ⟨0,3,false⟩ ⟨220,224,204,8192,0,260⟩ 0 z186R = true := by decide +kernel

def z187TagCode := markedList 1 224 228 0 59 library1 [0x2b1602b1601db101db101ec801ec801f1501f1501b0f01b0f008dc008dc008dc008dc00a58004f900a57004f9037e4037e4037e4037e4008a8008a8000980009800330003300007900079002c9002c900c2b00c2b0000000000000000000000000000000000000000000000000000000000000101c000000101c00000,0x337d0337d02bfe02bfe02d3202d3202c0902c0902a3e02a3e00c9500c9500c9500c950100800a580100800a57037e4037e4037e4037e400d9e00d9e0023d0023d0049f0049f0017e0017e005ca005ca00d0c00d0c0000000000000000000000000000000000000000000000000000000000000212e0101c0212d0101c,0x39ef039ef036d9036d9037fb037fb0359703597035420354200df900df900df900df90160f010080160f01008037e4037e4037e4037e4014b7014b70076500765009b8009b8005dc005dc00c3d00c3d0130a0130a000000000000000000000028e0028e0028e0028e00000000000000000000033430212e033420212d,0x3e0803e0803d8f03d8f03e4003e4003d3203d3203bbf03bbf00df900df900df900df90162e0160f0162e0160f037e4037e4037e4037e401e8101e81010a3010a3012080120800f5100f51014a5014a501e9401e9400000000000000000000006bc006bc006bb006bb006440000000643000000466b033430466b03342]
set_option maxRecDepth 32000 in
def z187Tag : Cache z187TagCode := fromSum (Eq.refl (1+z187TagCode))

def z187M : Nat := 0x11a00000026000001430000003e000001350147005a0013017d01a10081002001c701dd00bd003f04be01c80bf7004c049002100beb006b045301f80be00079042b02310bd4009803eb02560bc900b700000266000000c6000002e7000000e5000002f1000001040000030a0000012300000315000001360000031f000001520000032a000001710000032f000001900000033f000001b000000350000001cf0000034b000001ee000003420000020d0000033b0000022c000003350000024c000003200000026b000003080000028a000002fb000002a9000002df000002c9000002d0000002e8000002b3000003070000028f0000032600000282000003460000026f00000365000002480000038400000238000003a30000021b000003c20000020f000003e2000001e200000401000001df00000420000001c30000043f000001a60000045f000001a80000047e000001890000049d0000017f000004bc00000167000004dc00000160000004fb000001400000051a0000013d00000539000001360000055800000115000005780000011a000005970000010a000005b6000000fa000005d5000000f1000005f5000000e800000614000000dd00000633000000ce00000652000000c300000672000000c500000691000000ac000006b0000000bc000006cf000000a4000006ee000000a90000070e000000950000072d000000920000074c000000840000076b0000008c0000078b0000007e000007aa00000078000007c900000079000007e80000006e00000807000000690000082700000062000008460000006400000865000000610000088400000057000008a40000004d000008c300000054000008e20000004c00000901000000480000092100000046000009400000004f0000095f000000380000097e0000003c0000099d0000003a000009bd0000003a000009dc00000032000009fb0000003600000a1a0000003200000a3a0000003000000a590000002b00000a780000002a00000a970000002900000ab70000002600000ad60000002800000af50000001d00000b140000002700000b330000001c00000b530000001f00000b720000001c00000b910000002200000bb00000001800000bd00000001400000bef0000001a00000c0e0000001600000c2d0000001900000c4d0000001400000c6c0000001500000c8b0000001200000caa0000001300000cc90000001100000ce90000001300000d080000001000000d270000000f00000d460000000c00000d660000001300000d850000000900000da40000000c00000dc30000000d00000de30000000c00000e020000000a00000e210000000a00000e400000000c00000e5f0000000800000e7f0000000900000e9e0000000800000ebd0000000800000edc0000000900000efc0000000600000f1b0000000600000f3a0000000900000f590000000700000f780000000600000f980000000800000fb70000000700000fd60000000300000ff50000000700001015000000040000103400000002000010530000000500001072000000060000109200000003000010b100000003000010d000000005000010ef000000020000110e000000040000112e000000040000114d000000030000116c000000010000118b00000005000011ab00000003000011ca00000003000011e90000000400001208000000010000122800000001000012470000000300001266000000010000128500000002000012a400000002000012c400000004000012e30000000000001302000000010000132100000001000013410000000100001360000000020000137f000000010000139e00000002000013be00000000000013dd00000003000013fc000000000000141b000000020000143a000000010000145a0000000000001479000000000000149800000001000014b700000000000014d700000001000014f60000000200001515000000020000153400000000000015530000000000001573000000000000159200000000000015b100000001000015d000000000000015f0000000000000160f000000000000162e000000010000164d000000000000166d000000020000168c00000000000016ab00000000000016ca00000000000016e90000000000001709000000000000172800000001000017470000000100001766000000000000178600000000000017a500000000000017c400000000000017e30000000000001803000000010000182200000000000018410000000000001860000000000000187f000000000000189f00000000000018be00000001000018dd00000000000018fc000000000000191c000000000000193b000000000000195a0000000000001979000000010000199900000000000019b800000000000019d700000000000019f60000000000001a150000000000001a350000000000001a540000000000001a730000000000001a920000000000001ab20000000000001ad10000000000001af00000000000001b0f0000000000001b2f0000000000001b4e0000000000001b6d0000000000001b8c0000000000001bab0000000000001bcb0000000100001bea
def z187R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9d8ec75badd4ea743a1cee774395cee473b85cade72369c40070001bc006d801ae00
def z187TCode := makeCrate true 55763 16 1 z187Tag.val
set_option maxRecDepth 32000 in
def z187T : Cache z187TCode := fromSum (Eq.refl (1+z187TCode))

def z187UCode := makeCrate true 55763 16 5 (fetch false z187M shelves0)
set_option maxRecDepth 32000 in
def z187U : Cache z187UCode := fromSum (Eq.refl (1+z187UCode))

def z187VCode := makeCrate false 55763 13 3 (fetch true z187M shelves3)
set_option maxRecDepth 32000 in
def z187V : Cache z187VCode := fromSum (Eq.refl (1+z187VCode))

def z187B : Bundle := ⟨55763,1,5,3,z187T.val,z187U.val,z187V.val⟩

def z187J := schedule false z187B
set_option maxRecDepth 32000 in
theorem z187P : patrol ⟨0,3,false⟩ ⟨224,228,0,59,0,260⟩ z187M z187R z187B 936260770 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C0 : intervalOK 55763 z187J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C1 : intervalOK 55763 z187J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C2 : intervalOK 55763 z187J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C3 : intervalOK 55763 z187J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C4 : intervalOK 55763 z187J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C5 : intervalOK 55763 z187J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C6 : intervalOK 55763 z187J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C7 : intervalOK 55763 z187J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C8 : intervalOK 55763 z187J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C9 : intervalOK 55763 z187J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C10 : intervalOK 55763 z187J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C11 : intervalOK 55763 z187J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C12 : intervalOK 55763 z187J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C13 : intervalOK 55763 z187J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C14 : intervalOK 55763 z187J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C15 : intervalOK 55763 z187J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C16 : intervalOK 55763 z187J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C17 : intervalOK 55763 z187J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C18 : intervalOK 55763 z187J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C19 : intervalOK 55763 z187J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C20 : intervalOK 55763 z187J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C21 : intervalOK 55763 z187J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C22 : intervalOK 55763 z187J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C23 : intervalOK 55763 z187J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C24 : intervalOK 55763 z187J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C25 : intervalOK 55763 z187J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C26 : intervalOK 55763 z187J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C27 : intervalOK 55763 z187J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C28 : intervalOK 55763 z187J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C29 : intervalOK 55763 z187J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C30 : intervalOK 55763 z187J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C31 : intervalOK 55763 z187J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C32 : intervalOK 55763 z187J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C33 : intervalOK 55763 z187J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C34 : intervalOK 55763 z187J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C35 : intervalOK 55763 z187J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C36 : intervalOK 55763 z187J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C37 : intervalOK 55763 z187J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C38 : intervalOK 55763 z187J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C39 : intervalOK 55763 z187J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C40 : intervalOK 55763 z187J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C41 : intervalOK 55763 z187J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C42 : intervalOK 55763 z187J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C43 : intervalOK 55763 z187J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C44 : intervalOK 55763 z187J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C45 : intervalOK 55763 z187J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C46 : intervalOK 55763 z187J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C47 : intervalOK 55763 z187J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C48 : intervalOK 55763 z187J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C49 : intervalOK 55763 z187J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C50 : intervalOK 55763 z187J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C51 : intervalOK 55763 z187J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z187C52 : intervalOK 55763 z187J 936000000 936260770 = true := by decide +kernel

theorem z187Part0 : Scan 55763 z187J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z187C0) (Scan.part z187C1)) (Scan.join (Scan.part z187C2) (Scan.part z187C3))) (Scan.join (Scan.join (Scan.part z187C4) (Scan.part z187C5)) (Scan.join (Scan.part z187C6) (Scan.part z187C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z187C8) (Scan.part z187C9)) (Scan.join (Scan.part z187C10) (Scan.part z187C11))) (Scan.join (Scan.join (Scan.part z187C12) (Scan.part z187C13)) (Scan.join (Scan.part z187C14) (Scan.part z187C15)))))
theorem z187Part16 : Scan 55763 z187J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z187C16) (Scan.part z187C17)) (Scan.join (Scan.part z187C18) (Scan.part z187C19))) (Scan.join (Scan.join (Scan.part z187C20) (Scan.part z187C21)) (Scan.join (Scan.part z187C22) (Scan.part z187C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z187C24) (Scan.part z187C25)) (Scan.join (Scan.part z187C26) (Scan.part z187C27))) (Scan.join (Scan.join (Scan.part z187C28) (Scan.part z187C29)) (Scan.join (Scan.part z187C30) (Scan.part z187C31)))))
theorem z187Part32 : Scan 55763 z187J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z187C32) (Scan.part z187C33)) (Scan.join (Scan.part z187C34) (Scan.part z187C35))) (Scan.join (Scan.join (Scan.part z187C36) (Scan.part z187C37)) (Scan.join (Scan.part z187C38) (Scan.part z187C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z187C40) (Scan.part z187C41)) (Scan.join (Scan.part z187C42) (Scan.part z187C43))) (Scan.join (Scan.join (Scan.part z187C44) (Scan.part z187C45)) (Scan.join (Scan.part z187C46) (Scan.part z187C47)))))
theorem z187Part48 : Scan 55763 z187J 864000000 936260770 :=
  (Scan.join (Scan.join (Scan.part z187C48) (Scan.part z187C49)) (Scan.join (Scan.part z187C50) (Scan.join (Scan.part z187C51) (Scan.part z187C52))))
theorem z187Passed : Scan 55763 z187J 0 936260770 :=
  (Scan.join (Scan.join z187Part0 z187Part16) (Scan.join z187Part32 z187Part48))

end
end OrderTriple.Witness
