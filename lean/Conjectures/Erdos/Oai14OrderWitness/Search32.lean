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

def z188TagCode := markedList 1 224 228 59 123 library1 [0x2b1602b1601db101db101ec801ec80244c01f15028ad01b0f00c95008dc00c95008dc00a5800a5800a5700a57037e4037e4037e4037e4008a8008a8000980009800330003300007900079003ef002c900c4500c2b0000000000000000000000000000000000000000000000000000000000000101c0101c0101c0101c,0x337d0337d02bfe02bfe02d3202d3202fb602c090341702a3e00df900c9500df900c9501008010080100801008037e4037e4037e4037e400d9e00d9e0023d0023d0049f0049f001f70017e00865005ca011b900d0c000000000000000000000028e000000028e00000000000000000000000000212e0212e0212d0212d,0x39ef039ef036d9036d9037fb037fb039270359703b360354200df900df900df900df90160f0160f0160f0160f037e4037e4037e4037e4014b7014b70076500765009b8009b8006b0005dc00f0000c3d01c7c0130a00000000000000000000006bc0028e006bb0028e0000000000000000000003343033430334203342,0x3e0803e0803d8f03d8f03e4003e4003ee103d320400003bbf00df900df900df900df90162e0162e0162e0162e037e4037e4037e4037e401e8101e81010a3010a301208012080103900f51019a0014a5028c001e94000f200000000f10000000b29006bc00b29006bb006440064400643006430466b0466b0466b0466b]
set_option maxRecDepth 32000 in
def z188Tag : Cache z188TagCode := fromSum (Eq.refl (1+z188TagCode))

def z188M : Nat := (0x11a00000026000001430000003e000001350147005a0013017d01a10081002001c701dd00bd003f01b101c800bf004c01b1021000c1006b01a101f800c20079018f023100c4009800000256000000b700000266000000c6000002e7000000e5000002f1000001040000030a000001230000031500000136000002f100000138000002d60000013a000002b60000013b000002950000013d000002800000013d <<< 13696)
def z188R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f479bcde4f278bc5e0f077bbddcee763b1d6eb753a9d0e873b9dd0e573b91cee172b79c8da71365c0d86f35db6d6
def z188TCode := makeCrate true 10343 15 7 z188Tag.val
set_option maxRecDepth 32000 in
def z188T : Cache z188TCode := fromSum (Eq.refl (1+z188TCode))

def z188UCode := makeCrate true 10343 14 5 (fetch false z188M shelves0)
set_option maxRecDepth 32000 in
def z188U : Cache z188UCode := fromSum (Eq.refl (1+z188UCode))

def z188VCode := makeCrate false 10343 12 3 (fetch true z188M shelves3)
set_option maxRecDepth 32000 in
def z188V : Cache z188VCode := fromSum (Eq.refl (1+z188VCode))

def z188B : Bundle := ⟨10343,7,5,3,z188T.val,z188U.val,z188V.val⟩

def z188J := schedule false z188B
set_option maxRecDepth 32000 in
theorem z188P : patrol ⟨0,3,false⟩ ⟨224,228,59,123,0,260⟩ z188M z188R z188B 431396187 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C0 : intervalOK 10343 z188J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C1 : intervalOK 10343 z188J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C2 : intervalOK 10343 z188J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C3 : intervalOK 10343 z188J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C4 : intervalOK 10343 z188J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C5 : intervalOK 10343 z188J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C6 : intervalOK 10343 z188J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C7 : intervalOK 10343 z188J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C8 : intervalOK 10343 z188J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C9 : intervalOK 10343 z188J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C10 : intervalOK 10343 z188J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C11 : intervalOK 10343 z188J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C12 : intervalOK 10343 z188J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C13 : intervalOK 10343 z188J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C14 : intervalOK 10343 z188J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C15 : intervalOK 10343 z188J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C16 : intervalOK 10343 z188J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C17 : intervalOK 10343 z188J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C18 : intervalOK 10343 z188J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C19 : intervalOK 10343 z188J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C20 : intervalOK 10343 z188J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C21 : intervalOK 10343 z188J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C22 : intervalOK 10343 z188J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z188C23 : intervalOK 10343 z188J 414000000 431396187 = true := by decide +kernel

theorem z188Part0 : Scan 10343 z188J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z188C0) (Scan.part z188C1)) (Scan.join (Scan.part z188C2) (Scan.part z188C3))) (Scan.join (Scan.join (Scan.part z188C4) (Scan.part z188C5)) (Scan.join (Scan.part z188C6) (Scan.part z188C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z188C8) (Scan.part z188C9)) (Scan.join (Scan.part z188C10) (Scan.part z188C11))) (Scan.join (Scan.join (Scan.part z188C12) (Scan.part z188C13)) (Scan.join (Scan.part z188C14) (Scan.part z188C15)))))
theorem z188Part16 : Scan 10343 z188J 288000000 431396187 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z188C16) (Scan.part z188C17)) (Scan.join (Scan.part z188C18) (Scan.part z188C19))) (Scan.join (Scan.join (Scan.part z188C20) (Scan.part z188C21)) (Scan.join (Scan.part z188C22) (Scan.part z188C23))))
theorem z188Passed : Scan 10343 z188J 0 431396187 :=
  (Scan.join z188Part0 z188Part16)

def z189TagCode := markedList 1 224 228 123 166 library1 [0x2b1602b1601db101db10232d01ec80284a0244c02a3e028ad00c9500c9500c9500c9500a5800a5800a5700a57037e4037e4037e4037e4008a8008a800098000980035d00330000f900079005ca003ef00d0c00c450000000000000000000000000000000000000000000000000000000000000101c0101c0101c0101c,0x337d0337d02bfe02bfe0307102d32032d202fb6035420341700df900df900df900df901008010080100801008037e4037e4037e4037e400d9e00d9e0023d0023d005260049f003fa001f700b0b008650130a011b9000000000000000000000028e0028e0028e0028e000000000000000000000212e0212e0212d0212d,0x39ef039ef036d9036d903988037fb03ae40392703bbf03b3600df900df900df900df90160f0160f0160f0160f037e4037e4037e4037e4014b7014b7007650076500a86009b800b1b006b0012c100f0001e9401c7c00000000000000000000006bc006bc006bb006bb0000000000000000000003343033430334203342,0x3e0803e0803d8f03d8f03e7503e4003f9d03ee1040000400000df900df900df900df90162e0162e0162e0162e037e4037e4037e4037e401e8101e81010a3010a301353012080162b0103901e6c019a002b89028c0000f2000f2000f1000f100b2900b2900b2900b29006440064400643006430466b0466b0466b0466b]
set_option maxRecDepth 32000 in
def z189Tag : Cache z189TagCode := fromSum (Eq.refl (1+z189TagCode))

def z189M : Nat := (0x11a00000026000001430000003e000001350147003f0013012801a100410020011c01dd0043003f010f01c800440040000001b600000042000001a200000044000001900000004500000180000000450000016f00000045 <<< 14272)
def z189R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9d8ec75badd4ea743a1cee774395cee473b89cae172381c4df
def z189TCode := makeCrate true 7727 14 8 z189Tag.val
set_option maxRecDepth 32000 in
def z189T : Cache z189TCode := fromSum (Eq.refl (1+z189TCode))

def z189UCode := makeCrate true 7727 12 2 (fetch false z189M shelves0)
set_option maxRecDepth 32000 in
def z189U : Cache z189UCode := fromSum (Eq.refl (1+z189UCode))

def z189VCode := makeCrate false 7727 11 2 (fetch true z189M shelves3)
set_option maxRecDepth 32000 in
def z189V : Cache z189VCode := fromSum (Eq.refl (1+z189VCode))

def z189B : Bundle := ⟨7727,8,2,2,z189T.val,z189U.val,z189V.val⟩

def z189J := schedule false z189B
set_option maxRecDepth 32000 in
theorem z189P : patrol ⟨0,3,false⟩ ⟨224,228,123,166,0,260⟩ z189M z189R z189B 68553944 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z189C0 : intervalOK 7727 z189J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z189C1 : intervalOK 7727 z189J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z189C2 : intervalOK 7727 z189J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z189C3 : intervalOK 7727 z189J 54000000 68553944 = true := by decide +kernel

theorem z189Part0 : Scan 7727 z189J 0 68553944 :=
  (Scan.join (Scan.join (Scan.part z189C0) (Scan.part z189C1)) (Scan.join (Scan.part z189C2) (Scan.part z189C3)))
theorem z189Passed : Scan 7727 z189J 0 68553944 :=
  z189Part0

def z190R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f1783c1deef773b9d8ec75badd4ea743a1cee773399cae572391c6e3
set_option maxRecDepth 12000 in
theorem z190None : profileOK ⟨0,3,false⟩ ⟨224,228,166,8192,0,260⟩ 0 z190R = true := by decide +kernel

def z191TagCode := markedList 1 228 231 0 42 library1 [0x2a7802a7801e1c01e1c01efa01efa01c5b01c5b022300223002b8902b89000f2000f2000f1000f100b2900b2900b2900b2900d080064400d07006430466b0466b0466b0466b0160501605002cb002cb002d8002d8000ed000ed0057c0057c0063a0063a0023000230013a4013a40000000000000000000000000000000000000000000000000000000000000144c000000144c00000,0x33010330102c3702c3702cbe02cbe02b4502b4502e4802e4803827038270043200432004320043200fda00fda00fda00fda0143300d080143200d070466b0466b0466b0466b01b9601b96003e8003e800492004920026400264006c3006c3008e7008e70046800468013a4013a4000000000000000000000000000000000000000000000000000000000000029cd0144c029cd0144c,0x39a7039a7036f6036f6036d0036d0036e9036e9036f9036f903f2303f23007a4007a4007a4007a40119b0119b0119b0119b01bcb0143301bcb014320466b0466b0466b0466b022910229100875008750097a0097a007eb007eb00b2100b2100ee500ee500aee00aee017ee017ee00000000000000000000003370033700337003370000000000000000000004095029cd04095029cd]
set_option maxRecDepth 32000 in
def z191Tag : Cache z191TagCode := fromSum (Eq.refl (1+z191TagCode))

def z191M : Nat := 0x1420000002200000135000000390000016001740055000f019601dc007c001b01f801c800b8003a056902080c190047053a022c0c0e006604f0023f0c02007404be027e0bf700930000028c000000b2000002b9000000c100000341000000e000000357000000ff000003700000011e0000037800000131000003810000014d000003990000016c000003990000018b000003b6000001ab000003ab000001ca000003a2000001e9000003b900000208000003b7000002280000039c0000024700000380000002660000036b0000028500000370000002a40000034d000002c400000335000002e30000031a00000302000002f600000321000002dd00000341000002bf00000360000002950000037f0000028c0000039e00000275000003be0000024b000003dd00000239000003fc0000021d0000041b0000020f0000043a000001e30000045a000001df00000479000001c300000498000001a6000004b7000001a8000004d700000189000004f60000017f000005150000016700000534000001600000055300000140000005730000013d0000059200000136000005b100000115000005d00000011a000005f00000010a0000060f000000fa0000062e000000f10000064d000000e80000066d000000dd0000068c000000ce000006ab000000c3000006ca000000c5000006e9000000ac00000709000000bc00000728000000a400000747000000a900000766000000950000078600000092000007a500000084000007c40000008c000007e30000007e00000803000000780000082200000079000008410000006e00000860000000690000087f000000620000089f00000064000008be00000061000008dd00000057000008fc0000004d0000091c000000540000093b0000004c0000095a000000480000097900000046000009990000004f000009b800000038000009d70000003c000009f60000003a00000a150000003a00000a350000003200000a540000003600000a730000003200000a920000003000000ab20000002b00000ad10000002a00000af00000002900000b0f0000002600000b2f0000002800000b4e0000001d00000b6d0000002700000b8c0000001c00000bab0000001f00000bcb0000001c00000bea0000002200000c090000001800000c280000001400000c480000001a00000c670000001600000c860000001900000ca50000001400000cc40000001500000ce40000001200000d030000001300000d220000001100000d410000001300000d610000001000000d800000000f00000d9f0000000c00000dbe0000001300000dde0000000900000dfd0000000c00000e1c0000000d00000e3b0000000c00000e5a0000000a00000e7a0000000a00000e990000000c00000eb80000000800000ed70000000900000ef70000000800000f160000000800000f350000000900000f540000000600000f740000000600000f930000000900000fb20000000700000fd10000000600000ff00000000800001010000000070000102f000000030000104e000000070000106d000000040000108d00000002000010ac00000005000010cb00000006000010ea000000030000110a000000030000112900000005000011480000000200001167000000040000118600000004000011a600000003000011c500000001000011e40000000500001203000000030000122300000003000012420000000400001261000000010000128000000001000012a000000003000012bf00000001000012de00000002000012fd000000020000131c000000040000133c000000000000135b000000010000137a000000010000139900000001000013b900000002000013d800000001000013f70000000200001416000000000000143500000003000014550000000000001474000000020000149300000001000014b200000000000014d200000000000014f10000000100001510000000000000152f000000010000154f000000020000156e000000020000158d00000000000015ac00000000000015cb00000000000015eb000000000000160a000000010000162900000000000016480000000000001668000000000000168700000001000016a600000000000016c500000002000016e50000000000001704000000000000172300000000000017420000000000001761000000000000178100000001000017a000000001000017bf00000000000017de00000000000017fe000000000000181d000000000000183c000000000000185b000000010000187b000000000000189a00000000000018b900000000000018d800000000000018f70000000000001917000000010000193600000000000019550000000000001974000000000000199400000000000019b300000000000019d200000001000019f10000000000001a100000000000001a300000000000001a4f0000000000001a6e0000000000001a8d0000000000001aad0000000000001acc0000000000001aeb0000000000001b0a0000000000001b2a0000000000001b490000000000001b680000000000001b870000000000001ba60000000000001bc60000000000001be50000000000001c040000000000001c230000000100001c43
def z191R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f177bbddcee76bb5d6eb753a9d6e87539dd2e474385ccdd72001c4006f801b600
def z191TCode := makeCrate true 52067 16 1 z191Tag.val
set_option maxRecDepth 32000 in
def z191T : Cache z191TCode := fromSum (Eq.refl (1+z191TCode))

def z191UCode := makeCrate true 52067 16 5 (fetch false z191M shelves0)
set_option maxRecDepth 32000 in
def z191U : Cache z191UCode := fromSum (Eq.refl (1+z191UCode))

def z191VCode := makeCrate false 52067 13 3 (fetch true z191M shelves3)
set_option maxRecDepth 32000 in
def z191V : Cache z191VCode := fromSum (Eq.refl (1+z191VCode))

def z191B : Bundle := ⟨52067,1,5,3,z191T.val,z191U.val,z191V.val⟩

def z191J := schedule false z191B
set_option maxRecDepth 32000 in
theorem z191P : patrol ⟨0,3,false⟩ ⟨228,231,0,42,0,260⟩ z191M z191R z191B 893365586 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C0 : intervalOK 52067 z191J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C1 : intervalOK 52067 z191J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C2 : intervalOK 52067 z191J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C3 : intervalOK 52067 z191J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C4 : intervalOK 52067 z191J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C5 : intervalOK 52067 z191J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C6 : intervalOK 52067 z191J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C7 : intervalOK 52067 z191J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C8 : intervalOK 52067 z191J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C9 : intervalOK 52067 z191J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C10 : intervalOK 52067 z191J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C11 : intervalOK 52067 z191J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C12 : intervalOK 52067 z191J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C13 : intervalOK 52067 z191J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C14 : intervalOK 52067 z191J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C15 : intervalOK 52067 z191J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C16 : intervalOK 52067 z191J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C17 : intervalOK 52067 z191J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C18 : intervalOK 52067 z191J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C19 : intervalOK 52067 z191J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C20 : intervalOK 52067 z191J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C21 : intervalOK 52067 z191J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C22 : intervalOK 52067 z191J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C23 : intervalOK 52067 z191J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C24 : intervalOK 52067 z191J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C25 : intervalOK 52067 z191J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C26 : intervalOK 52067 z191J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C27 : intervalOK 52067 z191J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C28 : intervalOK 52067 z191J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C29 : intervalOK 52067 z191J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C30 : intervalOK 52067 z191J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C31 : intervalOK 52067 z191J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C32 : intervalOK 52067 z191J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C33 : intervalOK 52067 z191J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C34 : intervalOK 52067 z191J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C35 : intervalOK 52067 z191J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C36 : intervalOK 52067 z191J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C37 : intervalOK 52067 z191J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C38 : intervalOK 52067 z191J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C39 : intervalOK 52067 z191J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C40 : intervalOK 52067 z191J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C41 : intervalOK 52067 z191J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C42 : intervalOK 52067 z191J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C43 : intervalOK 52067 z191J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C44 : intervalOK 52067 z191J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C45 : intervalOK 52067 z191J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C46 : intervalOK 52067 z191J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C47 : intervalOK 52067 z191J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C48 : intervalOK 52067 z191J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z191C49 : intervalOK 52067 z191J 882000000 893365586 = true := by decide +kernel

theorem z191Part0 : Scan 52067 z191J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z191C0) (Scan.part z191C1)) (Scan.join (Scan.part z191C2) (Scan.part z191C3))) (Scan.join (Scan.join (Scan.part z191C4) (Scan.part z191C5)) (Scan.join (Scan.part z191C6) (Scan.part z191C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z191C8) (Scan.part z191C9)) (Scan.join (Scan.part z191C10) (Scan.part z191C11))) (Scan.join (Scan.join (Scan.part z191C12) (Scan.part z191C13)) (Scan.join (Scan.part z191C14) (Scan.part z191C15)))))
theorem z191Part16 : Scan 52067 z191J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z191C16) (Scan.part z191C17)) (Scan.join (Scan.part z191C18) (Scan.part z191C19))) (Scan.join (Scan.join (Scan.part z191C20) (Scan.part z191C21)) (Scan.join (Scan.part z191C22) (Scan.part z191C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z191C24) (Scan.part z191C25)) (Scan.join (Scan.part z191C26) (Scan.part z191C27))) (Scan.join (Scan.join (Scan.part z191C28) (Scan.part z191C29)) (Scan.join (Scan.part z191C30) (Scan.part z191C31)))))
theorem z191Part32 : Scan 52067 z191J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z191C32) (Scan.part z191C33)) (Scan.join (Scan.part z191C34) (Scan.part z191C35))) (Scan.join (Scan.join (Scan.part z191C36) (Scan.part z191C37)) (Scan.join (Scan.part z191C38) (Scan.part z191C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z191C40) (Scan.part z191C41)) (Scan.join (Scan.part z191C42) (Scan.part z191C43))) (Scan.join (Scan.join (Scan.part z191C44) (Scan.part z191C45)) (Scan.join (Scan.part z191C46) (Scan.part z191C47)))))
theorem z191Part48 : Scan 52067 z191J 864000000 893365586 :=
  (Scan.join (Scan.part z191C48) (Scan.part z191C49))
theorem z191Passed : Scan 52067 z191J 0 893365586 :=
  (Scan.join (Scan.join z191Part0 z191Part16) (Scan.join z191Part32 z191Part48))

end
end OrderTriple.Witness
