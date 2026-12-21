import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Inv0
import Conjectures.Erdos.Oai14OrderWitness.Inv1
import Conjectures.Erdos.Oai14OrderWitness.Inv3
/-
SPDX-License-Identifier: Apache-2.0

Checked intervals for tags 0 and 3, marked sum.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def z265TagCode := markedList 1 229 234 0 21 library1 [0x33010330102c3702c3702cbe02cbe02b4502b4502e4802e4803827038270043200432004320043200fda00fda00fda00fda00d0800d0800d0700d070466b0466b0466b0466b01b9601b96003e8003e800492004920026400264006c3006c3008e7008e70046800468013a4013a4000000000000000000000000000000000000000000000000000000000000029cd0144c029cd0144c,0x39a7039a7036f6036f6036d0036d0036e9036e9036f9036f903f2303f23007a4007a4007a4007a40119b0119b0119b0119b014330143301432014320466b0466b0466b0466b022910229100875008750097a0097a007eb007eb00b2100b2100ee500ee500aee00aee017ee017ee00000000000000000000003370033700337003370000000000000000000004095029cd04095029cd,0x3ddc03ddc03d9e03d9e03dc403dc403d2e03d2e03e3203e32040000400000b4b00b4b00b4b00b4b0119b0119b0119b0119b01bcb01bcb01bcb01bcb0466b0466b0466b0466b02b1902b19010bb010bb01256012560108901089014a5014a5016d5016d50144f0144f0222202222000000000000000000000087b0087b0087b0087b00000000000000000000058b804095058b804095,0x34460344601d9f01d9f01f5801f5801dfa01dfa021c5021c50220502205022cf022cf02d2402d240013000130001300013000e1000e1000e0f00e0f007e5007e5007e4007e4058b8058b8058b8058b80089a0089a00958009580003b0003b0009800098001fa001fa0038b0038b00629006290003b0003b00435004350081c0081c00000000000000000000000000000000000000000000000000000000000001993000000199200000,0x38e2038e202bc402bc402ce602ce602c4902c4902f3e02f3e02d8502d850301903019038cf038cf00549005490054900549013f9013f9013f8013f80106b0106b0106a0106a058b8058b8058b8058b800e2400e2400a2f00a2f001e8001e800251002510032d0032d00562005620068e0068e0039b0039b00700007000081c0081c000000000000000000000000000000000000000000000000000000000000034ab01993034aa01992]
set_option maxRecDepth 32000 in
def z265Tag : Cache z265TagCode := fromSum (Eq.refl (1+z265TagCode))

def z265M : Nat := 0x5d200002000000005c30000200000000569000020000000053a00002000000004f008832000200004be080b20002000049007c2200020000453077620002000042b071120002000000006d30000200000000677000020000000063d00002000000005d200002000000005c30000200000000569000020000000053a00002000000004f000002000000004be00002000000004900000200000000453000020000000042b00002000000003eb00002000000003cd00002000000003a9000020000000037800002000000003500000200000000334000020000000030300002000000002e800002000000002c40000200000000298000020000000028e0000200000000277000020000000024b0000200000000239000020000000021d000020000000020f00002000000001e300002000000001df00002000000001c300002000000001a600002000000001a80000200000000189000020000000017f000020000000016700002000000001600000200000000140000020000000013d00002000000001360000200000000115000020000000011a000020000000010a00002000000000fa00002000000000f100002000000000e800002000000000dd00002000000000ce00002000000000c300002000000000c500002000000000ac00002000000000bc00002000000000a400002000000000a9000020000000009500002000000000920000200000000084000020000000008c000020000000007e00002000000000780000200000000079000020000000006e00002000000000690000200000000062000020000000006400002000000000610000200000000057000020000000004d0000200000000054000020000000004c00002000000000480000200000000046000020000000004f0000200000000038000020000000003c000020000000003a000020000000003a0000200000000032000020000000003600002000000000320000200000000030000020000000002b000020000000002a000020000000002900002000000000260000200000000028000020000000001d0000200000000027000020000000001c000020000000001f000020000000001c000020000000002200002000000000180000200000000014000020000000001a000020000000001600002000000000190000200000000014000020000000001500002000000000120000200000000013000020000000001100002000000000130000200000000010000020000000000f000020000000000c00002000000000130000200000000009000020000000000c000020000000000d000020000000000c000020000000000a000020000000000a000020000000000c00002000000000080000200000000009000020000000000800002000000000080000200000000009000020000000000600002000000000060000200000000009000020000000000700002000000000060000200000000008000020000000000700002000000000030000200000000007000020000000000400002000000000020000200000000005000020000000000600002000000000030000200000000003000020000000000500002000000000020000200000000004000020000000000400002000000000030000200000000001000020000000000500002000000000030000200000000003000020000000000400002000000000010000200000000001000020000000000300002000000000010000200000000002000020000000000200002000000000040000200000000000000020000000000100002000000000010000200000000001000020000000000200002000000000010000200000000002000020000000000000002000000000030000200000000000000020000000000200002000000000010000200000000000000020000000000000002000000000010000200000000000000020000000000100002000000000020000200000000002000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000020000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000100002000
def z265R : Nat := 0x1c00071801ca0073001cc0072801c8da71b75c4df
def z265TCode := makeCrate false 31907 16 2 z265Tag.val
set_option maxRecDepth 32000 in
def z265T : Cache z265TCode := fromSum (Eq.refl (1+z265TCode))

def z265UCode := makeCrate true 31907 16 8 (fetch false z265M shelves0)
set_option maxRecDepth 32000 in
def z265U : Cache z265UCode := fromSum (Eq.refl (1+z265UCode))

def z265VCode := makeCrate true 31907 14 5 (fetch true z265M shelves3)
set_option maxRecDepth 32000 in
def z265V : Cache z265VCode := fromSum (Eq.refl (1+z265VCode))

def z265B : Bundle := ⟨31907,2,8,5,z265T.val,z265U.val,z265V.val⟩

def z265J := schedule true z265B
set_option maxRecDepth 32000 in
theorem z265P : patrol ⟨0,3,true⟩ ⟨229,234,0,21,0,260⟩ z265M z265R z265B 2441076942 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C0 : intervalOK 31907 z265J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C1 : intervalOK 31907 z265J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C2 : intervalOK 31907 z265J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C3 : intervalOK 31907 z265J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C4 : intervalOK 31907 z265J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C5 : intervalOK 31907 z265J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C6 : intervalOK 31907 z265J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C7 : intervalOK 31907 z265J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C8 : intervalOK 31907 z265J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C9 : intervalOK 31907 z265J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C10 : intervalOK 31907 z265J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C11 : intervalOK 31907 z265J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C12 : intervalOK 31907 z265J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C13 : intervalOK 31907 z265J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C14 : intervalOK 31907 z265J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C15 : intervalOK 31907 z265J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C16 : intervalOK 31907 z265J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C17 : intervalOK 31907 z265J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C18 : intervalOK 31907 z265J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C19 : intervalOK 31907 z265J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C20 : intervalOK 31907 z265J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C21 : intervalOK 31907 z265J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C22 : intervalOK 31907 z265J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C23 : intervalOK 31907 z265J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C24 : intervalOK 31907 z265J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C25 : intervalOK 31907 z265J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C26 : intervalOK 31907 z265J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C27 : intervalOK 31907 z265J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C28 : intervalOK 31907 z265J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C29 : intervalOK 31907 z265J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C30 : intervalOK 31907 z265J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C31 : intervalOK 31907 z265J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C32 : intervalOK 31907 z265J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C33 : intervalOK 31907 z265J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C34 : intervalOK 31907 z265J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C35 : intervalOK 31907 z265J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C36 : intervalOK 31907 z265J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C37 : intervalOK 31907 z265J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C38 : intervalOK 31907 z265J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C39 : intervalOK 31907 z265J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C40 : intervalOK 31907 z265J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C41 : intervalOK 31907 z265J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C42 : intervalOK 31907 z265J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C43 : intervalOK 31907 z265J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C44 : intervalOK 31907 z265J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C45 : intervalOK 31907 z265J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C46 : intervalOK 31907 z265J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C47 : intervalOK 31907 z265J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C48 : intervalOK 31907 z265J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C49 : intervalOK 31907 z265J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C50 : intervalOK 31907 z265J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C51 : intervalOK 31907 z265J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C52 : intervalOK 31907 z265J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C53 : intervalOK 31907 z265J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C54 : intervalOK 31907 z265J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C55 : intervalOK 31907 z265J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C56 : intervalOK 31907 z265J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C57 : intervalOK 31907 z265J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C58 : intervalOK 31907 z265J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C59 : intervalOK 31907 z265J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C60 : intervalOK 31907 z265J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C61 : intervalOK 31907 z265J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C62 : intervalOK 31907 z265J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C63 : intervalOK 31907 z265J 1134000000 1152000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C64 : intervalOK 31907 z265J 1152000000 1170000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C65 : intervalOK 31907 z265J 1170000000 1188000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C66 : intervalOK 31907 z265J 1188000000 1206000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C67 : intervalOK 31907 z265J 1206000000 1224000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C68 : intervalOK 31907 z265J 1224000000 1242000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C69 : intervalOK 31907 z265J 1242000000 1260000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C70 : intervalOK 31907 z265J 1260000000 1278000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C71 : intervalOK 31907 z265J 1278000000 1296000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C72 : intervalOK 31907 z265J 1296000000 1314000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C73 : intervalOK 31907 z265J 1314000000 1332000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C74 : intervalOK 31907 z265J 1332000000 1350000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C75 : intervalOK 31907 z265J 1350000000 1368000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C76 : intervalOK 31907 z265J 1368000000 1386000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C77 : intervalOK 31907 z265J 1386000000 1404000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C78 : intervalOK 31907 z265J 1404000000 1422000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C79 : intervalOK 31907 z265J 1422000000 1440000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C80 : intervalOK 31907 z265J 1440000000 1458000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C81 : intervalOK 31907 z265J 1458000000 1476000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C82 : intervalOK 31907 z265J 1476000000 1494000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C83 : intervalOK 31907 z265J 1494000000 1512000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C84 : intervalOK 31907 z265J 1512000000 1530000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C85 : intervalOK 31907 z265J 1530000000 1548000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C86 : intervalOK 31907 z265J 1548000000 1566000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C87 : intervalOK 31907 z265J 1566000000 1584000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C88 : intervalOK 31907 z265J 1584000000 1602000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C89 : intervalOK 31907 z265J 1602000000 1620000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C90 : intervalOK 31907 z265J 1620000000 1638000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C91 : intervalOK 31907 z265J 1638000000 1656000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C92 : intervalOK 31907 z265J 1656000000 1674000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C93 : intervalOK 31907 z265J 1674000000 1692000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C94 : intervalOK 31907 z265J 1692000000 1710000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C95 : intervalOK 31907 z265J 1710000000 1728000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C96 : intervalOK 31907 z265J 1728000000 1746000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C97 : intervalOK 31907 z265J 1746000000 1764000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C98 : intervalOK 31907 z265J 1764000000 1782000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C99 : intervalOK 31907 z265J 1782000000 1800000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C100 : intervalOK 31907 z265J 1800000000 1818000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C101 : intervalOK 31907 z265J 1818000000 1836000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C102 : intervalOK 31907 z265J 1836000000 1854000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C103 : intervalOK 31907 z265J 1854000000 1872000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C104 : intervalOK 31907 z265J 1872000000 1890000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C105 : intervalOK 31907 z265J 1890000000 1908000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C106 : intervalOK 31907 z265J 1908000000 1926000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C107 : intervalOK 31907 z265J 1926000000 1944000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C108 : intervalOK 31907 z265J 1944000000 1962000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C109 : intervalOK 31907 z265J 1962000000 1980000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C110 : intervalOK 31907 z265J 1980000000 1998000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C111 : intervalOK 31907 z265J 1998000000 2016000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C112 : intervalOK 31907 z265J 2016000000 2034000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C113 : intervalOK 31907 z265J 2034000000 2052000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C114 : intervalOK 31907 z265J 2052000000 2070000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C115 : intervalOK 31907 z265J 2070000000 2088000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C116 : intervalOK 31907 z265J 2088000000 2106000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C117 : intervalOK 31907 z265J 2106000000 2124000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C118 : intervalOK 31907 z265J 2124000000 2142000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C119 : intervalOK 31907 z265J 2142000000 2160000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C120 : intervalOK 31907 z265J 2160000000 2178000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C121 : intervalOK 31907 z265J 2178000000 2196000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C122 : intervalOK 31907 z265J 2196000000 2214000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C123 : intervalOK 31907 z265J 2214000000 2232000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C124 : intervalOK 31907 z265J 2232000000 2250000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C125 : intervalOK 31907 z265J 2250000000 2268000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C126 : intervalOK 31907 z265J 2268000000 2286000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C127 : intervalOK 31907 z265J 2286000000 2304000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C128 : intervalOK 31907 z265J 2304000000 2322000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C129 : intervalOK 31907 z265J 2322000000 2340000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C130 : intervalOK 31907 z265J 2340000000 2358000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C131 : intervalOK 31907 z265J 2358000000 2376000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C132 : intervalOK 31907 z265J 2376000000 2394000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C133 : intervalOK 31907 z265J 2394000000 2412000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C134 : intervalOK 31907 z265J 2412000000 2430000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z265C135 : intervalOK 31907 z265J 2430000000 2441076942 = true := by decide +kernel

theorem z265Part0 : Scan 31907 z265J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z265C0) (Scan.part z265C1)) (Scan.join (Scan.part z265C2) (Scan.part z265C3))) (Scan.join (Scan.join (Scan.part z265C4) (Scan.part z265C5)) (Scan.join (Scan.part z265C6) (Scan.part z265C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z265C8) (Scan.part z265C9)) (Scan.join (Scan.part z265C10) (Scan.part z265C11))) (Scan.join (Scan.join (Scan.part z265C12) (Scan.part z265C13)) (Scan.join (Scan.part z265C14) (Scan.part z265C15)))))
theorem z265Part16 : Scan 31907 z265J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z265C16) (Scan.part z265C17)) (Scan.join (Scan.part z265C18) (Scan.part z265C19))) (Scan.join (Scan.join (Scan.part z265C20) (Scan.part z265C21)) (Scan.join (Scan.part z265C22) (Scan.part z265C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z265C24) (Scan.part z265C25)) (Scan.join (Scan.part z265C26) (Scan.part z265C27))) (Scan.join (Scan.join (Scan.part z265C28) (Scan.part z265C29)) (Scan.join (Scan.part z265C30) (Scan.part z265C31)))))
theorem z265Part32 : Scan 31907 z265J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z265C32) (Scan.part z265C33)) (Scan.join (Scan.part z265C34) (Scan.part z265C35))) (Scan.join (Scan.join (Scan.part z265C36) (Scan.part z265C37)) (Scan.join (Scan.part z265C38) (Scan.part z265C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z265C40) (Scan.part z265C41)) (Scan.join (Scan.part z265C42) (Scan.part z265C43))) (Scan.join (Scan.join (Scan.part z265C44) (Scan.part z265C45)) (Scan.join (Scan.part z265C46) (Scan.part z265C47)))))
theorem z265Part48 : Scan 31907 z265J 864000000 1152000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z265C48) (Scan.part z265C49)) (Scan.join (Scan.part z265C50) (Scan.part z265C51))) (Scan.join (Scan.join (Scan.part z265C52) (Scan.part z265C53)) (Scan.join (Scan.part z265C54) (Scan.part z265C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z265C56) (Scan.part z265C57)) (Scan.join (Scan.part z265C58) (Scan.part z265C59))) (Scan.join (Scan.join (Scan.part z265C60) (Scan.part z265C61)) (Scan.join (Scan.part z265C62) (Scan.part z265C63)))))
theorem z265Part64 : Scan 31907 z265J 1152000000 1440000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z265C64) (Scan.part z265C65)) (Scan.join (Scan.part z265C66) (Scan.part z265C67))) (Scan.join (Scan.join (Scan.part z265C68) (Scan.part z265C69)) (Scan.join (Scan.part z265C70) (Scan.part z265C71)))) (Scan.join (Scan.join (Scan.join (Scan.part z265C72) (Scan.part z265C73)) (Scan.join (Scan.part z265C74) (Scan.part z265C75))) (Scan.join (Scan.join (Scan.part z265C76) (Scan.part z265C77)) (Scan.join (Scan.part z265C78) (Scan.part z265C79)))))
theorem z265Part80 : Scan 31907 z265J 1440000000 1728000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z265C80) (Scan.part z265C81)) (Scan.join (Scan.part z265C82) (Scan.part z265C83))) (Scan.join (Scan.join (Scan.part z265C84) (Scan.part z265C85)) (Scan.join (Scan.part z265C86) (Scan.part z265C87)))) (Scan.join (Scan.join (Scan.join (Scan.part z265C88) (Scan.part z265C89)) (Scan.join (Scan.part z265C90) (Scan.part z265C91))) (Scan.join (Scan.join (Scan.part z265C92) (Scan.part z265C93)) (Scan.join (Scan.part z265C94) (Scan.part z265C95)))))
theorem z265Part96 : Scan 31907 z265J 1728000000 2016000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z265C96) (Scan.part z265C97)) (Scan.join (Scan.part z265C98) (Scan.part z265C99))) (Scan.join (Scan.join (Scan.part z265C100) (Scan.part z265C101)) (Scan.join (Scan.part z265C102) (Scan.part z265C103)))) (Scan.join (Scan.join (Scan.join (Scan.part z265C104) (Scan.part z265C105)) (Scan.join (Scan.part z265C106) (Scan.part z265C107))) (Scan.join (Scan.join (Scan.part z265C108) (Scan.part z265C109)) (Scan.join (Scan.part z265C110) (Scan.part z265C111)))))
theorem z265Part112 : Scan 31907 z265J 2016000000 2304000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z265C112) (Scan.part z265C113)) (Scan.join (Scan.part z265C114) (Scan.part z265C115))) (Scan.join (Scan.join (Scan.part z265C116) (Scan.part z265C117)) (Scan.join (Scan.part z265C118) (Scan.part z265C119)))) (Scan.join (Scan.join (Scan.join (Scan.part z265C120) (Scan.part z265C121)) (Scan.join (Scan.part z265C122) (Scan.part z265C123))) (Scan.join (Scan.join (Scan.part z265C124) (Scan.part z265C125)) (Scan.join (Scan.part z265C126) (Scan.part z265C127)))))
theorem z265Part128 : Scan 31907 z265J 2304000000 2441076942 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z265C128) (Scan.part z265C129)) (Scan.join (Scan.part z265C130) (Scan.part z265C131))) (Scan.join (Scan.join (Scan.part z265C132) (Scan.part z265C133)) (Scan.join (Scan.part z265C134) (Scan.part z265C135))))
theorem z265Passed : Scan 31907 z265J 0 2441076942 :=
  (Scan.join (Scan.join (Scan.join z265Part0 z265Part16) (Scan.join z265Part32 z265Part48)) (Scan.join (Scan.join z265Part64 z265Part80) (Scan.join z265Part96 (Scan.join z265Part112 z265Part128))))

theorem z266Tail : beyond ⟨0,3,true⟩ ⟨229,234,21,8192,0,260⟩ = true := by decide +kernel

theorem z267Tail : beyond ⟨0,3,true⟩ ⟨234,260,0,8192,0,260⟩ = true := by decide +kernel

end
end OrderTriple.Witness
