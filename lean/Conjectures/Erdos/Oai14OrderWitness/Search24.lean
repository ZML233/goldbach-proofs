import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Inv0
import Conjectures.Erdos.Oai14OrderWitness.Inv1
import Conjectures.Erdos.Oai14OrderWitness.Inv3
/-
SPDX-License-Identifier: Apache-2.0

Checked intervals for tags 3 and 0, marked sum.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def z152TagCode := markedList 1 230 234 0 16 library1 [0x39a7039a7036f6036f6036d0036d0036e9036e9036f9036f903f2303f23007a4007a4007a4007a40119b0119b0119b0119b014330143301432014320466b0466b0466b0466b022910229100875008750097a0097a007eb007eb00b2100b2100ee500ee500aee00aee017ee017ee00000000000000000000003370033700337003370000000000000000000004095029cd04095029cd,0x3ddc03ddc03d9e03d9e03dc403dc403d2e03d2e03e3203e32040000400000b4b00b4b00b4b00b4b0119b0119b0119b0119b01bcb01bcb01bcb01bcb0466b0466b0466b0466b02b1902b19010bb010bb01256012560108901089014a5014a5016d5016d50144f0144f0222202222000000000000000000000087b0087b0087b0087b00000000000000000000058b804095058b804095,0x34460344601d9f01d9f01f5801f5801dfa01dfa021c5021c50220502205022cf022cf02d2402d240013000130001300013000e1000e1000e0f00e0f007e5007e5007e4007e4058b8058b8058b8058b80089a0089a00958009580003b0003b0009800098001fa001fa0038b0038b00629006290003b0003b00435004350081c0081c00000000000000000000000000000000000000000000000000000000000001993000000199200000,0x38e2038e202bc402bc402ce602ce602c4902c4902f3e02f3e02d8502d850301903019038cf038cf00549005490054900549013f9013f9013f8013f80106b0106b0106a0106a058b8058b8058b8058b800e2400e2400a2f00a2f001e8001e800251002510032d0032d00562005620068e0068e0039b0039b00700007000081c0081c000000000000000000000000000000000000000000000000000000000000034ab01993034aa01992]
set_option maxRecDepth 32000 in
def z152Tag : Cache z152TagCode := fromSum (Eq.refl (1+z152TagCode))

def z152M : Nat := 0xa2800002000000009d6000020000000092200002000000008e8000020000000088304f020002000080b04be2000200007c204902000200007760453200020000000042b00002000000003eb00002000000003cd00002000000003a9000020000000037800002000000003500000200000000334000020000000030300002000000002e800002000000002c40000200000000298000020000000028e0000200000000277000020000000024b0000200000000239000020000000021d000020000000020f00002000000001e300002000000001df00002000000001c300002000000001a600002000000001a80000200000000189000020000000017f000020000000016700002000000001600000200000000140000020000000013d00002000000001360000200000000115000020000000011a000020000000010a00002000000000fa00002000000000f100002000000000e800002000000000dd00002000000000ce00002000000000c300002000000000c500002000000000ac00002000000000bc00002000000000a400002000000000a9000020000000009500002000000000920000200000000084000020000000008c000020000000007e00002000000000780000200000000079000020000000006e00002000000000690000200000000062000020000000006400002000000000610000200000000057000020000000004d0000200000000054000020000000004c00002000000000480000200000000046000020000000004f0000200000000038000020000000003c000020000000003a000020000000003a0000200000000032000020000000003600002000000000320000200000000030000020000000002b000020000000002a000020000000002900002000000000260000200000000028000020000000001d0000200000000027000020000000001c000020000000001f000020000000001c000020000000002200002000000000180000200000000014000020000000001a000020000000001600002000000000190000200000000014000020000000001500002000000000120000200000000013000020000000001100002000000000130000200000000010000020000000000f000020000000000c00002000000000130000200000000009000020000000000c000020000000000d000020000000000c000020000000000a000020000000000a000020000000000c00002000000000080000200000000009000020000000000800002000000000080000200000000009000020000000000600002000000000060000200000000009000020000000000700002000000000060000200000000008000020000000000700002000000000030000200000000007000020000000000400002000000000020000200000000005000020000000000600002000000000030000200000000003000020000000000500002000000000020000200000000004000020000000000400002000000000030000200000000001000020000000000500002000000000030000200000000003000020000000000400002000000000010000200000000001000020000000000300002000000000010000200000000002000020000000000200002000000000040000200000000000000020000000000100002000000000010000200000000001000020000000000200002000000000010000200000000002000020000000000000002000000000030000200000000000000020000000000200002000000000010000200000000000000020000000000000002000000000010000200000000000000020000000000100002000000000020000200000000002000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000020000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000010000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000001000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000100002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000
def z152R : Nat := 0x70001c60072801cc0073001cadb72379c6e0
def z152TCode := makeCrate false 25523 16 2 z152Tag.val
set_option maxRecDepth 32000 in
def z152T : Cache z152TCode := fromSum (Eq.refl (1+z152TCode))

def z152UCode := makeCrate true 25523 15 7 (fetch false z152M shelves3)
set_option maxRecDepth 32000 in
def z152U : Cache z152UCode := fromSum (Eq.refl (1+z152UCode))

def z152VCode := makeCrate true 25523 15 5 (fetch true z152M shelves0)
set_option maxRecDepth 32000 in
def z152V : Cache z152VCode := fromSum (Eq.refl (1+z152VCode))

def z152B : Bundle := ⟨25523,2,7,5,z152T.val,z152U.val,z152V.val⟩

def z152J := schedule true z152B
set_option maxRecDepth 32000 in
theorem z152P : patrol ⟨3,0,true⟩ ⟨230,234,0,16,0,260⟩ z152M z152R z152B 2058736226 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C0 : intervalOK 25523 z152J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C1 : intervalOK 25523 z152J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C2 : intervalOK 25523 z152J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C3 : intervalOK 25523 z152J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C4 : intervalOK 25523 z152J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C5 : intervalOK 25523 z152J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C6 : intervalOK 25523 z152J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C7 : intervalOK 25523 z152J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C8 : intervalOK 25523 z152J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C9 : intervalOK 25523 z152J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C10 : intervalOK 25523 z152J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C11 : intervalOK 25523 z152J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C12 : intervalOK 25523 z152J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C13 : intervalOK 25523 z152J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C14 : intervalOK 25523 z152J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C15 : intervalOK 25523 z152J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C16 : intervalOK 25523 z152J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C17 : intervalOK 25523 z152J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C18 : intervalOK 25523 z152J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C19 : intervalOK 25523 z152J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C20 : intervalOK 25523 z152J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C21 : intervalOK 25523 z152J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C22 : intervalOK 25523 z152J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C23 : intervalOK 25523 z152J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C24 : intervalOK 25523 z152J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C25 : intervalOK 25523 z152J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C26 : intervalOK 25523 z152J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C27 : intervalOK 25523 z152J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C28 : intervalOK 25523 z152J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C29 : intervalOK 25523 z152J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C30 : intervalOK 25523 z152J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C31 : intervalOK 25523 z152J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C32 : intervalOK 25523 z152J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C33 : intervalOK 25523 z152J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C34 : intervalOK 25523 z152J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C35 : intervalOK 25523 z152J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C36 : intervalOK 25523 z152J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C37 : intervalOK 25523 z152J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C38 : intervalOK 25523 z152J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C39 : intervalOK 25523 z152J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C40 : intervalOK 25523 z152J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C41 : intervalOK 25523 z152J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C42 : intervalOK 25523 z152J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C43 : intervalOK 25523 z152J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C44 : intervalOK 25523 z152J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C45 : intervalOK 25523 z152J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C46 : intervalOK 25523 z152J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C47 : intervalOK 25523 z152J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C48 : intervalOK 25523 z152J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C49 : intervalOK 25523 z152J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C50 : intervalOK 25523 z152J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C51 : intervalOK 25523 z152J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C52 : intervalOK 25523 z152J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C53 : intervalOK 25523 z152J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C54 : intervalOK 25523 z152J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C55 : intervalOK 25523 z152J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C56 : intervalOK 25523 z152J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C57 : intervalOK 25523 z152J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C58 : intervalOK 25523 z152J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C59 : intervalOK 25523 z152J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C60 : intervalOK 25523 z152J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C61 : intervalOK 25523 z152J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C62 : intervalOK 25523 z152J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C63 : intervalOK 25523 z152J 1134000000 1152000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C64 : intervalOK 25523 z152J 1152000000 1170000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C65 : intervalOK 25523 z152J 1170000000 1188000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C66 : intervalOK 25523 z152J 1188000000 1206000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C67 : intervalOK 25523 z152J 1206000000 1224000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C68 : intervalOK 25523 z152J 1224000000 1242000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C69 : intervalOK 25523 z152J 1242000000 1260000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C70 : intervalOK 25523 z152J 1260000000 1278000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C71 : intervalOK 25523 z152J 1278000000 1296000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C72 : intervalOK 25523 z152J 1296000000 1314000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C73 : intervalOK 25523 z152J 1314000000 1332000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C74 : intervalOK 25523 z152J 1332000000 1350000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C75 : intervalOK 25523 z152J 1350000000 1368000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C76 : intervalOK 25523 z152J 1368000000 1386000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C77 : intervalOK 25523 z152J 1386000000 1404000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C78 : intervalOK 25523 z152J 1404000000 1422000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C79 : intervalOK 25523 z152J 1422000000 1440000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C80 : intervalOK 25523 z152J 1440000000 1458000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C81 : intervalOK 25523 z152J 1458000000 1476000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C82 : intervalOK 25523 z152J 1476000000 1494000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C83 : intervalOK 25523 z152J 1494000000 1512000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C84 : intervalOK 25523 z152J 1512000000 1530000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C85 : intervalOK 25523 z152J 1530000000 1548000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C86 : intervalOK 25523 z152J 1548000000 1566000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C87 : intervalOK 25523 z152J 1566000000 1584000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C88 : intervalOK 25523 z152J 1584000000 1602000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C89 : intervalOK 25523 z152J 1602000000 1620000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C90 : intervalOK 25523 z152J 1620000000 1638000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C91 : intervalOK 25523 z152J 1638000000 1656000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C92 : intervalOK 25523 z152J 1656000000 1674000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C93 : intervalOK 25523 z152J 1674000000 1692000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C94 : intervalOK 25523 z152J 1692000000 1710000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C95 : intervalOK 25523 z152J 1710000000 1728000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C96 : intervalOK 25523 z152J 1728000000 1746000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C97 : intervalOK 25523 z152J 1746000000 1764000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C98 : intervalOK 25523 z152J 1764000000 1782000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C99 : intervalOK 25523 z152J 1782000000 1800000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C100 : intervalOK 25523 z152J 1800000000 1818000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C101 : intervalOK 25523 z152J 1818000000 1836000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C102 : intervalOK 25523 z152J 1836000000 1854000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C103 : intervalOK 25523 z152J 1854000000 1872000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C104 : intervalOK 25523 z152J 1872000000 1890000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C105 : intervalOK 25523 z152J 1890000000 1908000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C106 : intervalOK 25523 z152J 1908000000 1926000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C107 : intervalOK 25523 z152J 1926000000 1944000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C108 : intervalOK 25523 z152J 1944000000 1962000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C109 : intervalOK 25523 z152J 1962000000 1980000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C110 : intervalOK 25523 z152J 1980000000 1998000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C111 : intervalOK 25523 z152J 1998000000 2016000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C112 : intervalOK 25523 z152J 2016000000 2034000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C113 : intervalOK 25523 z152J 2034000000 2052000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z152C114 : intervalOK 25523 z152J 2052000000 2058736226 = true := by decide +kernel

theorem z152Part0 : Scan 25523 z152J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z152C0) (Scan.part z152C1)) (Scan.join (Scan.part z152C2) (Scan.part z152C3))) (Scan.join (Scan.join (Scan.part z152C4) (Scan.part z152C5)) (Scan.join (Scan.part z152C6) (Scan.part z152C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z152C8) (Scan.part z152C9)) (Scan.join (Scan.part z152C10) (Scan.part z152C11))) (Scan.join (Scan.join (Scan.part z152C12) (Scan.part z152C13)) (Scan.join (Scan.part z152C14) (Scan.part z152C15)))))
theorem z152Part16 : Scan 25523 z152J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z152C16) (Scan.part z152C17)) (Scan.join (Scan.part z152C18) (Scan.part z152C19))) (Scan.join (Scan.join (Scan.part z152C20) (Scan.part z152C21)) (Scan.join (Scan.part z152C22) (Scan.part z152C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z152C24) (Scan.part z152C25)) (Scan.join (Scan.part z152C26) (Scan.part z152C27))) (Scan.join (Scan.join (Scan.part z152C28) (Scan.part z152C29)) (Scan.join (Scan.part z152C30) (Scan.part z152C31)))))
theorem z152Part32 : Scan 25523 z152J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z152C32) (Scan.part z152C33)) (Scan.join (Scan.part z152C34) (Scan.part z152C35))) (Scan.join (Scan.join (Scan.part z152C36) (Scan.part z152C37)) (Scan.join (Scan.part z152C38) (Scan.part z152C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z152C40) (Scan.part z152C41)) (Scan.join (Scan.part z152C42) (Scan.part z152C43))) (Scan.join (Scan.join (Scan.part z152C44) (Scan.part z152C45)) (Scan.join (Scan.part z152C46) (Scan.part z152C47)))))
theorem z152Part48 : Scan 25523 z152J 864000000 1152000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z152C48) (Scan.part z152C49)) (Scan.join (Scan.part z152C50) (Scan.part z152C51))) (Scan.join (Scan.join (Scan.part z152C52) (Scan.part z152C53)) (Scan.join (Scan.part z152C54) (Scan.part z152C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z152C56) (Scan.part z152C57)) (Scan.join (Scan.part z152C58) (Scan.part z152C59))) (Scan.join (Scan.join (Scan.part z152C60) (Scan.part z152C61)) (Scan.join (Scan.part z152C62) (Scan.part z152C63)))))
theorem z152Part64 : Scan 25523 z152J 1152000000 1440000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z152C64) (Scan.part z152C65)) (Scan.join (Scan.part z152C66) (Scan.part z152C67))) (Scan.join (Scan.join (Scan.part z152C68) (Scan.part z152C69)) (Scan.join (Scan.part z152C70) (Scan.part z152C71)))) (Scan.join (Scan.join (Scan.join (Scan.part z152C72) (Scan.part z152C73)) (Scan.join (Scan.part z152C74) (Scan.part z152C75))) (Scan.join (Scan.join (Scan.part z152C76) (Scan.part z152C77)) (Scan.join (Scan.part z152C78) (Scan.part z152C79)))))
theorem z152Part80 : Scan 25523 z152J 1440000000 1728000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z152C80) (Scan.part z152C81)) (Scan.join (Scan.part z152C82) (Scan.part z152C83))) (Scan.join (Scan.join (Scan.part z152C84) (Scan.part z152C85)) (Scan.join (Scan.part z152C86) (Scan.part z152C87)))) (Scan.join (Scan.join (Scan.join (Scan.part z152C88) (Scan.part z152C89)) (Scan.join (Scan.part z152C90) (Scan.part z152C91))) (Scan.join (Scan.join (Scan.part z152C92) (Scan.part z152C93)) (Scan.join (Scan.part z152C94) (Scan.part z152C95)))))
theorem z152Part96 : Scan 25523 z152J 1728000000 2016000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z152C96) (Scan.part z152C97)) (Scan.join (Scan.part z152C98) (Scan.part z152C99))) (Scan.join (Scan.join (Scan.part z152C100) (Scan.part z152C101)) (Scan.join (Scan.part z152C102) (Scan.part z152C103)))) (Scan.join (Scan.join (Scan.join (Scan.part z152C104) (Scan.part z152C105)) (Scan.join (Scan.part z152C106) (Scan.part z152C107))) (Scan.join (Scan.join (Scan.part z152C108) (Scan.part z152C109)) (Scan.join (Scan.part z152C110) (Scan.part z152C111)))))
theorem z152Part112 : Scan 25523 z152J 2016000000 2058736226 :=
  (Scan.join (Scan.part z152C112) (Scan.join (Scan.part z152C113) (Scan.part z152C114)))
theorem z152Passed : Scan 25523 z152J 0 2058736226 :=
  (Scan.join (Scan.join (Scan.join z152Part0 z152Part16) (Scan.join z152Part32 z152Part48)) (Scan.join (Scan.join z152Part64 z152Part80) (Scan.join z152Part96 z152Part112)))

theorem z153Tail : beyond ⟨3,0,true⟩ ⟨230,234,16,8192,0,260⟩ = true := by decide +kernel

theorem z154Tail : beyond ⟨3,0,true⟩ ⟨234,260,0,8192,0,260⟩ = true := by decide +kernel

end
end OrderTriple.Witness
