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

def z195TagCode := markedList 1 231 234 0 50 library1 [0x3ddc03ddc03d9e03d9e03dc403dc403d2e03d2e03e3203e32040000400000b4b00b4b00b4b00b4b0119b0119b0119b0119b01bf201bcb01bf201bcb0466b0466b0466b0466b02b1902b19010bb010bb01256012560108901089014a5014a5016d5016d50144f0144f0222202222000000000000000000000087b0087b0087b0087b007e500000007e400000058b804095058b804095,0x34460344601d9f01d9f01f5801f5801dfa01dfa021c5021c50220502205022cf022cf02d2402d240013000130001300013000e1000e1000e0f00e0f0106b007e50106a007e4058b8058b8058b8058b80089a0089a00958009580003b0003b0009800098001fa001fa0038b0038b00629006290003b0003b00435004350081c0081c00000000000000000000000000000000000000000000000000000000000001993000000199200000,0x38e2038e202bc402bc402ce602ce602c4902c4902f3e02f3e02d8502d850301903019038cf038cf00549005490054900549013f9013f9013f8013f8019730106b019720106a058b8058b8058b8058b800e2400e2400a2f00a2f001e8001e800251002510032d0032d00562005620068e0068e0039b0039b00700007000081c0081c000000000000000000000000000000000000000000000000000000000000034ab01993034aa01992]
set_option maxRecDepth 32000 in
def z195Tag : Cache z195TagCode := fromSum (Eq.refl (1+z195TagCode))

def z195M : Nat := 0x1700000001d00000160000000340000019001a90050000a01ce021e007700160223020700b30035063d02500c3b004205d202360c30006105c3028e0c24006f056902d00c19008e000002dd000000ad000002f8000000bc00000398000000db000003c3000000fa000003e000000119000003dc0000012c000003f4000001480000041700000167000004240000018600000422000001a600000427000001c50000041c000001e40000043700000203000004250000022300000412000002420000040c00000261000003f400000280000003dd000002a0000003b8000002bf0000039b000002de0000038f000002fd000003630000031c000003430000033c0000032a0000035b000003000000037a000002e300000399000002c2000003b900000297000003d80000028d000003f700000277000004160000024b0000043500000239000004550000021d000004740000020f00000493000001e3000004b2000001df000004d2000001c3000004f1000001a600000510000001a80000052f000001890000054f0000017f0000056e000001670000058d00000160000005ac00000140000005cb0000013d000005eb000001360000060a00000115000006290000011a000006480000010a00000668000000fa00000687000000f1000006a6000000e8000006c5000000dd000006e5000000ce00000704000000c300000723000000c500000742000000ac00000761000000bc00000781000000a4000007a0000000a9000007bf00000095000007de00000092000007fe000000840000081d0000008c0000083c0000007e0000085b000000780000087b000000790000089a0000006e000008b900000069000008d800000062000008f70000006400000917000000610000093600000057000009550000004d0000097400000054000009940000004c000009b300000048000009d200000046000009f10000004f00000a100000003800000a300000003c00000a4f0000003a00000a6e0000003a00000a8d0000003200000aad0000003600000acc0000003200000aeb0000003000000b0a0000002b00000b2a0000002a00000b490000002900000b680000002600000b870000002800000ba60000001d00000bc60000002700000be50000001c00000c040000001f00000c230000001c00000c430000002200000c620000001800000c810000001400000ca00000001a00000cc00000001600000cdf0000001900000cfe0000001400000d1d0000001500000d3c0000001200000d5c0000001300000d7b0000001100000d9a0000001300000db90000001000000dd90000000f00000df80000000c00000e170000001300000e360000000900000e560000000c00000e750000000d00000e940000000c00000eb30000000a00000ed20000000a00000ef20000000c00000f110000000800000f300000000900000f4f0000000800000f6f0000000800000f8e0000000900000fad0000000600000fcc0000000600000fec000000090000100b000000070000102a00000006000010490000000800001068000000070000108800000003000010a700000007000010c600000004000010e50000000200001105000000050000112400000006000011430000000300001162000000030000118100000005000011a100000002000011c000000004000011df00000004000011fe000000030000121e000000010000123d000000050000125c000000030000127b000000030000129b00000004000012ba00000001000012d900000001000012f80000000300001317000000010000133700000002000013560000000200001375000000040000139400000000000013b400000001000013d300000001000013f2000000010000141100000002000014310000000100001450000000020000146f000000000000148e00000003000014ad00000000000014cd00000002000014ec000000010000150b000000000000152a000000000000154a0000000100001569000000000000158800000001000015a700000002000015c700000002000015e60000000000001605000000000000162400000000000016430000000000001663000000010000168200000000000016a100000000000016c000000000000016e000000001000016ff000000000000171e000000020000173d000000000000175d000000000000177c000000000000179b00000000000017ba00000000000017d900000001000017f90000000100001818000000000000183700000000000018560000000000001876000000000000189500000000000018b400000001000018d300000000000018f2000000000000191200000000000019310000000000001950000000000000196f000000010000198f00000000000019ae00000000000019cd00000000000019ec0000000000001a0c0000000000001a2b0000000100001a4a0000000000001a690000000000001a880000000000001aa80000000000001ac70000000000001ae60000000000001b050000000000001b250000000000001b440000000000001b630000000000001b820000000000001ba20000000000001bc10000000000001be00000000000001bff0000000000001c1e0000000000001c3e0000000000001c5d0000000000001c7c0000000100001c9b
def z195R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f4793c9e2f1783c1dcee76bb5dceb76ba9d8e775b91d2e073801ca0071001bc00
def z195TCode := makeCrate true 59123 16 1 z195Tag.val
set_option maxRecDepth 32000 in
def z195T : Cache z195TCode := fromSum (Eq.refl (1+z195TCode))

def z195UCode := makeCrate true 59123 16 7 (fetch false z195M shelves0)
set_option maxRecDepth 32000 in
def z195U : Cache z195UCode := fromSum (Eq.refl (1+z195UCode))

def z195VCode := makeCrate false 59123 13 3 (fetch true z195M shelves3)
set_option maxRecDepth 32000 in
def z195V : Cache z195VCode := fromSum (Eq.refl (1+z195VCode))

def z195B : Bundle := ⟨59123,1,7,3,z195T.val,z195U.val,z195V.val⟩

def z195J := schedule false z195B
set_option maxRecDepth 32000 in
theorem z195P : patrol ⟨0,3,false⟩ ⟨231,234,0,50,0,260⟩ z195M z195R z195B 1193870739 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C0 : intervalOK 59123 z195J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C1 : intervalOK 59123 z195J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C2 : intervalOK 59123 z195J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C3 : intervalOK 59123 z195J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C4 : intervalOK 59123 z195J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C5 : intervalOK 59123 z195J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C6 : intervalOK 59123 z195J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C7 : intervalOK 59123 z195J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C8 : intervalOK 59123 z195J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C9 : intervalOK 59123 z195J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C10 : intervalOK 59123 z195J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C11 : intervalOK 59123 z195J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C12 : intervalOK 59123 z195J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C13 : intervalOK 59123 z195J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C14 : intervalOK 59123 z195J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C15 : intervalOK 59123 z195J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C16 : intervalOK 59123 z195J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C17 : intervalOK 59123 z195J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C18 : intervalOK 59123 z195J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C19 : intervalOK 59123 z195J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C20 : intervalOK 59123 z195J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C21 : intervalOK 59123 z195J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C22 : intervalOK 59123 z195J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C23 : intervalOK 59123 z195J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C24 : intervalOK 59123 z195J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C25 : intervalOK 59123 z195J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C26 : intervalOK 59123 z195J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C27 : intervalOK 59123 z195J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C28 : intervalOK 59123 z195J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C29 : intervalOK 59123 z195J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C30 : intervalOK 59123 z195J 540000000 558000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C31 : intervalOK 59123 z195J 558000000 576000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C32 : intervalOK 59123 z195J 576000000 594000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C33 : intervalOK 59123 z195J 594000000 612000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C34 : intervalOK 59123 z195J 612000000 630000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C35 : intervalOK 59123 z195J 630000000 648000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C36 : intervalOK 59123 z195J 648000000 666000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C37 : intervalOK 59123 z195J 666000000 684000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C38 : intervalOK 59123 z195J 684000000 702000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C39 : intervalOK 59123 z195J 702000000 720000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C40 : intervalOK 59123 z195J 720000000 738000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C41 : intervalOK 59123 z195J 738000000 756000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C42 : intervalOK 59123 z195J 756000000 774000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C43 : intervalOK 59123 z195J 774000000 792000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C44 : intervalOK 59123 z195J 792000000 810000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C45 : intervalOK 59123 z195J 810000000 828000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C46 : intervalOK 59123 z195J 828000000 846000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C47 : intervalOK 59123 z195J 846000000 864000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C48 : intervalOK 59123 z195J 864000000 882000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C49 : intervalOK 59123 z195J 882000000 900000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C50 : intervalOK 59123 z195J 900000000 918000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C51 : intervalOK 59123 z195J 918000000 936000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C52 : intervalOK 59123 z195J 936000000 954000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C53 : intervalOK 59123 z195J 954000000 972000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C54 : intervalOK 59123 z195J 972000000 990000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C55 : intervalOK 59123 z195J 990000000 1008000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C56 : intervalOK 59123 z195J 1008000000 1026000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C57 : intervalOK 59123 z195J 1026000000 1044000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C58 : intervalOK 59123 z195J 1044000000 1062000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C59 : intervalOK 59123 z195J 1062000000 1080000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C60 : intervalOK 59123 z195J 1080000000 1098000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C61 : intervalOK 59123 z195J 1098000000 1116000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C62 : intervalOK 59123 z195J 1116000000 1134000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C63 : intervalOK 59123 z195J 1134000000 1152000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C64 : intervalOK 59123 z195J 1152000000 1170000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C65 : intervalOK 59123 z195J 1170000000 1188000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z195C66 : intervalOK 59123 z195J 1188000000 1193870739 = true := by decide +kernel

theorem z195Part0 : Scan 59123 z195J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z195C0) (Scan.part z195C1)) (Scan.join (Scan.part z195C2) (Scan.part z195C3))) (Scan.join (Scan.join (Scan.part z195C4) (Scan.part z195C5)) (Scan.join (Scan.part z195C6) (Scan.part z195C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z195C8) (Scan.part z195C9)) (Scan.join (Scan.part z195C10) (Scan.part z195C11))) (Scan.join (Scan.join (Scan.part z195C12) (Scan.part z195C13)) (Scan.join (Scan.part z195C14) (Scan.part z195C15)))))
theorem z195Part16 : Scan 59123 z195J 288000000 576000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z195C16) (Scan.part z195C17)) (Scan.join (Scan.part z195C18) (Scan.part z195C19))) (Scan.join (Scan.join (Scan.part z195C20) (Scan.part z195C21)) (Scan.join (Scan.part z195C22) (Scan.part z195C23)))) (Scan.join (Scan.join (Scan.join (Scan.part z195C24) (Scan.part z195C25)) (Scan.join (Scan.part z195C26) (Scan.part z195C27))) (Scan.join (Scan.join (Scan.part z195C28) (Scan.part z195C29)) (Scan.join (Scan.part z195C30) (Scan.part z195C31)))))
theorem z195Part32 : Scan 59123 z195J 576000000 864000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z195C32) (Scan.part z195C33)) (Scan.join (Scan.part z195C34) (Scan.part z195C35))) (Scan.join (Scan.join (Scan.part z195C36) (Scan.part z195C37)) (Scan.join (Scan.part z195C38) (Scan.part z195C39)))) (Scan.join (Scan.join (Scan.join (Scan.part z195C40) (Scan.part z195C41)) (Scan.join (Scan.part z195C42) (Scan.part z195C43))) (Scan.join (Scan.join (Scan.part z195C44) (Scan.part z195C45)) (Scan.join (Scan.part z195C46) (Scan.part z195C47)))))
theorem z195Part48 : Scan 59123 z195J 864000000 1152000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z195C48) (Scan.part z195C49)) (Scan.join (Scan.part z195C50) (Scan.part z195C51))) (Scan.join (Scan.join (Scan.part z195C52) (Scan.part z195C53)) (Scan.join (Scan.part z195C54) (Scan.part z195C55)))) (Scan.join (Scan.join (Scan.join (Scan.part z195C56) (Scan.part z195C57)) (Scan.join (Scan.part z195C58) (Scan.part z195C59))) (Scan.join (Scan.join (Scan.part z195C60) (Scan.part z195C61)) (Scan.join (Scan.part z195C62) (Scan.part z195C63)))))
theorem z195Part64 : Scan 59123 z195J 1152000000 1193870739 :=
  (Scan.join (Scan.part z195C64) (Scan.join (Scan.part z195C65) (Scan.part z195C66)))
theorem z195Passed : Scan 59123 z195J 0 1193870739 :=
  (Scan.join (Scan.join z195Part0 z195Part16) (Scan.join z195Part32 (Scan.join z195Part48 z195Part64)))

end
end OrderTriple.Witness
