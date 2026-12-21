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

def z222TagCode := markedList 1 246 248 29 50 library1 [0x3c1c03c1c036ea036ea037b3037b30375d0375d0375a0375a037fe037fe0386f0386f039ee039ee0378a0378a0324b0324b035210352103c1f03c1f03e4e03e4e03fc203fc203fc203fc20134101341013400134002c5c02c5c02c5c02c5c04608032e604608032e50b1710b1710b1700b17001ea201ea2008570085700c5e00c5e007d4007d400c7f00c7f010380103801333013330084e0084e00ca300ca301152011520101b0101b000000000000000000000163401634016340163400d8400d8400d8300d83000000000000000000000081b0081b0081b0081b000000000000000000000a2bd0a2bd0a2bd0a2bd,0x3f3a03f3a03d9f03d9f03dc103dc103dc403dc403dc703dc703e7203e7203e5003e5003f2003f2003c2803c2803b8b03b8b03de303de3040000400004000040000400004000040000400001c7401c7401c7301c7302c5c02c5c02c5c02c5c0466b046080466b046080b1710b1710b1700b1700246402464011a7011a70149201492011a5011a50137a0137a018260182601b8401b840123801238012a7012a7018b4018b4016b6016b6000e2000e2000e1000e10212502125021240212401a5e01a5e01a5d01a5d0000000000000000000001560015600156001560013e300000013e3000000df8f0df8f0df900df90]
set_option maxRecDepth 32000 in
def z222Tag : Cache z222TagCode := fromSum (Eq.refl (1+z222TagCode))

def z222M : Nat := (0x2840000001d0000026a0000001e0000024f000000200000000003b80000001e000003900000001f000003690000002100000345000000210000032000000021 <<< 15680)
def z222R : Nat := 0x8140a01007fbfdfcfe7e3f1f6fb7cbe5f4f87cbd9f0f5
def z222TCode := makeCrate true 10139 15 2 z222Tag.val
set_option maxRecDepth 32000 in
def z222T : Cache z222TCode := fromSum (Eq.refl (1+z222TCode))

def z222UCode := makeCrate true 10139 13 1 (fetch false z222M shelves0)
set_option maxRecDepth 32000 in
def z222U : Cache z222UCode := fromSum (Eq.refl (1+z222UCode))

def z222VCode := makeCrate false 10139 11 2 (fetch true z222M shelves3)
set_option maxRecDepth 32000 in
def z222V : Cache z222VCode := fromSum (Eq.refl (1+z222VCode))

def z222B : Bundle := ⟨10139,2,1,2,z222T.val,z222U.val,z222V.val⟩

def z222J := schedule false z222B
set_option maxRecDepth 32000 in
theorem z222P : patrol ⟨0,3,false⟩ ⟨246,248,29,50,0,260⟩ z222M z222R z222B 37575134 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z222C0 : intervalOK 10139 z222J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z222C1 : intervalOK 10139 z222J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z222C2 : intervalOK 10139 z222J 36000000 37575134 = true := by decide +kernel

theorem z222Part0 : Scan 10139 z222J 0 37575134 :=
  (Scan.join (Scan.part z222C0) (Scan.join (Scan.part z222C1) (Scan.part z222C2)))
theorem z222Passed : Scan 10139 z222J 0 37575134 :=
  z222Part0

def z223R : Nat := 0x2050280401feff7f3f9f8fc7dbedf2f97c3e1eef7
set_option maxRecDepth 12000 in
theorem z223None : profileOK ⟨0,3,false⟩ ⟨246,248,50,8192,0,260⟩ 0 z223R = true := by decide +kernel

def z224TagCode := markedList 1 248 249 0 42 library1 [0x2c9502c9501f3a01f3a020d5020d501f5601f5601f9101f91023e6023e6027550275501f5001f5001afa01afa023fa023fa0228f0228f0042100421004210042102e8902e8902e8802e880283d0283d0283c0283c002fe002fe002fe002fe0236f0236f0236e0236e0295e013e30295e013e30df8f0df8f0df900df9001d6c01d6c00174001740075c0075c00208002080047b0047b0020a0020a013a4013a4000000000000000000000000000000000000000003d7603d7603d7603d760399603996039960399600000000000000000000000000000000000000000000000000000000000004070000000407000000]
set_option maxRecDepth 32000 in
def z224Tag : Cache z224TagCode := fromSum (Eq.refl (1+z224TagCode))

def z224M : Nat := (0x2a20000001b00000284000000380000026a000000390000000003e20000001c000003b8000000290000043c000000480000040f0000004f000003e400000050000003b90000005 <<< 15684)
def z224R : Nat := 0x2030180401feff7ebf5f8fc7d3e9f6f97d3d9f0f5
def z224TCode := makeCrate true 10271 16 5 z224Tag.val
set_option maxRecDepth 32000 in
def z224T : Cache z224TCode := fromSum (Eq.refl (1+z224TCode))

def z224UCode := makeCrate true 10271 13 3 (fetch false z224M shelves0)
set_option maxRecDepth 32000 in
def z224U : Cache z224UCode := fromSum (Eq.refl (1+z224UCode))

def z224VCode := makeCrate false 10271 11 1 (fetch true z224M shelves3)
set_option maxRecDepth 32000 in
def z224V : Cache z224VCode := fromSum (Eq.refl (1+z224VCode))

def z224B : Bundle := ⟨10271,5,3,1,z224T.val,z224U.val,z224V.val⟩

def z224J := schedule false z224B
set_option maxRecDepth 32000 in
theorem z224P : patrol ⟨0,3,false⟩ ⟨248,249,0,42,0,260⟩ z224M z224R z224B 165773940 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C0 : intervalOK 10271 z224J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C1 : intervalOK 10271 z224J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C2 : intervalOK 10271 z224J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C3 : intervalOK 10271 z224J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C4 : intervalOK 10271 z224J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C5 : intervalOK 10271 z224J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C6 : intervalOK 10271 z224J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C7 : intervalOK 10271 z224J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C8 : intervalOK 10271 z224J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z224C9 : intervalOK 10271 z224J 162000000 165773940 = true := by decide +kernel

theorem z224Part0 : Scan 10271 z224J 0 165773940 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z224C0) (Scan.part z224C1)) (Scan.join (Scan.part z224C2) (Scan.join (Scan.part z224C3) (Scan.part z224C4)))) (Scan.join (Scan.join (Scan.part z224C5) (Scan.part z224C6)) (Scan.join (Scan.part z224C7) (Scan.join (Scan.part z224C8) (Scan.part z224C9)))))
theorem z224Passed : Scan 10271 z224J 0 165773940 :=
  z224Part0

def z225R : Nat := 0x2030180401feff7ebf5f8fc7d3e9f2f9
set_option maxRecDepth 12000 in
theorem z225None : profileOK ⟨0,3,false⟩ ⟨248,249,42,8192,0,260⟩ 0 z225R = true := by decide +kernel

def z226TagCode := markedList 1 249 250 0 59 library1 [0x35050350502cfb02cfb02d8302d8302e2a02e2a02c7e02c7e0304503045031ca031ca02e1a02e1a028680286802e4002e4002d1a02d1a0079300793007920079203932039320393203932036ef036ef036ef036ef00d5100d5100d5100d5103253032530325303253040200295e040200295e0df8f0df8f0df900df9001e9301e930030d0030d008c3008c300305003050047b0047b0064a0064a017e4017e40000000000000000000000000000000000000000040fc040fc040fc040fc03996039960399603996000000000000000000000000000000000000000000000000000000000000084b504070084b504070]
set_option maxRecDepth 32000 in
def z226Tag : Cache z226TagCode := fromSum (Eq.refl (1+z226TagCode))

def z226M : Nat := (0x2bf00000019000002a200000036000002840000003800000000040e0000001b000003e2000000270000046e000000470000043c0000004d0000040f0000004f000003e40000004f <<< 15744)
def z226R : Nat := 0x80c0601007f3f9fafd7dbedf8fa7dbddf2f6
def z226TCode := makeCrate true 13799 16 4 z226Tag.val
set_option maxRecDepth 32000 in
def z226T : Cache z226TCode := fromSum (Eq.refl (1+z226TCode))

def z226UCode := makeCrate true 13799 13 2 (fetch false z226M shelves0)
set_option maxRecDepth 32000 in
def z226U : Cache z226UCode := fromSum (Eq.refl (1+z226UCode))

def z226VCode := makeCrate false 13799 11 1 (fetch true z226M shelves3)
set_option maxRecDepth 32000 in
def z226V : Cache z226VCode := fromSum (Eq.refl (1+z226VCode))

def z226B : Bundle := ⟨13799,4,2,1,z226T.val,z226U.val,z226V.val⟩

def z226J := schedule false z226B
set_option maxRecDepth 32000 in
theorem z226P : patrol ⟨0,3,false⟩ ⟨249,250,0,59,0,260⟩ z226M z226R z226B 142074504 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z226C0 : intervalOK 13799 z226J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z226C1 : intervalOK 13799 z226J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z226C2 : intervalOK 13799 z226J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z226C3 : intervalOK 13799 z226J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z226C4 : intervalOK 13799 z226J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z226C5 : intervalOK 13799 z226J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z226C6 : intervalOK 13799 z226J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z226C7 : intervalOK 13799 z226J 126000000 142074504 = true := by decide +kernel

theorem z226Part0 : Scan 13799 z226J 0 142074504 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z226C0) (Scan.part z226C1)) (Scan.join (Scan.part z226C2) (Scan.part z226C3))) (Scan.join (Scan.join (Scan.part z226C4) (Scan.part z226C5)) (Scan.join (Scan.part z226C6) (Scan.part z226C7))))
theorem z226Passed : Scan 13799 z226J 0 142074504 :=
  z226Part0

def z227R : Nat := 0x2030180401fcfe7ebf5f8fc
set_option maxRecDepth 12000 in
theorem z227None : profileOK ⟨0,3,false⟩ ⟨249,250,59,8192,0,260⟩ 0 z227R = true := by decide +kernel

def z228TagCode := markedList 1 250 251 0 33 library1 [0x3b2603b260375403754037c6037c6037f2037f20364e0364e039930399303af203af203884038840330703307035ee035ee0350e0350e00b3800b3800b3800b3803dde03dde03ddd03ddd03fb203fb203fb103fb101842018420184201842037e4037e4037e4037e4040200402004020040200df8f0df8f0df900df900228302283007eb007eb00c8200c82008ac008ac008150081500e0100e0101f9a01f9a000000000000000000000000000000000000000004b5704b5704b5704b57040650406504065040650000000000000000000000a3700a3700a3600a36000000000000000000000cd0a084b50cd09084b5]
set_option maxRecDepth 32000 in
def z228Tag : Cache z228TagCode := fromSum (Eq.refl (1+z228TagCode))

def z228M : Nat := (0x2de00000018000002bf00000034000002a20000003600000000043d000000190000040e000000260000049e000000450000046e0000004c0000043c0000004d0000040f0000004d <<< 15808)
def z228R : Nat := 0x203017fbfdfcfe7e3f1fafb7e3e1f4f7
def z228TCode := makeCrate true 11171 16 4 z228Tag.val
set_option maxRecDepth 32000 in
def z228T : Cache z228TCode := fromSum (Eq.refl (1+z228TCode))

def z228UCode := makeCrate true 11171 13 3 (fetch false z228M shelves0)
set_option maxRecDepth 32000 in
def z228U : Cache z228UCode := fromSum (Eq.refl (1+z228UCode))

def z228VCode := makeCrate false 11171 12 1 (fetch true z228M shelves3)
set_option maxRecDepth 32000 in
def z228V : Cache z228VCode := fromSum (Eq.refl (1+z228VCode))

def z228B : Bundle := ⟨11171,4,3,1,z228T.val,z228U.val,z228V.val⟩

def z228J := schedule false z228B
set_option maxRecDepth 32000 in
theorem z228P : patrol ⟨0,3,false⟩ ⟨250,251,0,33,0,260⟩ z228M z228R z228B 157600468 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z228C0 : intervalOK 11171 z228J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z228C1 : intervalOK 11171 z228J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z228C2 : intervalOK 11171 z228J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z228C3 : intervalOK 11171 z228J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z228C4 : intervalOK 11171 z228J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z228C5 : intervalOK 11171 z228J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z228C6 : intervalOK 11171 z228J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z228C7 : intervalOK 11171 z228J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z228C8 : intervalOK 11171 z228J 144000000 157600468 = true := by decide +kernel

theorem z228Part0 : Scan 11171 z228J 0 157600468 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z228C0) (Scan.part z228C1)) (Scan.join (Scan.part z228C2) (Scan.part z228C3))) (Scan.join (Scan.join (Scan.part z228C4) (Scan.part z228C5)) (Scan.join (Scan.part z228C6) (Scan.join (Scan.part z228C7) (Scan.part z228C8)))))
theorem z228Passed : Scan 11171 z228J 0 157600468 :=
  z228Part0

def z229R : Nat := 0x203017fbfdfcfe7e3f1f6fb
set_option maxRecDepth 12000 in
theorem z229None : profileOK ⟨0,3,false⟩ ⟨250,251,33,8192,0,260⟩ 0 z229R = true := by decide +kernel

end
end OrderTriple.Witness
