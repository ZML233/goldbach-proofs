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

def z218TagCode := markedList 1 244 246 0 16 library1 [0x2d9502d9501e3501e350203002030020290202901f7801f7802199021990224202242024710247101e8f01e8f01be001be0020d0020d002a5402a54032240322402d2402d2402d2402d2400260002600025f0025f01c1f01c1f01c1f01c1f00fc900fc900fc900fc90b1710b1710b1700b17001a5601a56000f3000f30067e0067e000bb000bb006b0006b000b5a00b5a00d4200d420028400284009c7009c7007d5007d50069e0069e0000000000000000000000b2f00b2f00b2f00b2f0081c0081c0081c0081c00000000000000000000000000000000000000000000000000000000000003325000000332600000,0x362e0362e02c6a02c6a02da602da602d2c02d2c02d2e02d2e02eaa02eaa02f0402f0402fc402fc402df202df2027fe027fe02bea02bea035850358503a9903a99038ce038ce038cd038cd00a9200a9200a9100a91027f1027f1027f1027f1020d6020d6020d5020d50b1710b1710b1700b17001b5701b57002e8002e80081f0081f001e2001e2008040080400c4000c4000f6500f650034e0034e009c7009c700b3500b35009fc009fc0000000000000000000000dfc00dfc00dfb00dfb0081c0081c0081c0081c00000000000000000000000000000000000000000000000000000000000006954033250695503326]
set_option maxRecDepth 32000 in
def z218Tag : Cache z218TagCode := fromSum (Eq.refl (1+z218TagCode))

def z218M : Nat := (0x24f00000020000002a30000003d0000028502ac0063000202b3036900650021029803450066002e000003b90000004d000003900000005b0000041d0000007a0000049400000099000004620000009c000004490000009e0000041d0000009f000003ee0000009f <<< 15232)
def z218R : Nat := 0x8140a030180401fcfe7ebf5f8fc7d3e9f2f97bbddf2f67c3cdecf07a3bde4ee
def z218TCode := makeCrate true 27743 16 2 z218Tag.val
set_option maxRecDepth 32000 in
def z218T : Cache z218TCode := fromSum (Eq.refl (1+z218TCode))

def z218UCode := makeCrate true 27743 14 3 (fetch false z218M shelves0)
set_option maxRecDepth 32000 in
def z218U : Cache z218UCode := fromSum (Eq.refl (1+z218UCode))

def z218VCode := makeCrate false 27743 12 3 (fetch true z218M shelves3)
set_option maxRecDepth 32000 in
def z218V : Cache z218VCode := fromSum (Eq.refl (1+z218VCode))

def z218B : Bundle := ⟨27743,2,3,3,z218T.val,z218U.val,z218V.val⟩

def z218J := schedule false z218B
set_option maxRecDepth 32000 in
theorem z218P : patrol ⟨0,3,false⟩ ⟨244,246,0,16,0,260⟩ z218M z218R z218B 308557646 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C0 : intervalOK 27743 z218J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C1 : intervalOK 27743 z218J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C2 : intervalOK 27743 z218J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C3 : intervalOK 27743 z218J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C4 : intervalOK 27743 z218J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C5 : intervalOK 27743 z218J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C6 : intervalOK 27743 z218J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C7 : intervalOK 27743 z218J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C8 : intervalOK 27743 z218J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C9 : intervalOK 27743 z218J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C10 : intervalOK 27743 z218J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C11 : intervalOK 27743 z218J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C12 : intervalOK 27743 z218J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C13 : intervalOK 27743 z218J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C14 : intervalOK 27743 z218J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C15 : intervalOK 27743 z218J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C16 : intervalOK 27743 z218J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z218C17 : intervalOK 27743 z218J 306000000 308557646 = true := by decide +kernel

theorem z218Part0 : Scan 27743 z218J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z218C0) (Scan.part z218C1)) (Scan.join (Scan.part z218C2) (Scan.part z218C3))) (Scan.join (Scan.join (Scan.part z218C4) (Scan.part z218C5)) (Scan.join (Scan.part z218C6) (Scan.part z218C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z218C8) (Scan.part z218C9)) (Scan.join (Scan.part z218C10) (Scan.part z218C11))) (Scan.join (Scan.join (Scan.part z218C12) (Scan.part z218C13)) (Scan.join (Scan.part z218C14) (Scan.part z218C15)))))
theorem z218Part16 : Scan 27743 z218J 288000000 308557646 :=
  (Scan.join (Scan.part z218C16) (Scan.part z218C17))
theorem z218Passed : Scan 27743 z218J 0 308557646 :=
  (Scan.join z218Part0 z218Part16)

def z219TagCode := markedList 1 244 246 16 59 library1 [0x2d9502d9501e3501e350203002030020290202901f7801f7802199021990224202242024710247101e8f01e8f01be001be0020d0020d002a5402a54032240322402d2402d2402d2402d2400260002600025f0025f01c1f01c1f01c1f01c1f020d600fc9020d500fc90b1710b1710b1700b17001a5601a56000f3000f30067e0067e000bb000bb006b0006b000b5a00b5a00d4200d420028400284009c7009c7007d5007d50069e0069e0000000000000000000000b2f00b2f00b2f00b2f0081c0081c0081c0081c00000000000000000000000000000000000000000000000000000000000003325033250332603326,0x362e0362e02c6a02c6a02da602da602d2c02d2c02d2e02d2e02eaa02eaa02f0402f0402fc402fc402df202df2027fe027fe02bea02bea035850358503a9903a99038ce038ce038cd038cd00a9200a9200a9100a91027f1027f1027f1027f1032e6020d6032e5020d50b1710b1710b1700b17001b5701b57002e8002e80081f0081f001e2001e2008040080400c4000c4000f6500f650034e0034e009c7009c700b3500b35009fc009fc0000000000000000000000dfc00dfc00dfb00dfb0081c0081c0081c0081c00000000000000000000000000000000000000000000000000000000000006954069540695506955]
set_option maxRecDepth 32000 in
def z219Tag : Cache z219TagCode := fromSum (Eq.refl (1+z219TagCode))

def z219M : Nat := (0x24f00000020000002a30000003d0000028502ac003e00020269036900400021000003450000002e000003b90000004d0000039000000054000003690000005500000345000000570000032200000057 <<< 15424)
def z219R : Nat := 0x2050280c0601007f3f9fafd7e3f1f4fa7cbe5eef77cbd9f0f37b3c9e8f1
def z219TCode := makeCrate true 11447 15 2 z219Tag.val
set_option maxRecDepth 32000 in
def z219T : Cache z219TCode := fromSum (Eq.refl (1+z219TCode))

def z219UCode := makeCrate true 11447 13 3 (fetch false z219M shelves0)
set_option maxRecDepth 32000 in
def z219U : Cache z219UCode := fromSum (Eq.refl (1+z219UCode))

def z219VCode := makeCrate false 11447 12 2 (fetch true z219M shelves3)
set_option maxRecDepth 32000 in
def z219V : Cache z219VCode := fromSum (Eq.refl (1+z219VCode))

def z219B : Bundle := ⟨11447,2,3,2,z219T.val,z219U.val,z219V.val⟩

def z219J := schedule false z219B
set_option maxRecDepth 32000 in
theorem z219P : patrol ⟨0,3,false⟩ ⟨244,246,16,59,0,260⟩ z219M z219R z219B 96269270 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z219C0 : intervalOK 11447 z219J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z219C1 : intervalOK 11447 z219J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z219C2 : intervalOK 11447 z219J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z219C3 : intervalOK 11447 z219J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z219C4 : intervalOK 11447 z219J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z219C5 : intervalOK 11447 z219J 90000000 96269270 = true := by decide +kernel

theorem z219Part0 : Scan 11447 z219J 0 96269270 :=
  (Scan.join (Scan.join (Scan.part z219C0) (Scan.join (Scan.part z219C1) (Scan.part z219C2))) (Scan.join (Scan.part z219C3) (Scan.join (Scan.part z219C4) (Scan.part z219C5))))
theorem z219Passed : Scan 11447 z219J 0 96269270 :=
  z219Part0

def z220R : Nat := 0x2050280c0601007f3f9fafd7e3f1f4fa7cbe5eef77b3d9eaf5
set_option maxRecDepth 12000 in
theorem z220None : profileOK ⟨0,3,false⟩ ⟨244,246,59,8192,0,260⟩ 0 z220R = true := by decide +kernel

def z221TagCode := markedList 1 246 248 0 29 library1 [0x3c1c03c1c036ea036ea037b3037b30375d0375d0375a0375a037fe037fe0386f0386f039ee039ee0378a0378a0324b0324b035210352103c1f03c1f03e4e03e4e03fc203fc203fc203fc20134101341013400134002c5c02c5c02c5c02c5c032e6032e6032e5032e50b1710b1710b1700b17001ea201ea2008570085700c5e00c5e007d4007d400c7f00c7f010380103801333013330084e0084e00ca300ca301152011520101b0101b000000000000000000000163401634016340163400d8400d8400d8300d83000000000000000000000081b0081b0081b0081b000000000000000000000a2bd069540a2bd06955,0x3f3a03f3a03d9f03d9f03dc103dc103dc403dc403dc703dc703e7203e7203e5003e5003f2003f2003c2803c2803b8b03b8b03de303de3040000400004000040000400004000040000400001c7401c7401c7301c7302c5c02c5c02c5c02c5c046080460804608046080b1710b1710b1700b1700246402464011a7011a70149201492011a5011a50137a0137a018260182601b8401b840123801238012a7012a7018b4018b4016b6016b6000e2000e2000e1000e10212502125021240212401a5e01a5e01a5d01a5d0000000000000000000001560015600156001560000000000000000000000df8f0a2bd0df900a2bd]
set_option maxRecDepth 32000 in
def z221Tag : Cache z221TagCode := fromSum (Eq.refl (1+z221TagCode))

def z221M : Nat := (0xa1000000074000009a8000000e400000afc0000018000000a8c0ee0018400780a140e40018c00ac0000103c0000012800000f9000000160000011f4000001dc000013f400000258000013140000026400001250000002680000118800000270000010c40000027 <<< 15362)
def z221R : Nat := 0x8140a01007fbfdfcfe7e3f1f6fb7cbe5f4f87d3d5f0f27b3c5e8f0
def z221TCode := makeCrate true 17123 16 4 z221Tag.val
set_option maxRecDepth 32000 in
def z221T : Cache z221TCode := fromSum (Eq.refl (1+z221TCode))

def z221UCode := makeCrate true 17123 14 4 (fetch false z221M shelves0)
set_option maxRecDepth 32000 in
def z221U : Cache z221UCode := fromSum (Eq.refl (1+z221UCode))

def z221VCode := makeCrate false 17123 12 2 (fetch true z221M shelves3)
set_option maxRecDepth 32000 in
def z221V : Cache z221VCode := fromSum (Eq.refl (1+z221VCode))

def z221B : Bundle := ⟨17123,4,4,2,z221T.val,z221U.val,z221V.val⟩

def z221J := schedule false z221B
set_option maxRecDepth 32000 in
theorem z221P : patrol ⟨0,3,false⟩ ⟨246,248,0,29,0,260⟩ z221M z221R z221B 410061604 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C0 : intervalOK 17123 z221J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C1 : intervalOK 17123 z221J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C2 : intervalOK 17123 z221J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C3 : intervalOK 17123 z221J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C4 : intervalOK 17123 z221J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C5 : intervalOK 17123 z221J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C6 : intervalOK 17123 z221J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C7 : intervalOK 17123 z221J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C8 : intervalOK 17123 z221J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C9 : intervalOK 17123 z221J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C10 : intervalOK 17123 z221J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C11 : intervalOK 17123 z221J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C12 : intervalOK 17123 z221J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C13 : intervalOK 17123 z221J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C14 : intervalOK 17123 z221J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C15 : intervalOK 17123 z221J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C16 : intervalOK 17123 z221J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C17 : intervalOK 17123 z221J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C18 : intervalOK 17123 z221J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C19 : intervalOK 17123 z221J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C20 : intervalOK 17123 z221J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C21 : intervalOK 17123 z221J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z221C22 : intervalOK 17123 z221J 396000000 410061604 = true := by decide +kernel

theorem z221Part0 : Scan 17123 z221J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z221C0) (Scan.part z221C1)) (Scan.join (Scan.part z221C2) (Scan.part z221C3))) (Scan.join (Scan.join (Scan.part z221C4) (Scan.part z221C5)) (Scan.join (Scan.part z221C6) (Scan.part z221C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z221C8) (Scan.part z221C9)) (Scan.join (Scan.part z221C10) (Scan.part z221C11))) (Scan.join (Scan.join (Scan.part z221C12) (Scan.part z221C13)) (Scan.join (Scan.part z221C14) (Scan.part z221C15)))))
theorem z221Part16 : Scan 17123 z221J 288000000 410061604 :=
  (Scan.join (Scan.join (Scan.part z221C16) (Scan.join (Scan.part z221C17) (Scan.part z221C18))) (Scan.join (Scan.join (Scan.part z221C19) (Scan.part z221C20)) (Scan.join (Scan.part z221C21) (Scan.part z221C22))))
theorem z221Passed : Scan 17123 z221J 0 410061604 :=
  (Scan.join z221Part0 z221Part16)

end
end OrderTriple.Witness
