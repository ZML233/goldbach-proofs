import Conjectures.Erdos.Oai14OrderWitness.Scan
import Conjectures.Erdos.Oai14OrderWitness.Inv0
import Conjectures.Erdos.Oai14OrderWitness.Inv1
import Conjectures.Erdos.Oai14OrderWitness.Inv3
/-
SPDX-License-Identifier: Apache-2.0

Checked intervals for tags 3 and 0, marked addend.
-/

namespace OrderTriple.Witness
open Packed
noncomputable section

def z113TagCode := markedList 1 243 244 0 20 library1 [0x3d4903d4903ddc03ddc03def03def03db103db103e1903e1903dfe03dfe03eb303eb303a5603a5603eae03eae03f5203f5204000040000400004000040000400001695016950169501695023350233502335023350379603796037960379608cd508cd508cd508cd5025f8025f8010ac010ac0134d0134d013c5013c50128b0128b01572015720162001620017f3017f3012cc012cc010c9010c9014d6014d601d2001d2002784027840222102221022200222000000000000000000000010f7010f7010f7010f7000000000000000000000b1710812b0b1700812a]
set_option maxRecDepth 32000 in
def z113Tag : Cache z113TagCode := fromSum (Eq.refl (1+z113TagCode))

def z113M : Nat := (0x68a0000003e0000064000000040000000000000000000000000000000000000000005a20000014c000006340000018a00000780000001c800000754000001ce00000700000001d0000006b0000001d <<< 15171)
def z113R : Nat := 0x2050280c0601007fbfdfcfe7e3f1f6fb7d3e9f0f87bbddeaf57a3d1e2f179bb9e2ed
def z113TCode := makeCrate true 12527 15 2 z113Tag.val
set_option maxRecDepth 32000 in
def z113T : Cache z113TCode := fromSum (Eq.refl (1+z113TCode))

def z113UCode := makeCrate true 12527 13 4 (fetch false z113M shelves3)
set_option maxRecDepth 32000 in
def z113U : Cache z113UCode := fromSum (Eq.refl (1+z113UCode))

def z113VCode := makeCrate false 12527 11 1 (fetch true z113M shelves0)
set_option maxRecDepth 32000 in
def z113V : Cache z113VCode := fromSum (Eq.refl (1+z113VCode))

def z113B : Bundle := ⟨12527,2,4,1,z113T.val,z113U.val,z113V.val⟩

def z113J := schedule false z113B
set_option maxRecDepth 32000 in
theorem z113P : patrol ⟨3,0,false⟩ ⟨243,244,0,20,0,260⟩ z113M z113R z113B 63211242 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z113C0 : intervalOK 12527 z113J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z113C1 : intervalOK 12527 z113J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z113C2 : intervalOK 12527 z113J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z113C3 : intervalOK 12527 z113J 54000000 63211242 = true := by decide +kernel

theorem z113Part0 : Scan 12527 z113J 0 63211242 :=
  (Scan.join (Scan.join (Scan.part z113C0) (Scan.part z113C1)) (Scan.join (Scan.part z113C2) (Scan.part z113C3)))
theorem z113Passed : Scan 12527 z113J 0 63211242 :=
  z113Part0

def z114R : Nat := 0x8140a030180401feff7f3f9f8fc7dbedf4fa7c3e1eef77abd5e8f478bc5e0f0
set_option maxRecDepth 12000 in
theorem z114None : profileOK ⟨3,0,false⟩ ⟨243,244,20,8192,0,260⟩ 0 z114R = true := by decide +kernel

def z115TagCode := markedList 1 244 246 0 16 library1 [0x2d9502d9501e3501e350203002030020290202901f7801f7802199021990224202242024710247101e8f01e8f01be001be0020d0020d002a5402a54032240322402d2402d2402d2402d2400260002600025f0025f01c1f01c1f01c1f01c1f00fc900fc900fc900fc90b1710b1710b1700b17001a5601a56000f3000f30067e0067e000bb000bb006b0006b000b5a00b5a00d4200d420028400284009c7009c7007d5007d50069e0069e0000000000000000000000b2f00b2f00b2f00b2f0081c0081c0081c0081c00000000000000000000000000000000000000000000000000000000000003325000000332600000,0x362e0362e02c6a02c6a02da602da602d2c02d2c02d2e02d2e02eaa02eaa02f0402f0402fc402fc402df202df2027fe027fe02bea02bea035850358503a9903a99038ce038ce038cd038cd00a9200a9200a9100a91027f1027f1027f1027f1020d6020d6020d5020d50b1710b1710b1700b17001b5701b57002e8002e80081f0081f001e2001e2008040080400c4000c4000f6500f650034e0034e009c7009c700b3500b35009fc009fc0000000000000000000000dfc00dfc00dfb00dfb0081c0081c0081c0081c00000000000000000000000000000000000000000000000000000000000006954033250695503326]
set_option maxRecDepth 32000 in
def z115Tag : Cache z115TagCode := fromSum (Eq.refl (1+z115TagCode))

def z115M : Nat := (0x3900000001b000003690000001d000003450000001f00000000000000000000000000000000000000000366000000c20000040d000000e1000003e5000000e4000003c2000000e5000003aa000000e700000380000000e7 <<< 15232)
def z115R : Nat := 0x8140a030180401fcfe7ebf5f8fc7d3e9f2f97bbddecf679bcde8f07a3bde4ee
def z115TCode := makeCrate true 13487 16 4 z115Tag.val
set_option maxRecDepth 32000 in
def z115T : Cache z115TCode := fromSum (Eq.refl (1+z115TCode))

def z115UCode := makeCrate true 13487 13 4 (fetch false z115M shelves3)
set_option maxRecDepth 32000 in
def z115U : Cache z115UCode := fromSum (Eq.refl (1+z115UCode))

def z115VCode := makeCrate false 13487 12 1 (fetch true z115M shelves0)
set_option maxRecDepth 32000 in
def z115V : Cache z115VCode := fromSum (Eq.refl (1+z115VCode))

def z115B : Bundle := ⟨13487,4,4,1,z115T.val,z115U.val,z115V.val⟩

def z115J := schedule false z115B
set_option maxRecDepth 32000 in
theorem z115P : patrol ⟨3,0,false⟩ ⟨244,246,0,16,0,260⟩ z115M z115R z115B 199499704 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C0 : intervalOK 13487 z115J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C1 : intervalOK 13487 z115J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C2 : intervalOK 13487 z115J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C3 : intervalOK 13487 z115J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C4 : intervalOK 13487 z115J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C5 : intervalOK 13487 z115J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C6 : intervalOK 13487 z115J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C7 : intervalOK 13487 z115J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C8 : intervalOK 13487 z115J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C9 : intervalOK 13487 z115J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C10 : intervalOK 13487 z115J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z115C11 : intervalOK 13487 z115J 198000000 199499704 = true := by decide +kernel

theorem z115Part0 : Scan 13487 z115J 0 199499704 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z115C0) (Scan.join (Scan.part z115C1) (Scan.part z115C2))) (Scan.join (Scan.part z115C3) (Scan.join (Scan.part z115C4) (Scan.part z115C5)))) (Scan.join (Scan.join (Scan.part z115C6) (Scan.join (Scan.part z115C7) (Scan.part z115C8))) (Scan.join (Scan.part z115C9) (Scan.join (Scan.part z115C10) (Scan.part z115C11)))))
theorem z115Passed : Scan 13487 z115J 0 199499704 :=
  z115Part0

def z116R : Nat := 0x2050280c0601007f3f9fafd7e3f1f4fa7cbe5eef77b3d9e6f3793c9e2f1
set_option maxRecDepth 12000 in
theorem z116None : profileOK ⟨3,0,false⟩ ⟨244,246,16,8192,0,260⟩ 0 z116R = true := by decide +kernel

def z117TagCode := markedList 1 246 247 0 29 library1 [0x3c1c03c1c036ea036ea037b3037b30375d0375d0375a0375a037fe037fe0386f0386f039ee039ee0378a0378a0324b0324b035210352103c1f03c1f03e4e03e4e03fc203fc203fc203fc20134101341013400134002c5c02c5c02c5c02c5c032e6032e6032e5032e50b1710b1710b1700b17001ea201ea2008570085700c5e00c5e007d4007d400c7f00c7f010380103801333013330084e0084e00ca300ca301152011520101b0101b000000000000000000000163401634016340163400d8400d8400d8300d83000000000000000000000081b0081b0081b0081b000000000000000000000a2bd069540a2bd06955]
set_option maxRecDepth 32000 in
def z117Tag : Cache z117TagCode := fromSum (Eq.refl (1+z117TagCode))

def z117M : Nat := (0xee00000006800000e400000006c000000000000000000000000000000000000000000000000000000000dac00000300000010dc0000037c000010580000038800000f940000039000000f000000039 <<< 15362)
def z117R : Nat := 0x8140a03017fbfdfcfe7ebf5f6fb7d3e9f0f87bbdde8f47abc5e8f0
def z117TCode := makeCrate true 6323 15 5 z117Tag.val
set_option maxRecDepth 32000 in
def z117T : Cache z117TCode := fromSum (Eq.refl (1+z117TCode))

def z117UCode := makeCrate true 6323 13 5 (fetch false z117M shelves3)
set_option maxRecDepth 32000 in
def z117U : Cache z117UCode := fromSum (Eq.refl (1+z117UCode))

def z117VCode := makeCrate false 6323 11 1 (fetch true z117M shelves0)
set_option maxRecDepth 32000 in
def z117V : Cache z117VCode := fromSum (Eq.refl (1+z117VCode))

def z117B : Bundle := ⟨6323,5,5,1,z117T.val,z117U.val,z117V.val⟩

def z117J := schedule false z117B
set_option maxRecDepth 32000 in
theorem z117P : patrol ⟨3,0,false⟩ ⟨246,247,0,29,0,260⟩ z117M z117R z117B 107111620 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z117C0 : intervalOK 6323 z117J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z117C1 : intervalOK 6323 z117J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z117C2 : intervalOK 6323 z117J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z117C3 : intervalOK 6323 z117J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z117C4 : intervalOK 6323 z117J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z117C5 : intervalOK 6323 z117J 90000000 107111620 = true := by decide +kernel

theorem z117Part0 : Scan 6323 z117J 0 107111620 :=
  (Scan.join (Scan.join (Scan.part z117C0) (Scan.join (Scan.part z117C1) (Scan.part z117C2))) (Scan.join (Scan.part z117C3) (Scan.join (Scan.part z117C4) (Scan.part z117C5))))
theorem z117Passed : Scan 6323 z117J 0 107111620 :=
  z117Part0

def z118R : Nat := 0x8140a03017fbfdfcfe7ebf5f6fb7d3e9f0f87bbddeaf5
set_option maxRecDepth 12000 in
theorem z118None : profileOK ⟨3,0,false⟩ ⟨246,247,29,8192,0,260⟩ 0 z118R = true := by decide +kernel

def z119TagCode := markedList 1 247 248 0 25 library1 [0x3f3a03f3a03d9f03d9f03dc103dc103dc403dc403dc703dc703e7203e7203e5003e5003f2003f2003c2803c2803b8b03b8b03de303de3040000400004000040000400004000040000400001c7401c7401c7301c7302c5c02c5c02c5c02c5c046080460804608046080b1710b1710b1700b1700246402464011a7011a70149201492011a5011a50137a0137a018260182601b8401b840123801238012a7012a7018b4018b4016b6016b6000e2000e2000e1000e10212502125021240212401a5e01a5e01a5d01a5d0000000000000000000001560015600156001560000000000000000000000df8f0a2bd0df900a2bd]
set_option maxRecDepth 32000 in
def z119Tag : Cache z119TagCode := fromSum (Eq.refl (1+z119TagCode))

def z119M : Nat := (0x1f10000000c000001dc0000000d0000000000000000000000000000000000000000000000000000000001c58000005f000002330000006f0000021b800000700000020b00000071000001f280000071 <<< 15425)
def z119R : Nat := 0x2050280401feff7f3f9f8fc7dbedf2f97c3e1eaf57b3c9eaf1
def z119TCode := makeCrate true 8807 15 4 z119Tag.val
set_option maxRecDepth 32000 in
def z119T : Cache z119TCode := fromSum (Eq.refl (1+z119TCode))

def z119UCode := makeCrate true 8807 13 4 (fetch false z119M shelves3)
set_option maxRecDepth 32000 in
def z119U : Cache z119UCode := fromSum (Eq.refl (1+z119UCode))

def z119VCode := makeCrate false 8807 11 1 (fetch true z119M shelves0)
set_option maxRecDepth 32000 in
def z119V : Cache z119VCode := fromSum (Eq.refl (1+z119VCode))

def z119B : Bundle := ⟨8807,4,4,1,z119T.val,z119U.val,z119V.val⟩

def z119J := schedule false z119B
set_option maxRecDepth 32000 in
theorem z119P : patrol ⟨3,0,false⟩ ⟨247,248,0,25,0,260⟩ z119M z119R z119B 113081880 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z119C0 : intervalOK 8807 z119J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z119C1 : intervalOK 8807 z119J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z119C2 : intervalOK 8807 z119J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z119C3 : intervalOK 8807 z119J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z119C4 : intervalOK 8807 z119J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z119C5 : intervalOK 8807 z119J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z119C6 : intervalOK 8807 z119J 108000000 113081880 = true := by decide +kernel

theorem z119Part0 : Scan 8807 z119J 0 113081880 :=
  (Scan.join (Scan.join (Scan.part z119C0) (Scan.join (Scan.part z119C1) (Scan.part z119C2))) (Scan.join (Scan.join (Scan.part z119C3) (Scan.part z119C4)) (Scan.join (Scan.part z119C5) (Scan.part z119C6))))
theorem z119Passed : Scan 8807 z119J 0 113081880 :=
  z119Part0

def z120R : Nat := 0x2050280401feff7f3f9f8fc7dbedf2f97c3e1ecf6
set_option maxRecDepth 12000 in
theorem z120None : profileOK ⟨3,0,false⟩ ⟨247,248,25,8192,0,260⟩ 0 z120R = true := by decide +kernel

def z121R : Nat := 0x2030180401fcfe7ebf5f6fb7d3e9eef77b3d9eaf5
set_option maxRecDepth 12000 in
theorem z121None : profileOK ⟨3,0,false⟩ ⟨248,250,0,8192,0,260⟩ 0 z121R = true := by decide +kernel

def z122R : Nat := 0x1fafd7e3f1f6fb7d3e9f2f97c3e1eef7
set_option maxRecDepth 12000 in
theorem z122None : profileOK ⟨3,0,false⟩ ⟨250,256,0,8192,0,260⟩ 0 z122R = true := by decide +kernel

theorem z123Tail : beyond ⟨3,0,false⟩ ⟨256,260,0,8192,0,260⟩ = true := by decide +kernel

end
end OrderTriple.Witness
