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

def z209TagCode := markedList 1 240 242 0 55 library1 [0x27ae027ae01ea201ea2020ff020ff01e2301e23020cd020cd01d5a01d5a022fe022fe016880168802cc602cc6022a4022a4035000350003108031080310703107001e2001e2001e2001e20165201652016520165201a1000c8801a1000c8808cd508cd508cd508cd501d0801d080006a0006a003ae003ae0055900559003410034100871008710085400854009e0009e0002aa002aa002cb002cb0075b0075b00afe00afe0161501615013a4013a4013a4013a400000000000000000000000000000000000000000000000000000000000002898000000289800000,0x31180311802ce102ce102e2702e2702bee02bee02e9602e9602bc702bc702f7302f730259602596035150351502f5a02f5a03bb703bb703a4903a4903a4903a490086400864008630086301fb401fb401fb301fb30286601a100286501a1008cd508cd508cd508cd501db301db300228002280054400544006ed006ed004c0004c00095d0095d009890098900bf500bf5002e6002e6005770057700a0900a0900d3700d370184e0184e013a4013a4013a4013a40000000000000000000000000000000000000000000000000000000000000539a028980539a02898]
set_option maxRecDepth 32000 in
def z209Tag : Cache z209TagCode := fromSum (Eq.refl (1+z209TagCode))

def z209M : Nat := (0xc300000007800000f8800000138000011b00000021800001470120003500040179816f005300140168815f8054001a815f81910054802a0000017f00000030800001da00000040800001f700000050000001f18000005700000227000000670000029800000076800002a880000086000002ab8000008f8000028e8000009080000272800000910000025b00000091 <<< 14721)
def z209R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7d3e9f2f97c3e1ecf67abd5eaf37abc9e8ef793b1e0e87739dd6e6
def z209TCode := makeCrate true 40847 16 2 z209Tag.val
set_option maxRecDepth 32000 in
def z209T : Cache z209TCode := fromSum (Eq.refl (1+z209TCode))

def z209UCode := makeCrate true 40847 14 4 (fetch false z209M shelves0)
set_option maxRecDepth 32000 in
def z209U : Cache z209UCode := fromSum (Eq.refl (1+z209UCode))

def z209VCode := makeCrate false 40847 13 2 (fetch true z209M shelves3)
set_option maxRecDepth 32000 in
def z209V : Cache z209VCode := fromSum (Eq.refl (1+z209VCode))

def z209B : Bundle := ⟨40847,2,4,2,z209T.val,z209U.val,z209V.val⟩

def z209J := schedule false z209B
set_option maxRecDepth 32000 in
theorem z209P : patrol ⟨0,3,false⟩ ⟨240,242,0,55,0,260⟩ z209M z209R z209B 553885320 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C0 : intervalOK 40847 z209J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C1 : intervalOK 40847 z209J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C2 : intervalOK 40847 z209J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C3 : intervalOK 40847 z209J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C4 : intervalOK 40847 z209J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C5 : intervalOK 40847 z209J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C6 : intervalOK 40847 z209J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C7 : intervalOK 40847 z209J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C8 : intervalOK 40847 z209J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C9 : intervalOK 40847 z209J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C10 : intervalOK 40847 z209J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C11 : intervalOK 40847 z209J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C12 : intervalOK 40847 z209J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C13 : intervalOK 40847 z209J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C14 : intervalOK 40847 z209J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C15 : intervalOK 40847 z209J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C16 : intervalOK 40847 z209J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C17 : intervalOK 40847 z209J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C18 : intervalOK 40847 z209J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C19 : intervalOK 40847 z209J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C20 : intervalOK 40847 z209J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C21 : intervalOK 40847 z209J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C22 : intervalOK 40847 z209J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C23 : intervalOK 40847 z209J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C24 : intervalOK 40847 z209J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C25 : intervalOK 40847 z209J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C26 : intervalOK 40847 z209J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C27 : intervalOK 40847 z209J 486000000 504000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C28 : intervalOK 40847 z209J 504000000 522000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C29 : intervalOK 40847 z209J 522000000 540000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z209C30 : intervalOK 40847 z209J 540000000 553885320 = true := by decide +kernel

theorem z209Part0 : Scan 40847 z209J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z209C0) (Scan.part z209C1)) (Scan.join (Scan.part z209C2) (Scan.part z209C3))) (Scan.join (Scan.join (Scan.part z209C4) (Scan.part z209C5)) (Scan.join (Scan.part z209C6) (Scan.part z209C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z209C8) (Scan.part z209C9)) (Scan.join (Scan.part z209C10) (Scan.part z209C11))) (Scan.join (Scan.join (Scan.part z209C12) (Scan.part z209C13)) (Scan.join (Scan.part z209C14) (Scan.part z209C15)))))
theorem z209Part16 : Scan 40847 z209J 288000000 553885320 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z209C16) (Scan.join (Scan.part z209C17) (Scan.part z209C18))) (Scan.join (Scan.join (Scan.part z209C19) (Scan.part z209C20)) (Scan.join (Scan.part z209C21) (Scan.part z209C22)))) (Scan.join (Scan.join (Scan.join (Scan.part z209C23) (Scan.part z209C24)) (Scan.join (Scan.part z209C25) (Scan.part z209C26))) (Scan.join (Scan.join (Scan.part z209C27) (Scan.part z209C28)) (Scan.join (Scan.part z209C29) (Scan.part z209C30)))))
theorem z209Passed : Scan 40847 z209J 0 553885320 :=
  (Scan.join z209Part0 z209Part16)

def z210TagCode := markedList 1 240 242 55 97 library1 [0x27ae027ae01ea201ea2020ff020ff01e2301e23020cd020cd01d5a01d5a022fe022fe016880168802cc602cc60256a022a4037c603500035c703108035c60310700864001e200863001e201fb40165201fb30165201a1001a1001a1001a1008cd508cd508cd508cd501d0801d080006a0006a003ae003ae0055900559003410034100871008710085400854009e0009e0002aa002aa002cb002cb0075b0075b00b4000afe0165701615013a4013a4013a4013a400000000000000000000000000000000000000000000000000000000000002898028980289802898,0x31180311802ce102ce102e2702e2702bee02bee02e9602e9602bc702bc702f7302f730259602596035150351502f5a02f5a03bb703bb703b0703a4903b0703a4900f480086400f48008630233501fb40233501fb30286602866028650286508cd508cd508cd508cd501db301db300228002280054400544006ed006ed004c0004c00095d0095d009890098900bf500bf5002e6002e6005770057700a0900a090106d00d3701b840184e017ee013a4017ee013a4000000000000000000000066f000000066f00000000000000000000000000539a0539a0539a0539a]
set_option maxRecDepth 32000 in
def z210Tag : Cache z210TagCode := fromSum (Eq.refl (1+z210TagCode))

def z210M : Nat := (0x1860000000f000001f100000027000001dc00000028000001c80240002a0008000002de00000028000002bf00000029000002a20000002b000002840000002b0000026a0000002b <<< 15296)
def z210R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f4fa7cbe5f0f87b3d9eaf57abcdeaf27a3c1e4ef
def z210TCode := makeCrate true 7703 15 6 z210Tag.val
set_option maxRecDepth 32000 in
def z210T : Cache z210TCode := fromSum (Eq.refl (1+z210TCode))

def z210UCode := makeCrate true 7703 12 2 (fetch false z210M shelves0)
set_option maxRecDepth 32000 in
def z210U : Cache z210UCode := fromSum (Eq.refl (1+z210UCode))

def z210VCode := makeCrate false 7703 11 1 (fetch true z210M shelves3)
set_option maxRecDepth 32000 in
def z210V : Cache z210VCode := fromSum (Eq.refl (1+z210VCode))

def z210B : Bundle := ⟨7703,6,2,1,z210T.val,z210U.val,z210V.val⟩

def z210J := schedule false z210B
set_option maxRecDepth 32000 in
theorem z210P : patrol ⟨0,3,false⟩ ⟨240,242,55,97,0,260⟩ z210M z210R z210B 88499767 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z210C0 : intervalOK 7703 z210J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z210C1 : intervalOK 7703 z210J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z210C2 : intervalOK 7703 z210J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z210C3 : intervalOK 7703 z210J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z210C4 : intervalOK 7703 z210J 72000000 88499767 = true := by decide +kernel

theorem z210Part0 : Scan 7703 z210J 0 88499767 :=
  (Scan.join (Scan.join (Scan.part z210C0) (Scan.part z210C1)) (Scan.join (Scan.part z210C2) (Scan.join (Scan.part z210C3) (Scan.part z210C4))))
theorem z210Passed : Scan 7703 z210J 0 88499767 :=
  z210Part0

def z211R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f4fa7cbe5f0f87b3d9eaf57a3d1e6f3
set_option maxRecDepth 12000 in
theorem z211None : profileOK ⟨0,3,false⟩ ⟨240,242,97,8192,0,260⟩ 0 z211R = true := by decide +kernel

end
end OrderTriple.Witness
