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

def z192TagCode := markedList 1 228 231 42 85 library1 [0x2a7802a7801e1c01e1c01efa01efa01c5b01c5b0239402230031ab02b89000f2000f2000f1000f100fda00b2900fda00b2900d0800d0800d0700d070466b0466b0466b0466b0160501605002cb002cb002d8002d8000ed000ed0057c0057c0063a0063a0027100230013a4013a40000000000000000000000000000000000000000000000000000000000000144c0144c0144c0144c,0x33010330102c3702c3702cbe02cbe02b4502b4502e4802e48038e403827004320043200432004320119b00fda0119b00fda014330143301432014320466b0466b0466b0466b01b9601b96003e8003e800492004920026400264006c3006c3008e7008e70079e00468017ee013a4000000000000000000000033700000003370000000000000000000000000029cd029cd029cd029cd,0x39a7039a7036f6036f6036d0036d0036e9036e9036f9036f903f2303f23007a4007a4007a4007a40119b0119b0119b0119b01bcb01bcb01bcb01bcb0466b0466b0466b0466b022910229100875008750097a0097a007eb007eb00b2100b2100ee500ee500e5600aee01d43017ee000000000000000000000087b003370087b003370000000000000000000004095040950409504095]
set_option maxRecDepth 32000 in
def z192Tag : Cache z192TagCode := fromSum (Eq.refl (1+z192TagCode))

def z192M : Nat := (0xa1000000110000009a8000001c800000b000ba002a800780cb00ee003e000d80fc00e4005c001d00f58104005d002380eb8116005e003300e3811f805e803a0000013f0000004980000146000000590000015c80000060800001a080000070000001ab8000007f800001b80000008f000001bc00000098800001a7800000998000019a8000009a8000018a8000009b000001768000009b <<< 13953)
def z192R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f479bcde4f278bc5deef773b9daed75badd4ea75ba1d4e774b91d0e173375c8dc7136dbeda
def z192TCode := makeCrate true 11867 14 3 z192Tag.val
set_option maxRecDepth 32000 in
def z192T : Cache z192TCode := fromSum (Eq.refl (1+z192TCode))

def z192UCode := makeCrate true 11867 14 6 (fetch false z192M shelves0)
set_option maxRecDepth 32000 in
def z192U : Cache z192UCode := fromSum (Eq.refl (1+z192UCode))

def z192VCode := makeCrate false 11867 12 3 (fetch true z192M shelves3)
set_option maxRecDepth 32000 in
def z192V : Cache z192VCode := fromSum (Eq.refl (1+z192VCode))

def z192B : Bundle := ⟨11867,3,6,3,z192T.val,z192U.val,z192V.val⟩

def z192J := schedule false z192B
set_option maxRecDepth 32000 in
theorem z192P : patrol ⟨0,3,false⟩ ⟨228,231,42,85,0,260⟩ z192M z192R z192B 229650184 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C0 : intervalOK 11867 z192J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C1 : intervalOK 11867 z192J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C2 : intervalOK 11867 z192J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C3 : intervalOK 11867 z192J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C4 : intervalOK 11867 z192J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C5 : intervalOK 11867 z192J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C6 : intervalOK 11867 z192J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C7 : intervalOK 11867 z192J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C8 : intervalOK 11867 z192J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C9 : intervalOK 11867 z192J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C10 : intervalOK 11867 z192J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C11 : intervalOK 11867 z192J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z192C12 : intervalOK 11867 z192J 216000000 229650184 = true := by decide +kernel

theorem z192Part0 : Scan 11867 z192J 0 229650184 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z192C0) (Scan.join (Scan.part z192C1) (Scan.part z192C2))) (Scan.join (Scan.part z192C3) (Scan.join (Scan.part z192C4) (Scan.part z192C5)))) (Scan.join (Scan.join (Scan.part z192C6) (Scan.join (Scan.part z192C7) (Scan.part z192C8))) (Scan.join (Scan.join (Scan.part z192C9) (Scan.part z192C10)) (Scan.join (Scan.part z192C11) (Scan.part z192C12)))))
theorem z192Passed : Scan 11867 z192J 0 229650184 :=
  z192Part0

def z193TagCode := markedList 1 228 231 85 149 library1 [0x2a7802a7801e1c01e1c01efa01efa021ef01c5b02a160239403827031ab00432000f200432000f100fda00fda00fda00fda00d0800d0800d0700d070466b0466b0466b0466b0160501605002cb002cb002d8002d8000ed000ed005e00057c008e70063a0046800271013a4013a40000000000000000000000000000000000000000000000000000000000000144c0144c0144c0144c,0x33010330102c3702c3702cbe02cbe0303602b450340802e4803f23038e4007a400432007a4004320119b0119b0119b0119b014330143301432014320466b0466b0466b0466b01b9601b96003e8003e8004920049200264002640078e006c300cdb008e700aee0079e017ee017ee000000000000000000000033700337003370033700000000000000000000029cd029cd029cd029cd,0x39a7039a7036f6036f6036d0036d0039b3036e903be0036f90400003f2300b4b007a400b4b007a40119b0119b0119b0119b01bcb01bcb01bcb01bcb0466b0466b0466b0466b022910229100875008750097a0097a007eb007eb00db100b210141b00ee50139d00e560222201d43000000000000000000000087b0087b0087b0087b0000000000000000000004095040950409504095]
set_option maxRecDepth 32000 in
def z193Tag : Cache z193TagCode := fromSum (Eq.refl (1+z193TagCode))

def z193M : Nat := (0x1420000002200000135000000390000016001740055000f015001dc0057001b014301c80059003a01350208005a00470000022c000000660000023f0000006d000002250000006e0000021000000070000001f800000071000001e300000071 <<< 14400)
def z193R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87bbddecf67abd5e8f479bcde4f278bc5deef773b9daed75badd4ea75ba1d4e774b91d0e373389c8e1
def z193TCode := makeCrate true 8807 15 8 z193Tag.val
set_option maxRecDepth 32000 in
def z193T : Cache z193TCode := fromSum (Eq.refl (1+z193TCode))

def z193UCode := makeCrate true 8807 13 3 (fetch false z193M shelves0)
set_option maxRecDepth 32000 in
def z193U : Cache z193UCode := fromSum (Eq.refl (1+z193UCode))

def z193VCode := makeCrate false 8807 11 2 (fetch true z193M shelves3)
set_option maxRecDepth 32000 in
def z193V : Cache z193VCode := fromSum (Eq.refl (1+z193VCode))

def z193B : Bundle := ⟨8807,8,3,2,z193T.val,z193U.val,z193V.val⟩

def z193J := schedule false z193B
set_option maxRecDepth 32000 in
theorem z193P : patrol ⟨0,3,false⟩ ⟨228,231,85,149,0,260⟩ z193M z193R z193B 135803940 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z193C0 : intervalOK 8807 z193J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z193C1 : intervalOK 8807 z193J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z193C2 : intervalOK 8807 z193J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z193C3 : intervalOK 8807 z193J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z193C4 : intervalOK 8807 z193J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z193C5 : intervalOK 8807 z193J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z193C6 : intervalOK 8807 z193J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z193C7 : intervalOK 8807 z193J 126000000 135803940 = true := by decide +kernel

theorem z193Part0 : Scan 8807 z193J 0 135803940 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z193C0) (Scan.part z193C1)) (Scan.join (Scan.part z193C2) (Scan.part z193C3))) (Scan.join (Scan.join (Scan.part z193C4) (Scan.part z193C5)) (Scan.join (Scan.part z193C6) (Scan.part z193C7))))
theorem z193Passed : Scan 8807 z193J 0 135803940 :=
  z193Part0

def z194R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f177bbddcee76bb5d6eb753a9d2e9743a1cee7
set_option maxRecDepth 12000 in
theorem z194None : profileOK ⟨0,3,false⟩ ⟨228,231,149,8192,0,260⟩ 0 z194R = true := by decide +kernel

end
end OrderTriple.Witness
