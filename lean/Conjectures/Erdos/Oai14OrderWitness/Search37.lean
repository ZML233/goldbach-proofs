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

def z204TagCode := markedList 1 236 238 50 114 library1 [0x2000020000202d0202d01ded01ded01dc701dc701e6a01e6a020ef020ef01d2501d250237f01e5602e060299e036f00283d006a90017f006a80017e0192a011b701929011b7014af014af014af014af06fc806fc806fc806fc8005fc005fc001b0001b00044a0044a001e1001e10052a0052a00093000930073000730002c4002c400ec000ca8006580062401eef01ebb01cca01cca01cca01cca00000000000000000000000000000000000000000000000000000000000002038020380203802038,0x20000200002cf002cf002c3502c3502bd902bd902ccd02ccd02e3402e3402b4202b4202f8002a79035fe035fe03fb2036f000c21006a900c21006a801bf20192a01bf2019290201002010020100201006fc806fc806fc806fc800ac300ac30032700327005fa005fa0038f0038f00638006380020200202008ee008ee002dc002dc01390010e700a74007e70230b0207e0203201cca0203201cca000000000000000000000051b000000051b00000000000000000000000000425b0425b0425a0425a]
set_option maxRecDepth 32000 in
def z204Tag : Cache z204TagCode := fromSum (Eq.refl (1+z204TagCode))

def z204M : Nat := (0x6d40000005800000684000000b40000077407e40128000c0720078c0130003c06d809a8013400b80000093c000000ec00000a8c0000016800000a1400000184000009a40000018c00000a6000000190000009ec0000019 <<< 14914)
def z204R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87b3d9eaf57a3d1e4f278bc5e4ef78bb9e0eb773a9d8e9
def z204TCode := makeCrate true 11927 15 6 z204Tag.val
set_option maxRecDepth 32000 in
def z204T : Cache z204TCode := fromSum (Eq.refl (1+z204TCode))

def z204UCode := makeCrate true 11927 13 3 (fetch false z204M shelves0)
set_option maxRecDepth 32000 in
def z204U : Cache z204UCode := fromSum (Eq.refl (1+z204UCode))

def z204VCode := makeCrate false 11927 12 2 (fetch true z204M shelves3)
set_option maxRecDepth 32000 in
def z204V : Cache z204VCode := fromSum (Eq.refl (1+z204VCode))

def z204B : Bundle := ⟨11927,6,3,2,z204T.val,z204U.val,z204V.val⟩

def z204J := schedule false z204B
set_option maxRecDepth 32000 in
theorem z204P : patrol ⟨0,3,false⟩ ⟨236,238,50,114,0,260⟩ z204M z204R z204B 140774381 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z204C0 : intervalOK 11927 z204J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z204C1 : intervalOK 11927 z204J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z204C2 : intervalOK 11927 z204J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z204C3 : intervalOK 11927 z204J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z204C4 : intervalOK 11927 z204J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z204C5 : intervalOK 11927 z204J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z204C6 : intervalOK 11927 z204J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z204C7 : intervalOK 11927 z204J 126000000 140774381 = true := by decide +kernel

theorem z204Part0 : Scan 11927 z204J 0 140774381 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z204C0) (Scan.part z204C1)) (Scan.join (Scan.part z204C2) (Scan.part z204C3))) (Scan.join (Scan.join (Scan.part z204C4) (Scan.part z204C5)) (Scan.join (Scan.part z204C6) (Scan.part z204C7))))
theorem z204Passed : Scan 11927 z204J 0 140774381 :=
  z204Part0

def z205R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1ecf67abd5e8f4793c9e2f1783c1deef
set_option maxRecDepth 12000 in
theorem z205None : profileOK ⟨0,3,false⟩ ⟨236,238,114,8192,0,260⟩ 0 z205R = true := by decide +kernel

def z206TagCode := markedList 1 238 240 0 42 library1 [0x200002000036ab036ab036db036db036e5036e50370a0370a038b5038b5035c7035c70341d0341d03c7d03c7d03fb203fb200c2100c2100c2100c2101bf201bf201bf201bf202c1e0201002c1e0201006fc806fc806fc806fc8011c6011c6008470084700b2c00b2c008380083800b4900b490071d0071d00d2b00d2b005fa005fa0189d0189d00d1500d15025ac025ac02032020320203202032000000000000000000000051b0051b0051b0051b00000000000000000000066850425b066840425a,0x20000200003cec03cec03da003da003da903da903def03def03e9003e9003c2103c2103d2203d2204000040000400004000011ed011ed011ec011ec01bf201bf201bf201bf202c5c02c1e02c5c02c1e06fc806fc806fc806fc801b9301b9301140011400141a0141a010fe010fe014170141700fa200fa2016330163300cb000cb0020ef020ef015160151602c9002c900284b0284b0284a0284a0000000000000000000000d7700d7700d7700d7700c880000000c880000008cd50668508cd506684]
set_option maxRecDepth 32000 in
def z206Tag : Cache z206TagCode := fromSum (Eq.refl (1+z206TagCode))

def z206M : Nat := (0xb300000009800000e40000001500000104000000238000012b010800368006015f815100548015815181420055801c014381700056802b8000018a80000032800001b280000042000001ce00000051800001cb00000059000001fa80000068800002650000007800000273800000878000027280000091000002600000009200000247000000930000022f80000093 <<< 14593)
def z206R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7c3e1eef77b3d9e8f479bcde6f179bc1e4ed783a9dce676395d2e4
def z206TCode := makeCrate true 19427 16 3 z206Tag.val
set_option maxRecDepth 32000 in
def z206T : Cache z206TCode := fromSum (Eq.refl (1+z206TCode))

def z206UCode := makeCrate true 19427 14 5 (fetch false z206M shelves0)
set_option maxRecDepth 32000 in
def z206U : Cache z206UCode := fromSum (Eq.refl (1+z206UCode))

def z206VCode := makeCrate false 19427 12 3 (fetch true z206M shelves3)
set_option maxRecDepth 32000 in
def z206V : Cache z206VCode := fromSum (Eq.refl (1+z206VCode))

def z206B : Bundle := ⟨19427,3,5,3,z206T.val,z206U.val,z206V.val⟩

def z206J := schedule false z206B
set_option maxRecDepth 32000 in
theorem z206P : patrol ⟨0,3,false⟩ ⟨238,240,0,42,0,260⟩ z206M z206R z206B 500517228 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C0 : intervalOK 19427 z206J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C1 : intervalOK 19427 z206J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C2 : intervalOK 19427 z206J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C3 : intervalOK 19427 z206J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C4 : intervalOK 19427 z206J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C5 : intervalOK 19427 z206J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C6 : intervalOK 19427 z206J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C7 : intervalOK 19427 z206J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C8 : intervalOK 19427 z206J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C9 : intervalOK 19427 z206J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C10 : intervalOK 19427 z206J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C11 : intervalOK 19427 z206J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C12 : intervalOK 19427 z206J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C13 : intervalOK 19427 z206J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C14 : intervalOK 19427 z206J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C15 : intervalOK 19427 z206J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C16 : intervalOK 19427 z206J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C17 : intervalOK 19427 z206J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C18 : intervalOK 19427 z206J 324000000 342000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C19 : intervalOK 19427 z206J 342000000 360000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C20 : intervalOK 19427 z206J 360000000 378000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C21 : intervalOK 19427 z206J 378000000 396000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C22 : intervalOK 19427 z206J 396000000 414000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C23 : intervalOK 19427 z206J 414000000 432000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C24 : intervalOK 19427 z206J 432000000 450000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C25 : intervalOK 19427 z206J 450000000 468000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C26 : intervalOK 19427 z206J 468000000 486000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z206C27 : intervalOK 19427 z206J 486000000 500517228 = true := by decide +kernel

theorem z206Part0 : Scan 19427 z206J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z206C0) (Scan.part z206C1)) (Scan.join (Scan.part z206C2) (Scan.part z206C3))) (Scan.join (Scan.join (Scan.part z206C4) (Scan.part z206C5)) (Scan.join (Scan.part z206C6) (Scan.part z206C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z206C8) (Scan.part z206C9)) (Scan.join (Scan.part z206C10) (Scan.part z206C11))) (Scan.join (Scan.join (Scan.part z206C12) (Scan.part z206C13)) (Scan.join (Scan.part z206C14) (Scan.part z206C15)))))
theorem z206Part16 : Scan 19427 z206J 288000000 500517228 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z206C16) (Scan.join (Scan.part z206C17) (Scan.part z206C18))) (Scan.join (Scan.part z206C19) (Scan.join (Scan.part z206C20) (Scan.part z206C21)))) (Scan.join (Scan.join (Scan.part z206C22) (Scan.join (Scan.part z206C23) (Scan.part z206C24))) (Scan.join (Scan.part z206C25) (Scan.join (Scan.part z206C26) (Scan.part z206C27)))))
theorem z206Passed : Scan 19427 z206J 0 500517228 :=
  (Scan.join z206Part0 z206Part16)

def z207TagCode := markedList 1 238 240 42 106 library1 [0x200002000036ab036ab036db036db036e5036e50370a0370a038b5038b5035c7035c7037110341d03c7d03c7d03fb203fb2011ed00c21011ec00c2101bf201bf201bf201bf202c1e02c1e02c1e02c1e06fc806fc806fc806fc8011c6011c6008470084700b2c00b2c008380083800b4900b490071d0071d00d2b00d2b005fa005fa01b6f0189d00fc800d150285f025ac0246d020320246c020320000000000000000000000d770051b00d770051b0000000000000000000006685066850668406684,0x20000200003cec03cec03da003da003da903da903def03def03e9003e9003c2103c2103e3703d22040000400004000040000162e011ed0162e011ec01bf201bf201bf201bf202c5c02c5c02c5c02c5c06fc806fc806fc806fc801b9301b9301140011400141a0141a010fe010fe014170141700fa200fa2016330163300cb000cb0024f2020ef018fa0151602f6d02c9002cc60284b02cc60284a001e200000001e2000000165200d770165200d7700c8800c8800c8800c8808cd508cd508cd508cd5]
set_option maxRecDepth 32000 in
def z207Tag : Cache z207TagCode := fromSum (Eq.refl (1+z207TagCode))

def z207M : Nat := (0x16600000013000001c80000002a0000020800000047000001f002100048000c01dd02a2004a002b0000028400000038000002e000000057000002bf0000005e000002a30000005f00000285000000610000026900000061 <<< 15040)
def z207R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7c3e1eef77b3d9e8f479bcde6f179bc1e4ed783b1dceb
def z207TCode := makeCrate true 8807 15 6 z207Tag.val
set_option maxRecDepth 32000 in
def z207T : Cache z207TCode := fromSum (Eq.refl (1+z207TCode))

def z207UCode := makeCrate true 8807 13 3 (fetch false z207M shelves0)
set_option maxRecDepth 32000 in
def z207U : Cache z207UCode := fromSum (Eq.refl (1+z207UCode))

def z207VCode := makeCrate false 8807 12 2 (fetch true z207M shelves3)
set_option maxRecDepth 32000 in
def z207V : Cache z207VCode := fromSum (Eq.refl (1+z207VCode))

def z207B : Bundle := ⟨8807,6,3,2,z207T.val,z207U.val,z207V.val⟩

def z207J := schedule false z207B
set_option maxRecDepth 32000 in
theorem z207P : patrol ⟨0,3,false⟩ ⟨238,240,42,106,0,260⟩ z207M z207R z207B 141440420 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z207C0 : intervalOK 8807 z207J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z207C1 : intervalOK 8807 z207J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z207C2 : intervalOK 8807 z207J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z207C3 : intervalOK 8807 z207J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z207C4 : intervalOK 8807 z207J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z207C5 : intervalOK 8807 z207J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z207C6 : intervalOK 8807 z207J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z207C7 : intervalOK 8807 z207J 126000000 141440420 = true := by decide +kernel

theorem z207Part0 : Scan 8807 z207J 0 141440420 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z207C0) (Scan.part z207C1)) (Scan.join (Scan.part z207C2) (Scan.part z207C3))) (Scan.join (Scan.join (Scan.part z207C4) (Scan.part z207C5)) (Scan.join (Scan.part z207C6) (Scan.part z207C7))))
theorem z207Passed : Scan 8807 z207J 0 141440420 :=
  z207Part0

def z208R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f0f87bbddecf67a3d1e6f3793c9e2f1
set_option maxRecDepth 12000 in
theorem z208None : profileOK ⟨0,3,false⟩ ⟨238,240,106,8192,0,260⟩ 0 z208R = true := by decide +kernel

end
end OrderTriple.Witness
