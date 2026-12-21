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

def z105TagCode := markedList 1 236 238 50 72 library1 [0x2000020000202d0202d01ded01ded01dc701dc701e6a01e6a020ef020ef01d2501d2501e5601e560299e0299e02fc70283d0017f0017f0017e0017e0192a011b701929011b7014af014af014af014af06fc806fc806fc806fc8005fc005fc001b0001b00044a0044a001e1001e10052a0052a00093000930073000730002c4002c400ca800ca8006240062401ebb01ebb01cca01cca01cca01cca00000000000000000000000000000000000000000000000000000000000002038020380203802038,0x20000200002cf002cf002c3502c3502bd902bd902ccd02ccd02e3402e3402b4202b4202a7902a79035fe035fe0381c036f0006a9006a9006a8006a801bf20192a01bf2019290201002010020100201006fc806fc806fc806fc800ac300ac30032700327005fa005fa0038f0038f00638006380020200202008ee008ee002dc002dc010e7010e7007e7007e70207e0207e0203201cca0203201cca000000000000000000000051b000000051b00000000000000000000000000425b0425b0425a0425a]
set_option maxRecDepth 32000 in
def z105Tag : Cache z105TagCode := fromSum (Eq.refl (1+z105TagCode))

def z105M : Nat := (0x7e4000000080000078c000000100000074000000018000000000000000000000000000000000000000008b4000002a00000087c000002a800000820000002b0000007c4000002b <<< 14914)
def z105R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf4fa7cbe5f0f87b3d9eaf57a3d1e4f278bc5deef773b9daeb76ba9d8e9
def z105TCode := makeCrate true 4463 14 4 z105Tag.val
set_option maxRecDepth 32000 in
def z105T : Cache z105TCode := fromSum (Eq.refl (1+z105TCode))

def z105UCode := makeCrate true 4463 12 4 (fetch false z105M shelves3)
set_option maxRecDepth 32000 in
def z105U : Cache z105UCode := fromSum (Eq.refl (1+z105UCode))

def z105VCode := makeCrate false 4463 11 2 (fetch true z105M shelves0)
set_option maxRecDepth 32000 in
def z105V : Cache z105VCode := fromSum (Eq.refl (1+z105VCode))

def z105B : Bundle := ⟨4463,4,4,2,z105T.val,z105U.val,z105V.val⟩

def z105J := schedule false z105B
set_option maxRecDepth 32000 in
theorem z105P : patrol ⟨3,0,false⟩ ⟨236,238,50,72,0,260⟩ z105M z105R z105B 27866972 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z105C0 : intervalOK 4463 z105J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z105C1 : intervalOK 4463 z105J 18000000 27866972 = true := by decide +kernel

theorem z105Part0 : Scan 4463 z105J 0 27866972 :=
  (Scan.join (Scan.part z105C0) (Scan.part z105C1))
theorem z105Passed : Scan 4463 z105J 0 27866972 :=
  z105Part0

def z106R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1ecf67abd5e8f4793c9e2f177bbddcee763b1d6eb
set_option maxRecDepth 12000 in
theorem z106None : profileOK ⟨3,0,false⟩ ⟨236,238,72,8192,0,260⟩ 0 z106R = true := by decide +kernel

def z107TagCode := markedList 1 238 241 0 20 library1 [0x200002000036ab036ab036db036db036e5036e50370a0370a038b5038b5035c7035c70341d0341d03c7d03c7d03fb203fb200c2100c2100c2100c2101bf201bf201bf201bf20201002010020100201006fc806fc806fc806fc8011c6011c6008470084700b2c00b2c008380083800b4900b490071d0071d00d2b00d2b005fa005fa0189d0189d00d1500d15025ac025ac02032020320203202032000000000000000000000051b0051b0051b0051b00000000000000000000066850425b066840425a,0x20000200003cec03cec03da003da003da903da903def03def03e9003e9003c2103c2103d2203d2204000040000400004000011ed011ed011ec011ec01bf201bf201bf201bf202c1e02c1e02c1e02c1e06fc806fc806fc806fc801b9301b9301140011400141a0141a010fe010fe014170141700fa200fa2016330163300cb000cb0020ef020ef015160151602c9002c900284b0284b0284a0284a0000000000000000000000d7700d7700d7700d770000000000000000000008cd50668508cd506684,0x27ae027ae01ea201ea2020ff020ff01e2301e23020cd020cd01d5a01d5a022fe022fe016880168802cc602cc6022a4022a4035000350003108031080310703107001e2001e2001e2001e20165201652016520165200c8800c8800c8800c8808cd508cd508cd508cd501d0801d080006a0006a003ae003ae0055900559003410034100871008710085400854009e0009e0002aa002aa002cb002cb0075b0075b00afe00afe0161501615013a4013a4013a4013a400000000000000000000000000000000000000000000000000000000000002898000000289800000]
set_option maxRecDepth 32000 in
def z107Tag : Cache z107TagCode := fromSum (Eq.refl (1+z107TagCode))

def z107M : Nat := (0x2de00000024000003450000006000000322000000620000035b00000064000003390287006500ab000002b9000000ca00000358000000e900000348000000f800000363000001170000038400000136000003930000015500000396000001680000036a0000016a0000034a0000016c000003250000016d000003010000016d <<< 14592)
def z107R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf2f97c3e1eef77abd5e8f4793c9e2f1773b9e0eb7839ddce676395d2e4
def z107TCode := makeCrate true 29723 16 2 z107Tag.val
set_option maxRecDepth 32000 in
def z107T : Cache z107TCode := fromSum (Eq.refl (1+z107TCode))

def z107UCode := makeCrate true 29723 14 4 (fetch false z107M shelves3)
set_option maxRecDepth 32000 in
def z107U : Cache z107UCode := fromSum (Eq.refl (1+z107UCode))

def z107VCode := makeCrate false 29723 12 2 (fetch true z107M shelves0)
set_option maxRecDepth 32000 in
def z107V : Cache z107VCode := fromSum (Eq.refl (1+z107VCode))

def z107B : Bundle := ⟨29723,2,4,2,z107T.val,z107U.val,z107V.val⟩

def z107J := schedule false z107B
set_option maxRecDepth 32000 in
theorem z107P : patrol ⟨3,0,false⟩ ⟨238,241,0,20,0,260⟩ z107M z107R z107B 340209458 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C0 : intervalOK 29723 z107J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C1 : intervalOK 29723 z107J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C2 : intervalOK 29723 z107J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C3 : intervalOK 29723 z107J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C4 : intervalOK 29723 z107J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C5 : intervalOK 29723 z107J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C6 : intervalOK 29723 z107J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C7 : intervalOK 29723 z107J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C8 : intervalOK 29723 z107J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C9 : intervalOK 29723 z107J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C10 : intervalOK 29723 z107J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C11 : intervalOK 29723 z107J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C12 : intervalOK 29723 z107J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C13 : intervalOK 29723 z107J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C14 : intervalOK 29723 z107J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C15 : intervalOK 29723 z107J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C16 : intervalOK 29723 z107J 288000000 306000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C17 : intervalOK 29723 z107J 306000000 324000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z107C18 : intervalOK 29723 z107J 324000000 340209458 = true := by decide +kernel

theorem z107Part0 : Scan 29723 z107J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z107C0) (Scan.part z107C1)) (Scan.join (Scan.part z107C2) (Scan.part z107C3))) (Scan.join (Scan.join (Scan.part z107C4) (Scan.part z107C5)) (Scan.join (Scan.part z107C6) (Scan.part z107C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z107C8) (Scan.part z107C9)) (Scan.join (Scan.part z107C10) (Scan.part z107C11))) (Scan.join (Scan.join (Scan.part z107C12) (Scan.part z107C13)) (Scan.join (Scan.part z107C14) (Scan.part z107C15)))))
theorem z107Part16 : Scan 29723 z107J 288000000 340209458 :=
  (Scan.join (Scan.part z107C16) (Scan.join (Scan.part z107C17) (Scan.part z107C18)))
theorem z107Passed : Scan 29723 z107J 0 340209458 :=
  (Scan.join z107Part0 z107Part16)

def z108TagCode := markedList 1 238 241 20 42 library1 [0x200002000036ab036ab036db036db036e5036e50370a0370a038b5038b5035c7035c70341d0341d03c7d03c7d03fb203fb200c2100c2100c2100c2101bf201bf201bf201bf202c1e0201002c1e0201006fc806fc806fc806fc8011c6011c6008470084700b2c00b2c008380083800b4900b490071d0071d00d2b00d2b005fa005fa0189d0189d00d1500d15025ac025ac02032020320203202032000000000000000000000051b0051b0051b0051b0000000000000000000006685066850668406684,0x20000200003cec03cec03da003da003da903da903def03def03e9003e9003c2103c2103d2203d2204000040000400004000011ed011ed011ec011ec01bf201bf201bf201bf202c5c02c1e02c5c02c1e06fc806fc806fc806fc801b9301b9301140011400141a0141a010fe010fe014170141700fa200fa2016330163300cb000cb0020ef020ef015160151602c9002c900284b0284b0284a0284a0000000000000000000000d7700d7700d7700d7700c880000000c880000008cd508cd508cd508cd5,0x27ae027ae01ea201ea2020ff020ff01e2301e23020cd020cd01d5a01d5a022fe022fe016880168802cc602cc6022a4022a4035000350003108031080310703107001e2001e2001e2001e20165201652016520165201a1000c8801a1000c8808cd508cd508cd508cd501d0801d080006a0006a003ae003ae0055900559003410034100871008710085400854009e0009e0002aa002aa002cb002cb0075b0075b00afe00afe0161501615013a4013a4013a4013a400000000000000000000000000000000000000000000000000000000000002898028980289802898]
set_option maxRecDepth 32000 in
def z108Tag : Cache z108TagCode := fromSum (Eq.refl (1+z108TagCode))

def z108M : Nat := (0x2de00000024000002bf00000025000002a2000000270000028400000029000000000287000000ab000002b9000000ca00000358000000e900000338000000ec00000319000000ed000002f7000000ef000002d6000000f1000002b9000000f1 <<< 14848)
def z108R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7cbe5f0f87bbddeaf57a3d1e4f278bc5dcee783addeea773a5d8e8
def z108TCode := makeCrate true 10103 15 2 z108Tag.val
set_option maxRecDepth 32000 in
def z108T : Cache z108TCode := fromSum (Eq.refl (1+z108TCode))

def z108UCode := makeCrate true 10103 13 4 (fetch false z108M shelves3)
set_option maxRecDepth 32000 in
def z108U : Cache z108UCode := fromSum (Eq.refl (1+z108UCode))

def z108VCode := makeCrate false 10103 12 1 (fetch true z108M shelves0)
set_option maxRecDepth 32000 in
def z108V : Cache z108VCode := fromSum (Eq.refl (1+z108VCode))

def z108B : Bundle := ⟨10103,2,4,1,z108T.val,z108U.val,z108V.val⟩

def z108J := schedule false z108B
set_option maxRecDepth 32000 in
theorem z108P : patrol ⟨3,0,false⟩ ⟨238,241,20,42,0,260⟩ z108M z108R z108B 84178196 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z108C0 : intervalOK 10103 z108J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z108C1 : intervalOK 10103 z108J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z108C2 : intervalOK 10103 z108J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z108C3 : intervalOK 10103 z108J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z108C4 : intervalOK 10103 z108J 72000000 84178196 = true := by decide +kernel

theorem z108Part0 : Scan 10103 z108J 0 84178196 :=
  (Scan.join (Scan.join (Scan.part z108C0) (Scan.part z108C1)) (Scan.join (Scan.part z108C2) (Scan.join (Scan.part z108C3) (Scan.part z108C4))))
theorem z108Passed : Scan 10103 z108J 0 84178196 :=
  z108Part0

def z109TagCode := markedList 1 238 241 42 63 library1 [0x200002000036ab036ab036db036db036e5036e50370a0370a038b5038b5035c7035c70341d0341d03c7d03c7d03fb203fb200c2100c2100c2100c2101bf201bf201bf201bf202c1e02c1e02c1e02c1e06fc806fc806fc806fc8011c6011c6008470084700b2c00b2c008380083800b4900b490071d0071d00d2b00d2b005fa005fa0189d0189d00d1500d15025ac025ac020320203202032020320000000000000000000000d770051b00d770051b0000000000000000000006685066850668406684,0x20000200003cec03cec03da003da003da903da903def03def03e9003e9003c2103c2103d2203d2204000040000400004000011ed011ed011ec011ec01bf201bf201bf201bf202c5c02c5c02c5c02c5c06fc806fc806fc806fc801b9301b9301140011400141a0141a010fe010fe014170141700fa200fa2016330163300cb000cb0020ef020ef015160151602c9002c900284b0284b0284a0284a000000000000000000000165200d770165200d7700c8800c8800c8800c8808cd508cd508cd508cd5,0x27ae027ae01ea201ea2020ff020ff01e2301e23020cd020cd01d5a01d5a022fe022fe016880168802cc602cc6022a4022a4035000350003108031080310703107001e2001e2001e2001e201fb40165201fb30165201a1001a1001a1001a1008cd508cd508cd508cd501d0801d080006a0006a003ae003ae0055900559003410034100871008710085400854009e0009e0002aa002aa002cb002cb0075b0075b00afe00afe0161501615013a4013a4013a4013a400000000000000000000000000000000000000000000000000000000000002898028980289802898]
set_option maxRecDepth 32000 in
def z109Tag : Cache z109TagCode := fromSum (Eq.refl (1+z109TagCode))

def z109M : Nat := (0x42000000002000003f20000000400000000000000000000000000000000000000000000000000000000048c0000014e0000045a000001500000042c0000015 <<< 15043)
def z109R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f8fc7dbedf2f97c3e1eef77abd5e8f4793c9e2f1773b9daed773b1daeb
def z109TCode := makeCrate true 3767 14 4 z109Tag.val
set_option maxRecDepth 32000 in
def z109T : Cache z109TCode := fromSum (Eq.refl (1+z109TCode))

def z109UCode := makeCrate true 3767 11 3 (fetch false z109M shelves3)
set_option maxRecDepth 32000 in
def z109U : Cache z109UCode := fromSum (Eq.refl (1+z109UCode))

def z109VCode := makeCrate false 3767 11 1 (fetch true z109M shelves0)
set_option maxRecDepth 32000 in
def z109V : Cache z109VCode := fromSum (Eq.refl (1+z109VCode))

def z109B : Bundle := ⟨3767,4,3,1,z109T.val,z109U.val,z109V.val⟩

def z109J := schedule false z109B
set_option maxRecDepth 32000 in
theorem z109P : patrol ⟨3,0,false⟩ ⟨238,241,42,63,0,260⟩ z109M z109R z109B 19452788 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z109C0 : intervalOK 3767 z109J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z109C1 : intervalOK 3767 z109J 18000000 19452788 = true := by decide +kernel

theorem z109Part0 : Scan 3767 z109J 0 19452788 :=
  (Scan.join (Scan.part z109C0) (Scan.part z109C1))
theorem z109Passed : Scan 3767 z109J 0 19452788 :=
  z109Part0

def z110R : Nat := 0x8140a030180401feff7f3f9fafd7e3f1f6fb7cbe5f0f87bbddeaf57a3d1e4f278bc5deef773b9daed
set_option maxRecDepth 12000 in
theorem z110None : profileOK ⟨3,0,false⟩ ⟨238,241,63,8192,0,260⟩ 0 z110R = true := by decide +kernel

def z111TagCode := markedList 1 241 243 0 29 library1 [0x31180311802ce102ce102e2702e2702bee02bee02e9602e9602bc702bc702f7302f730259602596035150351502f5a02f5a03bb703bb703a4903a4903a4903a490086400864008630086301fb401fb401fb301fb301a1001a1001a1001a1008cd508cd508cd508cd501db301db300228002280054400544006ed006ed004c0004c00095d0095d009890098900bf500bf5002e6002e6005770057700a0900a0900d3700d370184e0184e013a4013a4013a4013a40000000000000000000000000000000000000000000000000000000000000539a028980539a02898,0x3887038870374503745037fc037fc036e1036e103839038390368803688039a5039a5031c0031c0039d6039d6038a5038a503ea803ea803fcf03fcf03fce03fce00f4800f4800f4800f48023350233502335023350286602866028650286508cd508cd508cd508cd5020a0020a00076b0076b00a5700a5700b7100b71009c5009c500de200de200e1100e1100fa100fa10087a0087a00a5300a5300ee400ee4013bd013bd01ed401ed4017ee017ee017ee017ee000000000000000000000066f0066f0066f0066f000000000000000000000812b0539a0812a0539a]
set_option maxRecDepth 32000 in
def z111Tag : Cache z111TagCode := fromSum (Eq.refl (1+z111TagCode))

def z111M : Nat := (0x6400000004000000720000000ba000006d2000000be0000068a000000c00000000005660000014e000005f60000018e00000754000001cc00000716000001e80000075a000002280000078a00000266000007cc000002a4000007d0000002ca00000764000002ce0000072c000002d0000006d2000002d <<< 14787)
def z111R : Nat := 0x8140a030180401feff7f3f9fafd7dbedf4fa7cbe5eef77b3d9e8f479bcde0f0793b5e2e977ba1d8e7
def z111TCode := makeCrate true 22787 16 2 z111Tag.val
set_option maxRecDepth 32000 in
def z111T : Cache z111TCode := fromSum (Eq.refl (1+z111TCode))

def z111UCode := makeCrate true 22787 14 4 (fetch false z111M shelves3)
set_option maxRecDepth 32000 in
def z111U : Cache z111UCode := fromSum (Eq.refl (1+z111UCode))

def z111VCode := makeCrate false 22787 12 2 (fetch true z111M shelves0)
set_option maxRecDepth 32000 in
def z111V : Cache z111VCode := fromSum (Eq.refl (1+z111VCode))

def z111B : Bundle := ⟨22787,2,4,2,z111T.val,z111U.val,z111V.val⟩

def z111J := schedule false z111B
set_option maxRecDepth 32000 in
theorem z111P : patrol ⟨3,0,false⟩ ⟨241,243,0,29,0,260⟩ z111M z111R z111B 253756032 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C0 : intervalOK 22787 z111J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C1 : intervalOK 22787 z111J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C2 : intervalOK 22787 z111J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C3 : intervalOK 22787 z111J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C4 : intervalOK 22787 z111J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C5 : intervalOK 22787 z111J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C6 : intervalOK 22787 z111J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C7 : intervalOK 22787 z111J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C8 : intervalOK 22787 z111J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C9 : intervalOK 22787 z111J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C10 : intervalOK 22787 z111J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C11 : intervalOK 22787 z111J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C12 : intervalOK 22787 z111J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C13 : intervalOK 22787 z111J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z111C14 : intervalOK 22787 z111J 252000000 253756032 = true := by decide +kernel

theorem z111Part0 : Scan 22787 z111J 0 253756032 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z111C0) (Scan.join (Scan.part z111C1) (Scan.part z111C2))) (Scan.join (Scan.join (Scan.part z111C3) (Scan.part z111C4)) (Scan.join (Scan.part z111C5) (Scan.part z111C6)))) (Scan.join (Scan.join (Scan.join (Scan.part z111C7) (Scan.part z111C8)) (Scan.join (Scan.part z111C9) (Scan.part z111C10))) (Scan.join (Scan.join (Scan.part z111C11) (Scan.part z111C12)) (Scan.join (Scan.part z111C13) (Scan.part z111C14)))))
theorem z111Passed : Scan 22787 z111J 0 253756032 :=
  z111Part0

def z112R : Nat := 0x8140a030180401feff7f3f9fafd7dbedf4fa7cbe5eef77b3d9e8f479bcde0f077bbddcee
set_option maxRecDepth 12000 in
theorem z112None : profileOK ⟨3,0,false⟩ ⟨241,243,29,8192,0,260⟩ 0 z112R = true := by decide +kernel

end
end OrderTriple.Witness
