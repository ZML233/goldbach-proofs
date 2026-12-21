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

def z230TagCode := markedList 1 251 252 0 29 library1 [0x3ec703ec703dcf03dcf03df303df303de303de303de403de403eb803eb803f3e03f3e03dbb03dbb03a8603a8603cef03cef03d5603d5600df900df900df900df90400004000040000400004000040000400004000023d9023d9023d9023d9037e4037e4037e4037e40583c0583c0583c0583c0df8f0df8f0df900df900291b0291b00fa300fa30141f0141f011980119800faa00faa0174b0174b027ec027ec000000000000000000000011c0011c0011c0011c05921059210592005920050960509605096050960000000000000000000001aee01aee01aee01aee00000000000000000000119ab0cd0a119ab0cd09]
set_option maxRecDepth 32000 in
def z230Tag : Cache z230TagCode := fromSum (Eq.refl (1+z230TagCode))

def z230M : Nat := (0xbfc0000005800000b78000000cc00000afc000000d00000000011b00000005c000010f400000090000013500000010c0000127800000128000011b800000130000010f00000013 <<< 15874)
def z230R : Nat := 0x80401feff7ebf5fcfc7ebe5f6f8
def z230TCode := makeCrate true 11699 16 4 z230Tag.val
set_option maxRecDepth 32000 in
def z230T : Cache z230TCode := fromSum (Eq.refl (1+z230TCode))

def z230UCode := makeCrate true 11699 13 3 (fetch false z230M shelves0)
set_option maxRecDepth 32000 in
def z230U : Cache z230UCode := fromSum (Eq.refl (1+z230UCode))

def z230VCode := makeCrate false 11699 12 1 (fetch true z230M shelves3)
set_option maxRecDepth 32000 in
def z230V : Cache z230VCode := fromSum (Eq.refl (1+z230VCode))

def z230B : Bundle := ⟨11699,4,3,1,z230T.val,z230U.val,z230V.val⟩

def z230J := schedule false z230B
set_option maxRecDepth 32000 in
theorem z230P : patrol ⟨0,3,false⟩ ⟨251,252,0,29,0,260⟩ z230M z230R z230B 171741320 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C0 : intervalOK 11699 z230J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C1 : intervalOK 11699 z230J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C2 : intervalOK 11699 z230J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C3 : intervalOK 11699 z230J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C4 : intervalOK 11699 z230J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C5 : intervalOK 11699 z230J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C6 : intervalOK 11699 z230J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C7 : intervalOK 11699 z230J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C8 : intervalOK 11699 z230J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z230C9 : intervalOK 11699 z230J 162000000 171741320 = true := by decide +kernel

theorem z230Part0 : Scan 11699 z230J 0 171741320 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z230C0) (Scan.part z230C1)) (Scan.join (Scan.part z230C2) (Scan.join (Scan.part z230C3) (Scan.part z230C4)))) (Scan.join (Scan.join (Scan.part z230C5) (Scan.part z230C6)) (Scan.join (Scan.part z230C7) (Scan.join (Scan.part z230C8) (Scan.part z230C9)))))
theorem z230Passed : Scan 11699 z230J 0 171741320 :=
  z230Part0

def z231R : Nat := 0x80401feff7ebf5f8fc
set_option maxRecDepth 12000 in
theorem z231None : profileOK ⟨0,3,false⟩ ⟨251,252,29,8192,0,260⟩ 0 z231R = true := by decide +kernel

def z232TagCode := markedList 1 252 253 0 24 library1 [0x31700317001dab01dab020d0020d001e4a01e4a018f5018f50244f0244f032be032be0020e0020e0020e0020e00534005340053400534069ff069ff069ff069ff06210062100620f0620f003c5003c5003c5003c502ca402ca402ca402ca40190f0190f0190f0190f119ab119ab119ab119ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005130000000513000000]
set_option maxRecDepth 32000 in
def z232Tag : Cache z232TagCode := fromSum (Eq.refl (1+z232TagCode))

def z232M : Nat := (0x1900000000a0000017f800000188000016f0000001980000000024f8000000b000002360000001100000285800000210000026a000000240000024f000000250000023700000025 <<< 15937)
def z232R : Nat := 0x201007f3f9fefd7f3e9f8f9
def z232TCode := makeCrate true 12263 16 4 z232Tag.val
set_option maxRecDepth 32000 in
def z232T : Cache z232TCode := fromSum (Eq.refl (1+z232TCode))

def z232UCode := makeCrate true 12263 13 3 (fetch false z232M shelves0)
set_option maxRecDepth 32000 in
def z232U : Cache z232UCode := fromSum (Eq.refl (1+z232UCode))

def z232VCode := makeCrate false 12263 12 1 (fetch true z232M shelves3)
set_option maxRecDepth 32000 in
def z232V : Cache z232VCode := fromSum (Eq.refl (1+z232VCode))

def z232B : Bundle := ⟨12263,4,3,1,z232T.val,z232U.val,z232V.val⟩

def z232J := schedule false z232B
set_option maxRecDepth 32000 in
theorem z232P : patrol ⟨0,3,false⟩ ⟨252,253,0,24,0,260⟩ z232M z232R z232B 187280536 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C0 : intervalOK 12263 z232J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C1 : intervalOK 12263 z232J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C2 : intervalOK 12263 z232J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C3 : intervalOK 12263 z232J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C4 : intervalOK 12263 z232J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C5 : intervalOK 12263 z232J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C6 : intervalOK 12263 z232J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C7 : intervalOK 12263 z232J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C8 : intervalOK 12263 z232J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C9 : intervalOK 12263 z232J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z232C10 : intervalOK 12263 z232J 180000000 187280536 = true := by decide +kernel

theorem z232Part0 : Scan 12263 z232J 0 187280536 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z232C0) (Scan.part z232C1)) (Scan.join (Scan.part z232C2) (Scan.join (Scan.part z232C3) (Scan.part z232C4)))) (Scan.join (Scan.join (Scan.part z232C5) (Scan.join (Scan.part z232C6) (Scan.part z232C7))) (Scan.join (Scan.part z232C8) (Scan.join (Scan.part z232C9) (Scan.part z232C10)))))
theorem z232Passed : Scan 12263 z232J 0 187280536 :=
  z232Part0

def z233R : Nat := 0x201007f3f9fafd
set_option maxRecDepth 12000 in
theorem z233None : profileOK ⟨0,3,false⟩ ⟨252,253,24,8192,0,260⟩ 0 z233R = true := by decide +kernel

def z234TagCode := markedList 1 253 254 0 20 library1 [0x39150391502ba302ba302d8602d8602ce602ce6027cc027cc02f2b02f2b039620396200560005600055f0055f0098a0098a0098a0098a0776d0776d0776d0776d07494074940749407494010c8010c8010c7010c703f6803f6803f6703f670341f0341f0341f0341f119ab119ab119ab119ab00083000830008300083000000000000000000000000000000000000000000000000000000000000000000000000000000000a734051300a73305130]
set_option maxRecDepth 32000 in
def z234Tag : Cache z234TagCode := fromSum (Eq.refl (1+z234TagCode))

def z234M : Nat := (0x13980000009800001900000000a00000000000000000000000002698000000a0000024f8000000b000002360000000b0000021e8000000b <<< 16129)
def z234R : Nat := 0x1feff803f9fefc
def z234TCode := makeCrate true 11003 16 5 z234Tag.val
set_option maxRecDepth 32000 in
def z234T : Cache z234TCode := fromSum (Eq.refl (1+z234TCode))

def z234UCode := makeCrate true 11003 13 1 (fetch false z234M shelves0)
set_option maxRecDepth 32000 in
def z234U : Cache z234UCode := fromSum (Eq.refl (1+z234UCode))

def z234VCode := makeCrate false 11003 11 2 (fetch true z234M shelves3)
set_option maxRecDepth 32000 in
def z234V : Cache z234VCode := fromSum (Eq.refl (1+z234VCode))

def z234B : Bundle := ⟨11003,5,1,2,z234T.val,z234U.val,z234V.val⟩

def z234J := schedule false z234B
set_option maxRecDepth 32000 in
theorem z234P : patrol ⟨0,3,false⟩ ⟨253,254,0,20,0,260⟩ z234M z234R z234B 63399286 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z234C0 : intervalOK 11003 z234J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z234C1 : intervalOK 11003 z234J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z234C2 : intervalOK 11003 z234J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z234C3 : intervalOK 11003 z234J 54000000 63399286 = true := by decide +kernel

theorem z234Part0 : Scan 11003 z234J 0 63399286 :=
  (Scan.join (Scan.join (Scan.part z234C0) (Scan.part z234C1)) (Scan.join (Scan.part z234C2) (Scan.part z234C3)))
theorem z234Passed : Scan 11003 z234J 0 63399286 :=
  z234Part0

def z235R : Nat := 0x7fbfdfcfe
set_option maxRecDepth 12000 in
theorem z235None : profileOK ⟨0,3,false⟩ ⟨253,254,20,8192,0,260⟩ 0 z235R = true := by decide +kernel

def z236TagCode := markedList 1 254 255 0 16 library1 [0x3dc403dc403672036720381f0381f0369403694032f9032f9036a1036a103c6103c61008e4008e4008e3008e300e2300e2300e2200e2207d5007d5007d4f07d4f07f9e07f9e07f9d07f9d01e9001e9001e9001e900466b0466b0466b0466b050cb050cb050cb050cb119ab119ab119ab119ab006f0006f0006ef006ef008950089500894008940000000000000000000000cde00cde00cde00cde00000000000000000000102550a734102540a733]
set_option maxRecDepth 32000 in
def z236Tag : Cache z236TagCode := fromSum (Eq.refl (1+z236TagCode))

def z236M : Nat := (0xa3c00000044000009cc0000004c0000000000000000000000000f20000000480000134c000000500000127c00000050000011b00000005 <<< 16194)
def z236R : Nat := 0x80bfe00fd
def z236TCode := makeCrate true 17519 16 3 z236Tag.val
set_option maxRecDepth 32000 in
def z236T : Cache z236TCode := fromSum (Eq.refl (1+z236TCode))

def z236UCode := makeCrate true 17519 13 1 (fetch false z236M shelves0)
set_option maxRecDepth 32000 in
def z236U : Cache z236UCode := fromSum (Eq.refl (1+z236UCode))

def z236VCode := makeCrate false 17519 11 1 (fetch true z236M shelves3)
set_option maxRecDepth 32000 in
def z236V : Cache z236VCode := fromSum (Eq.refl (1+z236VCode))

def z236B : Bundle := ⟨17519,3,1,1,z236T.val,z236U.val,z236V.val⟩

def z236J := schedule false z236B
set_option maxRecDepth 32000 in
theorem z236P : patrol ⟨0,3,false⟩ ⟨254,255,0,16,0,260⟩ z236M z236R z236B 67378074 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z236C0 : intervalOK 17519 z236J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z236C1 : intervalOK 17519 z236J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z236C2 : intervalOK 17519 z236J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z236C3 : intervalOK 17519 z236J 54000000 67378074 = true := by decide +kernel

theorem z236Part0 : Scan 17519 z236J 0 67378074 :=
  (Scan.join (Scan.join (Scan.part z236C0) (Scan.part z236C1)) (Scan.join (Scan.part z236C2) (Scan.part z236C3)))
theorem z236Passed : Scan 17519 z236J 0 67378074 :=
  z236Part0

def z237R : Nat := 0x1feff
set_option maxRecDepth 12000 in
theorem z237None : profileOK ⟨0,3,false⟩ ⟨254,255,16,8192,0,260⟩ 0 z237R = true := by decide +kernel

def z238TagCode := markedList 1 255 256 0 12 library1 [0x3faf03faf03eaa03eaa03ec703ec703d2303d2303a1303a1303d1d03d1d03f5c03f5c00c9d00c9d00c9d00c9d0119b0119b0119b0119b080000800008000080000800008000080000800002d2b02d2b02d2b02d2b0466b0466b0466b0466b06f2b06f2b06f2b06f2b119ab119ab119ab119ab00dbe00dbe00dbe00dbe0133d0133d0133d0133d00000000000000000000021ee021ee021ed021ed00000000000000000000162e110255162e110254]
set_option maxRecDepth 32000 in
def z238Tag : Cache z238TagCode := fromSum (Eq.refl (1+z238TagCode))

def z238M : Nat := (0x14780000008800000000000000000000000000000000000000001e400000009000001cf00000009000001bb80000009 <<< 16257)
def z238R : Nat := 0x202fe
def z238TCode := makeCrate true 8543 16 6 z238Tag.val
set_option maxRecDepth 32000 in
def z238T : Cache z238TCode := fromSum (Eq.refl (1+z238TCode))

def z238UCode := makeCrate true 8543 12 2 (fetch false z238M shelves0)
set_option maxRecDepth 32000 in
def z238U : Cache z238UCode := fromSum (Eq.refl (1+z238UCode))

def z238VCode := makeCrate false 8543 10 1 (fetch true z238M shelves3)
set_option maxRecDepth 32000 in
def z238V : Cache z238VCode := fromSum (Eq.refl (1+z238VCode))

def z238B : Bundle := ⟨8543,6,2,1,z238T.val,z238U.val,z238V.val⟩

def z238J := schedule false z238B
set_option maxRecDepth 32000 in
theorem z238P : patrol ⟨0,3,false⟩ ⟨255,256,0,12,0,260⟩ z238M z238R z238B 34394118 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z238C0 : intervalOK 8543 z238J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z238C1 : intervalOK 8543 z238J 18000000 34394118 = true := by decide +kernel

theorem z238Part0 : Scan 8543 z238J 0 34394118 :=
  (Scan.join (Scan.part z238C0) (Scan.part z238C1))
theorem z238Passed : Scan 8543 z238J 0 34394118 :=
  z238Part0

theorem z239Tail : beyond ⟨0,3,false⟩ ⟨255,256,12,8192,0,260⟩ = true := by decide +kernel

theorem z240Tail : beyond ⟨0,3,false⟩ ⟨256,260,0,8192,0,260⟩ = true := by decide +kernel

end
end OrderTriple.Witness
