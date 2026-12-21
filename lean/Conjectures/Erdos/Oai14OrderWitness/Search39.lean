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

def z212TagCode := markedList 1 242 243 0 46 library1 [0x3887038870374503745037fc037fc036e1036e103839038390368803688039a5039a5031c0031c0039d6039d6038a5038a503ea803ea803fcf03fcf03fce03fce00f4800f4800f4800f48023350233502335023350379602866037960286508cd508cd508cd508cd5020a0020a00076b0076b00a5700a5700b7100b71009c5009c500de200de200e1100e1100fa100fa10087a0087a00a5300a5300ee400ee4013bd013bd01ed401ed4017ee017ee017ee017ee000000000000000000000066f0066f0066f0066f000000000000000000000812b0539a0812a0539a]
set_option maxRecDepth 32000 in
def z212Tag : Cache z212TagCode := fromSum (Eq.refl (1+z212TagCode))

def z212M : Nat := (0x2070000002500000250000000420000027b025800680007030902ff00a4002602f302de00a6003300000345000000520000032200000060000003dc0000007f0000041d0000009e0000040f000000ad00000467000000cc0000056e000000eb000005870000010a0000057c0000011d000005570000011f0000051b0000011f <<< 14848)
def z212R : Nat := 0x2050280c0601007fbfdfcfe7ebf5f6fb7d3e9f2f97bbddecf67a3d1ecf37a3c1e4ed783a5dae8
def z212TCode := makeCrate true 17627 15 2 z212Tag.val
set_option maxRecDepth 32000 in
def z212T : Cache z212TCode := fromSum (Eq.refl (1+z212TCode))

def z212UCode := makeCrate true 17627 14 5 (fetch false z212M shelves0)
set_option maxRecDepth 32000 in
def z212U : Cache z212UCode := fromSum (Eq.refl (1+z212UCode))

def z212VCode := makeCrate false 17627 12 2 (fetch true z212M shelves3)
set_option maxRecDepth 32000 in
def z212V : Cache z212VCode := fromSum (Eq.refl (1+z212VCode))

def z212B : Bundle := ⟨17627,2,5,2,z212T.val,z212U.val,z212V.val⟩

def z212J := schedule false z212B
set_option maxRecDepth 32000 in
theorem z212P : patrol ⟨0,3,false⟩ ⟨242,243,0,46,0,260⟩ z212M z212R z212B 301668478 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C0 : intervalOK 17627 z212J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C1 : intervalOK 17627 z212J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C2 : intervalOK 17627 z212J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C3 : intervalOK 17627 z212J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C4 : intervalOK 17627 z212J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C5 : intervalOK 17627 z212J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C6 : intervalOK 17627 z212J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C7 : intervalOK 17627 z212J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C8 : intervalOK 17627 z212J 144000000 162000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C9 : intervalOK 17627 z212J 162000000 180000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C10 : intervalOK 17627 z212J 180000000 198000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C11 : intervalOK 17627 z212J 198000000 216000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C12 : intervalOK 17627 z212J 216000000 234000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C13 : intervalOK 17627 z212J 234000000 252000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C14 : intervalOK 17627 z212J 252000000 270000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C15 : intervalOK 17627 z212J 270000000 288000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z212C16 : intervalOK 17627 z212J 288000000 301668478 = true := by decide +kernel

theorem z212Part0 : Scan 17627 z212J 0 288000000 :=
  (Scan.join (Scan.join (Scan.join (Scan.join (Scan.part z212C0) (Scan.part z212C1)) (Scan.join (Scan.part z212C2) (Scan.part z212C3))) (Scan.join (Scan.join (Scan.part z212C4) (Scan.part z212C5)) (Scan.join (Scan.part z212C6) (Scan.part z212C7)))) (Scan.join (Scan.join (Scan.join (Scan.part z212C8) (Scan.part z212C9)) (Scan.join (Scan.part z212C10) (Scan.part z212C11))) (Scan.join (Scan.join (Scan.part z212C12) (Scan.part z212C13)) (Scan.join (Scan.part z212C14) (Scan.part z212C15)))))
theorem z212Part16 : Scan 17627 z212J 288000000 301668478 :=
  (Scan.part z212C16)
theorem z212Passed : Scan 17627 z212J 0 301668478 :=
  (Scan.join z212Part0 z212Part16)

def z213TagCode := markedList 1 242 243 46 89 library1 [0x3887038870374503745037fc037fc036e1036e103839038390368803688039a5039a5031c0031c0039d6039d6038a5038a503ea803ea803fcf03fcf03fce03fce0169500f480169500f48023350233502335023350379603796037960379608cd508cd508cd508cd5020a0020a00076b0076b00a5700a5700b7100b71009c5009c500de200de200e1100e1100fa100fa10087a0087a00a5300a5300ee400ee401724013bd0223b01ed401d42017ee01d42017ee00000000000000000000010f70066f010f70066f000000000000000000000812b0812b0812a0812a]
set_option maxRecDepth 32000 in
def z213Tag : Cache z213TagCode := fromSum (Eq.refl (1+z213TagCode))

def z213M : Nat := (0x40e0000004a000003e20000004e0000000004b00000000e000005fe0000004c000005bc000000500000057e00000050000005440000005 <<< 15427)
def z213R : Nat := 0x8140a030180401feff7f3f9fafd7dbedf4fa7cbe5eef77b3d9e8f47b3cde8f1
def z213TCode := makeCrate true 4139 14 6 z213Tag.val
set_option maxRecDepth 32000 in
def z213T : Cache z213TCode := fromSum (Eq.refl (1+z213TCode))

def z213UCode := makeCrate true 4139 12 2 (fetch false z213M shelves0)
set_option maxRecDepth 32000 in
def z213U : Cache z213UCode := fromSum (Eq.refl (1+z213UCode))

def z213VCode := makeCrate false 4139 10 1 (fetch true z213M shelves3)
set_option maxRecDepth 32000 in
def z213V : Cache z213VCode := fromSum (Eq.refl (1+z213VCode))

def z213B : Bundle := ⟨4139,6,2,1,z213T.val,z213U.val,z213V.val⟩

def z213J := schedule false z213B
set_option maxRecDepth 32000 in
theorem z213P : patrol ⟨0,3,false⟩ ⟨242,243,46,89,0,260⟩ z213M z213R z213B 37830460 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z213C0 : intervalOK 4139 z213J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z213C1 : intervalOK 4139 z213J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z213C2 : intervalOK 4139 z213J 36000000 37830460 = true := by decide +kernel

theorem z213Part0 : Scan 4139 z213J 0 37830460 :=
  (Scan.join (Scan.part z213C0) (Scan.join (Scan.part z213C1) (Scan.part z213C2)))
theorem z213Passed : Scan 4139 z213J 0 37830460 :=
  z213Part0

def z214R : Nat := 0x8140a030180401feff7f3f9fafd7dbedf4fa7cbe5eef77b3d9eaf5
set_option maxRecDepth 12000 in
theorem z214None : profileOK ⟨0,3,false⟩ ⟨242,243,89,8192,0,260⟩ 0 z214R = true := by decide +kernel

def z215TagCode := markedList 1 243 244 0 42 library1 [0x3d4903d4903ddc03ddc03def03def03db103db103e1903e1903dfe03dfe03eb303eb303a5603a5603eae03eae03f5203f520400004000040000400004000040000169501695016950169502335023350233502335037e403796037e40379608cd508cd508cd508cd5025f8025f8010ac010ac0134d0134d013c5013c50128b0128b01572015720162001620017f3017f3012cc012cc010c9010c9014d6014d601d2001d2002784027840222102221022200222000000000000000000000010f7010f7010f7010f700fc90000000fc9000000b1710812b0b1700812a]
set_option maxRecDepth 32000 in
def z215Tag : Cache z215TagCode := fromSum (Eq.refl (1+z215TagCode))

def z215M : Nat := (0x21e00000023000002690000004000000298027300660005027b032000680024000002ff000000310000036900000050000003450000005e000003c70000007d000004490000009d0000041d0000009f000003ee000000a1000003c4000000a1 <<< 15168)
def z215R : Nat := 0x2050280c0601007fbfdfcfe7e3f1f6fb7d3e9f0f87bbddeaf57bbd1eaf179bb9e2ed
def z215TCode := makeCrate true 22247 16 2 z215Tag.val
set_option maxRecDepth 32000 in
def z215T : Cache z215TCode := fromSum (Eq.refl (1+z215TCode))

def z215UCode := makeCrate true 22247 14 3 (fetch false z215M shelves0)
set_option maxRecDepth 32000 in
def z215U : Cache z215UCode := fromSum (Eq.refl (1+z215UCode))

def z215VCode := makeCrate false 22247 12 2 (fetch true z215M shelves3)
set_option maxRecDepth 32000 in
def z215V : Cache z215VCode := fromSum (Eq.refl (1+z215VCode))

def z215B : Bundle := ⟨22247,2,3,2,z215T.val,z215U.val,z215V.val⟩

def z215J := schedule false z215B
set_option maxRecDepth 32000 in
theorem z215P : patrol ⟨0,3,false⟩ ⟨243,244,0,42,0,260⟩ z215M z215R z215B 158354146 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z215C0 : intervalOK 22247 z215J 0 18000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z215C1 : intervalOK 22247 z215J 18000000 36000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z215C2 : intervalOK 22247 z215J 36000000 54000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z215C3 : intervalOK 22247 z215J 54000000 72000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z215C4 : intervalOK 22247 z215J 72000000 90000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z215C5 : intervalOK 22247 z215J 90000000 108000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z215C6 : intervalOK 22247 z215J 108000000 126000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z215C7 : intervalOK 22247 z215J 126000000 144000000 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z215C8 : intervalOK 22247 z215J 144000000 158354146 = true := by decide +kernel

theorem z215Part0 : Scan 22247 z215J 0 158354146 :=
  (Scan.join (Scan.join (Scan.join (Scan.part z215C0) (Scan.part z215C1)) (Scan.join (Scan.part z215C2) (Scan.part z215C3))) (Scan.join (Scan.join (Scan.part z215C4) (Scan.part z215C5)) (Scan.join (Scan.part z215C6) (Scan.join (Scan.part z215C7) (Scan.part z215C8)))))
theorem z215Passed : Scan 22247 z215J 0 158354146 :=
  z215Part0

def z216TagCode := markedList 1 243 244 42 63 library1 [0x3d4903d4903ddc03ddc03def03def03db103db103e1903e1903dfe03dfe03eb303eb303a5603a5603eae03eae03f5203f520400004000040000400004000040000169501695016950169502335023350233502335037e4037e4037e4037e408cd508cd508cd508cd5025f8025f8010ac010ac0134d0134d013c5013c50128b0128b01572015720162001620017f3017f3012cc012cc010c9010c9014d6014d601d2001d200278402784022210222102220022200000000000000000000001c1f010f701c1f010f700fc900fc900fc900fc90b1710b1710b1700b170]
set_option maxRecDepth 32000 in
def z216Tag : Cache z216TagCode := fromSum (Eq.refl (1+z216TagCode))

def z216M : Nat := (0x10f0000001180000103800000128000000001398000000280000190000000120000017f800000130000016f000000130000015f80000013 <<< 15489)
def z216R : Nat := 0x2050280c0601007fbfdfcfe7e3f1f6fb7d3e9f0f87bbddeaf57bbd1eaf2
def z216TCode := makeCrate true 3203 13 2 z216Tag.val
set_option maxRecDepth 32000 in
def z216T : Cache z216TCode := fromSum (Eq.refl (1+z216TCode))

def z216UCode := makeCrate true 3203 12 3 (fetch false z216M shelves0)
set_option maxRecDepth 32000 in
def z216U : Cache z216UCode := fromSum (Eq.refl (1+z216UCode))

def z216VCode := makeCrate false 3203 11 1 (fetch true z216M shelves3)
set_option maxRecDepth 32000 in
def z216V : Cache z216VCode := fromSum (Eq.refl (1+z216VCode))

def z216B : Bundle := ⟨3203,2,3,1,z216T.val,z216U.val,z216V.val⟩

def z216J := schedule false z216B
set_option maxRecDepth 32000 in
theorem z216P : patrol ⟨0,3,false⟩ ⟨243,244,42,63,0,260⟩ z216M z216R z216B 17027148 = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem z216C0 : intervalOK 3203 z216J 0 17027148 = true := by decide +kernel

theorem z216Part0 : Scan 3203 z216J 0 17027148 :=
  (Scan.part z216C0)
theorem z216Passed : Scan 3203 z216J 0 17027148 :=
  z216Part0

def z217R : Nat := 0x8140a030180401feff7f3f9f8fc7dbedf4fa7c3e1eef77abd5e8f4
set_option maxRecDepth 12000 in
theorem z217None : profileOK ⟨0,3,false⟩ ⟨243,244,63,8192,0,260⟩ 0 z217R = true := by decide +kernel

end
end OrderTriple.Witness
