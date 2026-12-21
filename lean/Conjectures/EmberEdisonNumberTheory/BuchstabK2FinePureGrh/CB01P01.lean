import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk01

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem b_0 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 0).take 4) ((missIds_01.drop 0).take 4) = true := by decide +kernel
private theorem b_4 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 4).take 4) ((missIds_01.drop 4).take 4) = true := by decide +kernel
private theorem b_8 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 8).take 4) ((missIds_01.drop 8).take 4) = true := by decide +kernel
private theorem b_12 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 12).take 4) ((missIds_01.drop 12).take 4) = true := by decide +kernel
private theorem b_16 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 16).take 4) ((missIds_01.drop 16).take 4) = true := by decide +kernel
private theorem b_20 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 20).take 4) ((missIds_01.drop 20).take 4) = true := by decide +kernel
private theorem b_24 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 24).take 4) ((missIds_01.drop 24).take 4) = true := by decide +kernel
private theorem b_28 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 28).take 4) ((missIds_01.drop 28).take 4) = true := by decide +kernel
private theorem b_32 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 32).take 4) ((missIds_01.drop 32).take 4) = true := by decide +kernel
private theorem b_36 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 36).take 4) ((missIds_01.drop 36).take 4) = true := by decide +kernel
private theorem b_40 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 40).take 3) ((missIds_01.drop 40).take 3) = true := by decide +kernel
private theorem b_43 : checkCellBothSlice inv128Val 1 64 64 ((chunk01.certs.drop 43).take 2) ((missIds_01.drop 43).take 2) = true := by decide +kernel
private theorem b_45 : checkCellBothSlice inv128Val 1 32 64 ((chunk01.certs.drop 45).take 3) ((missIds_01.drop 45).take 3) = true := by decide +kernel
private theorem b_48 : checkCellBothSlice inv128Val 1 64 64 ((chunk01.certs.drop 48).take 1) ((missIds_01.drop 48).take 1) = true := by decide +kernel
private theorem b_49 : checkCellBothSlice inv128Val 1 64 128 ((chunk01.certs.drop 49).take 2) ((missIds_01.drop 49).take 2) = true := by decide +kernel

theorem cellBoth_01_p01_ok : ∀ c ∈ (chunk01.certs.drop 0).take 51, CellCheckValid inv128Val 1 c ∧ CellSmoothedF1RoundedValid inv128Val 1 c :=
  (list_take_mem_split 0 28 23 (list_take_mem_split 0 12 16 (list_take_mem_split 0 4 8 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_0) (list_take_mem_split 4 4 4 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_4) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_8))) (list_take_mem_split 12 8 8 (list_take_mem_split 12 4 4 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_12) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_16)) (list_take_mem_split 20 4 4 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_20) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_24)))) (list_take_mem_split 28 15 8 (list_take_mem_split 28 8 7 (list_take_mem_split 28 4 4 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_28) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_32)) (list_take_mem_split 36 4 3 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_36) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_40))) (list_take_mem_split 43 5 3 (list_take_mem_split 43 2 3 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ b_43) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ b_45)) (list_take_mem_split 48 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ b_48) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ b_49)))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
