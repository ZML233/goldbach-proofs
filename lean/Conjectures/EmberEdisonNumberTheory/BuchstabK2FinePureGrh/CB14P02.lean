import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk14

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem b_24 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 24).take 1) [] = true := by decide +kernel
private theorem b_25 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 25).take 1) [] = true := by decide +kernel
private theorem b_26 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 26).take 1) [] = true := by decide +kernel
private theorem b_27 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 27).take 1) [] = true := by decide +kernel
private theorem b_28 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 28).take 1) [] = true := by decide +kernel
private theorem b_29 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 29).take 1) [] = true := by decide +kernel
private theorem b_30 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 30).take 1) [] = true := by decide +kernel
private theorem b_31 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 31).take 1) [] = true := by decide +kernel
private theorem b_32 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 32).take 1) [] = true := by decide +kernel
private theorem b_33 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 33).take 1) [] = true := by decide +kernel
private theorem b_34 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 34).take 1) [] = true := by decide +kernel
private theorem b_35 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 35).take 1) [] = true := by decide +kernel
private theorem b_36 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 36).take 1) [] = true := by decide +kernel
private theorem b_37 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 37).take 1) [] = true := by decide +kernel
private theorem b_38 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 38).take 1) [] = true := by decide +kernel
private theorem b_39 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 39).take 1) [] = true := by decide +kernel
private theorem b_40 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 40).take 1) [] = true := by decide +kernel
private theorem b_41 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 41).take 1) [] = true := by decide +kernel
private theorem b_42 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 42).take 1) [] = true := by decide +kernel
private theorem b_43 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 43).take 1) [] = true := by decide +kernel
private theorem b_44 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 44).take 1) [] = true := by decide +kernel
private theorem b_45 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 45).take 1) [] = true := by decide +kernel
private theorem b_46 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 46).take 1) [] = true := by decide +kernel
private theorem b_47 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 47).take 1) [] = true := by decide +kernel
private theorem b_48 : checkCellBothSlice inv128Val 14 8 8 ((chunk14.certs.drop 48).take 1) [] = true := by decide +kernel

theorem cellBoth_14_p02_ok : ∀ c ∈ (chunk14.certs.drop 24).take 25, CellCheckValid inv128Val 14 c ∧ CellSmoothedF1RoundedValid inv128Val 14 c :=
  (list_take_mem_split 24 12 13 (list_take_mem_split 24 6 6 (list_take_mem_split 24 3 3 (list_take_mem_split 24 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_24) (list_take_mem_split 25 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_25) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_26))) (list_take_mem_split 27 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_27) (list_take_mem_split 28 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_28) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_29)))) (list_take_mem_split 30 3 3 (list_take_mem_split 30 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_30) (list_take_mem_split 31 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_31) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_32))) (list_take_mem_split 33 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_33) (list_take_mem_split 34 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_34) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_35))))) (list_take_mem_split 36 6 7 (list_take_mem_split 36 3 3 (list_take_mem_split 36 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_36) (list_take_mem_split 37 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_37) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_38))) (list_take_mem_split 39 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_39) (list_take_mem_split 40 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_40) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_41)))) (list_take_mem_split 42 3 4 (list_take_mem_split 42 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_42) (list_take_mem_split 43 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_43) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_44))) (list_take_mem_split 45 2 2 (list_take_mem_split 45 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_45) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_46)) (list_take_mem_split 47 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_47) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_48))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
