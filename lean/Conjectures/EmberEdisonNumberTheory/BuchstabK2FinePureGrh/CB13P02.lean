import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk13

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem b_29 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 29).take 1) [] = true := by decide +kernel
private theorem b_30 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 30).take 1) [] = true := by decide +kernel
private theorem b_31 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 31).take 1) [] = true := by decide +kernel
private theorem b_32 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 32).take 1) [] = true := by decide +kernel
private theorem b_33 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 33).take 1) [] = true := by decide +kernel
private theorem b_34 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 34).take 1) [] = true := by decide +kernel
private theorem b_35 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 35).take 1) [] = true := by decide +kernel
private theorem b_36 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 36).take 1) [] = true := by decide +kernel
private theorem b_37 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 37).take 1) [] = true := by decide +kernel
private theorem b_38 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 38).take 1) [] = true := by decide +kernel
private theorem b_39 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 39).take 1) [] = true := by decide +kernel
private theorem b_40 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 40).take 1) [] = true := by decide +kernel
private theorem b_41 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 41).take 1) [] = true := by decide +kernel
private theorem b_42 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 42).take 1) [] = true := by decide +kernel
private theorem b_43 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 43).take 1) [] = true := by decide +kernel
private theorem b_44 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 44).take 1) [] = true := by decide +kernel
private theorem b_45 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 45).take 1) [] = true := by decide +kernel
private theorem b_46 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 46).take 1) [] = true := by decide +kernel
private theorem b_47 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 47).take 1) [] = true := by decide +kernel
private theorem b_48 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 48).take 1) [] = true := by decide +kernel
private theorem b_49 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 49).take 1) [] = true := by decide +kernel
private theorem b_50 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 50).take 1) [] = true := by decide +kernel
private theorem b_51 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 51).take 1) [] = true := by decide +kernel
private theorem b_52 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 52).take 1) [] = true := by decide +kernel
private theorem b_53 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 53).take 1) [] = true := by decide +kernel
private theorem b_54 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 54).take 1) [] = true := by decide +kernel
private theorem b_55 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 55).take 1) [] = true := by decide +kernel
private theorem b_56 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 56).take 1) [] = true := by decide +kernel
private theorem b_57 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 57).take 1) [] = true := by decide +kernel

theorem cellBoth_13_p02_ok : ∀ c ∈ (chunk13.certs.drop 29).take 29, CellCheckValid inv128Val 13 c ∧ CellSmoothedF1RoundedValid inv128Val 13 c :=
  (list_take_mem_split 29 14 15 (list_take_mem_split 29 7 7 (list_take_mem_split 29 3 4 (list_take_mem_split 29 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_29) (list_take_mem_split 30 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_30) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_31))) (list_take_mem_split 32 2 2 (list_take_mem_split 32 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_32) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_33)) (list_take_mem_split 34 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_34) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_35)))) (list_take_mem_split 36 3 4 (list_take_mem_split 36 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_36) (list_take_mem_split 37 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_37) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_38))) (list_take_mem_split 39 2 2 (list_take_mem_split 39 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_39) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_40)) (list_take_mem_split 41 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_41) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_42))))) (list_take_mem_split 43 7 8 (list_take_mem_split 43 3 4 (list_take_mem_split 43 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_43) (list_take_mem_split 44 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_44) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_45))) (list_take_mem_split 46 2 2 (list_take_mem_split 46 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_46) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_47)) (list_take_mem_split 48 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_48) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_49)))) (list_take_mem_split 50 4 4 (list_take_mem_split 50 2 2 (list_take_mem_split 50 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_50) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_51)) (list_take_mem_split 52 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_52) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_53))) (list_take_mem_split 54 2 2 (list_take_mem_split 54 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_54) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_55)) (list_take_mem_split 56 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_56) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_57))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
