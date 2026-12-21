import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_12 : checkCellBothSlice inv128Val 18 2 4 ((chunk18.certs.drop 12).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_13 : checkCellBothSlice inv128Val 18 2 4 ((chunk18.certs.drop 13).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_18_p03_ok : ∀ c ∈ (chunk18.certs.drop 12).take 2, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
  (list_take_mem_split 12 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ b_12) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ b_13))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
