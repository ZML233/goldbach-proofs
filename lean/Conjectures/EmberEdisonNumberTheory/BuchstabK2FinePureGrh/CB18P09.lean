import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_26 : checkCellBothSlice inv128Val 18 4 16 ((chunk18.certs.drop 26).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_18_p09_ok : ∀ c ∈ (chunk18.certs.drop 26).take 1, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
  (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 15) ⟨32, rfl⟩ ⟨8, rfl⟩ b_26)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
