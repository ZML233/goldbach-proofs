import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk17
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17Slice1 : (∀ c ∈ (BuchstabSwitchingK2.FiniteSlabs.chunk17.certs.drop 0).take 18,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk17.dpTab (fun _ => 0) c) := by
  intro c hc
  rw [List.drop_zero] at hc
  exact Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17 (fun _ => 0) c
    (List.mem_of_mem_take hc)
