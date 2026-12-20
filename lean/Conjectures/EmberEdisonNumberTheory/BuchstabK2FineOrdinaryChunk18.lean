import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Chunk18

open BuchstabSwitchingK2.FiniteSlabs

-- The archived certificate checks all 36 cells with the shared lookup table.
-- With no pruned rows, changing the lookup preserves every cell check.
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk18 : (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk18.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk18.dpTab tml c) := by
  intro tml c hc
  exact ordCellCertOK_congr_noPruned noPruned_ch18 (K2Combined.full18 c hc)
