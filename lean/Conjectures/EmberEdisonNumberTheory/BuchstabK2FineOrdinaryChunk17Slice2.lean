import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17Slice2 : (∀ c ∈ (BuchstabSwitchingK2.FiniteSlabs.chunk17.certs.drop 18).take 17,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk17.dpTab (fun _ => 0) c) := by
  intro c hc
  exact Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17
    (fun _ => 0) c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
