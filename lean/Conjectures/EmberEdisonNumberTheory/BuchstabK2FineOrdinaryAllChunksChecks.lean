import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.CoverBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTreeMaxLogData.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TreeMaxLogData
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk09
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk10
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk11
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk12
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk13
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk14
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk15
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Chunk16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Chunk17
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

theorem full1 : ChunkOK chunk01 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk01

theorem full2 : ChunkOK chunk02 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk02

theorem full3 : ChunkOK chunk03 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk03 sharedTreeMaxLogTab.get

theorem full4 : ChunkOK chunk04 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk04 sharedTreeMaxLogTab.get

theorem full5 : ChunkOK chunk05 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk05 sharedTreeMaxLogTab.get

theorem full6 : ChunkOK chunk06 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk06 sharedTreeMaxLogTab.get

theorem full7 : ChunkOK chunk07 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk07 sharedTreeMaxLogTab.get

theorem full8 : ChunkOK chunk08 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk08 sharedTreeMaxLogTab.get

theorem full9 : ChunkOK chunk09 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk09 sharedTreeMaxLogTab.get

theorem full10 : ChunkOK chunk10 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk10 sharedTreeMaxLogTab.get

theorem full11 : ChunkOK chunk11 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk11 sharedTreeMaxLogTab.get

theorem full12 : ChunkOK chunk12 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk12 sharedTreeMaxLogTab.get

theorem full13 : ChunkOK chunk13 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk13 sharedTreeMaxLogTab.get

theorem full14 : ChunkOK chunk14 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk14 sharedTreeMaxLogTab.get

theorem full15 : ChunkOK chunk15 :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk15 sharedTreeMaxLogTab.get

theorem validFrom16 : ∀ ch ∈ chunksFrom16, ChunkOK ch :=
  prepend (P := ChunkOK) chunk16 full16 (List.forall_mem_nil ChunkOK)

theorem validFrom15 : ∀ ch ∈ chunksFrom15, ChunkOK ch :=
  prepend (P := ChunkOK) chunk15 full15 (validFrom16)

theorem validFrom14 : ∀ ch ∈ chunksFrom14, ChunkOK ch :=
  prepend (P := ChunkOK) chunk14 full14 (validFrom15)

theorem validFrom13 : ∀ ch ∈ chunksFrom13, ChunkOK ch :=
  prepend (P := ChunkOK) chunk13 full13 (validFrom14)

theorem validFrom12 : ∀ ch ∈ chunksFrom12, ChunkOK ch :=
  prepend (P := ChunkOK) chunk12 full12 (validFrom13)

theorem validFrom11 : ∀ ch ∈ chunksFrom11, ChunkOK ch :=
  prepend (P := ChunkOK) chunk11 full11 (validFrom12)

theorem validFrom10 : ∀ ch ∈ chunksFrom10, ChunkOK ch :=
  prepend (P := ChunkOK) chunk10 full10 (validFrom11)

theorem validFrom9 : ∀ ch ∈ chunksFrom09, ChunkOK ch :=
  prepend (P := ChunkOK) chunk09 full9 (validFrom10)

theorem validFrom8 : ∀ ch ∈ chunksFrom08, ChunkOK ch :=
  prepend (P := ChunkOK) chunk08 full8 (validFrom9)

theorem validFrom7 : ∀ ch ∈ chunksFrom07, ChunkOK ch :=
  prepend (P := ChunkOK) chunk07 full7 (validFrom8)

theorem validFrom6 : ∀ ch ∈ chunksFrom06, ChunkOK ch :=
  prepend (P := ChunkOK) chunk06 full6 (validFrom7)

theorem validFrom5 : ∀ ch ∈ chunksFrom05, ChunkOK ch :=
  prepend (P := ChunkOK) chunk05 full5 (validFrom6)

theorem validFrom4 : ∀ ch ∈ chunksFrom04, ChunkOK ch :=
  prepend (P := ChunkOK) chunk04 full4 (validFrom5)

theorem validFrom3 : ∀ ch ∈ chunksFrom03, ChunkOK ch :=
  prepend (P := ChunkOK) chunk03 full3 (validFrom4)

theorem validFrom2 : ∀ ch ∈ chunksFrom02, ChunkOK ch :=
  prepend (P := ChunkOK) chunk02 full2 (validFrom3)

theorem validFrom1 : ∀ ch ∈ chunksFrom01, ChunkOK ch :=
  prepend (P := ChunkOK) chunk01 full1 (validFrom2)

theorem extensionOK : ∀ ch ∈ extChunks, ChunkOK ch :=
  prepend (P := ChunkOK) chunk17 full17
    (prepend (P := ChunkOK) chunk18 full18 (List.forall_mem_nil ChunkOK))

theorem complete : ∀ ch ∈ allChunksTo3685, ChunkOK ch :=
  List.forall_mem_append.mpr ⟨validFrom1, extensionOK⟩

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks : (∀ ch ∈ BuchstabSwitchingK2.FiniteSlabs.allChunksTo3685, ∀ c ∈ ch.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt ch.dpTab BuchstabSwitchingK2.FiniteSlabs.sharedTreeMaxLogTab.get c) :=
  BuchstabSwitchingK2.FiniteSlabs.K2Combined.complete
