import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From6
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From12
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From18
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From24
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From30

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

theorem row18_8 : ∀ c ∈ Chunk18Internal.cs_8, CellOK chunk18 c :=
  prepend (P := CellOK chunk18) Chunk18Internal.c32 check18_32 (
    prepend (P := CellOK chunk18) Chunk18Internal.c33 check18_33 (
    prepend (P := CellOK chunk18) Chunk18Internal.c34 check18_34 (
    prepend (P := CellOK chunk18) Chunk18Internal.c35 check18_35 (
    List.forall_mem_nil (CellOK chunk18)))))

theorem row18_7 : ∀ c ∈ Chunk18Internal.cs_7, CellOK chunk18 c :=
  prepend (P := CellOK chunk18) Chunk18Internal.c28 check18_28 (
    prepend (P := CellOK chunk18) Chunk18Internal.c29 check18_29 (
    prepend (P := CellOK chunk18) Chunk18Internal.c30 check18_30 (
    prepend (P := CellOK chunk18) Chunk18Internal.c31 check18_31 (
    row18_8))))

theorem row18_6 : ∀ c ∈ Chunk18Internal.cs_6, CellOK chunk18 c :=
  prepend (P := CellOK chunk18) Chunk18Internal.c24 check18_24 (
    prepend (P := CellOK chunk18) Chunk18Internal.c25 check18_25 (
    prepend (P := CellOK chunk18) Chunk18Internal.c26 check18_26 (
    prepend (P := CellOK chunk18) Chunk18Internal.c27 check18_27 (
    row18_7))))

theorem row18_5 : ∀ c ∈ Chunk18Internal.cs_5, CellOK chunk18 c :=
  prepend (P := CellOK chunk18) Chunk18Internal.c20 check18_20 (
    prepend (P := CellOK chunk18) Chunk18Internal.c21 check18_21 (
    prepend (P := CellOK chunk18) Chunk18Internal.c22 check18_22 (
    prepend (P := CellOK chunk18) Chunk18Internal.c23 check18_23 (
    row18_6))))

theorem row18_4 : ∀ c ∈ Chunk18Internal.cs_4, CellOK chunk18 c :=
  prepend (P := CellOK chunk18) Chunk18Internal.c16 check18_16 (
    prepend (P := CellOK chunk18) Chunk18Internal.c17 check18_17 (
    prepend (P := CellOK chunk18) Chunk18Internal.c18 check18_18 (
    prepend (P := CellOK chunk18) Chunk18Internal.c19 check18_19 (
    row18_5))))

theorem row18_3 : ∀ c ∈ Chunk18Internal.cs_3, CellOK chunk18 c :=
  prepend (P := CellOK chunk18) Chunk18Internal.c12 check18_12 (
    prepend (P := CellOK chunk18) Chunk18Internal.c13 check18_13 (
    prepend (P := CellOK chunk18) Chunk18Internal.c14 check18_14 (
    prepend (P := CellOK chunk18) Chunk18Internal.c15 check18_15 (
    row18_4))))

theorem row18_2 : ∀ c ∈ Chunk18Internal.cs_2, CellOK chunk18 c :=
  prepend (P := CellOK chunk18) Chunk18Internal.c8 check18_8 (
    prepend (P := CellOK chunk18) Chunk18Internal.c9 check18_9 (
    prepend (P := CellOK chunk18) Chunk18Internal.c10 check18_10 (
    prepend (P := CellOK chunk18) Chunk18Internal.c11 check18_11 (
    row18_3))))

theorem row18_1 : ∀ c ∈ Chunk18Internal.cs_1, CellOK chunk18 c :=
  prepend (P := CellOK chunk18) Chunk18Internal.c4 check18_4 (
    prepend (P := CellOK chunk18) Chunk18Internal.c5 check18_5 (
    prepend (P := CellOK chunk18) Chunk18Internal.c6 check18_6 (
    prepend (P := CellOK chunk18) Chunk18Internal.c7 check18_7 (
    row18_2))))

theorem row18_0 : ∀ c ∈ Chunk18Internal.cs_0, CellOK chunk18 c :=
  prepend (P := CellOK chunk18) Chunk18Internal.c0 check18_0 (
    prepend (P := CellOK chunk18) Chunk18Internal.c1 check18_1 (
    prepend (P := CellOK chunk18) Chunk18Internal.c2 check18_2 (
    prepend (P := CellOK chunk18) Chunk18Internal.c3 check18_3 (
    row18_1))))

theorem full18 : ChunkOK chunk18 := row18_0

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
