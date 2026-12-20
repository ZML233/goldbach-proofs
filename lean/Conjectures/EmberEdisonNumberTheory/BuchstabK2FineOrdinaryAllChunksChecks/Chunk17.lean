import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells17From0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells17From6
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells17From12
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells17From18
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells17From24
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells17From30

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

theorem row17_8 : ∀ c ∈ Chunk17Internal.cs_8, CellOK chunk17 c :=
  prepend (P := CellOK chunk17) Chunk17Internal.c32 check17_32 (
    prepend (P := CellOK chunk17) Chunk17Internal.c33 check17_33 (
    prepend (P := CellOK chunk17) Chunk17Internal.c34 check17_34 (
    List.forall_mem_nil (CellOK chunk17))))

theorem row17_7 : ∀ c ∈ Chunk17Internal.cs_7, CellOK chunk17 c :=
  prepend (P := CellOK chunk17) Chunk17Internal.c28 check17_28 (
    prepend (P := CellOK chunk17) Chunk17Internal.c29 check17_29 (
    prepend (P := CellOK chunk17) Chunk17Internal.c30 check17_30 (
    prepend (P := CellOK chunk17) Chunk17Internal.c31 check17_31 (
    row17_8))))

theorem row17_6 : ∀ c ∈ Chunk17Internal.cs_6, CellOK chunk17 c :=
  prepend (P := CellOK chunk17) Chunk17Internal.c24 check17_24 (
    prepend (P := CellOK chunk17) Chunk17Internal.c25 check17_25 (
    prepend (P := CellOK chunk17) Chunk17Internal.c26 check17_26 (
    prepend (P := CellOK chunk17) Chunk17Internal.c27 check17_27 (
    row17_7))))

theorem row17_5 : ∀ c ∈ Chunk17Internal.cs_5, CellOK chunk17 c :=
  prepend (P := CellOK chunk17) Chunk17Internal.c20 check17_20 (
    prepend (P := CellOK chunk17) Chunk17Internal.c21 check17_21 (
    prepend (P := CellOK chunk17) Chunk17Internal.c22 check17_22 (
    prepend (P := CellOK chunk17) Chunk17Internal.c23 check17_23 (
    row17_6))))

theorem row17_4 : ∀ c ∈ Chunk17Internal.cs_4, CellOK chunk17 c :=
  prepend (P := CellOK chunk17) Chunk17Internal.c16 check17_16 (
    prepend (P := CellOK chunk17) Chunk17Internal.c17 check17_17 (
    prepend (P := CellOK chunk17) Chunk17Internal.c18 check17_18 (
    prepend (P := CellOK chunk17) Chunk17Internal.c19 check17_19 (
    row17_5))))

theorem row17_3 : ∀ c ∈ Chunk17Internal.cs_3, CellOK chunk17 c :=
  prepend (P := CellOK chunk17) Chunk17Internal.c12 check17_12 (
    prepend (P := CellOK chunk17) Chunk17Internal.c13 check17_13 (
    prepend (P := CellOK chunk17) Chunk17Internal.c14 check17_14 (
    prepend (P := CellOK chunk17) Chunk17Internal.c15 check17_15 (
    row17_4))))

theorem row17_2 : ∀ c ∈ Chunk17Internal.cs_2, CellOK chunk17 c :=
  prepend (P := CellOK chunk17) Chunk17Internal.c8 check17_8 (
    prepend (P := CellOK chunk17) Chunk17Internal.c9 check17_9 (
    prepend (P := CellOK chunk17) Chunk17Internal.c10 check17_10 (
    prepend (P := CellOK chunk17) Chunk17Internal.c11 check17_11 (
    row17_3))))

theorem row17_1 : ∀ c ∈ Chunk17Internal.cs_1, CellOK chunk17 c :=
  prepend (P := CellOK chunk17) Chunk17Internal.c4 check17_4 (
    prepend (P := CellOK chunk17) Chunk17Internal.c5 check17_5 (
    prepend (P := CellOK chunk17) Chunk17Internal.c6 check17_6 (
    prepend (P := CellOK chunk17) Chunk17Internal.c7 check17_7 (
    row17_2))))

theorem row17_0 : ∀ c ∈ Chunk17Internal.cs_0, CellOK chunk17 c :=
  prepend (P := CellOK chunk17) Chunk17Internal.c0 check17_0 (
    prepend (P := CellOK chunk17) Chunk17Internal.c1 check17_1 (
    prepend (P := CellOK chunk17) Chunk17Internal.c2 check17_2 (
    prepend (P := CellOK chunk17) Chunk17Internal.c3 check17_3 (
    row17_1))))

theorem full17 : ChunkOK chunk17 := row17_0

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
