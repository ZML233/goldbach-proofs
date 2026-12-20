import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells16From73
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells16From79
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells16From85
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice1
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice3
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice4

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

theorem useSlice {l : List FiniteCellCert}
    (h : ∀ c ∈ l, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c) :
    ∀ c ∈ l, CellOK chunk16 c :=
  fun c hc => ordCellCertOK_congr_noPruned noPruned_ch16 (h c hc)

theorem joinAt (i n : Nat)
    (head : ∀ c ∈ (chunk16.certs.drop i).take n, CellOK chunk16 c)
    (tail : ∀ c ∈ chunk16.certs.drop (i + n), CellOK chunk16 c) :
    ∀ c ∈ chunk16.certs.drop i, CellOK chunk16 c := by
  intro c hc
  have h := List.take_append_drop n (chunk16.certs.drop i)
  rw [← h] at hc
  rcases List.mem_append.mp hc with first | rest
  · exact head c first
  · rw [List.drop_drop] at rest
    exact tail c rest

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem tail16_84 : ∀ c ∈ chunk16.certs.drop 84, CellOK chunk16 c :=
  prepend (P := CellOK chunk16) Chunk16Internal.c84 check16_84 (
    prepend (P := CellOK chunk16) Chunk16Internal.c85 check16_85 (
    prepend (P := CellOK chunk16) Chunk16Internal.c86 check16_86 (
    prepend (P := CellOK chunk16) Chunk16Internal.c87 check16_87 (
    prepend (P := CellOK chunk16) Chunk16Internal.c88 check16_88 (
    prepend (P := CellOK chunk16) Chunk16Internal.c89 check16_89 (
    List.forall_mem_nil (CellOK chunk16)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem tail16_78 : ∀ c ∈ chunk16.certs.drop 78, CellOK chunk16 c :=
  prepend (P := CellOK chunk16) Chunk16Internal.c78 check16_78 (
    prepend (P := CellOK chunk16) Chunk16Internal.c79 check16_79 (
    prepend (P := CellOK chunk16) Chunk16Internal.c80 check16_80 (
    prepend (P := CellOK chunk16) Chunk16Internal.c81 check16_81 (
    prepend (P := CellOK chunk16) Chunk16Internal.c82 check16_82 (
    prepend (P := CellOK chunk16) Chunk16Internal.c83 check16_83 (
    tail16_84))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem tail16_73 : ∀ c ∈ chunk16.certs.drop 73, CellOK chunk16 c :=
  prepend (P := CellOK chunk16) Chunk16Internal.c73 check16_73 (
    prepend (P := CellOK chunk16) Chunk16Internal.c74 check16_74 (
    prepend (P := CellOK chunk16) Chunk16Internal.c75 check16_75 (
    prepend (P := CellOK chunk16) Chunk16Internal.c76 check16_76 (
    prepend (P := CellOK chunk16) Chunk16Internal.c77 check16_77 (
    tail16_78)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem tail16_56 : ∀ c ∈ chunk16.certs.drop 56, CellOK chunk16 c :=
  joinAt 56 17 (useSlice Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice4) tail16_73

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem tail16_39 : ∀ c ∈ chunk16.certs.drop 39, CellOK chunk16 c :=
  joinAt 39 17 (useSlice Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice3) tail16_56

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem tail16_17 : ∀ c ∈ chunk16.certs.drop 17, CellOK chunk16 c :=
  joinAt 17 22 (useSlice Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice2) tail16_39

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem tail16_0 : ∀ c ∈ chunk16.certs.drop 0, CellOK chunk16 c :=
  joinAt 0 17 (useSlice Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice1) tail16_17

theorem full16 : ChunkOK chunk16 := by
  have h := tail16_0
  rw [List.drop_zero] at h
  exact h

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
