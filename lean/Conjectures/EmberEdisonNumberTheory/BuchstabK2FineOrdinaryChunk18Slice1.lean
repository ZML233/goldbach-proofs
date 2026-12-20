import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From6
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From12

namespace BuchstabSwitchingK2.FiniteSlabs
namespace Ordinary18Slice1

open K2Combined

private abbrev OK (c : FiniteCellCert) : Prop :=
  OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c

private theorem fromScan {z id : Nat} {cell : FiniteCellCert}
    {gs : List Int × List Int} {cs : List SciHi18 × List SciHi18}
    (hg : runGapDp18 (bins18For 1) z 1962 = gs)
    (hc : runCountDp18 (bins18For 1) z 1962 = cs)
    (hs : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
      1 1962 WeightMode.linear [cell] z gs cs [(z, id)] = true)
    (hm : [(z, id)].any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 cell) = true) :
    OK cell :=
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 z gs cs [(z, id)] hg hc hs cell
    (List.mem_singleton_self cell) hm

private theorem c0_ok  : OK Chunk18Internal.c0  := fromScan High.g166 High.c166 scan18_0  (by decide)
private theorem c1_ok  : OK Chunk18Internal.c1  := fromScan High.g170 High.c170 scan18_1  (by decide)
private theorem c2_ok  : OK Chunk18Internal.c2  := fromScan High.g173 High.c173 scan18_2  (by decide)
private theorem c3_ok  : OK Chunk18Internal.c3  := fromScan High.g177 High.c177 scan18_3  (by decide)
private theorem c4_ok  : OK Chunk18Internal.c4  := fromScan High.g180 High.c180 scan18_4  (by decide)
private theorem c5_ok  : OK Chunk18Internal.c5  := fromScan High.g184 High.c184 scan18_5  (by decide)
private theorem c6_ok  : OK Chunk18Internal.c6  := fromScan High.g187 High.c187 scan18_6  (by decide)
private theorem c7_ok  : OK Chunk18Internal.c7  := fromScan High.g191 High.c191 scan18_7  (by decide)
private theorem c8_ok  : OK Chunk18Internal.c8  := fromScan High.g194 High.c194 scan18_8  (by decide)
private theorem c9_ok  : OK Chunk18Internal.c9  := fromScan High.g197 High.c197 scan18_9  (by decide)
private theorem c10_ok : OK Chunk18Internal.c10 := fromScan High.g201 High.c201 scan18_10 (by decide)
private theorem c11_ok : OK Chunk18Internal.c11 := fromScan High.g204 High.c204 scan18_11 (by decide)
private theorem c12_ok : OK Chunk18Internal.c12 := fromScan High.g210 High.c210 scan18_12 (by decide)
private theorem c13_ok : OK Chunk18Internal.c13 := fromScan High.g215 High.c215 scan18_13 (by decide)
private theorem c14_ok : OK Chunk18Internal.c14 := fromScan High.g220 High.c220 scan18_14 (by decide)
private theorem c15_ok : OK Chunk18Internal.c15 := fromScan High.g225 High.c225 scan18_15 (by decide)
private theorem c16_ok : OK Chunk18Internal.c16 := fromScan High.g230 High.c230 scan18_16 (by decide)
private theorem c17_ok : OK Chunk18Internal.c17 := fromScan High.g235 High.c235 scan18_17 (by decide)

private theorem slice_eq :
    (chunk18.certs.drop 0).take 18 =
      [Chunk18Internal.c0, Chunk18Internal.c1, Chunk18Internal.c2, Chunk18Internal.c3,
       Chunk18Internal.c4, Chunk18Internal.c5, Chunk18Internal.c6, Chunk18Internal.c7,
       Chunk18Internal.c8, Chunk18Internal.c9, Chunk18Internal.c10, Chunk18Internal.c11,
       Chunk18Internal.c12, Chunk18Internal.c13, Chunk18Internal.c14, Chunk18Internal.c15,
       Chunk18Internal.c16, Chunk18Internal.c17] :=
  rfl

private theorem all_ok : ∀ c ∈ (chunk18.certs.drop 0).take 18, OK c := by
  rw [slice_eq]
  exact List.forall_mem_cons.mpr ⟨c0_ok,
    List.forall_mem_cons.mpr ⟨c1_ok,
    List.forall_mem_cons.mpr ⟨c2_ok,
    List.forall_mem_cons.mpr ⟨c3_ok,
    List.forall_mem_cons.mpr ⟨c4_ok,
    List.forall_mem_cons.mpr ⟨c5_ok,
    List.forall_mem_cons.mpr ⟨c6_ok,
    List.forall_mem_cons.mpr ⟨c7_ok,
    List.forall_mem_cons.mpr ⟨c8_ok,
    List.forall_mem_cons.mpr ⟨c9_ok,
    List.forall_mem_cons.mpr ⟨c10_ok,
    List.forall_mem_cons.mpr ⟨c11_ok,
    List.forall_mem_cons.mpr ⟨c12_ok,
    List.forall_mem_cons.mpr ⟨c13_ok,
    List.forall_mem_cons.mpr ⟨c14_ok,
    List.forall_mem_cons.mpr ⟨c15_ok,
    List.forall_mem_cons.mpr ⟨c16_ok,
    List.forall_mem_cons.mpr ⟨c17_ok,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Ordinary18Slice1
end BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk18Slice1 : (∀ c ∈ (BuchstabSwitchingK2.FiniteSlabs.chunk18.certs.drop 0).take 18,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk18.dpTab (fun _ => 0) c) :=
  BuchstabSwitchingK2.FiniteSlabs.Ordinary18Slice1.all_ok
