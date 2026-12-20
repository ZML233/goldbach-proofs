import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From18
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From24
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Cells18From30

namespace BuchstabSwitchingK2.FiniteSlabs
namespace Ordinary18Slice2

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

private theorem c18_ok : OK Chunk18Internal.c18 := fromScan High.g241 High.c241 scan18_18 (by decide)
private theorem c19_ok : OK Chunk18Internal.c19 := fromScan High.g246 High.c246 scan18_19 (by decide)
private theorem c20_ok : OK Chunk18Internal.c20 := fromScan High.g251 High.c251 scan18_20 (by decide)
private theorem c21_ok : OK Chunk18Internal.c21 := fromScan High.g256 High.c256 scan18_21 (by decide)
private theorem c22_ok : OK Chunk18Internal.c22 := fromScan High.g261 High.c261 scan18_22 (by decide)
private theorem c23_ok : OK Chunk18Internal.c23 := fromScan High.g267 High.c267 scan18_23 (by decide)
private theorem c24_ok : OK Chunk18Internal.c24 := fromScan High.g272 High.c272 scan18_24 (by decide)
private theorem c25_ok : OK Chunk18Internal.c25 := fromScan High.g279 High.c279 scan18_25 (by decide)
private theorem c26_ok : OK Chunk18Internal.c26 := fromScan High.g286 High.c286 scan18_26 (by decide)
private theorem c27_ok : OK Chunk18Internal.c27 := fromScan High.g293 High.c293 scan18_27 (by decide)
private theorem c28_ok : OK Chunk18Internal.c28 := fromScan High.g301 High.c301 scan18_28 (by decide)
private theorem c29_ok : OK Chunk18Internal.c29 := fromScan High.g308 High.c308 scan18_29 (by decide)
private theorem c30_ok : OK Chunk18Internal.c30 := fromScan High.g315 High.c315 scan18_30 (by decide)
private theorem c31_ok : OK Chunk18Internal.c31 := fromScan High.g322 High.c322 scan18_31 (by decide)
private theorem c32_ok : OK Chunk18Internal.c32 := fromScan High.g329 High.c329 scan18_32 (by decide)
private theorem c33_ok : OK Chunk18Internal.c33 := fromScan High.g337 High.c337 scan18_33 (by decide)
private theorem c34_ok : OK Chunk18Internal.c34 := fromScan High.g344 High.c344 scan18_34 (by decide)
private theorem c35_ok : OK Chunk18Internal.c35 := fromScan High.g348 High.c348 scan18_35 (by decide)

private theorem slice_eq :
    (chunk18.certs.drop 18).take 18 =
      [Chunk18Internal.c18, Chunk18Internal.c19, Chunk18Internal.c20, Chunk18Internal.c21,
       Chunk18Internal.c22, Chunk18Internal.c23, Chunk18Internal.c24, Chunk18Internal.c25,
       Chunk18Internal.c26, Chunk18Internal.c27, Chunk18Internal.c28, Chunk18Internal.c29,
       Chunk18Internal.c30, Chunk18Internal.c31, Chunk18Internal.c32, Chunk18Internal.c33,
       Chunk18Internal.c34, Chunk18Internal.c35] :=
  rfl

private theorem all_ok : ∀ c ∈ (chunk18.certs.drop 18).take 18, OK c := by
  rw [slice_eq]
  exact List.forall_mem_cons.mpr ⟨c18_ok,
    List.forall_mem_cons.mpr ⟨c19_ok,
    List.forall_mem_cons.mpr ⟨c20_ok,
    List.forall_mem_cons.mpr ⟨c21_ok,
    List.forall_mem_cons.mpr ⟨c22_ok,
    List.forall_mem_cons.mpr ⟨c23_ok,
    List.forall_mem_cons.mpr ⟨c24_ok,
    List.forall_mem_cons.mpr ⟨c25_ok,
    List.forall_mem_cons.mpr ⟨c26_ok,
    List.forall_mem_cons.mpr ⟨c27_ok,
    List.forall_mem_cons.mpr ⟨c28_ok,
    List.forall_mem_cons.mpr ⟨c29_ok,
    List.forall_mem_cons.mpr ⟨c30_ok,
    List.forall_mem_cons.mpr ⟨c31_ok,
    List.forall_mem_cons.mpr ⟨c32_ok,
    List.forall_mem_cons.mpr ⟨c33_ok,
    List.forall_mem_cons.mpr ⟨c34_ok,
    List.forall_mem_cons.mpr ⟨c35_ok,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Ordinary18Slice2
end BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk18Slice2 : (∀ c ∈ (BuchstabSwitchingK2.FiniteSlabs.chunk18.certs.drop 18).take 18,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk18.dpTab (fun _ => 0) c) :=
  BuchstabSwitchingK2.FiniteSlabs.Ordinary18Slice2.all_ok
