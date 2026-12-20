import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.CoverBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTreeMaxLogData.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TreeMaxLogData

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

/-- 统一采用归档的树对数表。前两块需要保留这张表。 -/
def CellOK (ch : FiniteChunk) (c : FiniteCellCert) : Prop :=
  OrdCellCertOK sharedGridsExt ch.dpTab sharedTreeMaxLogTab.get c

def ChunkOK (ch : FiniteChunk) : Prop :=
  ∀ c ∈ ch.certs, CellOK ch c

theorem prepend {α : Type} {P : α → Prop} {xs : List α} (x : α)
    (hx : P x) (hxs : ∀ c ∈ xs, P c) : ∀ c ∈ x :: xs, P c :=
  List.forall_mem_cons.mpr ⟨hx, hxs⟩

/-- 在对应的检查点只检查给定元胞的键。 -/
theorem fromCheckpoint (ch : FiniteChunk)
    {grid : SharedPrimeGrid} {si z cap id : Nat} {cell : FiniteCellCert}
    {gs : List Int × List Int} {cs : List SciHi18 × List SciHi18}
    (hnp : ch.dpTab.noPruned = true)
    (hg : runGapDp18 (bins18For si) z cap = gs)
    (hc : runCountDp18 (bins18For si) z cap = cs)
    (hs : checkPlainSweepCerts sharedGridsExt grid ch.dpTab si cap WeightMode.linear
      [cell] z gs cs [(z, id)] = true)
    (hgr : findPrimeGrid sharedGridsExt si = some grid)
    (hm : [(z, id)].any (fun k => cellMatchesKey si 0 WeightMode.linear k.1 k.2 cell) = true) :
    CellOK ch cell :=
  checkPlainSweepCerts_sound hgr hnp z gs cs [(z, id)] hg hc hs cell
    (List.mem_singleton_self cell) hm

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
