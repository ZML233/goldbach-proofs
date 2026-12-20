import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk17
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast

namespace BuchstabSwitchingK2.FiniteSlabs
namespace Ordinary17

/-- 每个元胞只检查自己的键。无剪枝性质使结论适用于任意树函数。 -/
theorem certify {cell : FiniteCellCert} {z id : Nat}
    {gs : List Int × List Int} {cs : List SciHi18 × List SciHi18}
    (hg : runGapDp18 (bins18For 1) z 919 = gs)
    (hc : runCountDp18 (bins18For 1) z 919 = cs)
    (hs : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
      1 919 WeightMode.linear [cell] z gs cs [(z, id)] = true)
    (hm : [(z, id)].any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 cell) = true) :
    ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml cell :=
  fun tml => checkPlainSweepCerts_sound (by decide) noPruned_ch17
    z gs cs [(z, id)] hg hc hs cell (List.mem_singleton_self cell) hm

def Checked (xs : List FiniteCellCert) : Prop :=
  ∀ (tml : Nat → Int), ∀ c ∈ xs, OrdCellCertOK sharedGridsExt chunk17.dpTab tml c

theorem empty_ok : Checked [] :=
  fun _ => List.forall_mem_nil _

theorem extend {x : FiniteCellCert} {xs : List FiniteCellCert}
    (hx : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml x)
    (tail_ok : Checked xs) : Checked (x :: xs) :=
  fun tml => List.forall_mem_cons.mpr ⟨hx tml, tail_ok tml⟩

end Ordinary17
end BuchstabSwitchingK2.FiniteSlabs
