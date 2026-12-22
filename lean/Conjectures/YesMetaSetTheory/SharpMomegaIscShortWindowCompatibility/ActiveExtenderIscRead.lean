import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderFragment
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveIscWindow

/-! # 原 ISC 秩窗内的主动测度片段 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原短图在同一个 ISC 秩窗中产生可供读回的片段。短图、原派生图和原
主动标签对秩窗的同一个实际测试给出相同答案。 -/
theoremₛ momega_extender_fragment_isc_window_l
    {E α X δ ω κ K R ξ F G r v C U A one : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (window : Momega_isc_rank_window_d Z E α X δ ω κ ξ r G v C U)
    (short : Momega_support_cut_d ω ξ F G) (measure : Momega_active_measure_d ω C A one ξ G) :
    ∃ D, M.mem D X ∧ Momega_extender_fragment_d ω ξ C F D ∧
      ∀ n a T, M.mem n ω → Fn0_d n ξ a → M.mem T C →
        ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧ (Rd_entry_d a T D ↔ M.mem p A) := by
  obtain_dep ⟨cX, tc, _, _, _, _, ξC, gC, _, _⟩ := window
  have tx := src.transitive
  obtain_dep ⟨D, dX, fragment⟩ :=
    momega_extender_fragment_of_short_l Z oa source src (tx C cX ξ ξC) cX (tx C cX G gC) short
  refine ⟨D, dX, fragment, ?_⟩
  intro n a T hn ha hT
  obtain_dep ⟨p, q, tag, pair, read⟩ := measure n a T hn ha hT
  have same : Rd_entry_d a T D ↔ ∃ H, M.mem H C ∧ Rd_entry_d a H G ∧ M.mem T H := by
    refine (fragment.entry_l (ZF.modelsKP Z)).trans ⟨?_, ?_⟩
    · rintro ⟨finite, _, H, row, hit⟩
      have restricted := short.entry_l.mpr ⟨finite, row⟩
      exact ⟨H, (rd_entry_transitive_l tc gC restricted).2, restricted, hit⟩
    · rintro ⟨H, _, restricted, hit⟩
      exact ⟨⟨n, hn, ha⟩, hT, H, (short.entry_l.mp restricted).2, hit⟩
  exact ⟨p, q, tag, pair, same.trans read.symm⟩

end YesMetaZFC.SetTheory.InnerModel
