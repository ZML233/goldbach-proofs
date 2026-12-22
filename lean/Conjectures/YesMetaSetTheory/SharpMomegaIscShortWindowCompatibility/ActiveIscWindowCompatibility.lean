import Conjectures.YesMetaSetTheory.SharpMomegaIscShortWindowCompatibility.TopExtenderShortCompatibility
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortWindowCompatibility.ActiveExtenderIscRead

/-! # 两个原主动秩窗在共同测试上的 ISC

两个秩窗都来自同一原顶扩张子。用实际短图之间的限制，在原 Jensen 层内
分离出共同测试的片段。它同时是两个秩窗片段在小支撑和共同测试上的限制。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一顶扩张子的两张实际短图具有一致的坍塌因子和共同测试片段。
两个秩窗可取自不同的较早 Jensen 层，测试集由它们在原层内的交给出。 -/
theoremₛ sharp4MOmega_active_isc_windows_compatible_l
    {E α X Y ω κ K R j k ξ η S₀ F A one r δ₀ δ₁ G H v₀ v₁ C₀ C₁ U₀ U₁ q c Q W : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (ξη : M.mem ξ η) (ηα : M.mem η α)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ α S₀ F) (family : Em_source_d ω κ α X F)
    (window₀ : Momega_isc_rank_window_d Z E α X δ₀ ω κ ξ r G v₀ C₀ U₀)
    (window₁ : Momega_isc_rank_window_d Z E α X δ₁ ω κ η r H v₁ C₁ U₁)
    (cut₀ : Momega_support_cut_d ω ξ F G) (cut₁ : Momega_support_cut_d ω η F H)
    (factor₀ : Momega_top_isc_factor_d Z ω X Y R j κ k ξ G q c Q W)
    (factor₁ : Momega_top_isc_factor_d Z ω X Y R j κ k η H q c Q W)
    (measure₀ : Momega_active_measure_d ω C₀ A one ξ G) (measure₁ : Momega_active_measure_d ω C₁ A one η H) :
    Momega_short_window_comparison_d Z ω κ ξ η X Y R j G H ∧
    ∃ C D D₀ D₁ S, M.mem C X ∧ M.mem D X ∧ M.mem D₀ X ∧ M.mem D₁ X ∧ M.mem S X ∧
      (∀ T, M.mem T C ↔ M.mem T C₀ ∧ M.mem T C₁) ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ξ S ∧
      Momega_extender_fragment_d ω ξ C F D ∧ Momega_extender_fragment_d ω ξ C₀ F D₀ ∧
      Momega_extender_fragment_d ω η C₁ F D₁ ∧ Res0_d D D₀ S C ∧ Res0_d D D₁ S C ∧
      ∀ n a T, M.mem n ω → Fn0_d n ξ a → M.mem T C →
        ∃ p v, KPair_d M p one v ∧ KPair_d M v a T ∧ (Rd_entry_d a T D ↔ M.mem p A) ∧
          (Rd_entry_d a T D₀ ↔ M.mem p A) ∧ (Rd_entry_d a T D₁ ↔ M.mem p A) := by
  have comparison := sharp4MOmega_short_window_comparison_l Z src oa ξη ηα top.1.1 family cut₀ cut₁ factor₀ factor₁
  have support := factor₁.1.1.transitive ξ ξη
  obtain_dep ⟨D₀, d₀X, fragment₀, label₀⟩ := momega_extender_fragment_isc_window_l Z oa source src window₀ cut₀ measure₀
  obtain_dep ⟨D₁, d₁X, fragment₁, _⟩ := momega_extender_fragment_isc_window_l Z oa source src window₁ cut₁ measure₁
  have c₁X := window₁.1
  obtain_dep ⟨c₀X, _, _, _, _, _, ξC₀, gC₀, _, _⟩ := window₀
  have ξX := src.transitive C₀ c₀X ξ ξC₀
  have gX := src.transitive C₀ c₀X G gC₀
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  obtain_dep ⟨B, bX, outside⟩ := cl.exists_l (ZF.modelsKP Z) .diff c₀X c₁X c₀X
  obtain_dep ⟨C, cX, inside⟩ := cl.exists_l (ZF.modelsKP Z) .diff c₀X bX c₀X
  have tests T : M.mem T C ↔ M.mem T C₀ ∧ M.mem T C₁ := by
    rw [inside T]; change (M.mem T C₀ ∧ ¬ M.mem T B) ↔ _
    rw [outside T]; change (M.mem T C₀ ∧ ¬ (M.mem T C₀ ∧ ¬ M.mem T C₁)) ↔ _
    exact ⟨fun ⟨h, exclude⟩ => ⟨h, Classical.byContradiction (fun missing => exclude ⟨h, missing⟩)⟩,
      fun ⟨h, h'⟩ => ⟨h, fun exclude => exclude.2 h'⟩⟩
  obtain_dep ⟨S, sX, space⟩ := (src.sequences_l (ZF.modelsKP Z)).1 ξ ξX
  obtain_dep ⟨D, dX, shortFragment⟩ := momega_extender_fragment_of_short_l Z oa source src ξX cX gX comparison.1
  have common : Momega_extender_fragment_d ω ξ C F D := by
    intro p
    refine (shortFragment p).trans ⟨?_, ?_⟩
    · rintro ⟨a, T, pair, finite, hT, U, row, hit⟩
      exact ⟨a, T, pair, finite, hT, U, (cut₁.entry_l.mp row).2, hit⟩
    · rintro ⟨a, T, pair, ⟨n, hn, ha⟩, hT, U, row, hit⟩
      exact ⟨a, T, pair, ⟨n, hn, ha⟩, hT, U, cut₁.entry_l.mpr ⟨⟨n, hn, ha.mono_target_l support⟩, row⟩, hit⟩
  have restriction₀ := common.restrict_l (ZF.modelsKP Z) fragment₀ space (fun _ h => h) (fun T hT => ((tests T).mp hT).1)
  have restriction₁ := common.restrict_l (ZF.modelsKP Z) fragment₁ space support (fun T hT => ((tests T).mp hT).2)
  refine ⟨comparison, C, D, D₀, D₁, S, cX, dX, d₀X, d₁X, sX, tests, space, common, fragment₀, fragment₁,
    restriction₀, restriction₁, ?_⟩
  intro n a T hn ha hT
  obtain_dep ⟨p, v, tag, test, label⟩ := label₀ n a T hn ha ((tests T).mp hT).1
  have aS := (space a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩
  have same := (restriction₀.2.2 a aS T hT).trans label
  exact ⟨p, v, tag, test, same, label, (restriction₁.2.2 a aS T hT).symm.trans same⟩

end YesMetaZFC.SetTheory.InnerModel

