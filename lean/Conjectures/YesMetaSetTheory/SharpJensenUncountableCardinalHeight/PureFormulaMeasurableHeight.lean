import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.InnerModel.GCH.Model
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace

/-! # 可测高度的纯 Jensen 源与共尾不可分辨元 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 不可数基数的 Jensen 宏层具有相同的序数高度。空谓词给出下界，
    每个较早层的基数界排除 κ 本身。 -/
theoremₛ jh_uncountable_cardinal_height_l {ω κ X : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ) (above : M.mem ω κ)
    (layer : Jh_value_d κ X) :
    ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x := by
  let kpi := ZF.models_kpi_l (ZFC.models_zf_l ZC)
  have inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ :=
    ⟨card, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (card.1.transitive ω above)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw) inf
  obtain_dep ⟨B, empty, _⟩ := hw.1.1
  obtain ⟨Y, lev⟩ := ja_value_exists_l kpi B κ
  have same := jh_value_unique_l kpi (ja_empty_l kpi empty lev) layer
  have lower : M.MemberSubset κ X := same ▸ ja_value_ordinals_l kpi card.1 lev
  have miss : ¬ M.mem κ X := by
    intro κX
    obtain_dep ⟨a, aκ, U, hU, κU⟩ := (jh_limit_l kpi lim layer κ).mp κX
    obtain_dep ⟨ν, νκ, infν, small, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 above aκ aκ
    obtain_dep ⟨f, fU⟩ := jh_cardinal_bound_l ZC hw infν (card.1.mem aκ) small hU
    have sub := jh_value_transitive_l kpi hU κ κU
    obtain_dep ⟨g, gκ⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) sub
    exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card νκ (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) gκ fU)
  intro x
  refine ⟨fun hx => ⟨lower x hx, card.1.mem hx⟩, ?_⟩
  rintro ⟨hx, ox⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) ox card.1 with eq | lt | gt
  · exact (miss (eq ▸ hx)).elim
  · exact lt
  · exact (miss (jh_value_transitive_l kpi layer x hx κ gt)).elim

end YesMetaZFC.SetTheory.InnerModel
