import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefRudBound
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefInJensen
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate

/-! # Devlin V.4.3–4.6 的极限 Def 原源与种子求值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project FilterZF Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在给定的极限 Def 层上，从原嵌入和原临界种子得到可构造子集代数上的超滤。
    同一层包含源函数图的实际值域和常值代表，因此原图的种子求值也适用于它们。 -/
theoremₛ sharp_devlin_def_stage_measure_l {ω α A B E cA RA cB RB j γ γ' : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α)
    (empty : ∀ t, ¬ M.mem t E)
    (source : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (trB : M.TransitiveSet B) (srcA : Smem_d ((kp_pair_l (ZF.modelsKP Z))) cA A RA) (srcB : Smem_d ((kp_pair_l (ZF.modelsKP Z))) cB B RB)
    (elem : Smap_d ((kp_pair_l (ZF.modelsKP Z))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (cover : ∀ s, L_d s → M.MemberSubset s γ → M.mem s A) :
    ∃ P U, Source_d A γ P ∧ (∀ s, M.mem s P ↔ L_d s ∧ M.MemberSubset s γ) ∧
      Ed_filter_d ((kp_pair_l (ZF.modelsKP Z))) j γ γ U ∧ Rel_ultra_d γ P U ∧
      (∀ f X, M.mem f A → Fn0_d γ X f → ∃ R, M.mem R A ∧
        Rd_fun_d .range f f f R ∧ Fn0_d γ R f ∧
        ∃ y, M.mem y B ∧ Ee_value_d j γ f y ∧ ∀ z, Ee_value_d j γ f z → z = y) ∧
      (∀ x x', Rd_entry_d x x' j → ∃ f, M.mem f A ∧ Fn0_d γ A f ∧
        Rs_const_d γ x f ∧ Ee_value_d j γ f x') := by
  have trA := jpdef_value_trans_induction_l Z lp_set_membership_schema (lp_set_membership_env_l E) hw source
  have closed := jpdef_value_limit_rud_closed_l Z lp_set_membership_schema (lp_set_membership_env_l E)
    hw lim source
  have emb : Spred_emb_d ((kp_pair_l (ZF.modelsKP Z))) ω A E B E j :=
    ⟨cA, RA, cB, RB, srcA.empty_pred_l ((kp_pair_l (ZF.modelsKP Z))) empty, srcB.empty_pred_l ((kp_pair_l (ZF.modelsKP Z))) empty, elem⟩
  obtain_dep ⟨P, U, power, measure, ultra⟩ :=
    ed_source_ultrafilter_l ((kp_pair_l (ZF.modelsKP Z))) Z hw emb trA trB closed row seed
  have constructible (s : M.Domain) (hs : M.mem s A) : L_d s := by
    have h := jpdef_member_in_lp_zf_l Z lp_set_membership_schema (lp_set_membership_env_l E)
      hw lim.1 source hs
    obtain_dep ⟨a, V, oa, hV, hsV⟩ := (lp_set_membership_iff_l ((ZF.models_kpi_l Z)) E s).mp h
    exact ⟨a, V, ⟨oa, ja_empty_l ((ZF.models_kpi_l Z)) empty hV⟩, hsV⟩
  have range {f X : M.Domain} (hA : M.mem f A) (fn : Fn0_d γ X f) :
      ∃ R, M.mem R A ∧ Rd_fun_d .range f f f R ∧ Fn0_d γ R f := by
    obtain_dep ⟨R, hR⟩ := rd_fun_exists_l ((ZF.modelsKP Z)) .range f f f
    exact ⟨R, closed .range f f f hA hA hA R hR, hR,
      fn.retarget_l (fun i y hy => (hR y).mpr ⟨i, hy⟩)⟩
  refine ⟨P, U, power, fun s => (power s).trans ?_, measure, ultra, ?_, ?_⟩
  · exact ⟨fun ⟨hs, sub⟩ => ⟨constructible s hs, sub⟩,
      fun ⟨hs, sub⟩ => ⟨cover s hs sub, sub⟩⟩
  · intro f X hA fn
    obtain_dep ⟨R, hRA, hR, hfn⟩ := range hA fn
    exact ⟨R, hRA, hR, hfn, ed_evaluation_l Z hw emb trA trB row seed ⟨hA, R, hRA, hfn⟩⟩
  · intro x x' hx
    have γA := elem.1.1.input_mem_of_pairMember row
    have xA := elem.1.1.input_mem_of_pairMember hx
    obtain_dep ⟨f, fA, fn, rows⟩ := source_constant_l ((ZF.modelsKP Z)) closed γA xA
    have constant : Rs_const_d γ x f := fun i hi => (rows i x).mpr ⟨hi, rfl⟩
    obtain_dep ⟨R, hRA, _, hfn⟩ := range fA fn
    have hFun : Sfun_d A γ f := ⟨fA, R, hRA, hfn⟩
    obtain_dep ⟨y, _, hy, _⟩ := ed_evaluation_l Z hw emb trA trB row seed hFun
    have eq := ed_constant_value_l Z hw emb trA trB γA hFun constant hx hy
    exact ⟨f, fA, fn, constant, eq ▸ hy⟩

end YesMetaZFC.SetTheory.InnerModel
