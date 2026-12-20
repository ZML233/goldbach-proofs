import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.Card.InfiniteBound
import Conjectures.YesMetaSetTheory.StackingKunenClaimThreeFromHull.ShortSequenceBound

/-! # Stacking mice · 短序列壳的后继

在一个正则强极限基数以下把整批短序列加入旧种子，再构造实际初等壳。
用原模型的选择公理把所有后继收集为同一张可作连续递归的函数图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule stacking_short_size := Formula.satisfies_cardinalLessOrEqual_iff
set_predicate_rule stacking_short_sub := ssub_sat_l
set_predicate_rule stacking_short_elem := selem_sat_l

set_predicate Stacking_elementary_shell_d / stacking_elementary_shell_m (ω c U R X) in M using I :=
  ⟪∃ d S, stacking_short_sub(c,d,U,R,X,S) ∧ stacking_short_elem(ω,c,d)⟫

set_predicate Stacking_short_hull_step_d / stacking_short_hull_step_m (ω κ c U R A B) in M using I :=
  ⟪(A ⊆ B ∧ (∀ f, (∃ δ ∈ κ, fn0_sat_l(δ,A,f)) → f ∈ B) ∧
      stacking_short_size(B,κ) ∧ Stacking_elementary_shell_d(ω,c,U,R,B)) ∨
    (¬ stacking_short_size(A,κ) ∧ Formula.satisfies_extensionalEq_iff_eq(B,A))⟫

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 旧壳连同其全部短序列进入同一个新 κ 小初等子结构。 -/
theoremₛ stacking_kunen_short_hull_step_l
    {ω κ c U R A : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω κ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c U R) (subset : M.MemberSubset A U) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A κ)
    (ambient : ∀ δ f, M.mem δ κ → Fn0_d δ U f → M.mem f U) :
    ∃ B, M.MemberSubset B U ∧
      M.MemberSubset A B ∧ (∀ f, (∃ δ, M.mem δ κ ∧ Fn0_d δ A f) → M.mem f B) ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) B κ ∧ Stacking_elementary_shell_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c U R B := by
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ :=
    ⟨regular.isCardinal,ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (regular.isCardinal.1.transitive ω above)⟩
  obtain_dep ⟨D,desc,ds⟩ := stacking_kunen_short_sequences_bound_l C (U := U) hw above regular strong small
  obtainₛ W,un := ⟪A ∪ D⟫
  have ws := ZF.infinite_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw infinite small ds un
  have wu : M.MemberSubset W U := fun x hx =>
    ((un x).mp hx).elim (subset x) (fun hx => ((desc x).mp hx).1)
  obtain_dep ⟨B,d,S,sub,incl,bs,elem⟩ := selem_hull_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw infinite model wu ws
  refine ⟨B,sub.subset,fun x hx => incl x ((un x).mpr (.inl hx)),?_,bs,d,S,sub,elem⟩
  rintro f ⟨δ,hδ,fn⟩
  exact incl f ((un f).mpr (.inr ((desc f).mpr ⟨ambient δ f hδ (fn.mono_target_l subset),δ,hδ,fn⟩)))

/-- 收集实际后继函数，有限步和超限步都可使用它的同一张图。 -/
theoremₛ stacking_kunen_short_hull_operator_l
    {ω κ c U R P : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω κ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c U R) (power : M.IsPowerSetOf P U)
    (ambient : ∀ δ f, M.mem δ κ → Fn0_d δ U f → M.mem f U) :
    ∃ F, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F P P ∧
      ∀ A B, Rd_entry_d A B F → Stacking_short_hull_step_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c U R A B := by
  classical
  let φ : BinarySchema 5 := {
    code := closedₛ stacking_short_hull_step_m (𝒞 := kpair_convention_l)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 5 := ⟨Fin.cases R (Fin.cases U (Fin.cases c (Fin.cases κ (fun _ => ω)))),fun _ => U⟩
  have sat A B : φ.denote ρ A B ↔ Stacking_short_hull_step_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c U R A B :=
    readₛ stacking_short_hull_step_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C).1 ..
  obtain_dep ⟨F,ff,read⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C φ ρ (X := P) (Y := P) (by
    intro A hA
    by_cases size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A κ
    · obtain_dep ⟨B,bu,extend,close,bs,elem⟩ :=
        stacking_kunen_short_hull_step_l C hw above regular strong model ((power A).mp hA) size ambient
      exact ⟨B,(power B).mpr bu,(sat A B).mpr (.inl ⟨extend,close,bs,elem⟩)⟩
    · exact ⟨A,hA,(sat A A).mpr (.inr ⟨size,rfl⟩)⟩)
  exact ⟨F,ff,fun A B ab => (sat A B).mp (read A B ab)⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
