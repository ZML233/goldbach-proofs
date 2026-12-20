import YesMetaZFC.SetTheory.InaccessibleEnumeration
import YesMetaZFC.SetTheory.CumulativeClosure
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # Stacking mice · κ 小载体上的短函数图

先沿真正的单射对函数的值重新编号，再用正则性把编号的值域限在 κ
以下。所得函数图落入 Vκ，从而可用 Vκ 的实际 κ 枚举控制大小。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
open Definitional.Project
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

private theoremₛ stacking_kunen_sequence_rank_l
    {κ δ F V : M.Domain}
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (vV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ V)
    (short : M.mem δ κ) (fn : Fn0_d δ κ F) : M.mem F V := by
  have size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ δ :=
    ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ h => h)
  obtain_dep ⟨β,hβ,bounded⟩ :=
    ZF.ord_range_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regular short size (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) fn)
  obtain_dep ⟨A,aV,left,right⟩ := v_joint_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) vV
    (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) vV short) (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) vV hβ)
  refine v_relation_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) vV regular.isLimitOrdinal aV ?_
  intro p hp
  obtain_dep ⟨a,ha,b,hb,pair⟩ := (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) bounded).1 p hp
  exact ⟨a,left a ha,b,right b hb,pair⟩

/-- 在给定集合 U 内收集所有取值于 X 的短函数图，构造到 κ 的单射。
    当 U 对短函数封闭时，这个集合包含取值于 X 的全部短函数图。 -/
theoremₛ stacking_kunen_short_sequences_bound_l
    {ω κ U X : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω κ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X κ) :
    ∃ D, (∀ f, M.mem f D ↔ M.mem f U ∧ ∃ δ, M.mem δ κ ∧ Fn0_d δ X f) ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) D κ := by
  obtainₛ D,hD := ⟪f ∈ U | ∃ δ ∈ κ, fn0_sat_l(δ, X, f)⟫
  obtain_dep ⟨ι,inj⟩ := small
  have into := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) inj.1
  obtain_dep ⟨V,vV⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regular.isCardinal.1
  obtain_dep ⟨e,enumeration⟩ := ZFC.inaccessible_enumeration_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw above regular strong vV
  obtain_dep ⟨j,back⟩ := (show M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ V from ⟨e,enumeration⟩).symm (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  let φ : BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 4)
      (.conj (fn0_m .newest (.bound 4) (.bound 2))
        (cp0_m .newest (.bound 4) (.bound 5) (.bound 2) (.bound 3) (.bound 1))) }
  let ρ : Env M 3 := ⟨Fin.cases ι (Fin.cases X (fun _ => κ)),fun _ => κ⟩
  have sat f g : φ.denote ρ f g ↔
      ∃ δ, M.mem δ κ ∧ Fn0_d δ X f ∧ Cp0_d δ X κ f ι g := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      fn0_sat_l (ZFC.models_zf_l C).1,cp0_sat_l (ZFC.models_zf_l C).1] <;> rfl
  have total f (hf : M.mem f D) : ∃ g, φ.denote ρ f g := by
    obtain_dep ⟨δ,hδ,ff⟩ := ((hD f).mp hf).2
    obtain_dep ⟨g,comp⟩ := cp0_exists_l (ZF.modelsKP (ZFC.models_zf_l C)) ff into
    exact ⟨g,(sat f g).mpr ⟨δ,hδ,ff,comp⟩⟩
  have single f (_ : M.mem f D) g h (hg : φ.denote ρ f g) (hh : φ.denote ρ f h) : g = h := by
    obtain_dep ⟨δ,_,ff,comp⟩ := (sat f g).mp hg
    obtain_dep ⟨ε,_,ff',comp'⟩ := (sat f h).mp hh
    have eq := ff.domain_eq_l (ZFC.models_zf_l C).1 ff'
    subst ε
    exact cp0_unique_l (ZFC.models_zf_l C).1 ff into comp comp'
  have target f g (_ : M.mem f D) (hg : φ.denote ρ f g) : M.mem g V := by
    obtain_dep ⟨δ,hδ,_,comp⟩ := (sat f g).mp hg
    exact stacking_kunen_sequence_rank_l C regular vV hδ comp.1
  have injective f h g (_ : M.mem f D) (_ : M.mem h D)
      (hf : φ.denote ρ f g) (hh : φ.denote ρ h g) : f = h := by
    obtain_dep ⟨δ,_,ff,comp⟩ := (sat f g).mp hf
    obtain_dep ⟨ε,_,hh,comp'⟩ := (sat h g).mp hh
    have eq := comp.1.domain_eq_l (ZFC.models_zf_l C).1 comp'.1
    subst ε
    apply ff.ext_l (ZFC.models_zf_l C).1 hh
    intro a ha
    obtain_dep ⟨b,hb,ab⟩ := ff.2.1 a ha
    obtain_dep ⟨z,_,bz⟩ := into.2.1 b hb
    have az := (comp.entry_l ff into).mpr ⟨b,ab,bz⟩
    obtain_dep ⟨y,ay,yz⟩ := (comp'.entry_l hh into).mp az
    have eq := inj.2 y b z yz bz
    exact ⟨b,ab,eq ▸ ay⟩
  obtain_dep ⟨k,toV⟩ := ZF.exists_setInjectionFromTo_of_denote (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) φ ρ
    (source := D) (target := V) total single target injective
  exact ⟨D,hD,ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) toV back.1⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull
