import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorCofinality
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeight.UltrapowerOrdinalBound
import YesMetaZFC.SetTheory.Card.SmallBound
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.ProjectumCutSubset
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.PredicateHeightCardinal
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

/-! # 原后继超幂的 Jensen 高度估计

Jensen–Steel 引理 4.8。对一个低序数 `b`，将所有取值于 `b` 的有限幂代表
同时降到原 Jensen 基数截点。在坍塌 weasel 一支，连续性和背景正则性
约束最大基数的像。沿原初等图运输源内序数编号，排除目标包含背景高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一个包含有限列空间和 `b` 的小 Jensen 基数截点容纳原超幂的全部 `b` 值代表。 -/
theoremₛ js_jensen_ultrapower_image_lt_l
    {ω κ K X R c L F Y S d j b v Ω A a β C θ μ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (family : Em_source_d ω κ L X F) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j)
    (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω) (LΩ : M.mem L Ω)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X) (acceptable : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (lim : M.IsLimitOrdinal β) (βa : M.mem β a) (cutLevel : Ja_value_d A β C)
    (height : Ra_height_d μ C) (cut : Ra_cardinal_cut_d (ZF.modelsKP Z) X θ μ) (μΩ : M.mem μ Ω)
    (KC : M.mem K C) (bC : M.mem b C) (ob : M.IsOrdinal b) (bv : Rd_entry_d b v j) :
    M.mem v Ω := by
  obtain_dep ⟨χ, χΩ, inf, μSize, g, supportSize⟩ :=
    ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z background.1.1 background.2 μΩ LΩ
  have size := ja_cardinal_bound_by_height_l Z source.omega lim.1 cutLevel height inf μSize
  obtain_dep ⟨P, pC, prod⟩ := ja_prod_l (ZF.modelsKP Z)
    (ja_value_closed_l (ZF.models_kpi_l Z) lim.1 cutLevel).1 KC bC
  apply js_ultrapower_ordinal_bound_l Z source mx my actual family ob bv background.1 χΩ inf
    ⟨g, supportSize⟩ size
  intro n D f hn space fX fn
  have graph := fn0_function_l (ZF.modelsKP Z) fn
  have sub : M.MemberSubset f P := by
    intro p hp
    obtain_dep ⟨s, y, tag⟩ := graph.1.1 p hp
    have sy : Rd_entry_d s y f := ⟨p, tag, hp⟩
    have sD := graph.input_mem_of_pairMember sy
    have sK := (source.finite_l (ZF.modelsKP Z) s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space s).mp sD)⟩
    exact (prod p).mpr ⟨s, sK, y, graph.output_mem_of_pairMember sy, tag⟩
  exact cut.bounded_subset_mem_l Z source.omega oa level acceptable lim βa cutLevel height pC fX sub

private theoremₛ js_successor_ordinal_indices_image_l
    {ω c d X R Y S j γ Γ : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (image : Rd_entry_d γ Γ j)
    (indices : ∀ a, M.mem a X → M.IsOrdinal a → ∃ f, M.mem f X ∧ Sc_index_d γ a f) :
    ∀ a, M.mem a Y → M.IsOrdinal a → ∃ f, M.mem f Y ∧ Sc_index_d Γ a f := by
  let φ : Formula 1 1 := .forallE (.imp (KP.ord0_m .newest)
    (.existsE (sc_index_m (.bound 2) (.bound 1) .newest)))
  have read {U : M.Domain} (tr : M.TransitiveSet U)
      (ne : Nonempty {x // M.mem x U}) (a : (rt_model_l U ne).Domain) :
      Formula.satisfies (⟨fun _ => a, fun _ => a⟩ : Env (rt_model_l U ne) 1) φ ↔
        ∀ b, M.mem b U → M.IsOrdinal b → ∃ f, M.mem f U ∧ Sc_index_d a.val b f := by
    let ρ : Env (rt_model_l U ne) 1 := ⟨fun _ => a, fun _ => a⟩
    have ord (b : (rt_model_l U ne).Domain) :
        Formula.satisfies (ρ.push b) (KP.ord0_m .newest) ↔ M.IsOrdinal b.val :=
      (rt_model_delta_l tr ne (KP.ord0_delta_l _) (ρ.push b)).trans (KP.ord0_sat_l (ZF.modelsKP Z) ..)
    have index (b f : (rt_model_l U ne).Domain) :
        Formula.satisfies ((ρ.push b).push f) (sc_index_m (.bound 2) (.bound 1) .newest) ↔
          Sc_index_d a.val b.val f.val :=
      (rt_model_delta_l tr ne (sc_index_delta_l ..) ((ρ.push b).push f)).trans (sc_index_sat_l (ZF.modelsKP Z) ..)
    change Formula.satisfies ρ φ ↔ _
    simp only [φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_exists_iff, ord, index]
    constructor
    · intro h b bU ob
      obtain_dep ⟨f, hf⟩ := h ⟨b, bU⟩ ob
      exact ⟨f.val, f.property, hf⟩
    · intro h b ob
      obtain_dep ⟨f, fU, hf⟩ := h b.val b.property ob
      exact ⟨⟨f, fU⟩, hf⟩
  let a : {x // M.mem x X} := ⟨γ, map.1.1.input_mem_of_pairMember image⟩
  let b : {y // M.mem y Y} := ⟨Γ, map.1.1.output_mem_of_pairMember image⟩
  let nx : Nonempty {x // M.mem x X} := ⟨a⟩
  let ny : Nonempty {y // M.mem y Y} := ⟨b⟩
  have transfer := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 my.1 map φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    ⟨fun _ => a, fun _ => a⟩ ⟨fun _ => b, fun _ => b⟩ (fun _ => image)
  have sourceSat := (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) mx nx φ ⟨fun _ => a, fun _ => a⟩).mp
    ((read trX nx a).mpr indices)
  exact (read trY ny b).mp
    ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) my ny φ ⟨fun _ => b, fun _ => b⟩).mpr (transfer.mp sourceSat))

/-- 当实际施加源有最大基数 `γ`、其内部共尾数不是临界点，且低于 `γ` 的代表
    落在小 Jensen 基数截点时，原后继节点的传递载体不含背景基数。 -/
theoremₛ js_phalanx_collapsing_successor_height_l
    {ω κ K X R c L F Y S d j κ' γ η Γ Ω A a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (family : Em_source_d ω κ L X F) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ') (cf : Js_internal_cofinality_d X η γ) (different : η ≠ κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (ωΩ : M.mem ω Ω) (LΩ : M.mem L Ω)
    (γΩ : M.mem γ Ω) (image : Rd_entry_d γ Γ j)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X) (acceptable : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (cuts : ∀ b, M.mem b γ → ∃ β C θ μ, M.IsLimitOrdinal β ∧ M.mem β a ∧
      Ja_value_d A β C ∧ Ra_height_d μ C ∧ Ra_cardinal_cut_d (ZF.modelsKP Z) X θ μ ∧
      M.mem μ Ω ∧ M.mem K C ∧ M.mem b C)
    (indices : ∀ b, M.mem b X → M.IsOrdinal b → ∃ f, M.mem f X ∧ Sc_index_d γ b f) :
    M.mem Γ Ω ∧ ¬ M.mem Ω Y := by
  have cofinal := js_ultrapower_continuous_internal_cf_ne_l Z source mx my family actual crit cf image different
  have ty := actual.transitive_l Z my.1
  have map := actual.elementary_l Z mx.1 my.1
  have oΩ := reg.isCardinal.1
  have oγ := oΩ.mem γΩ
  have oΓ := map.ordinal_l Z source.omega source.transitive ty mx my image oγ
  have γX := map.1.1.input_mem_of_pairMember image
  obtain_dep ⟨g, cut⟩ := ZF.exists_restriction Z (kp_pair_l (ZF.modelsKP Z)) j γ
  have fnY := cut.isSetFunctionFromTo map.1.1 (source.transitive γ γX)
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g γ Ω := by
    refine ⟨fnY.1, fnY.2.1, fun b hb => ?_⟩
    obtain_dep ⟨v, _, bv⟩ := fnY.2.2 b hb
    obtain_dep ⟨β, C, θ, μ, lim, βa, cutLevel, height, card, μΩ, KC, bC⟩ := cuts b hb
    have vΩ := js_jensen_ultrapower_image_lt_l Z source mx my family actual ⟨reg.isCardinal, ωΩ⟩ LΩ
      oa level acceptable lim βa cutLevel height card μΩ KC bC (oγ.mem hb) ((cut.2 b v).mp bv).2
    exact ⟨v, vΩ, bv⟩
  obtainₛ U, range := ⟪ranₛ(g)⟫ using (kp_pair_l (ZF.modelsKP Z)) via fn
  obtain_dep ⟨B, BΩ, upper⟩ := (reg.range_bounded_of_domain_mem Z (kp_pair_l (ZF.modelsKP Z)) γΩ fn range).exists_bound
  have bounded : M.MemberSubset Γ B := by
    intro x xΓ
    obtain_dep ⟨b, v, bγ, bv, xv⟩ := cofinal x xΓ
    have vU := (range v).mpr ⟨b, (cut.2 b v).mpr ⟨bγ, bv⟩⟩
    exact (upper v vU).elim (fun eq => eq ▸ xv) (fun vB => (oΩ.mem BΩ).transitive v vB x xv)
  have ΓΩ := ordinal_down_l (ZF.modelsKP Z) oΓ oΩ bounded BΩ
  refine ⟨ΓΩ, fun ΩY => ?_⟩
  obtain_dep ⟨f, _, fi⟩ := js_successor_ordinal_indices_image_l Z source.omega source.transitive ty
    mx my map image indices Ω ΩY oΩ
  exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z reg.isCardinal ΓΩ (fi.bound_l (ZF.modelsKP Z))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
