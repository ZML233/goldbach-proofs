import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.OrdinalSectionOrder
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinHullUncollapse
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.CollapseShift
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailHistory

/-! # Devlin V.4.2 的较晚导点及其壳在同一逆坍塌下固定 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 对壳内的序数，逆坍塌固定它当且仅当壳前缀的成员序型等于它。 -/
theoremₛ sharp_uncollapse_fixed_iff_order_type_l (Z : M.Models ZF)
    {X F v A R P : M.Domain} {x : ((rt_model_l C hn)).Domain}
    (slice : McOrdinalSection_d (kp_pair_l (ZF.modelsKP Z)) X F x.val v A R P)
    (iso : Mc_iso_d X C F) {j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain}
    (graph : ∀ y, Rd_entry_d (j y).val y.val F) (xv : Rd_entry_d x.val v F) :
    j x = x ↔ M.IsWellOrderType (kp_pair_l (ZF.modelsKP Z)) R A x.val := by
  constructor
  · intro fixed
    have diagonal := graph x
    rw [fixed] at diagonal
    exact (slice.order_type_l Z).mpr
      ((fn0_function_l (ZF.modelsKP Z) iso.function).1.2 _ _ _ diagonal xv)
  · intro typed
    have eq := (slice.order_type_l Z).mp typed
    exact Subtype.ext (iso.injective _ _ _ (graph x) (eq.symm ▸ xv))

/-- 后行在一个基数以下提供足够多的前行点。实际壳中该基数的前缀具有原序型。
    初段 `a` 可以是原临界点，也可以是 Claim 2 的较早坐标。 -/
theoremₛ SharpTailHistory_d.hull_later_section_l (Z : M.Models ZF)
    {θ U H i l V W X F x : M.Domain} {a : ((rt_model_l C hn)).Domain}
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP Z)) θ U H)
    (earlier : M.mem i l) (iV : Rd_entry_d i V H) (lW : Rd_entry_d l W H)
    (xW : M.mem x W) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) x)
    (shell : SharpOrdinalHull_d hn a V X) (iso : Mc_iso_d X C F) (tr : M.TransitiveSet C) :
    let I := kp_pair_l (ZF.modelsKP Z)
    Rd_entry_d x x F ∧ ∃ A R P, McOrdinalSection_d I X F x x A R P ∧ M.IsWellOrderType I R A x := by
  obtain_dep ⟨xV, D, cut, large⟩ := history.edge_l earlier iV lW xW
  obtain ⟨v, _, xv⟩ := iso.function.2.1 x (shell.tail x xV)
  obtain_dep ⟨A, R, P, slice⟩ := iso.ordinal_section_order_l Z tr card.1 xv
  have eq := slice.eq_cardinal_l Z card
    (fun y hy => shell.tail y ((cut y).mp hy).1) (fun y hy => ((cut y).mp hy).2) large
  subst v
  exact ⟨xv, A, R, P, slice, (slice.order_type_l Z).mpr rfl⟩

/-- 同一历史行给出原全层的逆坍塌。后行的实际成员良序决定尾点不动，继而固定后行生成的整个壳。 -/
theoremₛ SharpTailHistory_d.devlin_hull_uncollapse_l (ZC : M.Models ZFC)
    {ω κ θ U H i V : M.Domain} (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (above : M.mem ω κ) (layer : Jh_value_d κ C)
    (γ : ((rt_model_l C hn)).Domain) (ord : M.IsOrdinal γ.val) {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain}
    (elem : Pe_d e) (moved : e γ ≠ γ)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedBase : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val U → e x = x)
    (base : ∀ x, M.mem x U → M.mem x κ ∧
      M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ U H)
    (iV : Rd_entry_d i V H)
    (large : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ V) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ X F G c R, SharpOrdinalHull_d hn γ V X ∧ Mc_iso_d X C F ∧
      Smem_d I c C R ∧ M.IsSetBijectionFromTo I G C X ∧ Smap_d I ω c c C C G ∧
      (∀ x y, Rd_entry_d x y G ↔ Rd_entry_d y x F) ∧ ¬ M.mem γ.val X ∧
      ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ (∀ x, Rd_entry_d (j x).val x.val F) ∧
        (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → j x = x) ∧
        M.IsOrdinal (j γ).val ∧ M.mem γ.val (j γ).val ∧ M.mem (j γ).val X ∧
        Rd_entry_d γ.val (j γ).val G ∧
        (∀ x, M.mem x X → M.mem x (j γ).val → M.mem x γ.val) ∧
        ∀ l W, M.mem i l → Rd_entry_d l W H →
          (∀ x, M.mem x W → Rd_entry_d x x G ∧
            ∃ A S P, McOrdinalSection_d I X F x x A S P ∧ M.IsWellOrderType I S A x) ∧
          ∃ Y, SharpOrdinalHull_d hn γ W Y ∧ M.MemberSubset Y X ∧ ∀ x, M.mem x Y → Rd_entry_d x x G := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  have tr := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  have root {s W : M.Domain} (sW : M.PairMember I s W H) : M.MemberSubset W U :=
    fun x hx => ((history.read s W sW x).mp hx).1
  have tail : M.MemberSubset V κ := fun x hx => (base x (root iV x hx)).1
  obtain_dep ⟨X, F, shell, iso, j, elementary, graph⟩ :=
    sharp_cardinal_hull_uncollapse_l ZC hw standard card above layer γ tail large
  obtain ⟨absent, fixed, imageOrd, strict, inShell, least⟩ :=
    shell.uncollapse_critical_l Z tr iso elem elementary graph ord moved fixedLower
      (fun x hx => fixedBase x (root iV x.val hx))
  obtain_dep ⟨c, R, code, read⟩ := smdl_membership_l I Z (X := C) ⟨γ.val, γ.property⟩
  have model : Smem_d I c C R := ⟨code, read⟩
  obtain_dep ⟨G, bij, map, reverse⟩ := sharp_uncollapse_smap_l Z hw standard model tr
    shell.subset iso elementary graph
  refine ⟨X, F, G, c, R, shell, iso, model, bij, map, reverse, absent, j, elementary, graph,
    fixed, imageOrd, strict, inShell, (reverse _ _).mpr (graph γ), least, ?_⟩
  intro l W il lW
  have later (x : M.Domain) (hx : M.mem x W) :=
    SharpTailHistory_d.hull_later_section_l Z history il iV lW hx (base x (root lW x hx)).2 shell iso tr
  refine ⟨fun x hx => ⟨(reverse x x).mpr (later x hx).1, (later x hx).2⟩, ?_⟩
  have nested : M.MemberSubset W V := fun x hx => (history.edge_l il iV lW hx).1
  obtain_dep ⟨Y, child⟩ := sharp_ordinal_hull_exists_l Z hw standard card.1 layer γ
    (fun x hx => shell.subset x (shell.tail x (nested x hx)))
  refine ⟨Y, child, child.mono_l shell (fun _ h => h) nested, fun x hx => ?_⟩
  have tailFixed (y : ((rt_model_l C hn)).Domain) (hy : M.mem y.val W) : j y = y := by
    obtain ⟨edge, _, _, _, slice, typed⟩ := later y.val hy
    exact (sharp_uncollapse_fixed_iff_order_type_l Z slice iso graph edge).mpr typed
  let y : ((rt_model_l C hn)).Domain := ⟨x, child.subset x hx⟩
  have diagonal := graph y
  rw [child.fixed_l elementary fixed tailFixed y hx] at diagonal
  exact (reverse x x).mpr diagonal

end YesMetaZFC.SetTheory.InnerModel
