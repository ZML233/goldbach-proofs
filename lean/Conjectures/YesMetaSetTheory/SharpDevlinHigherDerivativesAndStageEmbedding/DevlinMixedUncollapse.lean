import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinHullLater
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullGap

/-! # Devlin V.4.2 Claim 2 的混合壳和实际逆图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 以原行的坐标为首段，以后行的原尾集为另一参数块。
    用原行的逆坍塌拉回中间序数，确定混合壳逆坍塌的移动点。
    所有更晚壳由原前缀容量在同一实际逆图上逐点固定。 -/
theoremₛ SharpTailHistory_d.devlin_mixed_uncollapse_l (ZC : M.Models ZFC)
    {ω κ θ U H l V Y c R : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (above : M.mem ω κ) (layer : Jh_value_d κ C)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ U H)
    (base : ∀ x, M.mem x U → M.mem x κ ∧
      M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x)
    (lV : Rd_entry_d l V H)
    (large : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ V)
    {γ b : ((rt_model_l C hn)).Domain} {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} (elem : Pe_d e)
    (laterShell : SharpOrdinalHull_d hn γ V Y)
    (imageOrdinal : M.IsOrdinal (e γ).val) (bOrdinal : M.IsOrdinal b.val)
    (raised : M.mem γ.val (e γ).val) (ordered : M.mem (e γ).val b.val)
    (fixed : e b = b) (fixedTail : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val V → e x = x)
    (bY : M.mem b.val Y)
    (least : ∀ x, M.mem x Y → M.mem x b.val → M.mem x γ.val) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ X P Q, SharpOrdinalHull_d hn (e γ) V X ∧ Mc_iso_d X C P ∧
      M.IsSetBijectionFromTo I Q C X ∧ Smap_d I ω c c C C Q ∧
      (∀ x y, Rd_entry_d x y Q ↔ Rd_entry_d y x P) ∧
      ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ (∀ x, Rd_entry_d (j x).val x.val P) ∧
        j (e γ) = b ∧ Rd_entry_d (e γ).val b.val Q ∧
        (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val (e γ).val → j x = x) ∧
        ∀ r W, M.mem l r → Rd_entry_d r W H → ∀ J, SharpOrdinalHull_d hn γ W J →
          M.MemberSubset J X ∧ ∀ x, M.mem x J → Rd_entry_d x x Q := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let tr := jh_value_transitive_l K layer
  have root {r W : M.Domain} (rW : Rd_entry_d r W H) : M.MemberSubset W U :=
    fun x hx => ((history.read r W rW x).mp hx).1
  have tail : M.MemberSubset V κ := fun x hx => (base x (root lV x hx)).1
  obtain_dep ⟨X, P, mixed, iso, j, elementary, graph⟩ :=
    sharp_cardinal_hull_uncollapse_l ZC hw standard card above layer (e γ) tail large
  have lower : M.MemberSubset γ.val (e γ).val := imageOrdinal.transitive γ.val raised
  have bX := laterShell.mono_l mixed lower (fun _ h => h) b.val bY
  have cut := sharp_uncollapse_cut_l Z tr iso graph elementary (e γ) imageOrdinal mixed.lower
  have moved : j (e γ) = b := by
    apply Subtype.ext
    rcases KP.ordinal_trichotomy_l k cut.1 bOrdinal with eq | lt | gt
    · exact eq
    · obtain_dep ⟨x, xY, notBelow, below⟩ := sharp_hull_gap_pull_l (rt_model_ext_l Z.1 tr hn)
        elem fixed fixedTail laterShell mixed (j (e γ)) cut.2.1 cut.2.2.1 lt
      exact (notBelow (least x.val xY below)).elim
    · exact (KP.mem_irrefl_d k b.val
        (bOrdinal.transitive (e γ).val ordered b.val (cut.2.2.2 b.val bX gt))).elim
  obtain_dep ⟨Q, bij, map, reverse⟩ := sharp_uncollapse_smap_l Z hw standard model tr
    mixed.subset iso elementary graph
  have belowFixed (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val (e γ).val) : j x = x :=
    sharp_uncollapse_fixed_l K tr iso graph imageOrdinal.transitive mixed.lower x hx
  have edge : Rd_entry_d (e γ).val b.val Q :=
    (reverse _ _).mpr (moved ▸ graph (e γ))
  refine ⟨X, P, Q, mixed, iso, bij, map, reverse, j, elementary, graph, moved, edge, belowFixed, ?_⟩
  intro r W lr rW J shell
  have nested : M.MemberSubset W V := fun x hx => (history.edge_l lr lV rW hx).1
  have tailFixed (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val W) : j x = x := by
    obtain ⟨diag, A, S, D, slice, typed⟩ := SharpTailHistory_d.hull_later_section_l
      Z history lr lV rW hx (base x.val (root rW x.val hx)).2 mixed iso tr
    exact (sharp_uncollapse_fixed_iff_order_type_l Z slice iso graph diag).mpr typed
  refine ⟨shell.mono_l mixed lower nested, ?_⟩
  intro x hx
  let p : ((rt_model_l C hn)).Domain := ⟨x, shell.subset x hx⟩
  have diag := graph p
  rw [shell.fixed_l elementary (fun y hy => belowFixed y (lower y.val hy)) tailFixed p hx] at diag
  exact (reverse x x).mpr diag

end YesMetaZFC.SetTheory.InnerModel
