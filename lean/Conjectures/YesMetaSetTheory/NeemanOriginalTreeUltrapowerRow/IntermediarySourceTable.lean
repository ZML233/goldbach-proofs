import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit.ShrubSwitchSet

/-! # 按原树换源集合构造超幂源表

源表的每一行由原树的实际前驱索引，不用后继序数的直接前一项。
严格下降选择坍塌壳，见证等号选择原前驱模型。源表定义在原树的全部后继节点上。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate It_shrub_source_row_d / it_shrub_source_row_m (T S N K s c) in M using Z.1 :=
  ⟪∃ k, it_pred_sat_l(T,k,s) ∧
    ((s ∈ S ∧ rd_entry0_sat_l(k,c,K)) ∨ (s ∉ S ∧ rd_entry0_sat_l(k,c,N)))⟫

/-- 用原树和见证得到一张实际的施加源表，逐边给出原文两种情况的准确读法。
    返回的换源集合可直接用于无换源尾段的直极限构造。 -/
theoremₛ It_drop_witness_d.intermediary_sources_l {ω α T Q G E Θ N K : M.Domain}
    (witness : It_drop_witness_d Z ω α Q G E Θ)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G)
    (full : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) N) (hull : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) K)
    (models : ∀ k s, M.mem s α → It_pred_d T k s →
      (∃ c, Rd_entry_d k c N) ∧ (∃ c, Rd_entry_d k c K)) :
    ∃ S B H, (∀ s, M.mem s S ↔ It_witness_switch_d T G Θ s) ∧
      (∀ s, M.mem s B ↔ M.mem s α ∧ ∃ n, M.SuccessorOf s n) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B H ∧
      ∀ s n k f θₖ θₛ y c, M.SuccessorOf s n → It_pred_d T k s → It_map_d G k s f →
        Rd_entry_d k θₖ Θ → Rd_entry_d s θₛ Θ → Rd_entry_d θₖ y f →
        (Rd_entry_d s c H ↔
          (M.mem θₛ y ∧ Rd_entry_d k c K) ∨ (θₛ = y ∧ Rd_entry_d k c N)) := by
  obtain ⟨S, readS, cases⟩ := witness.switch_set_l Z diagram
  obtainₛ B, readB := ⟪s ∈ α | ∃ n, KP.succ0_sat_l(s,n)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D, _range, H, graph, readH := ⟪s ∈ B ↦ c | It_shrub_source_row_d(T,S,N,K,s,c)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro s hs
    obtain ⟨sα, n, succ⟩ := (readB s).mp hs
    obtain ⟨k, pred⟩ := diagram.order.predecessor n s sα succ
    obtain ⟨fullRow, hullRow⟩ := models k s sα pred
    by_cases sw : M.mem s S
    · obtain ⟨c, kc⟩ := hullRow
      exact ⟨c, k, pred, Or.inl ⟨sw, kc⟩⟩
    · obtain ⟨c, kc⟩ := fullRow
      exact ⟨c, k, pred, Or.inr ⟨sw, kc⟩⟩
  case unique =>
    rintro s hs c d ⟨k, pred, left⟩ ⟨k', pred', right⟩
    have same := It_pred_d.unique_l Z diagram.order pred pred' ((readB s).mp hs).1
    subst k'
    rcases left with ⟨sw, kc⟩ | ⟨sw, kc⟩
    · exact right.elim (fun h => hull.2 k c d kc h.2) (fun h => (h.1 sw).elim)
    · exact right.elim (fun h => (sw h.1).elim) (fun h => full.2 k c d kc h.2)
  refine ⟨S, B, H, readS, readB, graph.1, graph.2.1, ?_⟩
  intro s n k f θₖ θₛ y c succ pred edge source target value
  have sα := (diagram.order.bound k s (diagram.map_bound_l Z edge)).2
  have sB := (readB s).mpr ⟨sα, n, succ⟩
  obtain ⟨drop, keep⟩ := cases s n k f θₖ θₛ y succ pred edge source target value
  refine (readH s c).trans ⟨?_, ?_⟩
  · rintro ⟨_, k', pred', row⟩
    have same := It_pred_d.unique_l Z diagram.order pred' pred sα
    subst k'
    exact row.imp (fun h => ⟨drop.mp h.1, h.2⟩) (fun h => ⟨keep.mp h.1, h.2⟩)
  · intro row
    exact ⟨sB, k, pred,
      row.imp (fun h => ⟨drop.mpr h.1, h.2⟩) (fun h => ⟨keep.mpr h.1, h.2⟩)⟩

end YesMetaZFC.SetTheory.LargeCardinal
