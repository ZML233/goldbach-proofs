import Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength.NondomesticCoveredRankWindow
import Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength.TopExtenderStrongWitness
import YesMetaZFC.Model.SetTheory.Embedding.TransitiveRestriction

/-! # 原初等图限制到真实局部秩窗

原图的源载体可以是 Jensen 层。给定其中的实际局部秩窗和历史，
先识别其目标相对秩窗，再限制原图，保留原临界点和目标覆盖层。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从原父图构造局部限制图，并将其交给已有的有界强性消费者。
外部良基性是现有全 Smap 限制定理的适用前提。 -/
theoremₛ nd_bounded_rank_strength_of_parent_window_l
    {ω c C R d T S j μ k δ X η θ W}
    (wf : WellFounded M.mem) (hω : M.IsOmega ω)
    (tc : M.TransitiveSet C) (tt : M.TransitiveSet T)
    (mc : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (mt : Smem_d (kp_pair_l (ZF.modelsKP Z)) d T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C T j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) C j μ k)
    (δC : M.mem δ C) (xC : M.mem X C)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ X) (history : Vr_d C δ X)
    (μδ : M.mem μ δ) (ηδ : M.mem η δ) (θδ : M.mem θ δ)
    (low : V_d (kp_pair_l (ZF.modelsKP Z)) η W) (cover : M.MemberSubset W T) (above : M.mem η k) :
    ∃ β Y q a P b Q, Rd_entry_d δ β j ∧ Rd_entry_d X Y j ∧
      M.mem Y T ∧ Vr_d T β Y ∧ M.mem W Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y Q ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X Y q ∧
      (∀ x y, Rd_entry_d x y q ↔ M.mem x X ∧ Rd_entry_d x y j) ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X q μ k ∧ Nd_bounded_rank_strength_d (kp_pair_l (ZF.modelsKP Z)) μ η θ := by
  obtain_dep ⟨β, _, δβ⟩ := map.1.1.2.2 δ δC
  obtain_dep ⟨Y, yT, xy⟩ := map.1.1.2.2 X xC
  have target : Vr_d T β Y := (map.hierarchy_l Z hω tc tt mc mt δβ xy).mp history
  have kβ := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mc mt critical.image δβ).mp μδ
  have oβ := map.ordinal_l Z hω tc tt mc mt δβ (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rank)
  have ηβ := oβ.transitive k kβ η above
  have wY := target.covered_rank_mem_l Z tt yT ηβ low cover
  have tx := v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank
  have ty := target.transitive_l tt yT
  have μX := ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank μδ
  have kY := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mc mt critical.image xy).mp μX
  obtain_dep ⟨a, P, mx⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨μ, μX⟩
  obtain_dep ⟨b, Q, my⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨k, kY⟩
  obtain_dep ⟨q, restricted, graph⟩ := Smap_d.transitive_restrict_l Z wf hω tc tt
    mc mt map xy tx ty mx my
  have smallCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X q μ k :=
    ⟨critical.ordinal, μX, critical.ordinal_image, (graph μ k).mpr ⟨μX, critical.image⟩,
      critical.moved, fun x xμ => (graph x x).mpr ⟨tx μ μX x xμ, critical.fixed x xμ⟩⟩
  have bounded := nd_bounded_rank_strength_of_map_l Z hω μδ ηδ θδ rank low mx my
    restricted smallCritical ty (ty W wY) above
  exact ⟨β, Y, q, a, P, b, Q, δβ, xy, yT, target, wY, mx, my, restricted, graph,
    smallCritical, bounded⟩

end YesMetaZFC.SetTheory.LargeCardinal
