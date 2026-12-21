import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRankCut
import Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength.NondomesticParentRankWindow

/-! # 原 Jensen 层中的实际局部秩窗与强性见证

从原层内已覆盖较高真实秩层的容器构造较早秩窗及其完整历史。
再限制同一原初等图，向 StrongWitness 提交实际源窗、目标窗和临界点。
定义 2.9(c) 的 Jensen 强性如何产生所列原图和覆盖容器仍待证明。
-/
namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在同一 Jensen 层内切出真实 Vζ，再回收较早 Vδ 及其原递归历史。 -/
theoremₛ ja_nondomestic_rank_window_l {A α C B ζ H δ}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α C)
    (bC : M.mem B C) (ζC : M.mem ζ C) (limit : M.IsLimitOrdinal ζ)
    (upper : V_d (kp_pair_l (ZF.modelsKP Z)) ζ H) (cover : M.MemberSubset H B) (δζ : M.mem δ ζ) :
    M.mem H C ∧ ∃ X, V_d (kp_pair_l (ZF.modelsKP Z)) δ X ∧ M.mem X C ∧ Vr_d C δ X := by
  have tc := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨D, dC, cut⟩ := ja_rank_cut_l Z oa level bC ζC upper
  have same : D = H := Z.1.eq_of_same_members D H fun x =>
    (cut x).trans ⟨And.left, fun hx => ⟨hx, cover x hx⟩⟩
  have hC : M.mem H C := same ▸ dC
  obtain_dep ⟨X, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (limit.1.mem δζ)
  have xH := ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank upper δζ
  obtain_dep ⟨D₀, F₀, dH, fH, cert, _⟩ := vr_source_l Z upper limit δζ rank
  exact ⟨hC, X, rank, tc H hC X xH, D₀, F₀, tc H hC D₀ dH, tc H hC F₀ fH,
    fun t _ => cert t⟩

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ nd_pair_below_limit_l {ζ x y}
    (limit : M.IsLimitOrdinal ζ) (xζ : M.mem x ζ) (yζ : M.mem y ζ) :
    ∃ δ, M.mem δ ζ ∧ M.mem x δ ∧ M.mem y δ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (limit.1.mem xζ) (limit.1.mem yζ) with
    rfl | xy | yx
  · obtain_dep ⟨δ, δζ, xδ⟩ := limit.2.2 x xζ
    exact ⟨δ, δζ, xδ, xδ⟩
  · obtain_dep ⟨δ, δζ, yδ⟩ := limit.2.2 y yζ
    exact ⟨δ, δζ, (limit.1.mem δζ).transitive y yδ x xy, yδ⟩
  · obtain_dep ⟨δ, δζ, xδ⟩ := limit.2.2 x xζ
    exact ⟨δ, δζ, xδ, (limit.1.mem δζ).transitive x xδ y yx⟩

include Z in
private theoremₛ nd_three_below_limit_l {ζ μ η θ}
    (limit : M.IsLimitOrdinal ζ) (μζ : M.mem μ ζ) (ηζ : M.mem η ζ) (θζ : M.mem θ ζ) :
    ∃ δ, M.mem δ ζ ∧ M.mem μ δ ∧ M.mem η δ ∧ M.mem θ δ := by
  obtain_dep ⟨γ, γζ, μγ, ηγ⟩ := nd_pair_below_limit_l Z limit μζ ηζ
  obtain_dep ⟨δ, δζ, γδ, θδ⟩ := nd_pair_below_limit_l Z limit γζ θζ
  exact ⟨δ, δζ, (limit.1.mem δζ).transitive γ γδ μ μγ,
    (limit.1.mem δζ).transitive γ γδ η ηγ, θδ⟩

/-- 原 Jensen 父图在一个新选出的局部秩窗上生成实际有界强性见证。
输入为原图、其临界点和覆盖数据，源高与两个界均严格落在原 ζ 窗内。 -/
theoremₛ ja_nondomestic_bounded_rank_strength_l
    {ω A α C B ζ H c R d T S j μ k η θ W}
    (wf : WellFounded M.mem) (hω : M.IsOmega ω)
    (oa : M.IsOrdinal α) (level : InnerModel.Ja_value_d A α C)
    (bC : M.mem B C) (ζC : M.mem ζ C) (limit : M.IsLimitOrdinal ζ)
    (upper : V_d (kp_pair_l (ZF.modelsKP Z)) ζ H) (sourceCover : M.MemberSubset H B)
    (μζ : M.mem μ ζ) (ηζ : M.mem η ζ) (θζ : M.mem θ ζ)
    (tt : M.TransitiveSet T) (mc : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (mt : Smem_d (kp_pair_l (ZF.modelsKP Z)) d T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C T j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) C j μ k)
    (low : V_d (kp_pair_l (ZF.modelsKP Z)) η W) (targetCover : M.MemberSubset W T) (above : M.mem η k) :
    ∃ δ X β Y q a P b Q, M.mem δ ζ ∧ M.mem μ δ ∧ M.mem η δ ∧ M.mem θ δ ∧
      V_d (kp_pair_l (ZF.modelsKP Z)) δ X ∧ M.mem X C ∧ Vr_d C δ X ∧
      Rd_entry_d δ β j ∧ Rd_entry_d X Y j ∧ M.mem Y T ∧ Vr_d T β Y ∧ M.mem W Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y Q ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X Y q ∧
      (∀ x y, Rd_entry_d x y q ↔ M.mem x X ∧ Rd_entry_d x y j) ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X q μ k ∧ Nd_bounded_rank_strength_d (kp_pair_l (ZF.modelsKP Z)) μ η θ := by
  have tc := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨δ, δζ, μδ, ηδ, θδ⟩ := nd_three_below_limit_l Z limit μζ ηζ θζ
  obtain_dep ⟨_, X, rank, xC, history⟩ :=
    ja_nondomestic_rank_window_l Z oa level bC ζC limit upper sourceCover δζ
  obtain_dep ⟨β, Y, q, a, P, b, Q, δβ, xy, yT, target, wY, mx, my, restricted, graph,
      smallCritical, bounded⟩ :=
    nd_bounded_rank_strength_of_parent_window_l Z wf hω tc tt mc mt map critical
      (tc ζ ζC δ δζ) xC rank history μδ ηδ θδ low targetCover above
  exact ⟨δ, X, β, Y, q, a, P, b, Q, δζ, μδ, ηδ, θδ, rank, xC, history, δβ, xy, yT,
    target, wY, mx, my, restricted, graph, smallCritical, bounded⟩

end YesMetaZFC.SetTheory.LargeCardinal
