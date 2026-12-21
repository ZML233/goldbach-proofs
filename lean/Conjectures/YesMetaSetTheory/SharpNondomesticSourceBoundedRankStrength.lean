import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength.NondomesticCoveredRankWindow
import Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength.NondomesticParentRankWindow
import Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength.NondomesticSourceStrongFamily

theorem Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω A α C B ζ H c R d T S j μ k η θ W : M.Domain}
    (wf : WellFounded M.mem) (hω : M.IsOmega ω)
    (oa : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C)
    (bC : M.mem B C) (ζC : M.mem ζ C) (limit : M.IsLimitOrdinal ζ)
    (upper : YesMetaZFC.SetTheory.V_d I ζ H) (sourceCover : M.MemberSubset H B)
    (μζ : M.mem μ ζ) (ηζ : M.mem η ζ) (θζ : M.mem θ ζ)
    (tt : M.TransitiveSet T)
    (mc : YesMetaZFC.SetTheory.Internal.Smem_d I c C R)
    (mt : YesMetaZFC.SetTheory.Internal.Smem_d I d T S)
    (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d C T j)
    (critical : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I C j μ k)
    (low : YesMetaZFC.SetTheory.V_d I η W) (targetCover : M.MemberSubset W T)
    (above : M.mem η k),
    ∃ δ X β Y q a P b Q : M.Domain,
      M.mem δ ζ ∧ M.mem μ δ ∧ M.mem η δ ∧ M.mem θ δ ∧
      YesMetaZFC.SetTheory.V_d I δ X ∧ M.mem X C ∧ YesMetaZFC.SetTheory.Vr_d C δ X ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ β j ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d X Y j ∧
      M.mem Y T ∧ YesMetaZFC.SetTheory.Vr_d T β Y ∧ M.mem W Y ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I a X P ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I b Y Q ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω a b X Y q ∧
      (∀ x y : M.Domain, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y q ↔
        M.mem x X ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j) ∧
      YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X q μ k ∧
      (∃ ω₀ δ₀ X₀ e₀ N₀ j₀ W₀ k₀ : M.Domain,
        M.IsOmega ω₀ ∧ M.mem μ δ₀ ∧ M.mem η δ₀ ∧ M.mem θ δ₀ ∧
        YesMetaZFC.SetTheory.V_d I δ₀ X₀ ∧ YesMetaZFC.SetTheory.V_d I η W₀ ∧
        (∀ x : M.Domain, ¬ M.mem x e₀) ∧
        M.TransitiveSet N₀ ∧ M.MemberSubset δ₀ N₀ ∧ M.MemberSubset W₀ N₀ ∧
        YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω₀ X₀ e₀ N₀ e₀ j₀ ∧
        YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X₀ j₀ μ k₀ ∧ M.mem η k₀) := by
  intro M Z I ω A α C B ζ H c R d T S j μ k η θ W
  intro wf hω oa level bC ζC limit upper sourceCover μζ ηζ θζ tt mc mt map critical
    low targetCover above
  rcases @YesMetaZFC.SetTheory.LargeCardinal.ja_nondomestic_bounded_rank_strength_l
      M Z ω A α C B ζ H c R d T S j μ k η θ W
      wf hω oa level bC ζC limit upper sourceCover μζ ηζ θζ tt mc mt map critical
      low targetCover above with
    ⟨δ, X, β, Y, q, a, P, b, Q, δζ, μδ, ηδ, θδ, rank, xC, sourceHistory,
      δβ, xy, yT, targetHistory, wY, mx, my, restricted, readback, localCritical, bounded⟩
  unfold YesMetaZFC.SetTheory.LargeCardinal.Nd_bounded_rank_strength_d at bounded
  rcases bounded with
    ⟨ω₀, δ₀, X₀, e₀, N₀, j₀, W₀, k₀, omega₀, μδ₀, ηδ₀, θδ₀, rank₀, low₀,
      empty₀, transitive₀, ordinalCover₀, rankCover₀, embedding₀, critical₀, above₀⟩
  refine ⟨δ, X, β, Y, q, a, P, b, Q, δζ, μδ, ηδ, θδ, rank, xC, sourceHistory,
    δβ, xy, yT, targetHistory, wY, mx, my, restricted, readback, localCritical, ?_⟩
  exact ⟨ω₀, δ₀, X₀, e₀, N₀, j₀, W₀, k₀, omega₀, μδ₀, ηδ₀, θδ₀, rank₀, low₀,
    empty₀, transitive₀, (fun x hx => ordinalCover₀ x hx), (fun x hx => rankCover₀ x hx),
    embedding₀, critical₀, above₀⟩
