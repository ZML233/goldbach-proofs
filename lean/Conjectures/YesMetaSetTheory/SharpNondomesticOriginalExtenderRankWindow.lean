import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderStrongTransport
import Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength.NondomesticSourceStrongFamily
import Conjectures.YesMetaSetTheory.SharpNondomesticOriginalExtenderRankWindow.NondomesticExtenderRankWindow
import Conjectures.YesMetaSetTheory.SharpNondomesticOriginalExtenderRankWindow.NondomesticOriginalStrongness

theorem Conjectures.YesMetaSetTheory.SharpNondomesticOriginalExtenderRankWindow :
  ∀ {M : YesMetaZFC.SetTheory.Structure},
  let sourceAt := fun (P : YesMetaZFC.SetTheory.Structure)
      (CM : P.Models YesMetaZFC.SetTheory.ZFC) (μ γ ω K L F A α C B ζ H c R : P.Domain) =>
    let J := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
      (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l CM))
    YesMetaZFC.SetTheory.LargeCardinal.Ex_short_d J ω μ L F ∧
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d J ω μ K C R ∧
    YesMetaZFC.SetTheory.Internal.Smem_d J c C R ∧
    (P.mem L C ∧ P.mem F C ∧
      ∃ D Q S Y e, P.mem D C ∧ P.mem Y C ∧ YesMetaZFC.SetTheory.FilterZF.Source_d C μ D ∧
        YesMetaZFC.SetTheory.LargeCardinal.Eb_collapse_d ω μ L K C D F Q S Y e ∧
        ∀ x, P.mem x C → P.MemberSubset x γ → P.mem x Y) ∧
    P.IsOrdinal α ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C ∧
    P.mem B C ∧ P.mem ζ C ∧ P.IsLimitOrdinal ζ ∧ YesMetaZFC.SetTheory.V_d J ζ H ∧
    P.MemberSubset H B ∧ P.mem γ ζ ∧ P.mem γ L
  let extenderFamily := fun (P : YesMetaZFC.SetTheory.Structure)
      (CM : P.Models YesMetaZFC.SetTheory.ZFC) (μ : P.Domain) =>
    ∀ γ, P.IsOrdinal γ →
      ∃ ω K L F A α C B ζ H c R, sourceAt P CM μ γ ω K L F A α C B ζ H c R
  (∀ (CM : M.Models YesMetaZFC.SetTheory.ZFC) {μ : M.Domain}
    (family : extenderFamily M CM μ) (wf : WellFounded M.mem),
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
      (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l CM))
    M.IsCardinal I μ ∧
      ∀ η θ : M.Domain, M.IsOrdinal η → M.IsOrdinal θ →
        (∃ ω δ X e N j W k : M.Domain,
          M.IsOmega ω ∧ M.mem μ δ ∧ M.mem η δ ∧ M.mem θ δ ∧
          YesMetaZFC.SetTheory.V_d I δ X ∧ YesMetaZFC.SetTheory.V_d I η W ∧
          (∀ x : M.Domain, ¬ M.mem x e) ∧ M.TransitiveSet N ∧
          M.MemberSubset δ N ∧ M.MemberSubset W N ∧
          YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X e N e j ∧
          YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X j μ k ∧ M.mem η k) ∧
        ∃ γ ω K L F A α C B ζ H c R W,
          M.IsOrdinal γ ∧ M.mem η γ ∧ M.mem θ γ ∧ M.mem μ γ ∧ sourceAt M CM μ γ ω K L F A α C B ζ H c R ∧
          ∃ d T S j k δ X β Y q a P b Q,
            YesMetaZFC.SetTheory.Internal.Smem_d I d T S ∧
            YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j ∧
            YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I C j μ k ∧
            M.mem δ ζ ∧ M.mem μ δ ∧ M.mem η δ ∧ M.mem θ δ ∧
            YesMetaZFC.SetTheory.V_d I δ X ∧ M.mem X C ∧ YesMetaZFC.SetTheory.Vr_d C δ X ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ β j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d X Y j ∧
            M.mem Y T ∧ YesMetaZFC.SetTheory.Vr_d T β Y ∧ YesMetaZFC.SetTheory.V_d I η W ∧ M.mem W Y ∧
            YesMetaZFC.SetTheory.Internal.Smem_d I a X P ∧ YesMetaZFC.SetTheory.Internal.Smem_d I b Y Q ∧
            YesMetaZFC.SetTheory.Internal.Smap_d I ω a b X Y q ∧
            (∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y q ↔ M.mem x X ∧
              YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j) ∧
            YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X q μ k) ∧
  (∀ (Z : M.Models YesMetaZFC.SetTheory.ZF) {X κ U b : M.Domain}
    (wf : WellFounded M.mem) (tx : M.TransitiveSet X)
    (cut : YesMetaZFC.SetTheory.LargeCardinal.Nd_rank_cut_d X κ U)
    (hb : M.mem b U),
    let P := YesMetaZFC.SetTheory.InnerModel.rt_model_l U ⟨⟨b, hb⟩⟩
    ∀ (CM : P.Models YesMetaZFC.SetTheory.ZFC)
      (cofinal : ∀ x, M.mem x κ → ∃ μ, ∃ hμ : M.mem μ κ,
        M.mem x μ ∧ extenderFamily P CM ⟨μ, cut.hierarchy.ordinal_subset_l Z tx cut.member μ hμ⟩),
      YesMetaZFC.SetTheory.LargeCardinal.Nd_cut_strongs_d U) := by
  intro M sourceAt extenderFamily
  constructor
  · intro CM μ family wf I
    let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l CM
    let KP := YesMetaZFC.SetTheory.ZF.modelsKP Z
    have original : YesMetaZFC.SetTheory.LargeCardinal.Nd_cofinal_jensen_extenders_d CM μ := family
    have strong := YesMetaZFC.SetTheory.LargeCardinal.Nd_cofinal_jensen_extenders_d.rank_strong_l CM original wf
    refine ⟨strong.1, ?_⟩
    intro η θ hη hθ
    have above (a b : M.Domain) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) :
        ∃ γ, M.IsOrdinal γ ∧ M.mem a γ ∧ M.mem b γ := by
      rcases YesMetaZFC.SetTheory.KP.ordinal_trichotomy_l KP oa ob with eq | ab | ba
      · obtain ⟨γ, oγ, succ⟩ := YesMetaZFC.SetTheory.KP.ordinal_successor_l KP ob
        exact ⟨γ, oγ, eq.symm ▸ succ.predecessor_mem, succ.predecessor_mem⟩
      · obtain ⟨γ, oγ, succ⟩ := YesMetaZFC.SetTheory.KP.ordinal_successor_l KP ob
        exact ⟨γ, oγ, oγ.transitive b succ.predecessor_mem a ab, succ.predecessor_mem⟩
      · obtain ⟨γ, oγ, succ⟩ := YesMetaZFC.SetTheory.KP.ordinal_successor_l KP oa
        exact ⟨γ, oγ, succ.predecessor_mem, oγ.transitive a succ.predecessor_mem b ba⟩
    obtain ⟨ω₀, _, _, _, _, _, _, _, _, _, _, _, first, _⟩ := original η hη
    obtain ⟨W, low⟩ := YesMetaZFC.SetTheory.ZF.v_exists_l I Z hη
    obtain ⟨ξ, card, f, bij⟩ := YesMetaZFC.SetTheory.ZFC.cardinal_rep_l I CM W
    obtain ⟨ρ, oρ, ηρ, θρ⟩ := above η θ hη hθ
    obtain ⟨σ, oσ, ω₀σ, ξσ⟩ := above ω₀ ξ (first.omega.isOrdinal KP) card.1
    obtain ⟨β, oβ, ρβ, σβ⟩ := above ρ σ oρ oσ
    obtain ⟨γ, oγ, βγ, μγ⟩ := above β μ oβ first.critical.1
    have ργ := oγ.transitive β βγ ρ ρβ
    have σγ := oγ.transitive β βγ σ σβ
    have ηγ := oγ.transitive ρ ργ η ηρ
    have θγ := oγ.transitive ρ ργ θ θρ
    have ξγ := oγ.transitive σ σγ ξ ξσ
    have ω₀γ := oγ.transitive σ σγ ω₀ ω₀σ
    obtain ⟨ω, K, L, F, A, α, C, B, ζ, H, c, R, short, source, mc, strength, oa, level,
      bC, ζC, limit, upper, cover, γζ, γL⟩ := original γ oγ
    have ωγ : M.mem ω γ := (first.omega.eq_l Z.1 short.omega) ▸ ω₀γ
    have window := YesMetaZFC.SetTheory.LargeCardinal.ja_nondomestic_extender_window_l CM
      wf short source mc strength oa level bC ζC limit upper cover γζ γL ωγ ξγ
      (limit.1.transitive γ γζ μ μγ) ηγ (limit.1.transitive γ γζ θ θγ) low bij
    exact ⟨window.1, γ, ω, K, L, F, A, α, C, B, ζ, H, c, R, W, oγ, ηγ, θγ, μγ,
      ⟨short, source, mc, strength, oa, level, bC, ζC, limit, upper, cover, γζ, γL⟩, window.2⟩
  · intro Z X κ U b wf tx cut hb P CM cofinal
    exact YesMetaZFC.SetTheory.LargeCardinal.nd_cut_strongs_of_jensen_extenders_l Z wf tx cut hb CM cofinal
