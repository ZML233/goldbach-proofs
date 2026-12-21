import Conjectures.YesMetaSetTheory.SharpNondomesticOriginalExtenderRankWindow.NondomesticExtenderRankWindow
import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderStrongPersistence
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! # 原被动截段中同一候选的全部秩界

扩张子、源层及其窗口在同一个被动截段内解释。先枚举给定的覆盖层，再为
枚举序数及两个指定秩界选取同一个原扩张子。由此得到该截段的内部共尾
强性语句，作为原顶迭代的起始语义。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

section

variable (CM : M.Models ZFC)

/-- 固定 μ 的原短扩张子。每项给出同一个局部 Jensen 源以及
指定序数界处由原有界幂集像给出的正向覆盖。 -/
noncomputable def Nd_cofinal_jensen_extenders_d (μ : M.Domain) : Prop :=
  ∀ γ, M.IsOrdinal γ →
    ∃ ω K L F A α C B ζ H c R,
      Ex_short_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ L F ∧ Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ K C R ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c C R ∧
      Nd_jensen_extender_cover_d ω μ L K C F γ ∧ M.IsOrdinal α ∧ InnerModel.Ja_value_d A α C ∧
      M.mem B C ∧ M.mem ζ C ∧ M.IsLimitOrdinal ζ ∧ V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ζ H ∧ M.MemberSubset H B ∧
      M.mem γ ζ ∧ M.mem γ L

include CM in
private theoremₛ nd_ordinals_above_l {a b}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) :
    ∃ γ, M.IsOrdinal γ ∧ M.mem a γ ∧ M.mem b γ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l CM)) oa ob with eq | ab | ba
  · obtain_dep ⟨γ, oγ, next⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l CM)) ob
    exact ⟨γ, oγ, eq.symm ▸ next.predecessor_mem, next.predecessor_mem⟩
  · obtain_dep ⟨γ, oγ, next⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l CM)) ob
    exact ⟨γ, oγ, oγ.transitive b next.predecessor_mem a ab, next.predecessor_mem⟩
  · obtain_dep ⟨γ, oγ, next⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l CM)) oa
    exact ⟨γ, oγ, next.predecessor_mem, oγ.transitive a next.predecessor_mem b ba⟩

/-- 从同一候选的原扩张子生成其内部基数性及任意两个内部序数界的秩见证。 -/
theoremₛ Nd_cofinal_jensen_extenders_d.rank_strong_l {μ}
    (family : Nd_cofinal_jensen_extenders_d CM μ) (wf : WellFounded M.mem) :
    Nd_rank_strong_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) μ := by
  have zf : M.Models ZF := (ZFC.models_zf_l CM)
  obtainₛ zero, empty := ⟪∅[M]⟫
  obtain_dep ⟨ω₀, _, _, _, _, _, _, _, _, _, _, _, first, _⟩ :=
    family zero (Structure.IsOrdinal.of_no_members empty)
  refine ⟨first.critical, ?_⟩
  intro η θ hη hθ
  obtain_dep ⟨W, low⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) hη
  obtain_dep ⟨ξ, card, f, bij⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) CM W
  obtain_dep ⟨ρ, oρ, ηρ, θρ⟩ := nd_ordinals_above_l CM hη hθ
  obtain_dep ⟨σ, oσ, ω₀σ, ξσ⟩ := nd_ordinals_above_l CM (first.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l CM))) card.1
  obtain_dep ⟨β, oβ, ρβ, σβ⟩ := nd_ordinals_above_l CM oρ oσ
  obtain_dep ⟨γ, oγ, βγ, μγ⟩ := nd_ordinals_above_l CM oβ first.critical.1
  have ργ := oγ.transitive β βγ ρ ρβ
  have σγ := oγ.transitive β βγ σ σβ
  have ηγ := oγ.transitive ρ ργ η ηρ
  have θγ := oγ.transitive ρ ργ θ θρ
  have ξγ := oγ.transitive σ σγ ξ ξσ
  have ω₀γ := oγ.transitive σ σγ ω₀ ω₀σ
  obtain_dep ⟨ω, K, L, F, A, α, C, B, ζ, H, c, R, short, source, mc, strength, oa, level,
    bC, ζC, limit, upper, cover, γζ, γL⟩ := family γ oγ
  have ωγ : M.mem ω γ := (first.omega.eq_l (ZFC.models_zf_l CM).1 short.omega) ▸ ω₀γ
  exact (ja_nondomestic_extender_window_l CM wf short source mc strength oa level bC ζC limit
    upper cover γζ γL ωγ ξγ (limit.1.transitive γ γζ μ μγ) ηγ
    (limit.1.transitive γ γζ θ θγ) low bij).1

end

variable (Z : M.Models ZF)

include Z in
/-- 在原被动段内读取固定候选 μ 的强性，供同一序数的初等像和类界使用。 -/
theoremₛ nd_cut_strong_of_jensen_extenders_l {U b μ}
    (wf : WellFounded M.mem) (tu : M.TransitiveSet U)
    (hb : M.mem b U) (CM : (rt_model_l U ⟨⟨b, hb⟩⟩).Models ZFC)
    (hμ : M.mem μ U) (family : Nd_cofinal_jensen_extenders_d CM ⟨μ, hμ⟩) :
    Nd_cut_strong_d U μ := by
  let P := rt_model_l U ⟨⟨b, hb⟩⟩
  have well : WellFounded P.mem := InvImage.wf (fun x : P.Domain => x.val) wf
  let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
  exact (nd_cut_strong_read_l Z tu hμ J).mpr
    (Nd_cofinal_jensen_extenders_d.rank_strong_l CM family well)

/-- 与原临界点 κ 配套的同一个被动截段获得整个共尾强性语句。
截段中的外部良基性由原环境的隶属关系沿子类型限制继承。 -/
theoremₛ nd_cut_strongs_of_jensen_extenders_l {X κ U b}
    (wf : WellFounded M.mem) (tx : M.TransitiveSet X) (cut : Nd_rank_cut_d X κ U)
    (hb : M.mem b U) (CM : (rt_model_l U ⟨⟨b, hb⟩⟩).Models ZFC)
    (cofinal : ∀ x, M.mem x κ → ∃ μ, ∃ hμ : M.mem μ κ,
      M.mem x μ ∧ Nd_cofinal_jensen_extenders_d CM
        ⟨μ, cut.hierarchy.ordinal_subset_l Z tx cut.member μ hμ⟩) :
    Nd_cut_strongs_d U := by
  let hn : Nonempty {a : M.Domain // M.mem a U} := ⟨⟨b, hb⟩⟩
  let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
  have tu := cut.hierarchy.transitive_l tx cut.member
  refine nd_cut_strongs_of_native_l Z tu hb J ?_
  intro x ox
  have ambient := (rt_ordinal_iff_l tu hn (ZF.modelsKP Z) x).mp ox
  have xκ := cut.hierarchy.ordinal_height_l Z tx cut.member ambient x.property
  obtain_dep ⟨μ, μκ, xμ, extenders⟩ := cofinal x.val xκ
  have μU := cut.hierarchy.ordinal_subset_l Z tx cut.member μ μκ
  have strong := nd_cut_strong_of_jensen_extenders_l Z wf tu hb CM μU extenders
  exact ⟨⟨μ, μU⟩, xμ, (nd_cut_strong_read_l Z tu μU J).mp strong⟩

/-- 原内部扩张子产生起始共尾语义，随后由已有实际顶迭代入腿搬运。 -/
theoremₛ Nd_top_predicate_history_d.cone_rank_strongs_of_jensen_extenders_l
    {ω c₀ α T Q G E C d N W P i₀ κ c X R U b}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (start : Rd_entry_d i₀ κ C) (row : Rd_entry_d i₀ c Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (κX : M.mem κ X)
    (cut : Nd_rank_cut_d X κ U) (wf : WellFounded M.mem)
    (hb : M.mem b U) (CM : (rt_model_l U ⟨⟨b, hb⟩⟩).Models ZFC)
    (cofinal : ∀ x, M.mem x κ → ∃ μ, ∃ hμ : M.mem μ κ,
      M.mem x μ ∧ Nd_cofinal_jensen_extenders_d CM
        ⟨μ, cut.hierarchy.ordinal_subset_l Z tx cut.member μ hμ⟩) :
    ∃ ν V, M.mem ν N ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧
      Nd_rank_cut_d N ν V ∧ Nd_cut_strongs_d V ∧
      ∀ x, M.mem x ν → ∃ i a f d' Y S B μ,
        Nd_cone_strong_witness_d Z Q C P V x i a f d' Y S B μ ν := by
  have strong := nd_cut_strongs_of_jensen_extenders_l Z wf tx cut hb CM cofinal
  exact h.cone_rank_strongs_l Z lim cone mn tn start row mx tx κX cut strong

end YesMetaZFC.SetTheory.LargeCardinal
