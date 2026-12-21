import Conjectures.YesMetaSetTheory.SharpNondomesticSourceBoundedRankStrength.NondomesticSourceStrongFamily
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Limit

/-! # 同一原扩张子超幂的目标秩窗

在被动段内枚举指定累积层。原扩张子的有界幂集像搬运这一个枚举的隶属码，
由同一传递超幂内的塌缩唯一性恢复该秩层及其枚举。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

/-- 同一原扩张子的有界幂集像包含源中给定序数界内的全部子集。 -/
noncomputable def Nd_jensen_extender_cover_d (ω μ L K C F γ : M.Domain) : Prop :=
  M.mem L C ∧ M.mem F C ∧
  ∃ P A Q Y e, M.mem P C ∧ M.mem Y C ∧ FilterZF.Source_d C μ P ∧
    Eb_collapse_d ω μ L K C P F A Q Y e ∧
    ∀ x, M.mem x C → M.MemberSubset x γ → M.mem x Y

/-- 在指定的实际超幂上读取原有界幂集像，包括它覆盖的每个源内子集。 -/
private theoremₛ nd_jensen_extender_cover_realize_l
    {ω μ L K C F γ R c d T S j}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ K C R) (family : Em_source_d ω μ L C F)
    (hμ : M.IsOrdinal μ) (mc : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c C R) (mt : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d T S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ L F c d j)
    (strength : Nd_jensen_extender_cover_d ω μ L K C F γ) :
    ∀ x, M.mem x C → M.MemberSubset x γ → M.mem x T := by
  obtain_dep ⟨_, _, P, _, _, Y, _, pC, _, power, collapse, cover⟩ := strength
  have trans : M.TransitiveSet P := by
    intro x xP y yx
    have yμ := ((power x).mp xP).2 y yx
    exact (power y).mpr ⟨source.transitive μ source.cardinal_mem y yμ, hμ.transitive y yμ⟩
  have edge := (collapse.image_l (ZFC.models_zf_l CM) source family mc mt ultra pC trans).1
  have yT := (ultra.elementary_l (ZFC.models_zf_l CM) mc.1 mt.1).1.1.output_mem_of_pairMember edge
  exact fun x xC sub => ultra.transitive_l (ZFC.models_zf_l CM) mt.1 Y yT x (cover x xC sub)

/-- 同一源内的高秩容器回收实际枚举，有限列覆盖将隶属码送入原超幂。 -/
theoremₛ nd_jensen_ultra_target_rank_l
    {ω μ K L F A α C B ζ H c R d T S j γ η W ξ f}
    (short : Ex_short_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ L F) (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ K C R)
    (strength : Nd_jensen_extender_cover_d ω μ L K C F γ)
    (oa : M.IsOrdinal α) (level : InnerModel.Ja_value_d A α C)
    (bC : M.mem B C) (ζC : M.mem ζ C) (limit : M.IsLimitOrdinal ζ)
    (upper : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ζ H) (sourceCover : M.MemberSubset H B)
    (γζ : M.mem γ ζ) (γL : M.mem γ L) (ωγ : M.mem ω γ) (ξγ : M.mem ξ γ)
    (ηζ : M.mem η ζ) (low : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) η W) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) f ξ W)
    (mc : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c C R) (mt : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d T S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ L F c d j) :
    ∃ k, Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) C j μ k ∧ M.MemberSubset L k ∧ M.mem W T := by
  let family := short.measures.source_l (ZF.modelsKP (ZFC.models_zf_l CM)) (fun _ D _ _ => ZF.exists_powerSet (ZFC.models_zf_l CM) D) C
  let coherent := short.coherent.source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) C
  have map := ultra.elementary_l (ZFC.models_zf_l CM) mc.1 mt.1
  have tt := ultra.transitive_l (ZFC.models_zf_l CM) mt.1
  obtain_dep ⟨k, kT, image⟩ := map.1.1.2.2 μ source.cardinal_mem
  have support := It_ultra_d.support_l (ZFC.models_zf_l CM) source family coherent short.atoms (short.normal.source_l C)
    short.critical.1 short.length mc mt ultra image
  have critical := It_ultra_d.critical_pre_l (ZFC.models_zf_l CM) source short.toEx_pre_d mc mt ultra image
  obtain_dep ⟨hH, _, _, _, _⟩ :=
    ja_nondomestic_rank_window_l (ZFC.models_zf_l CM) oa level bC ζC limit upper sourceCover γζ
  have γH := ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) upper γζ
  have γC := source.transitive H hH γ γH
  have γT := tt k kT γ (support γ γL)
  have oγ := limit.1.mem γζ
  have below := oγ.transitive ω ωγ
  have ξbelow := oγ.transitive ξ ξγ
  have ξH := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) upper γ γH ξ ξγ
  have wH := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) low upper ηζ
  obtain_dep ⟨D₀, dH, ξD, wD⟩ := v_joint_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) upper ξH wH
  have fH := v_relation_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) upper limit dH (F := f) (fun p hp => by
    obtain_dep ⟨a, ha, b, hb, pair⟩ := (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l CM)) bij.1.1).1 p hp
    exact ⟨a, ξD a ha, b, wD b hb, pair⟩)
  have theory := source.theory.map_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) short.omega mc.1 mt.1 map
  obtain_dep ⟨_, src⟩ := source.rebase_l γC below
    (sc_ordinal_small_l (ZFC.models_zf_l CM) short.omega source.transitive mc source.theory γC oγ)
  obtain_dep ⟨_, dst⟩ := source.successor_l (ZFC.models_zf_l CM) mc mt tt map γT below
    (sc_ordinal_small_l (ZFC.models_zf_l CM) short.omega tt mt theory γT oγ)
  obtain_dep ⟨J, seq⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) short.omega γ
  have jH := ZF.v_fseq_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) upper limit short.omega
    (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) upper γ γH ω ωγ) γH seq
  have back : Ea_subset_d ω γ T C := by
    intro n D a hn space sub _
    have dH := v_subset_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) upper jH (fun s hs =>
      (seq s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP (ZFC.models_zf_l CM)) ((space s).mp hs)⟩)
    exact source.transitive H hH a (v_subset_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) upper dH sub)
  have forward := ea_subset_cover_l (ZFC.models_zf_l CM) src dst oγ
    (nd_jensen_extender_cover_realize_l CM source family short.critical.1 mc mt ultra strength) back
  obtain_dep ⟨G, gC, pairs, iso⟩ :=
    ep_transitive_code_l (ZFC.models_zf_l CM) src (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) low) (source.transitive H hH f fH) bij
  obtain_dep ⟨wT, _⟩ := forward.collapse_l (ZFC.models_zf_l CM) src dst (tt γ γT ξ ξγ)
    ((dst.cardinal_small_l (ZF.modelsKP (ZFC.models_zf_l CM))).mono_l ξbelow) gC
    (fun p hp => by
      obtain_dep ⟨a, ha, b, hb, pair⟩ := pairs p hp
      exact ⟨a, ξbelow a ha, b, ξbelow b hb, pair⟩) iso
  exact ⟨k, critical, support, wT⟩

/-- 施加原扩张子并限制其实际图。限制图在每条边上回读到同一扩张子，
临界点仍是 μ，两处指定秩界均在新的源窗以内。 -/
theoremₛ ja_nondomestic_extender_window_l
    {ω μ K L F A α C B ζ H c R γ η θ W ξ f}
    (wf : WellFounded M.mem) (short : Ex_short_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ L F)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ K C R) (mc : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c C R)
    (strength : Nd_jensen_extender_cover_d ω μ L K C F γ)
    (oa : M.IsOrdinal α) (level : InnerModel.Ja_value_d A α C)
    (bC : M.mem B C) (ζC : M.mem ζ C) (limit : M.IsLimitOrdinal ζ)
    (upper : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ζ H) (sourceCover : M.MemberSubset H B)
    (γζ : M.mem γ ζ) (γL : M.mem γ L) (ωγ : M.mem ω γ) (ξγ : M.mem ξ γ)
    (μζ : M.mem μ ζ) (ηγ : M.mem η γ) (θζ : M.mem θ ζ)
    (low : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) η W) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) f ξ W) :
    Nd_bounded_rank_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) μ η θ ∧
    ∃ d T S j k δ X β Y q a P b Q,
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d T S ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω μ L F c d j ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) C j μ k ∧
      M.mem δ ζ ∧ M.mem μ δ ∧ M.mem η δ ∧ M.mem θ δ ∧ V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) δ X ∧ M.mem X C ∧ Vr_d C δ X ∧
      Rd_entry_d δ β j ∧ Rd_entry_d X Y j ∧ M.mem Y T ∧ Vr_d T β Y ∧ V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) η W ∧ M.mem W Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) a X P ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b Y Q ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω a b X Y q ∧
      (∀ x y, Rd_entry_d x y q ↔ M.mem x X ∧ Rd_entry_d x y j) ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X q μ k := by
  obtain_dep ⟨d, j, ultra, _⟩ := it_ultra_exists_l (ZFC.models_zf_l CM) mc (short.limit_l CM source)
  obtain_dep ⟨T, S, mt, tt⟩ := ultra.target_mem_l (ZFC.models_zf_l CM)
  have map := ultra.elementary_l (ZFC.models_zf_l CM) mc.1 mt.1
  have ηζ := limit.1.transitive γ γζ η ηγ
  obtain_dep ⟨k, critical, support, wT⟩ :=
    nd_jensen_ultra_target_rank_l CM short source strength oa level bC ζC limit upper sourceCover
      γζ γL ωγ ξγ ηζ low bij mc mt ultra
  obtain_dep ⟨δ, X, β, Y, q, a, P, b, Q, δζ, μδ, ηδ, θδ, rankX, xC, hist, δβ, xy, yT, target, wY,
    mx, my, restricted, graph, smallCritical, bounded⟩ :=
    ja_nondomestic_bounded_rank_strength_l (ZFC.models_zf_l CM) wf short.omega oa level bC ζC limit upper sourceCover
      μζ ηζ θζ tt mc mt map critical low (tt W wT) (support η (short.length.transitive γ γL η ηγ))
  exact ⟨bounded, d, T, S, j, k, δ, X, β, Y, q, a, P, b, Q, mt, ultra, critical,
    δζ, μδ, ηδ, θδ, rankX, xC, hist, δβ, xy, yT, target, low, wY, mx, my, restricted, graph, smallCritical⟩

end YesMetaZFC.SetTheory.LargeCardinal
