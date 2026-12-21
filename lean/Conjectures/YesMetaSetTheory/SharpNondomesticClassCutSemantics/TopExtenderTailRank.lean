import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderStrongTransport

/-! # 小枚举给出顶迭代的低秩固定性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一个原生序数枚举的指标全部固定时，目标相对秩层的每个成员都有原像。
传递性遂给出同一低秩层及逐点固定。 -/
theoremₛ Nd_rank_cut_d.fixed_of_enumeration_l {ω c d X R Y S f β U μ e}
    (cut : Nd_rank_cut_d X β U) (hω : M.IsOmega ω)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f)
    (bb : Rd_entry_d β β f) (mm : Rd_entry_d μ μ f)
    (fixed : ∀ n, M.mem n μ → Rd_entry_d n n f)
    (he : M.mem e X) (enumerates : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e μ U) :
    Nd_rank_cut_d Y β U ∧ Rd_entry_d U U f ∧ ∀ x, M.mem x U → Rd_entry_d x x f := by
  obtain_dep ⟨V, target, uv⟩ := cut.image_l Z hω tx ty mx my map bb
  obtain_dep ⟨g, _, eg⟩ := map.1.1.2.2 e he
  let φ : Formula 1 3 := sh_bijection_m .newest (.bound 1) (.bound 2)
  let ρ : Env M 3 := ⟨Fin.cases e (Fin.cases μ (fun _ => U)), fun _ => e⟩
  let η : Env M 3 := ⟨Fin.cases g (Fin.cases μ (fun _ => V)), fun _ => g⟩
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tx ty mx my map φ
    (by simp -implicitDefEqProofs [φ]) (sh_bijection_delta_l ..) ρ η
    (Fin.cases eg (Fin.cases mm (fun _ => uv)))
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g μ V :=
    (sh_bijection_sat_l (ZF.modelsKP Z) η .newest (.bound 1) (.bound 2)).mp
      (moved.mp ((sh_bijection_sat_l (ZF.modelsKP Z) ρ .newest (.bound 1) (.bound 2)).mpr enumerates))
  have cover y (hy : M.mem y V) : ∃ x, Rd_entry_d x y f := by
    obtain_dep ⟨n, hn, ny⟩ := bij.2 y hy
    obtain_dep ⟨x, hx, nx⟩ := enumerates.1.1.2.2 n hn
    obtain_dep ⟨z, _, xz⟩ := map.1.1.2.2 x (tx U cut.member x hx)
    have nz := (map.entry_l Z hω tx ty mx my (fixed n hn) xz eg).mp nx
    exact ⟨x, bij.1.1.1.2 n z y nz ny ▸ xz⟩
  have points := (mem_embedding_fixed_l Z tx map.1
    (fun _ _ _ _ xu yv => map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my xu yv)
    (target.hierarchy.transitive_l ty target.member) cover).2
  have same : V = U := Z.1.eq_of_same_members V U (fun x => by
    refine ⟨fun hx => (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my (points x hx) uv).mpr hx, ?_⟩
    intro hx
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x (tx U cut.member x hx)
    have hy := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my xy uv).mp hx
    have eq := map.1.2 x y y xy (points y hy)
    exact eq.symm ▸ hy)
  subst V
  exact ⟨target, uv, points⟩

/-- 每个临界点以下的原秩层由更小的内部序数枚举。沿固定这些序数的
同一个阶段图，整个临界截段的成员因此逐点固定。 -/
theoremₛ Nd_rank_cut_d.tail_points_l {ω c d X R Y S j κ J U}
    (cut : Nd_rank_cut_d X κ U) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R)
    (lim : M.IsLimitOrdinal κ) (sizes : Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) X κ)
    (ty : M.TransitiveSet Y) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (fixed : ∀ x, M.mem x κ → Rd_entry_d x x j) :
    (∀ β, M.mem β κ → ∃ W, Nd_rank_cut_d X β W ∧ Nd_rank_cut_d Y β W ∧
      Rd_entry_d W W j ∧ ∀ x, M.mem x W → Rd_entry_d x x j) ∧
    ∀ x, M.mem x U → Rd_entry_d x x j := by
  have tx := source.transitive
  have low β (hβ : M.mem β κ) : ∃ W, Nd_rank_cut_d X β W ∧ Nd_rank_cut_d Y β W ∧
      Rd_entry_d W W j ∧ ∀ x, M.mem x W → Rd_entry_d x x j := by
    obtain_dep ⟨W, μ, e, hW, rank, hμ, he, bij⟩ := sizes.lower β hβ
    let initial : Nd_rank_cut_d X β W := ⟨hW, rank⟩
    have stays := initial.fixed_of_enumeration_l Z source.omega tx ty mx my map
      (fixed β hβ) (fixed μ hμ) (fun n hn => fixed n (lim.1.transitive μ hμ n hn)) he bij
    exact ⟨W, initial, stays⟩
  refine ⟨low, ?_⟩
  intro x hx
  obtain_dep ⟨β, V, hβ, hV, rank, hxV⟩ :=
    sc_rank_limit_l Z source.omega tx mx source.theory cut.member cut.hierarchy lim hx
  obtain_dep ⟨W, initial, _, _, points⟩ := low β hβ
  have eq := rank.unique_l Z tx hV initial.member initial.hierarchy
  exact points x (eq ▸ hxV)

end YesMetaZFC.SetTheory.LargeCardinal
