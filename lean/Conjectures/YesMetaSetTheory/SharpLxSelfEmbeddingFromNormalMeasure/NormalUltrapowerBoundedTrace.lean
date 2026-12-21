import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import YesMetaZFC.SetTheory.Collapse.RelationSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapower
import YesMetaZFC.SetTheory.Rank

/-! # 原正规测度类超幂的实际有界商

每个有界商使用同一个滤子和原模型中的全部指定值域函数图。类商的有限参数
可放进同一个累积层。局部商像包含其成员前驱，前驱的原图在见证大集之外以
载体内的一个值补齐。比较完全由原代表及同一个滤子给出。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Nu_bounded_stage_d (κ U X R c G p C T : M.Domain) : Prop where
  transitive : M.TransitiveSet X
  functions : ∀ f, M.mem f G ↔ Fn0_d κ X f
  membership : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y
  model : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) κ X U R c G p C T

theoremₛ nu_bounded_stage_exists_l {κ U X : M.Domain}
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (ht : M.TransitiveSet X)
    (nonempty : ∃ x, M.mem x X) : ∃ R c G p C T, Nu_bounded_stage_d Z κ U X R c G p C T := by
  obtain_dep ⟨x, hx⟩ := nonempty
  obtainₛ G, space := ⟪κ ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  have functions f : M.mem f G ↔ Fn0_d κ X f :=
    (space f).trans ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩
  obtainₛ f, hf, _ := ⟪κ ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
  obtain_dep ⟨R, _, member⟩ := wf_membership_l Z X
  obtain_dep ⟨c, p, C, T, model⟩ := rp_model_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hU.1.base_l
    (fun g hg => (functions g).mp hg) ⟨f, (space f).mpr hf⟩ R
  exact ⟨R, c, G, p, C, T, ht, functions, member, model⟩

noncomputable def Nu_bounded_link_d {κ U : M.Domain} (hU : FilterZF.IsFilter_d (ℳ := M) κ U)
    (p b : M.Domain) (q : Nu_raw_m (kp_pair_l (ZF.modelsKP Z)) hU) : Prop :=
  ∃ f : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) κ, Rd_entry_d f.graph b p ∧ nu_class_l (kp_pair_l (ZF.modelsKP Z)) hU f = q

/-- 相等的逐点值只需用一个载体约束。另一代表可以取自不同的有界商。 -/
theoremₛ nu_bounded_rep_eq_l {κ U X : M.Domain} (f g : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) κ) (hf : Fn0_d κ X f.graph) :
    Rp_eq_d X U f.graph g.graph ↔ Nu_eq_d (kp_pair_l (ZF.modelsKP Z)) U f g := by
  constructor
  · rintro ⟨A, hA, point⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, _, fx, gx⟩ := point ξ hξ
    exact ⟨x, x, fx, gx, rfl⟩
  · rintro ⟨A, hA, point⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, y, fx, gy, rfl⟩ := point ξ hξ
    exact ⟨x, (hf.bound_l fx).2, fx, gy⟩

variable {κ U X R c G p C T : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
  (stage : Nu_bounded_stage_d Z κ U X R c G p C T)
include stage

theoremₛ Nu_bounded_stage_d.link_edge_l {f b : M.Domain} (fb : Rd_entry_d f b p) :
    ∃ q, Nu_bounded_link_d Z hU.1 p b q := by
  have bounded := stage.model.map.functions f (stage.model.map.projection.input_mem_of_pairMember fb)
  have fn := fn0_function_l (ZF.modelsKP Z) bounded
  let rep : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) κ := ⟨f, fn.1, fn.2.1⟩
  exact ⟨nu_class_l (kp_pair_l (ZF.modelsKP Z)) hU.1 rep, rep, fb, rfl⟩

theoremₛ Nu_bounded_stage_d.link_total_l {b : M.Domain} (hb : M.mem b C) :
    ∃ q, Nu_bounded_link_d Z hU.1 p b q := by
  obtain ⟨f, fb⟩ := (stage.model.map.range b).mp hb
  exact stage.link_edge_l Z hU fb

theoremₛ Nu_bounded_stage_d.link_mem_l {b : M.Domain} {q : Nu_raw_m (kp_pair_l (ZF.modelsKP Z)) hU.1}
    (link : Nu_bounded_link_d Z hU.1 p b q) : M.mem b C := by
  obtain_dep ⟨_, fb, _⟩ := link
  exact stage.model.map.projection.output_mem_of_pairMember fb

theoremₛ Nu_bounded_stage_d.link_eq_l {b d : M.Domain} {q r : Nu_raw_m (kp_pair_l (ZF.modelsKP Z)) hU.1}
    (left : Nu_bounded_link_d Z hU.1 p b q) (right : Nu_bounded_link_d Z hU.1 p d r) :
    b = d ↔ q = r := by
  obtain_dep ⟨f, fb, rfl⟩ := left
  obtain_dep ⟨g, gd, rfl⟩ := right
  have bounded := stage.model.map.functions f.graph (stage.model.map.projection.input_mem_of_pairMember fb)
  exact (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hU.1.base_l stage.model.map fb gd).trans
    ((nu_bounded_rep_eq_l Z f g bounded).trans (nu_class_eq_l (kp_pair_l (ZF.modelsKP Z)) hU.1 f g).symm)

theoremₛ Nu_bounded_stage_d.link_member_l {b d : M.Domain} {q r : Nu_raw_m (kp_pair_l (ZF.modelsKP Z)) hU.1}
    (left : Nu_bounded_link_d Z hU.1 p b q) (right : Nu_bounded_link_d Z hU.1 p d r) :
    Rd_entry_d b d T ↔ nu_member_d (kp_pair_l (ZF.modelsKP Z)) hU.1 q r := by
  obtain_dep ⟨f, fb, rfl⟩ := left
  obtain_dep ⟨g, gd, rfl⟩ := right
  have ff := stage.model.map.functions f.graph (stage.model.map.projection.input_mem_of_pairMember fb)
  have fg := stage.model.map.functions g.graph (stage.model.map.projection.input_mem_of_pairMember gd)
  refine (stage.model.relation f.graph g.graph b d fb gd).trans
    ((show Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f.graph g.graph ↔ Nu_mem_d (kp_pair_l (ZF.modelsKP Z)) U f g from ?_).trans
      (nu_class_member_l (kp_pair_l (ZF.modelsKP Z)) hU.1 f g).symm)
  constructor
  · rintro ⟨A, hA, point⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, _, y, _, fx, gy, edge⟩ := point ξ hξ
    exact ⟨x, y, fx, gy, ((stage.membership x y).mp edge).2.2⟩
  · rintro ⟨A, hA, point⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, y, fx, gy, edge⟩ := point ξ hξ
    have hx := (ff.bound_l fx).2
    have hy := (fg.bound_l gy).2
    exact ⟨x, hx, y, hy, fx, gy, (stage.membership x y).mpr ⟨hx, hy, edge⟩⟩

/-- 每个类商前驱在同一测度下有一个取值落在原载体内的实际代表。 -/
theoremₛ Nu_bounded_stage_d.link_down_l {d : M.Domain} {q r : Nu_raw_m (kp_pair_l (ZF.modelsKP Z)) hU.1}
    (upper : Nu_bounded_link_d Z hU.1 p d r) (edge : nu_member_d (kp_pair_l (ZF.modelsKP Z)) hU.1 q r) :
    ∃ b, Nu_bounded_link_d Z hU.1 p b q := by
  obtain_dep ⟨g, gd, rfl⟩ := upper
  revert edge
  refine Quotient.inductionOn q (fun f edge => ?_)
  obtain_dep ⟨A, hA, point⟩ := (nu_class_member_l (kp_pair_l (ZF.modelsKP Z)) hU.1 f g).mp edge
  have fg := stage.model.map.functions g.graph (stage.model.map.projection.input_mem_of_pairMember gd)
  have rangeOnLarge ξ (hξ : M.mem ξ A) : ∃ x, M.mem x X ∧ Rd_entry_d ξ x f.graph := by
    obtain_dep ⟨x, y, fx, gy, xy⟩ := point ξ hξ
    exact ⟨x, stage.transitive y (fg.bound_l gy).2 x xy, fx⟩
  obtain ⟨ξ₀, hξ₀⟩ := hU.2.1 A hA
  obtain_dep ⟨o, ho, _⟩ := rangeOnLarge ξ₀ hξ₀
  let F := f.graph
  obtainₛ s, hs, graph := ⟪ξ ∈ κ ↦ x ∈ X |
    (ξ ∈ A ∧ Rd_entry_d(ξ, x, F)) ∨ (ξ ∉ A ∧ x = o)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro ξ _
    by_cases hξ : M.mem ξ A
    · obtain_dep ⟨x, _, fx⟩ := rangeOnLarge ξ hξ
      exact ⟨x, .inl ⟨hξ, fx⟩⟩
    · exact ⟨o, .inr ⟨hξ, rfl⟩⟩
  case unique =>
    intro ξ _ x y hx hy
    rcases hx with ⟨_, fx⟩ | ⟨_, eqx⟩ <;> rcases hy with ⟨_, fy⟩ | ⟨_, eqy⟩
    · exact f.function.2 ξ x y fx fy
    · contradiction
    · contradiction
    · exact eqx.trans eqy.symm
  case bound =>
    intro ξ x _ hx
    rcases hx with ⟨hξ, fx⟩ | ⟨_, rfl⟩
    · obtain_dep ⟨y, hy, fy⟩ := rangeOnLarge ξ hξ
      exact (f.function.2 ξ x y fx fy).symm ▸ hy
    · exact ho
  let rep : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) κ := ⟨s, hs.1, hs.2.1⟩
  have same : Nu_eq_d (kp_pair_l (ZF.modelsKP Z)) U rep f := by
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, _, fx⟩ := rangeOnLarge ξ hξ
    exact ⟨x, x, (graph ξ x).mpr ⟨hU.1.1 A hA ξ hξ, .inl ⟨hξ, fx⟩⟩, fx, rfl⟩
  obtain_dep ⟨b, _, sb⟩ := stage.model.map.projection.2.2 s
    ((stage.functions s).mpr (fn0_of_function_l (ZF.modelsKP Z) hs))
  exact ⟨b, rep, sb, (nu_class_eq_l (kp_pair_l (ZF.modelsKP Z)) hU.1 rep f).mpr same⟩

omit stage in
/-- 两张实际代表图所属的同一个累积层也包含其全部取值。 -/
theoremₛ nu_bounded_rep_pair_rank_l (f g : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) κ) :
    ∃ α X, V_d (kp_pair_l (ZF.modelsKP Z)) α X ∧ M.mem f.graph X ∧ M.mem g.graph X ∧ Fn0_d κ X f.graph ∧ Fn0_d κ X g.graph := by
  obtainₛ P, pair := ⟪{f.graph, g.graph}⟫
  obtain_dep ⟨α, X, rank, sub, _⟩ := ZF.rk_exists_l (kp_pair_l (ZF.modelsKP Z)) Z P
  have fX := sub f.graph ((pair f.graph).mpr (.inl rfl))
  have gX := sub g.graph ((pair g.graph).mpr (.inr rfl))
  have bounded (t : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) κ) (ht : M.mem t.graph X) : Fn0_d κ X t.graph := by
    apply fn0_of_function_l (ZF.modelsKP Z)
    refine ⟨t.function, t.domain, fun ξ hξ => ?_⟩
    obtain ⟨x, tx⟩ := t.total_l (kp_pair_l (ZF.modelsKP Z)) hξ
    exact ⟨x, (rd_entry_transitive_l (v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank) ht tx).2, tx⟩
  exact ⟨α, X, rank, fX, gX, bounded f fX, bounded g gX⟩

omit stage in
/-- 两个任意类商元素同在一个实际有界商的像中。 -/
theoremₛ nu_bounded_pair_stage_l (q r : Nu_raw_m (kp_pair_l (ZF.modelsKP Z)) hU.1) :
    ∃ α X R c G p C T b d, M.IsOrdinal α ∧ V_d (kp_pair_l (ZF.modelsKP Z)) α X ∧ Nu_bounded_stage_d Z κ U X R c G p C T ∧
      Nu_bounded_link_d Z hU.1 p b q ∧ Nu_bounded_link_d Z hU.1 p d r := by
  refine Quotient.inductionOn₂ q r (fun f g => ?_)
  obtain_dep ⟨α, X, rank, fX, _, ff, fg⟩ := nu_bounded_rep_pair_rank_l Z f g
  obtain_dep ⟨R, c, G, p, C, T, stage⟩ := nu_bounded_stage_exists_l Z hU (v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank) ⟨f.graph, fX⟩
  obtain_dep ⟨b, _, fb⟩ := stage.model.map.projection.2.2 f.graph ((stage.functions f.graph).mpr ff)
  obtain_dep ⟨d, _, gd⟩ := stage.model.map.projection.2.2 g.graph ((stage.functions g.graph).mpr fg)
  exact ⟨α, X, R, c, G, p, C, T, b, d, v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rank, rank, stage,
    ⟨f, fb, rfl⟩, ⟨g, gd, rfl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
