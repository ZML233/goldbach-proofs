import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore

/-! # 相对 Jensen 初段中第一投影低于截点的最早层

Steel 定义 2.1 的投影分支在第一度使用原生标准参数与实际 Skolem 壳。
层内扩张子谓词由给定序列在该层上的集合迹解释。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
/-- 载体包含截点以下的序数，带迹层的第一投影严格低于截点，
    且第一投影与标准参数的规范 Skolem 壳等于整个载体。 -/
set_predicate Steel_projecting_layer_d / steel_projecting_layer_m (ω A δ a U P c R ρ p)
    in M using k, k.1, (kp_pair_l k) :=
  ⟪Ja_value_d(A, a, U) ∧ δ ⊆ U ∧ Ra_cut_d(A, U, P) ∧ spred_sat_l(c, U, P, R) ∧
    Ra_p1_d(ω, c, U, ρ, p) ∧ ρ ∈ δ ∧
    ∃ T b L, (∀ x, x ∈ T ↔ x ∈ ρ ∨ Formula.satisfies_extensionalEq_iff_eq(x, p)) ∧ KP.ord0_sat_l(b) ∧
      Ra_order_value_d(P, b, U, L) ∧ Ra_sw_hull_d(ω, P, U, L, T, U)⟫

structure Steel_first_projecting_layer_d (k : M.Models KP)
    (ω A δ a U P c R ρ p : M.Domain) : Prop where
  ordinal : M.IsOrdinal a
  layer : Steel_projecting_layer_d k ω A δ a U P c R ρ p
  earlier : ∀ b, M.mem b a → ∀ V Q d S σ q, ¬ Steel_projecting_layer_d k ω A δ b V Q d S σ q

/-- 在给定的投影层及其所有初段中，分离合格层号并取隶属最小元。 -/
theoremₛ steel_first_projecting_layer_l (Z : M.Models ZF)
    {ω A δ α Y P c R ρ p : M.Domain} (oa : M.IsOrdinal α)
    (top : Steel_projecting_layer_d (ZF.modelsKP Z) ω A δ α Y P c R ρ p) :
    ∃ a U Q d S σ q, (a = α ∨ M.mem a α) ∧
      Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U Q d S σ q := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨t, ot, next⟩ := KP.ordinal_successor_l k oa
  obtainₛ D, read := ⟪b ∈ t | ∃ V Q d S σ q, Steel_projecting_layer_d(ω,A,δ,b,V,Q,d,S,σ,q)⟫ using I
  obtain_dep ⟨a, aD, least⟩ :=
    KP.mem_minimal_exists_d k ⟨α, (read α).mpr ⟨next.predecessor_mem, Y, P, c, R, ρ, p, top⟩⟩
  obtain ⟨ha, U, Q, d, S, σ, q, layer⟩ := (read a).mp aD
  have bound : a = α ∨ M.mem a α := by
    rcases (next a).mp ha with lt | eq
    · exact Or.inr lt
    · exact Or.inl (Z.1.eq_of_same_members a α eq)
  refine ⟨a, U, Q, d, S, σ, q, bound, ⟨ot.mem ha, layer, ?_⟩⟩
  intro b hb V Q d S σ q bad
  exact least b ((read b).mpr ⟨ot.transitive a ha b hb, V, Q, d, S, σ, q, bad⟩) hb

/-- 原层在截点以下省略的实际 Σ₁ 子集使第一投影严格低于截点。
    在原层健全的条件下，这个见证启动对最早层的搜索。 -/
theoremₛ steel_first_projecting_layer_of_omission_l (Z : M.Models ZF)
    {ω A δ α Y P c R ξ W : M.Domain} (hw : M.IsOmega ω) (oδ : M.IsOrdinal δ) (oa : M.IsOrdinal α)
    (level : Ja_value_d A α Y) (sub : M.MemberSubset δ Y) (trace : Ra_cut_d A Y P)
    (s : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y P R)
    (below : M.mem ξ δ) (absent : ¬ M.mem W Y)
    (defined : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c Y ξ W)
    (sound : ∀ r p, Ra_p1_d (ZF.modelsKP Z) ω c Y r p → ∃ T b L,
      (∀ x, M.mem x T ↔ M.mem x r ∨ x = p) ∧ M.IsOrdinal b ∧ Ra_order_value_d P b Y L ∧
      Ra_sw_hull_d (ZF.modelsKP Z) ω P Y L T Y) :
    ∃ a U Q d S ρ p, (a = α ∨ M.mem a α) ∧
      Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U Q d S ρ p := by
  let k := ZF.modelsKP Z
  have same x (hx : M.mem x Y) : M.mem x A ↔ M.mem x P :=
    ⟨fun h => trace.2 x hx h, fun h => (trace.1 x h).2⟩
  obtain_dep ⟨ρ, p, hp, _⟩ := ja_p1_exists_l Z hw oa level s same
  have low : M.mem ρ δ := by
    rcases KP.ordinal_trichotomy_l k hp.1.1 (oδ.mem below) with eq | lt | gt
    · exact eq.symm ▸ below
    · exact oδ.transitive ξ below ρ lt
    · exact (hp.1.2.2 ξ gt ⟨W, absent, defined⟩).elim
  exact steel_first_projecting_layer_l Z oa ⟨level, sub, trace, s, hp, low, sound ρ p hp⟩

/-- 最早层的标准参数给出一个实际省略子集及其内部定义。 -/
theoremₛ Steel_first_projecting_layer_d.omitted_l (k : M.Models KP)
    {ω A δ a U P c R ρ p : M.Domain}
    (h : Steel_first_projecting_layer_d k ω A δ a U P c R ρ p) :
    ∃ W, ¬ M.mem W U ∧ Ra_s1_p_subset_d k ω c U ρ p W := by
  obtain ⟨_, _, _, _, hp, _, _⟩ := h.layer
  exact hp.2.1.2.2

end YesMetaZFC.SetTheory.InnerModel
