import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderClassLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Padding

/-! # 极限顶超幂的实际后继箭头

把原锥附在极限位，再沿该极限的实际超幂附上后继。后继入腿是原锥入腿
与这条超幂边的实际复合。新图的值可直接回读到这两个因子。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_history_tree_l {ω c₀ α T Q G E C}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) :
    It_tree_d Z ω c₀ α T Q G E := by
  refine ⟨h.tree, ?_⟩
  intro i c ic
  have hi := (h.tree.diagram.model_domain i).mpr ⟨c, ic⟩
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨f, edge⟩ := h.tree.diagram.map_l Z (h.tree.diagram.order.refl i hi)
  obtain_dep ⟨b, _, X, R, _, _, J, _, _, _, _, _, _, _, ib, _, mx, _, src, _⟩ :=
    h.predicate_maps i i f κ κ edge ik ik
  have eq := h.tree.diagram.model_function.2 i b c ib ic
  obtain_dep ⟨_, source⟩ := src.rebase_l src.omega_mem (fun _ hn => hn)
    (src.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) mx src.omega_mem src.below)
  exact eq ▸ it_source_mem_l Z mx source

/-- 两个新阶段的内部图，以及旧箭头、极限入腿和后继入腿的精确读回。 -/
structure Nd_top_limit_arrows_d
    (ω c₀ α T Q G E d P b j β U Q₁ G₁ γ V Q₂ G₂ : M.Domain) : Prop where
  limit_successor : M.SuccessorOf β α
  limit_tree : It_tree_d Z ω c₀ β U Q₁ G₁ E
  next_successor : M.SuccessorOf γ β
  diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω γ V Q₂ G₂
  limit_order : ∀ i k, Rd_entry_d i k U ↔ Rd_entry_d i k T ∨ k = α ∧ (i = α ∨ M.mem i α)
  next_order : ∀ i k, Rd_entry_d i k V ↔ Rd_entry_d i k U ∨ k = β ∧ (i = β ∨ Rd_entry_d i α U)
  limit_models : ∀ i c, Rd_entry_d i c Q₁ ↔ Rd_entry_d i c Q ∨ i = α ∧ c = d
  next_models : ∀ i c, Rd_entry_d i c Q₂ ↔ Rd_entry_d i c Q₁ ∨ i = β ∧ c = b
  middle_old_maps : ∀ i k f, M.mem k α → (It_map_d G₁ i k f ↔ It_map_d G i k f)
  middle_legs : ∀ i f, M.mem i α → (It_map_d G₁ i α f ↔ Rd_entry_d i f P)
  old_maps : ∀ i k f, M.mem k α → (It_map_d G₂ i k f ↔ It_map_d G i k f)
  limit_maps : ∀ i f, M.mem i α → (It_map_d G₂ i α f ↔ Rd_entry_d i f P)
  next_edge : It_map_d G₂ α β j
  next_maps : ∀ i g, M.mem i α →
    (It_map_d G₂ i β g ↔ ∃ f, Rd_entry_d i f P ∧ It_comp_d f j g)

/-- 使用原锥及同一坍塌超幂形成两个新阶段的模型列和全部转移箭头。 -/
theoremₛ Nd_top_predicate_history_d.limit_successor_arrows_l
    {ω c₀ α T Q G E C d N W P ν J Λ F b j}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ F d b j) :
    ∃ β U Q₁ G₁ γ V Q₂ G₂ Y S, Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S ∧
      Nd_top_limit_arrows_d Z ω c₀ α T Q G E d P b j β U Q₁ G₁ γ V Q₂ G₂ := by
  obtain_dep ⟨_, limitSource⟩ := source.rebase_l source.omega_mem (fun _ hn => hn)
    (source.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) mn source.omega_mem source.below)
  obtain_dep ⟨β, U, Q₁, G₁, hβ, middle, order₁, models₁, old, legs⟩ :=
    it_tree_limit_l Z (nd_top_history_tree_l Z h) lim h.linear cone (it_source_mem_l Z mn limitSource)
  obtain_dep ⟨Y, S, my, _⟩ := ultra.target_mem_l Z
  have atLimit := (models₁ α d).mpr (Or.inr ⟨rfl, rfl⟩)
  obtain_dep ⟨γ, V, Q₂, G₂, e, hγ, diagram, order₂, models₂, maps₂, step⟩ :=
    it_diagram_extend_l Z h.tree.omega middle.diagram hβ atLimit mn.1 my.1
      (ultra.elementary_l Z mn.1 my.1)
  have no : ¬ M.mem β β := KP.mem_irrefl_d (ZF.modelsKP Z) β
  have retained i k f (hk : M.mem k β) : It_map_d G₂ i k f ↔ It_map_d G₁ i k f :=
    (maps₂ i k f).trans ⟨fun hh => hh.elim id (fun hh => (no (hh.1 ▸ hk)).elim), Or.inl⟩
  refine ⟨β, U, Q₁, G₁, γ, V, Q₂, G₂, Y, S, my, ⟨hβ, middle, hγ, diagram, order₁,
    order₂, models₁, models₂, old, legs, fun i k f hk => (retained i k f ((hβ k).mpr (Or.inl hk))).trans
      (old i k f hk), fun i f hi => (retained i α f hβ.predecessor_mem).trans (legs i f hi),
    step, ?_⟩⟩
  intro i g hi
  have hiβ := (hβ i).mpr (Or.inl hi)
  constructor
  · intro edge
    rcases (maps₂ i β g).mp edge with edge | ⟨_, ⟨eq, _⟩ | ⟨f, hf, comp⟩⟩
    · exact (no (middle.diagram.order.bound i β (middle.diagram.map_bound_l Z edge)).2).elim
    · exact (no (eq ▸ hiβ)).elim
    · exact ⟨f, (legs i f hi).mp hf, comp⟩
  · rintro ⟨f, hf, comp⟩
    exact (maps₂ i β g).mpr (Or.inr ⟨rfl, Or.inr ⟨f, (legs i f hi).mpr hf, comp⟩⟩)

/-- 新后继图的三角形沿原箭头、原锥入腿和实际末边逐值交换。 -/
theoremₛ Nd_top_limit_arrows_d.commute_l
    {ω c₀ α T Q G E d N W P b j β U Q₁ G₁ γ V Q₂ G₂}
    (arrows : Nd_top_limit_arrows_d Z ω c₀ α T Q G E d P b j β U Q₁ G₁ γ V Q₂ G₂)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    {i k σ f g t x y z w}
    (edge : It_map_d G i k σ) (hf : Rd_entry_d i f P) (hg : Rd_entry_d k g P)
    (ht : It_map_d G₂ i β t) (xy : Rd_entry_d x y σ) (yz : Rd_entry_d y z g)
    (zw : Rd_entry_d z w j) : Rd_entry_d x w t := by
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  obtain_dep ⟨f', hf', comp⟩ := (arrows.next_maps i t hi).mp ht
  have eq := cone.function.2 i f f' hf hf'
  exact (comp.2 x w).mpr ⟨z, eq ▸ cone.commute i k σ f g edge hf hg x y z xy yz, zw⟩

/-- 识别第 20 轮共尾列所指定的临界点，而后读取原锥中每条腿的临界点。 -/
theoremₛ Nd_top_predicate_history_d.limit_critical_legs_l
    {ω c₀ α T Q G E C d N W P ν}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν) :
    ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν := by
  obtain_dep ⟨ν₀, _, _, read, critical⟩ := h.critical_sequence_l Z lim cone mn tn
  obtain_dep ⟨range, ran, un⟩ := cof.isLimit.2.2
  have eq : ν₀ = ν := Z.1.eq_of_same_members ν₀ ν (fun x => (read x).trans ((un x).trans
    ⟨fun ⟨κ, hκ, hx⟩ => by
      obtain_dep ⟨i, ik⟩ := (ran κ).mp hκ
      exact ⟨i, κ, ik, hx⟩,
    fun ⟨i, κ, ik, hx⟩ => ⟨κ, (ran κ).mpr ⟨i, ik⟩, hx⟩⟩).symm)
  exact eq ▸ critical

/-- 原入腿上的临界点和新超幂上的临界点像由同一复合图连接。 -/
theoremₛ Nd_top_limit_arrows_d.critical_image_l
    {ω c₀ α T Q G E d P b j β U Q₁ G₁ γ V Q₂ G₂ i f t X κ ν ν'}
    (arrows : Nd_top_limit_arrows_d Z ω c₀ α T Q G E d P b j β U Q₁ G₁ γ V Q₂ G₂)
    (hi : M.mem i α) (hf : Rd_entry_d i f P) (ht : It_map_d G₂ i β t)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (image : Rd_entry_d ν ν' j) : Rd_entry_d κ ν' t := by
  obtain_dep ⟨f', hf', comp⟩ := (arrows.next_maps i t hi).mp ht
  exact (comp.2 κ ν').mpr ⟨ν, function.2 i f f' hf hf' ▸ critical.image, image⟩

/-- 第 20 轮给出的良基商、实际源及超幂共同生成两阶段图和新的临界点像。 -/
theoremₛ Nd_top_predicate_history_d.well_founded_limit_successor_arrows_of_omega_bounded_l
    {ω c₀ α T Q G E C}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (wf : It_wf_branch_d Z ω α T Q G α) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (bounded : Nd_stage_omega_bounded_d ω α) :
    ∃ d N W P ν J Λ A F b j Y S ν' β U Q₁ G₁ γ V Q₂ G₂,
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W ∧
      M.IsOrdinal Λ ∧ M.mem ν Λ ∧ Nd_top_predicate_d N F A ∧
      Em_source_d ω ν Λ N F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ F d b j ∧ It_source_d Z ω b ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S ∧
      Nd_top_limit_arrows_d Z ω c₀ α T Q G E d P b j β U Q₁ G₁ γ V Q₂ G₂ ∧
      Rd_entry_d ν ν' j ∧ M.IsOrdinal ν' ∧ M.mem ν' Y ∧
      ∀ i κ t, Rd_entry_d i κ C → It_map_d G₂ i β t → Rd_entry_d κ ν' t := by
  obtain_dep ⟨d, N, W, P, ν, J, Λ, A, F, _, _, _, _, _, _, _, _, _, _, _, cone, mn,
    cof, source, oΛ, νΛ, trace, family, coherent, _, _, _, _, _, b, j, ultra, ready⟩ :=
    h.well_founded_limit_ultrapower_of_omega_bounded_l Z lim wf dc bounded
  obtain_dep ⟨β, U, Q₁, G₁, γ, V, Q₂, G₂, Y, S, my, arrows⟩ :=
    h.limit_successor_arrows_l Z lim cone mn source ultra
  have map := ultra.elementary_l Z mn.1 my.1
  obtain_dep ⟨ν', hν'Y, image⟩ := map.1.1.2.2 ν source.cardinal_mem
  have ordinal := map.ordinal_l Z source.omega source.transitive (ultra.transitive_l Z my.1)
    mn my image cof.1.1
  have critical := h.limit_critical_legs_l Z lim cone mn source.transitive cof
  refine ⟨d, N, W, P, ν, J, Λ, A, F, b, j, Y, S, ν', β, U, Q₁, G₁, γ, V, Q₂, G₂,
    cone, mn, cof, source, oΛ, νΛ, trace, family, coherent, ultra, ready, my, arrows, image,
    ordinal, hν'Y, ?_⟩
  intro i κ t ik ht
  have hi := (h.criticals.1.2.2 i).mpr ⟨κ, ik⟩
  obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
  obtain_dep ⟨c, ic⟩ := (h.tree.diagram.model_domain i).mp hi
  obtain_dep ⟨X, R, mx, tx, κX⟩ := h.stages i κ c ik ic
  exact arrows.critical_image_l Z hi hf ht cone.function (critical i κ f c X R ik hf ic mx tx κX) image

end YesMetaZFC.SetTheory.LargeCardinal
