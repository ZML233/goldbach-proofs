import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageImages
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.ConeComparison

/-! # 读取相容线性顶迭代的实际极限后继 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_continuation_cone_l
    {ω c₀ α Q G θ U Q' G' E' C'}
    (later : Nd_top_predicate_history_d Z ω c₀ θ U Q' G' E' C')
    (hα : M.mem α θ) (lim : M.IsLimitOrdinal α)
    (models : ∀ i c, M.mem i α → Rd_entry_d i c Q → Rd_entry_d i c Q')
    (maps : ∀ i k f, M.mem k α → It_map_d G i k f → It_map_d G' i k f) :
    ∃ d Y V P', Rd_entry_d α d Q' ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y V ∧ M.TransitiveSet Y ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d Y V P' ∧
      ∀ i f, Rd_entry_d i f P' ↔ M.mem i α ∧ It_map_d G' i α f := by
  let diagram := later.tree.diagram
  have inside i (hi : M.mem i α) := diagram.order.ordinal.transitive α hα i hi
  obtain_dep ⟨ν, αν⟩ := (later.criticals.1.2.2 α).mp hα
  obtain_dep ⟨d, αd⟩ := (diagram.model_domain α).mp hα
  obtain_dep ⟨Y, V, my, ty, _⟩ := later.stages α ν d αν αd
  obtainₛ D, _range, P', fn, legs := ⟪i ∈ α ↦ f | It_map_d(G', i, α, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    exact diagram.map_l Z (later.linear.forward_l diagram.order (inside i hi) hα (Or.inr hi))
  case unique =>
    intro i _ f g hf hg
    exact diagram.map_unique_l Z hf hg
  have embedding : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d Y V P' := by
    refine ⟨my.1, fn.1, fn.2.1, ?_, ?_⟩
    · intro i f c X R hf ic mx
      obtain ⟨hi, hiα⟩ := (legs i f).mp hf
      exact diagram.elementary i α f c X R d Y V hiα (models i c hi ic) αd mx my.1
    · intro i k f u v hf hu hv x y z xy yz
      obtain ⟨hi, hiα⟩ := (legs i u).mp hu
      obtain ⟨hk, hkα⟩ := (legs k v).mp hv
      exact diagram.comp i k α f v u (maps i k f hk hf) hkα hiα x y z xy yz
  refine ⟨d, Y, V, P', αd, my, ty, ⟨embedding, ?_⟩, legs⟩
  intro y hy
  obtain_dep ⟨i, hi, _, f, hf, x, xy⟩ := later.tree.limits α hα lim d Y V αd my.1.1 y hy
  exact ⟨i, f, x, (legs i f).mpr ⟨hi, hf⟩, xy⟩

/-- Uniqueness of the original transitive cone identifies the limit of a longer
linear history. One of its original incoming legs identifies the critical point,
support, and measure table used by its actual successor. -/
theoremₛ Nd_top_predicate_history_d.limit_continuation_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A β θ U Q' G' E' C'}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (family : Em_source_d ω ν Λ N F) (trace : Nd_top_predicate_d N F A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (later : Nd_top_predicate_history_d Z ω c₀ θ U Q' G' E' C') (lim' : M.IsLimitOrdinal θ)
    (succ : M.SuccessorOf β α) (hβ : M.mem β θ)
    (models : ∀ i c, M.mem i α → Rd_entry_d i c Q → Rd_entry_d i c Q')
    (maps : ∀ i k f, M.mem k α → It_map_d G i k f → It_map_d G' i k f)
    (moves : ∀ i p, M.mem i α → Rd_entry_d i p E → Rd_entry_d i p E')
    (criticals : ∀ i κ, M.mem i α → Rd_entry_d i κ C → Rd_entry_d i κ C') :
    ∃ b j p, Rd_entry_d α d Q' ∧ Rd_entry_d β b Q' ∧ Rd_entry_d α ν C' ∧
      Rd_entry_d α p E' ∧ It_payload_d p ν Λ F ∧ It_map_d G' α β j ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ F d b j ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i α ∧ It_map_d G' i α f) ∧
      ∀ i f t, Rd_entry_d i f P → It_map_d G' i β t → It_comp_d f j t := by
  let diagram := later.tree.diagram
  have hα := diagram.order.ordinal.transitive β hβ α succ.predecessor_mem
  obtain_dep ⟨d', Y, V, P', αd', my, ty, other, legRead⟩ :=
    nd_top_continuation_cone_l Z later hα lim models maps
  obtain ⟨ec, ey, ev, ep⟩ := cone.transitive_unique_l Z h.tree.omega h.tree.diagram h.linear lim.2.1
    mn source.transitive other my ty
  subst d' Y V P'
  obtain_dep ⟨b, βb⟩ := (diagram.model_domain β).mp hβ
  obtain_dep ⟨j, αβ⟩ := diagram.map_l Z (later.linear.forward_l diagram.order hα hβ (Or.inr succ.predecessor_mem))
  obtain_dep ⟨μ, αμ⟩ := (later.criticals.1.2.2 α).mp hα
  obtain_dep ⟨_, Λ', F', p, αp, payload, _, _, _, _, _, _, _, _, ultra⟩ :=
    later.top α β μ d b N W j succ αμ αd' βb mn αβ
  obtain_dep ⟨i, hi⟩ := lim.2.1
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
  obtain_dep ⟨c, X, R, _, L, F₀, _, p₀, ic, mx, earlier, _, _, ip₀, payload₀, _⟩ :=
    h.limit_stage_owned_l Z lim ik
  have iα := ((legRead i f).mp hf).2
  have iκ := criticals i κ hi ik
  have kk := (h.limit_critical_legs_l Z lim cone mn source.transitive cof i κ f c X R ik hf ic mx
    earlier.transitive earlier.cardinal_mem).image
  have owned := h.limit_owned_measure_l Z lim cone mn source cof family trace sub readA rows fn
  have images := owned.2 i κ f p₀ L F₀ ik hf ip₀ payload₀
  have images' := later.limit_stage_length_measure_images_l Z lim' iα iκ αμ (moves i p₀ hi ip₀) αp
    payload₀ payload
  have elem := cone.elementary i f c X R hf ic mx.1
  have sameν := elem.1.1.1.2 κ ν μ kk (later.critical_image Z iα iκ αμ)
  have sameΛ := elem.1.1.1.2 L Λ Λ' images.1 images'.1
  have sameF := elem.1.1.1.2 F₀ F F' images.2 images'.2
  subst μ Λ' F'
  refine ⟨b, j, p, αd', βb, αμ, αp, payload, αβ, ultra, legRead, ?_⟩
  intro k g t kg kt
  obtain ⟨hk, kα⟩ := (legRead k g).mp kg
  obtain_dep ⟨e, X', R', ke, me⟩ := h.tree.diagram.model_l Z hk
  obtain_dep ⟨Y', V', my', _⟩ := ultra.target_mem_l Z
  have gMap := cone.elementary k g e X' R' kg ke me
  have jMap := ultra.elementary_l Z mn.1 my'.1
  have tMap := diagram.elementary k β t e X' R' b Y' V' kt (models k e hk ke) βb me my'.1
  refine ⟨tMap.1.1.1.1, fun x z => ⟨?_, fun ⟨y, xy, yz⟩ => diagram.comp k α β g j t kα αβ kt x y z xy yz⟩⟩
  intro xz
  obtain_dep ⟨y, hy, xy⟩ := gMap.1.1.2.2 x (tMap.1.1.input_mem_of_pairMember xz)
  obtain_dep ⟨z', _, yz⟩ := jMap.1.1.2.2 y hy
  have same := tMap.1.1.1.2 x z' z (diagram.comp k α β g j t kα αβ kt x y z' xy yz) xz
  exact ⟨y, xy, same ▸ yz⟩

end YesMetaZFC.SetTheory.LargeCardinal
