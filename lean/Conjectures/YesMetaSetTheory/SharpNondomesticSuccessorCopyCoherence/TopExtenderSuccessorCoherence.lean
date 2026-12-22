import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyCoherence.ValuePresentations

/-! # 原顶迭代后继复制图与超幂呈示无关 -/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 后继图读取前一图同时搬运的有限支撑和代表函数。 -/
def Nd_top_copy_values_d (σ q e q' e' t : M.Domain) : Prop :=
  ∀ a a' u u' x y, Rd_entry_d a a' σ → Rd_entry_d u u' σ →
    Ep_value_d q e a u x → Ep_value_d q' e' a' u' y → Rd_entry_d x y t

private theoremₛ nd_top_copy_collapse_iso_l {B W P e}
    (transitive : M.TransitiveSet P) (collapse : Wc_graph_d B W e)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e B P) : Wc_iso_d B W P e :=
  ⟨transitive, fn0_of_function_l (ZF.modelsKP Z) bij.1.1, bij.2, fun x _ y _ z _ => bij.1.2 x y z,
    fun _ _ _ _ _ _ _ _ => collapse.member_l (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) bij.1.2⟩

/-- 对两个指定的原后继超幂，前一张初等图搬运原临界点、支撑界和测度图。
所得后继图与原常值嵌入交换。在两个固定传递节点上任选同一原扩张子的超幂
呈示，逐代表读取的仍是这一张图，且这些代表方程确定整张图。 -/
theoremₛ Nd_top_predicate_history_d.successor_copy_coherent_l
    {ω c₀ α T Q G E C i k i₁ k₁ κ μ σ f g c d c₁ d₁ X R Y S P W P' W'}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (si : M.SuccessorOf i₁ i) (sk : M.SuccessorOf k₁ k)
    (left : It_map_d G i i₁ f) (right : It_map_d G k k₁ g)
    (ia : Rd_entry_d i κ C) (kb : Rd_entry_d k μ C)
    (ic : Rd_entry_d i c Q) (kd : Rd_entry_d k d Q)
    (ic₁ : Rd_entry_d i₁ c₁ Q) (kd₁ : Rd_entry_d k₁ d₁ Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mp : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ P W) (mp' : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₁ P' W')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y σ) (critical : Rd_entry_d κ μ σ)
    (images : ∀ p p' L L' F F', Rd_entry_d i p E → Rd_entry_d k p' E →
      It_payload_d p κ L F → It_payload_d p' μ L' F' → Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ) :
    ∃ L L' F F' p p' t, Rd_entry_d i p E ∧ Rd_entry_d k p' E ∧
      It_payload_d p κ L F ∧ It_payload_d p' μ L' F' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₁ d₁ P P' t ∧ Rd_entry_d κ μ t ∧
      (∀ x x' y y', Rd_entry_d x x' σ → Rd_entry_d x y f → Rd_entry_d x' y' g →
        Rd_entry_d y y' t) ∧
      ∀ J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ B₀ S₀ e₀ J₁ O₁ U₁ A₁ p₁ T₁ V₁ q₁ B₁ S₁ e₁,
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J₀ O₀ U₀ A₀ p₀ T₀ V₀ →
        Di_limit_d A₀ p₀ T₀ V₀ q₀ B₀ S₀ → Wc_iso_d B₀ S₀ P e₀ →
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L' Y S F' J₁ O₁ U₁ A₁ p₁ T₁ V₁ →
        Di_limit_d A₁ p₁ T₁ V₁ q₁ B₁ S₁ → Wc_iso_d B₁ S₁ P' e₁ →
        Nd_top_copy_values_d σ q₀ e₀ q₁ e₁ t ∧
        ∀ v, Fn0_d P P' v → Nd_top_copy_values_d σ q₀ e₀ q₁ e₁ v → v = t := by
  obtain_dep ⟨_, L, F, p, ip, pay, source, family, coherent, atoms, normal, _, oL, small, ultra⟩ :=
    h.top i i₁ κ c c₁ X R f si ia ic ic₁ mx left
  obtain_dep ⟨_, L', F', p', kp, pay', target, family', coherent', atoms', normal', _, _, _, ultra'⟩ :=
    h.top k k₁ μ d d₁ Y S g sk kb kd kd₁ my right
  have transP := ultra.transitive_l Z mp.1
  have transP' := ultra'.transitive_l Z mp'.1
  obtain_dep ⟨X₀, R₀, P₀, W₀, J, _, _, _, _, _, _, q, _, B, V, _, e,
    mx₀, mp₀, system, limit, model, wc, bij, _, _, constants, _, comp⟩ := ultra
  obtain_dep ⟨Y₀, S₀, P₁, W₁, J', _, _, _, _, _, _, q', _, B', V', _, e',
    my₀, mp₁, system', limit', model', wc', bij', forward, _, constants', _, comp'⟩ := ultra'
  obtain ⟨eqX, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx₀.1 mx.1
  obtain ⟨eqP, eqW⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp₀.1 mp.1
  obtain ⟨eqY, eqS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my₀.1 my.1
  obtain ⟨eqP', eqW'⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp₁.1 mp'.1
  subst X₀ R₀ P₀ W₀ Y₀ S₀ P₁ W₁
  obtain ⟨length, measure⟩ := images p p' L L' F F' ip kp pay pay'
  have oκ := h.criticals.2 i ((h.criticals.1.2.2 i).mpr ⟨κ, ia⟩) κ ia
  have agrees : Ea_maps_d ω κ X σ σ := fun _ _ _ _ _ _ _ _ entry => entry
  obtain_dep ⟨τ, _, _, quotient, _, _, copied, _, _, _⟩ :=
    ep_copy_l Z source target mx my map critical source.transitive target.transitive mx my map
      source.theory source.omega_mem length measure family family' coherent coherent' agrees
      system limit model system' limit' model'
  obtain_dep ⟨t, ht, _, _, square, seed⟩ :=
    ep_copy_collapse_l Z source target mx my map critical source.transitive target.transitive
      mx my map source.omega_mem length measure oκ.transitive oL.transitive
      family family' coherent coherent' atoms atoms' normal normal' system limit system' limit'
      quotient copied model mp wc bij wc' bij' forward
  have sourceIso := nd_top_copy_collapse_iso_l Z transP wc bij
  have targetIso := nd_top_copy_collapse_iso_l Z transP' wc' bij'
  have values : Nd_top_copy_values_d σ q e q' e' t := by
    intro a a' u u' x y aa uu value value'
    obtain_dep ⟨b, rep, bx⟩ := value
    obtain_dep ⟨b', rep', b'y⟩ := value'
    exact (square b b' x y bx b'y).mpr (ep_copy_repr_l limit.projection copied aa uu rep rep')
  have covers x (hx : M.mem x P) :
      ∃ a a' u u' y, Rd_entry_d a a' σ ∧ Rd_entry_d u u' σ ∧
        Ep_value_d q e a u x ∧ Ep_value_d q' e' a' u' y := by
    obtain_dep ⟨b, hb, bx⟩ := bij.2 x hx
    obtain_dep ⟨n, a, D, u, hn, aJ, ha, space, uX, fn, rep⟩ := ep_repr_surjective_l Z family system limit hb
    obtain_dep ⟨U, row⟩ := family.total n a hn ha
    have aX := (rd_entry_transitive_l source.transitive (map.1.1.input_mem_of_pairMember measure) row).1
    obtain_dep ⟨a', _, aa⟩ := map.1.1.2.2 a aX
    obtain_dep ⟨u', u'Y, uu⟩ := map.1.1.2.2 u uX
    have nn := map.natural_l Z source.omega source.transitive target.transitive mx my source.omega_mem n hn
    have ha' := (map.function_l Z source.omega source.transitive target.transitive mx my nn length aa).mp ha
    have aJ' := (system'.indices a').mpr (ec_support_image_l Z source.omega source.transitive target.transitive
      mx my map source.omega_mem length aa ((system.indices a).mp aJ))
    obtain_dep ⟨D', space', fn'⟩ := ep_function_image_l Z source target mx my map critical hn uu ⟨D, space, fn⟩
    obtain_dep ⟨b', hb', rep'⟩ := ep_repr_exists_l Z family' system' limit' aJ' ha' space' u'Y fn'
    obtain_dep ⟨y, _, b'y⟩ := targetIso.function.2.1 b' hb'
    exact ⟨a, a', u, u', y, aa, uu, ⟨b, rep, bx⟩, ⟨b', rep', b'y⟩⟩
  refine_pack ⟨L, L', F, F', p, p', t, ip, kp, pay, pay', ht, seed κ μ small critical, ?_, ?_⟩
  · intro x x' y y' xx' xy x'y'
    obtain_dep ⟨H, xH, Hy⟩ := (comp.2 x y).mp xy
    obtain_dep ⟨H', xH', Hy'⟩ := (comp'.2 x' y').mp x'y'
    obtain_dep ⟨v, a, B₀, u, _, _, fn, constant, huB₀, tag, hq⟩ := constants x H xH
    obtain_dep ⟨v', a', B₁, u', _, _, fn', constant', hu'B₁, tag', hq'⟩ := constants' x' H' xH'
    exact (square H H' y y' Hy Hy').mpr
      (ep_copy_constant_l Z source target mx my map critical
        source.transitive target.transitive mx my map source.omega_mem length measure
        family family' system limit system' limit' copied xx'
        (fn.function_l source.transitive) constant ⟨v, B₀, tag, huB₀, hq⟩
        (fn'.function_l target.transitive) constant' ⟨v', B₁, tag', hu'B₁, hq'⟩)
  · intro J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ B₀ S₀ e₀ J₁ O₁ U₁ A₁ p₁ T₁ V₁ q₁ B₁ S₁ e₁
    intro sys₀ lim₀ iso₀ sys₁ lim₁ iso₁
    have replay₀ := ep_value_presentations_l Z mx family system limit sourceIso sys₀ lim₀ iso₀
    have replay₁ := ep_value_presentations_l Z my family' system' limit' targetIso sys₁ lim₁ iso₁
    refine ⟨fun a a' u u' x y aa uu value value' =>
      values a a' u u' x y aa uu ((replay₀ a u x).mpr value) ((replay₁ a' u' y).mpr value'), ?_⟩
    intro v hv law
    apply hv.ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) ht.1.1)
    intro x hx
    obtain_dep ⟨a, a', u, u', y, aa, uu, value, value'⟩ := covers x hx
    exact ⟨y, law a a' u u' x y aa uu ((replay₀ a u x).mp value) ((replay₁ a' u' y).mp value'),
      values a a' u u' x y aa uu value value'⟩

end YesMetaZFC.SetTheory.LargeCardinal
