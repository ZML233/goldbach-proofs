import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageCopy

/-! # 从实际阶段超幂复制到指定极限顶商 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原入腿同时搬运支撑和函数。目标使用调用者指定的极限投影，
其良基性在构造复制图时尚未使用。 -/
theoremₛ Nd_top_predicate_history_d.limit_leg_copy_l
    {ω c₀ α T Q G E C i κ p L F c X R Jx f
      d N W P ν Λ F' A J
      J₀ O₀ V₀ D₀ p₀ T₀ R₀ q₀ b₀ B₀ S₀
      J₁ O₁ V₁ D₁ p₁ T₁ R₁ q₁ b₁ B₁ S₁}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν)
    (family' : Em_source_d ω ν Λ N F') (coherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F')
    (trace : Nd_top_predicate_d N F' A) (sub : M.MemberSubset Λ N)
    (readA : ∀ y, M.mem y A ↔ M.mem y N ∧ Nd_top_limit_accept_d E P y)
    (rows : ∀ a U, Rd_entry_d a U F' → Nd_top_limit_row_d N A a U)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F')
    (ik : Rd_entry_d i κ C) (hf : Rd_entry_d i f P)
    (ip : Rd_entry_d i p E) (pay : It_payload_d p κ L F)
    (ic : Rd_entry_d i c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Jx X R) (family : Em_source_d ω κ L X F)
    (sys : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J₀ O₀ V₀ D₀ p₀ T₀ R₀)
    (limit : Di_limit_d D₀ p₀ T₀ R₀ q₀ B₀ S₀) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ B₀ S₀)
    (sys' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F' J₁ O₁ V₁ D₁ p₁ T₁ R₁)
    (limit' : Di_limit_d D₁ p₁ T₁ R₁ q₁ B₁ S₁) (model' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₁ B₁ S₁) :
    Ec_limit_d Z ω c X d N f f q₀ q₁ b₀ B₀ S₀ b₁ B₁ S₁ := by
  obtain ⟨_, ll, ff⟩ := h.limit_owned_measure_on_leg_l Z lim cone mn target cof family' trace sub
    readA rows function ik hf ip pay
  have map := cone.elementary i f c X R hf ic mx.1
  have critical := (h.limit_critical_legs_l Z lim cone mn target.transitive cof
    i κ f c X R ik hf ic mx source.transitive source.cardinal_mem).image
  have loc := h.limit_payload_owned_l Z lim ic mx source.transitive ip pay
  have agree : Ea_maps_d ω κ X f f := by
    intro n D A A' hn hd hA sub entry
    exact entry
  exact ep_copy_l Z source target mx mn map critical source.transitive target.transitive mx mn map
    source.theory source.omega_mem ll ff family family' (loc.coherent_l Z (source.read_source_l Z) source.code)
    coherent' agree sys limit model sys' limit' model'

/-- 该原入腿上的任意支撑和函数前像代表恰好复制到给定的极限值。 -/
theoremₛ Nd_top_predicate_history_d.limit_leg_preimage_repr_l
    {ω c₀ α T Q G E C i κ p L F c X R Jx f
      d N W P ν Λ F' A J
      J₀ O₀ V₀ D₀ p₀ T₀ R₀ q₀ B₀ S₀
      J₁ O₁ V₁ D₁ p₁ T₁ R₁ q₁ B₁ S₁ a a' g g' y}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν)
    (family' : Em_source_d ω ν Λ N F') (trace : Nd_top_predicate_d N F' A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F' → Nd_top_limit_row_d N A a U)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F')
    (ik : Rd_entry_d i κ C) (hf : Rd_entry_d i f P)
    (ip : Rd_entry_d i p E) (pay : It_payload_d p κ L F)
    (ic : Rd_entry_d i c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Jx X R) (family : Em_source_d ω κ L X F)
    (sys : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J₀ O₀ V₀ D₀ p₀ T₀ R₀)
    (limit : Di_limit_d D₀ p₀ T₀ R₀ q₀ B₀ S₀)
    (sys' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F' J₁ O₁ V₁ D₁ p₁ T₁ R₁)
    (limit' : Di_limit_d D₁ p₁ T₁ R₁ q₁ B₁ S₁)
    (aa : Rd_entry_d a a' f) (gg : Rd_entry_d g g' f) (value : Ep_repr_d q₁ a' g' y) :
    ∃ x, M.mem x B₀ ∧ Ep_repr_d q₀ a g x := by
  obtain ⟨_, ll, _⟩ := h.limit_owned_measure_on_leg_l Z lim cone mn target cof family' trace sub
    readA rows function ik hf ip pay
  have map := cone.elementary i f c X R hf ic mx.1
  have kk := (h.limit_critical_legs_l Z lim cone mn target.transitive cof
    i κ f c X R ik hf ic mx source.transitive source.cardinal_mem).image
  obtain_dep ⟨_, n, hn, ha', D', space', fn'⟩ := value.source_l Z family' sys' limit'
  have nn := map.natural_l Z source.omega source.transitive target.transitive mx mn source.omega_mem n hn
  have ha := (map.function_l Z source.omega source.transitive target.transitive mx mn nn ll aa).mpr ha'
  obtain_dep ⟨D, hD, space⟩ := source.space_l Z hn
  obtain_dep ⟨V, _, dv⟩ := map.1.1.2.2 D hD
  have sp := ep_space_map_l Z source target mx mn map kk hn space dv
  have eq := Z.1.eq_of_same_members V D' (fun x => (sp x).trans (space' x).symm)
  subst V
  have gX := map.1.1.input_mem_of_pairMember gg
  have g'N := map.1.1.output_mem_of_pairMember gg
  obtain_dep ⟨_, B', hB', bound'⟩ := target.function_l Z g'N fn'
  let φ : Formula 1 3 := fn0_m (.bound 1) .newest (.bound 2)
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => g), fun _ => g⟩
  let η : Env M 2 := ⟨Fin.cases D' (fun _ => g'), fun _ => g'⟩
  have transport := map.exists_delta_l Z source.omega source.transitive target.transitive mx mn φ
    (by simp -implicitDefEqProofs [φ]) (fn0_delta_l ..) ρ η (Fin.cases dv (fun _ => gg))
  simp only [φ, fn0_sat_l Z.1] at transport
  obtain_dep ⟨B, hB, bound⟩ := transport.mpr ⟨B', hB', bound'⟩
  have fn : Fn0_d D X g := bound.mono_target_l (source.transitive B hB)
  have aJ : M.mem a J₀ := by
    obtain_dep ⟨m, hm, support, injective⟩ := (sys'.indices a').mp (value.index_l Z sys' limit')
    have eq := support.domain_eq_l Z.1 ha'
    subst m
    apply (sys.indices a).mpr
    refine ⟨n, hn, ha, ?_⟩
    intro r s z rz sz
    have zr := (rd_entry_transitive_l source.transitive (map.1.1.input_mem_of_pairMember aa) rz).2
    obtain_dep ⟨z', _, zz⟩ := map.1.1.2.2 z zr
    have nr := map.natural_l Z source.omega source.transitive target.transitive mx mn source.omega_mem r
      (source.omega.transitive (ZF.modelsKP Z) n hn r (ha.bound_l rz).1)
    have ns := map.natural_l Z source.omega source.transitive target.transitive mx mn source.omega_mem s
      (source.omega.transitive (ZF.modelsKP Z) n hn s (ha.bound_l sz).1)
    exact injective r s z' ((map.entry_l Z source.omega source.transitive target.transitive mx mn nr zz aa).mp rz)
      ((map.entry_l Z source.omega source.transitive target.transitive mx mn ns zz aa).mp sz)
  exact ep_repr_exists_l Z family sys limit aJ ha space gX fn

end YesMetaZFC.SetTheory.LargeCardinal
