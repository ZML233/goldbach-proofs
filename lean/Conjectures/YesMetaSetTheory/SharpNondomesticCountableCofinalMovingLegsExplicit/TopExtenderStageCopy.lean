import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageImages
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Copy the two specified systems along their original history edge. -/
theoremₛ Nd_top_predicate_history_d.limit_stage_copy_l
    {ω c₀ α T Q G E C i k σ κ μ r s L L' F F'
      c d X R Y S K₀ K₁
      J₀ O₀ Z₀ D₀ p₀ T₀ V₀ q₀ e₀ C₀ W₀
      J₁ O₁ Z₁ D₁ p₁ T₁ V₁ q₁ e₁ C₁ W₁}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (edge : It_map_d G i k σ)
    (ik : Rd_entry_d i κ C) (km : Rd_entry_d k μ C)
    (ir : Rd_entry_d i r E) (ks : Rd_entry_d k s E)
    (pay : It_payload_d r κ L F) (pay' : It_payload_d s μ L' F')
    (ic : Rd_entry_d i c Q) (kd : Rd_entry_d k d Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₁ Y S)
    (family : Em_source_d ω κ L X F)
    (family' : Em_source_d ω μ L' Y F')
    (sys : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J₀ O₀ Z₀ D₀ p₀ T₀ V₀)
    (limit : Di_limit_d D₀ p₀ T₀ V₀ q₀ C₀ W₀)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e₀ C₀ W₀)
    (sys' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L' Y S F' J₁ O₁ Z₁ D₁ p₁ T₁ V₁)
    (limit' : Di_limit_d D₁ p₁ T₁ V₁ q₁ C₁ W₁)
    (model' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e₁ C₁ W₁) :
    Ec_limit_d Z ω c X d Y σ σ q₀ q₁ e₀ C₀ W₀ e₁ C₁ W₁ := by
  have images := h.limit_stage_length_measure_images_l Z lim edge ik km ir ks pay pay'
  have map := h.tree.diagram.elementary i k σ c X R d Y S edge ic kd mx.1 my.1
  have critical := h.critical_image Z edge ik km
  have loc := h.limit_payload_owned_l Z lim ic mx source.transitive ir pay
  have loc' := h.limit_payload_owned_l Z lim kd my target.transitive ks pay'
  have coherent := loc.coherent_l Z (source.read_source_l Z) source.code
  have coherent' := loc'.coherent_l Z (target.read_source_l Z) target.code
  have agree : Ea_maps_d ω κ X σ σ := by
    intro n D A A' hn hd hA sub entry
    exact entry
  exact ep_copy_l Z source target mx my map critical
    source.transitive target.transitive mx my map source.theory source.omega_mem
    images.1 images.2 family family' coherent coherent' agree
    sys limit model sys' limit' model'

/-- The same copy descends through the supplied collapse graphs and carries their values. -/
theoremₛ Nd_top_predicate_history_d.limit_stage_copy_collapse_l
    {ω c₀ α T Q G E C i k σ κ μ r s L L' F F'
      c d X R Y S K₀ K₁
      J₀ O₀ Z₀ D₀ p₀ T₀ V₀ q₀ e₀ C₀ W₀
      J₁ O₁ Z₁ D₁ p₁ T₁ V₁ q₁ e₁ C₁ W₁
      P P' o Rₚ o' g g'}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (edge : It_map_d G i k σ)
    (ik : Rd_entry_d i κ C) (km : Rd_entry_d k μ C)
    (ir : Rd_entry_d i r E) (ks : Rd_entry_d k s E)
    (pay : It_payload_d r κ L F) (pay' : It_payload_d s μ L' F')
    (ic : Rd_entry_d i c Q) (kd : Rd_entry_d k d Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₁ Y S)
    (family : Em_source_d ω κ L X F)
    (family' : Em_source_d ω μ L' Y F')
    (sys : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J₀ O₀ Z₀ D₀ p₀ T₀ V₀)
    (limit : Di_limit_d D₀ p₀ T₀ V₀ q₀ C₀ W₀)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e₀ C₀ W₀)
    (sys' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L' Y S F' J₁ O₁ Z₁ D₁ p₁ T₁ V₁)
    (limit' : Di_limit_d D₁ p₁ T₁ V₁ q₁ C₁ W₁)
    (model' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e₁ C₁ W₁)
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP Z)) o P Rₚ)
    (wc : Wc_graph_d C₀ W₀ g)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C₀ P)
    (wc' : Wc_graph_d C₁ W₁ g')
    (bij' : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g' C₁ P')
    (forward : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e₁ o' C₁ P' g') :
    ∃ τ j j' t,
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e₀ e₁ C₀ C₁ τ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e₀ X C₀ j ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e₁ Y C₁ j' ∧
      (∀ B H, Rd_entry_d B H τ ↔
        M.mem B C₀ ∧ ∃ u, Rd_entry_d u B q₀ ∧ Ec_node_d σ σ q₁ u H) ∧
      (∀ x x' B H, Rd_entry_d x x' σ → Rd_entry_d x B j →
        (Rd_entry_d B H τ ↔ Rd_entry_d x' H j')) ∧
      (∀ f, Fn0_d C₀ C₁ f →
        (∀ u B H, Rd_entry_d u B q₀ → Ec_node_d σ σ q₁ u H →
          Rd_entry_d B H f) → f = τ) ∧
      (Wf_rel_d C₁ W₁ → Wf_rel_d C₀ W₀) ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω o o' P P' t ∧
      M.MemberSubset L P ∧ M.MemberSubset L' P' ∧
      (∀ H H' x y, Rd_entry_d H x g → Rd_entry_d H' y g' →
        (Rd_entry_d x y t ↔ Rd_entry_d H H' τ)) ∧
      (∀ β β', M.mem β L → Rd_entry_d β β' σ → Rd_entry_d β β' t) ∧
      (∀ a a' f f' x y, Rd_entry_d a a' σ → Rd_entry_d f f' σ →
        Ep_value_d q₀ g a f x → Ep_value_d q₁ g' a' f' y →
          Rd_entry_d x y t) ∧
      (∀ x x' H H' y y', Rd_entry_d x x' σ →
        Rd_entry_d x H j → Rd_entry_d x' H' j' →
        Rd_entry_d H y g → Rd_entry_d H' y' g' → Rd_entry_d y y' t) := by
  obtain_dep ⟨τ, j, j', mapτ, map₀, map₁, copy, constants, unique, reflectWf⟩ :=
    h.limit_stage_copy_l Z lim edge ik km ir ks pay pay' ic kd mx my source target
      family family' sys limit model sys' limit' model'
  have images := h.limit_stage_length_measure_images_l Z lim edge ik km ir ks pay pay'
  have map := h.tree.diagram.elementary i k σ c X R d Y S edge ic kd mx.1 my.1
  have critical := h.critical_image Z edge ik km
  have loc := h.limit_payload_owned_l Z lim ic mx source.transitive ir pay
  have loc' := h.limit_payload_owned_l Z lim kd my target.transitive ks pay'
  have ord := loc.ordinals_l (ZF.modelsKP Z) source.transitive source.code
  have coherent := loc.coherent_l Z (source.read_source_l Z) source.code
  have coherent' := loc'.coherent_l Z (target.read_source_l Z) target.code
  have atoms := loc.atoms_l Z (source.read_source_l Z) source.code
  have atoms' := loc'.atoms_l Z (target.read_source_l Z) target.code
  have normal := loc.normal_l Z (source.read_source_l Z) source.code
  have normal' := loc'.normal_l Z (target.read_source_l Z) target.code
  obtain_dep ⟨t, ht, cover, cover', square, fixed⟩ :=
    ep_copy_collapse_l Z source target mx my map critical
      source.transitive target.transitive mx my map source.omega_mem images.1 images.2
      ord.1.transitive ord.2.transitive family family' coherent coherent'
      atoms atoms' normal normal' sys limit sys' limit' mapτ copy model mdl wc bij wc' bij' forward
  refine_pack ⟨τ, j, j', t, mapτ, map₀, map₁, copy, constants, unique, reflectWf,
    ht, cover, cover', square, fixed, ?_, ?_⟩
  · intro a a' f f' x y aa ff value value'
    obtain_dep ⟨H, repr, Hx⟩ := value
    obtain_dep ⟨H', repr', H'y⟩ := value'
    exact (square H H' x y Hx H'y).mpr
      (ep_copy_repr_l limit.projection copy aa ff repr repr')
  · intro x x' H H' y y' xx' xH x'H' Hy H'y'
    exact (square H H' y y' Hy H'y').mpr
      ((constants x x' H H' xx' xH).mpr x'H')

end YesMetaZFC.SetTheory.LargeCardinal
