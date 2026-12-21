import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopyBounded
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 沿实际顶后继回传指定商的良基性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一源及其实际超幂边确定指定原商到实际传递后继的因子。该因子保持指定
常值图，并沿实际后继的隶属关系回传良基性。 -/
theoremₛ It_ultra_d.replay_quotient_l
    {ω ν J Λ N W F d b f J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂ j}
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ F d b f)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω N W ν Λ F)
    (family : Em_source_d ω ν Λ N F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₂ B₂ S₂)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d b₂ N B₂ j) (constants : Ep_constants_d N q₂ j) :
    ∃ Y V t, Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y V ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₂ b B₂ Y t ∧
      It_comp_d j t f ∧ Wf_rel_d B₂ S₂ := by
  obtain_dep ⟨N', W', Y, V, J', O', V', D', p', T', R', q', b', B', S', i', e',
    mn', my, system', limit', model', _, _, collapse, map', constants', target, composed⟩ := actual
  obtain ⟨sameCarrier, sameRelation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mn'.1 mn.1
  subst N' W'
  obtain_dep ⟨id, identity, fixed⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (X := N) (c := d) source.omega
  obtain_dep ⟨_, _, hΛ, hF, _⟩ := locality
  have hνν := (fixed ν ν).mpr ⟨source.cardinal_mem, rfl⟩
  have hΛΛ := (fixed Λ Λ).mpr ⟨hΛ, rfl⟩
  have hFF := (fixed F F).mpr ⟨hF, rfl⟩
  have agree : Ea_maps_d ω ν N id id := by
    intro _ _ _ _ _ _ _ _ entry
    exact entry
  obtain_dep ⟨τ, _, _, comparison, _, _, copy, _⟩ :=
    ep_copy_l Z source source mn mn identity hνν source.transitive source.transitive mn mn identity
      source.theory source.omega_mem hΛΛ hFF family family coherent coherent agree
      system limit model system' limit' model'
  obtain_dep ⟨t, factor, spec⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z comparison collapse
  have onConstants x B H (xB : Rd_entry_d x B j) (xH : Rd_entry_d x H i') : Rd_entry_d B H τ := by
    obtain_dep ⟨u, a, C, g, D, _, funG, constG, gC, ua, uB⟩ := constants x B xB
    obtain_dep ⟨v, a', C', g', D', _, funG', constG', gC', va, vH⟩ := constants' x H xH
    exact ep_copy_constant_l Z source source mn mn identity hνν
      source.transitive source.transitive mn mn identity source.omega_mem hΛΛ hFF
      family family system limit system' limit' copy
      ((fixed x x).mpr ⟨map.1.1.input_mem_of_pairMember xB, rfl⟩)
      (funG.function_l source.transitive) constG ⟨u, C, ua, gC, uB⟩
      (funG'.function_l source.transitive) constG' ⟨v, C', va, gC', vH⟩
  have square : It_comp_d j t f := by
    refine ⟨target.1.1.1.1, fun x y => ⟨?_, ?_⟩⟩
    · intro xy
      obtain_dep ⟨H, xH, Hy⟩ := (composed.2 x y).mp xy
      obtain_dep ⟨B, hB, xB⟩ := map.1.1.2.2 x (target.1.1.input_mem_of_pairMember xy)
      exact ⟨B, xB, (spec B y).mpr ⟨hB, H, onConstants x B H xB xH, Hy⟩⟩
    · rintro ⟨B, xB, By⟩
      obtain_dep ⟨_, H', BH', H'y⟩ := (spec B y).mp By
      obtain_dep ⟨H, _, xH⟩ := map'.1.1.2.2 x (map.1.1.input_mem_of_pairMember xB)
      have eq := comparison.1.1.1.2 B H' H BH' (onConstants x B H xB xH)
      exact (composed.2 x y).mpr ⟨H, xH, eq ▸ H'y⟩
  have well := wf_of_map_l Z ((it_wf_mem_l (ZF.modelsKP Z) my).read_l (kp_pair_l (ZF.modelsKP Z)) my.1)
    (fn0_of_function_l (ZF.modelsKP Z) factor.1.1)
    (fun _ _ _ _ edge ax by₀ => (factor.relation_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega model my.1 ax by₀).mp edge)
  exact ⟨Y, V, t, my, factor, square, well⟩

end YesMetaZFC.SetTheory.LargeCardinal
