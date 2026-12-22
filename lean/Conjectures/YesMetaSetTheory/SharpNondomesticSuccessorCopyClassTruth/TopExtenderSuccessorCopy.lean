import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageCopy

/-! # 同一顶迭代中实际后继的复制 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Copy the original successor ultrapowers over an earlier history edge.
The copy carries the old critical ordinal and commutes with both actual
successor maps, independently of their choices of constant representatives. -/
theoremₛ Nd_top_predicate_history_d.successor_copy_l
    {ω c₀ α T Q G E C i k i₁ k₁ κ μ σ f g c d c₁ d₁ X R Y S P W P' W'}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (si : M.SuccessorOf i₁ i) (sk : M.SuccessorOf k₁ k)
    (edge : It_map_d G i k σ) (left : It_map_d G i i₁ f) (right : It_map_d G k k₁ g)
    (ia : Rd_entry_d i κ C) (kb : Rd_entry_d k μ C)
    (ic : Rd_entry_d i c Q) (kd : Rd_entry_d k d Q)
    (ic₁ : Rd_entry_d i₁ c₁ Q) (kd₁ : Rd_entry_d k₁ d₁ Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mp : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ P W) (mp' : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₁ P' W') :
    ∃ t, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₁ d₁ P P' t ∧ Rd_entry_d κ μ t ∧
      ∀ x x' y y', Rd_entry_d x x' σ → Rd_entry_d x y f → Rd_entry_d x' y' g →
        Rd_entry_d y y' t := by
  obtain_dep ⟨_, L, F, p, ip, pay, source, family, _, _, _, _, _, small, ultra⟩ :=
    h.top i i₁ κ c c₁ X R f si ia ic ic₁ mx left
  obtain_dep ⟨_, L', F', p', kp, pay', target, family', _, _, _, _, _, _, ultra'⟩ :=
    h.top k k₁ μ d d₁ Y S g sk kb kd kd₁ my right
  obtain_dep ⟨X₀, R₀, P₀, W₀, _, _, _, _, _, _, _, q, _, B, V, _, e,
    mx₀, mp₀, system, limit, model, wc, bij, _, _, constants, _, comp⟩ := ultra
  obtain_dep ⟨Y₀, S₀, P₁, W₁, _, _, _, _, _, _, _, q', _, B', V', _, e',
    my₀, mp₁, system', limit', model', wc', bij', forward, _, constants', _, comp'⟩ := ultra'
  obtain ⟨eqX, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx₀.1 mx.1
  obtain ⟨eqP, eqW⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp₀.1 mp.1
  obtain ⟨eqY, eqS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my₀.1 my.1
  obtain ⟨eqP', eqW'⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp₁.1 mp'.1
  subst X₀ R₀ P₀ W₀ Y₀ S₀ P₁ W₁
  obtain_dep ⟨_, _, _, t, _, _, _, copy, _, _, _, map, _, _, square, seed, _, _⟩ :=
    h.limit_stage_copy_collapse_l Z lim edge ia kb ip kp pay pay' ic kd mx my
      source target family family' system limit model system' limit' model' mp wc bij wc' bij' forward
  have critical := h.critical_image Z edge ia kb
  have payload := h.limit_stage_length_measure_images_l Z lim edge ia kb ip kp pay pay'
  have original := h.tree.diagram.elementary i k σ c X R d Y S edge ic kd mx.1 my.1
  refine ⟨t, map, seed κ μ small critical, ?_⟩
  intro x x' y y' xx' xy x'y'
  obtain_dep ⟨H, xH, Hy⟩ := (comp.2 x y).mp xy
  obtain_dep ⟨H', xH', Hy'⟩ := (comp'.2 x' y').mp x'y'
  obtain_dep ⟨u, a, D, v, _, _, fn, constant, hvD, tag, hq⟩ := constants x H xH
  obtain_dep ⟨u', a', D', v', _, _, fn', constant', hvD', tag', hq'⟩ := constants' x' H' xH'
  exact (square H H' y y' Hy Hy').mpr
    (ep_copy_constant_l Z source target mx my original critical
      source.transitive target.transitive mx my original source.omega_mem payload.1 payload.2
      family family' system limit system' limit' copy xx'
      (fn.function_l source.transitive) constant ⟨u, D, tag, hvD, hq⟩
      (fn'.function_l target.transitive) constant' ⟨u', D', tag', hvD', hq'⟩)

end YesMetaZFC.SetTheory.LargeCardinal
