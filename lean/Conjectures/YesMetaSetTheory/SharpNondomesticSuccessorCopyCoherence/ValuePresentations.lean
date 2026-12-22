import YesMetaZFC.SetTheory.LargeCardinal.Extender.Value
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 同一有限支撑代表在两份传递呈示中的值 -/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一源和扩张子的两份定向极限由实际代表对应。坍塌后的值是同一个集合。 -/
theoremₛ ep_value_presentations_l
    {ω κ L X R F c J O U A p T V q C W N e J' O' U' A' p' T' V' q' C' W' N' e'}
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W) (collapse : Wc_iso_d C W N e)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J' O' U' A' p' T' V')
    (limit' : Di_limit_d A' p' T' V' q' C' W') (collapse' : Wc_iso_d C' W' N' e') :
    ∀ a f x, Ep_value_d q e a f x ↔ Ep_value_d q' e' a f x := by
  obtain_dep ⟨g, injection, relation, represents⟩ :=
    ep_inclusion_l Z source source (fun _ hx => hx) family family system limit system' limit'
  have original_repr a f E' (rep' : Ep_repr_d q' a f E') :
      ∃ E, M.mem E C ∧ Ep_repr_d q a f E := by
    obtain_dep ⟨fX, n, _, ha, D, space, fn⟩ := rep'.source_l Z family system' limit'
    have aJ := (system.indices a).mpr ((system'.indices a).mp (rep'.index_l Z system' limit'))
    exact ep_repr_exists_l Z family system limit aJ ha space fX fn
  have onto E' (entry : M.mem E' C') : ∃ E, M.mem E C ∧ Rd_entry_d E E' g := by
    obtain_dep ⟨_, a, _, f, _, _, _, _, _, _, rep'⟩ := ep_repr_surjective_l Z family system' limit' entry
    obtain_dep ⟨E, hE, rep⟩ := original_repr a f E' rep'
    exact ⟨E, hE, (represents a f E E' rep).mpr rep'⟩
  have bij := collapse'.bijection_l (ZF.modelsKP Z)
  obtainₛ k, hk, entries := ⟪e' ∘ g⟫ via injection.1, bij.1.1
  have agrees : Wc_iso_d C W N' k := by
    refine ⟨collapse'.transitive, fn0_of_function_l (ZF.modelsKP Z) hk, ?_, ?_, ?_⟩
    · intro x hx
      obtain_dep ⟨E', hE', E'x⟩ := collapse'.onto x hx
      obtain_dep ⟨E, hE, EE'⟩ := onto E' hE'
      exact ⟨E, hE, (entries E x).mpr ⟨hE, E', EE', E'x⟩⟩
    · intro E _ H _ x _ Ex Hx
      obtain_dep ⟨_, E', EE', E'x⟩ := (entries E x).mp Ex
      obtain_dep ⟨_, H', HH', H'x⟩ := (entries H x).mp Hx
      exact injection.2 E H H' (bij.1.2 E' H' x E'x H'x ▸ EE') HH'
    · intro E _ H _ x hx y hy Ex Hy
      obtain_dep ⟨_, E', EE', E'x⟩ := (entries E x).mp Ex
      obtain_dep ⟨_, H', HH', H'y⟩ := (entries H y).mp Hy
      exact (relation E H E' H' EE' HH').trans
        (collapse'.member E' (injection.1.output_mem_of_pairMember EE')
          H' (injection.1.output_mem_of_pairMember HH') x hx y hy E'x H'y)
  have same := collapse.graph_unique_l Z agrees
  subst k
  intro a f x
  constructor
  · rintro ⟨E, rep, Ex⟩
    obtain_dep ⟨_, E', EE', E'x⟩ := (entries E x).mp Ex
    exact ⟨E', (represents a f E E' rep).mp EE', E'x⟩
  · rintro ⟨E', rep', E'x⟩
    obtain_dep ⟨E, hE, rep⟩ := original_repr a f E' rep'
    exact ⟨E, rep, (entries E x).mpr ⟨hE, E', (represents a f E E' rep).mpr rep', E'x⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
