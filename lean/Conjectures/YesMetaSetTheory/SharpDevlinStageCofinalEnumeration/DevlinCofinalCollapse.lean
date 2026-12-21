import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.DevlinTailSuccessorStage
import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.HullMinimalCofinality

/-! # Devlin V.2.16：最小 Jensen 层及实际共尾坍塌 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用已有的逐点移动选择最小 Jensen 层。前驱层继承原坐标、枚举及移动，
    故最小层是非零极限。对该层的纯尾壳作凝聚，得到实际共尾坐标和复合图。 -/
theoremₛ sharp_devlin_minimal_cofinal_collapse_l
    {ω θ α C H E : M.Domain} (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (wf : WellFounded M.mem) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (initial : J_d α C) (hc : Nonempty {x // M.mem x C})
    (inside : M.MemberSubset H C) (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (moves : SharpTailMoves_d (fun x : (rt_model_l C hc).Domain => M.mem x.val H)) :
    ∃ a A U L b X β B F δ V G, M.IsLimitOrdinal a ∧ Jh_value_d a A ∧
      ∃ ha : Nonempty {x // M.mem x A}, ∃ hb : M.mem b A,
        M.MemberSubset U A ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) L θ U ∧
        M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) L θ ∧
        SharpTailMoves_d (fun x : (rt_model_l A ha).Domain => M.mem x.val U) ∧
        (∀ x, ¬ M.mem x b) ∧
        SharpOrdinalHull_d ha (⟨b, hb⟩ : (rt_model_l A ha).Domain) U X ∧
        SharpHullCofinal_d X U ∧ SharpTermCofinal_d ha U ∧
        J_d β B ∧ Mc_iso_d X B F ∧ M.IsOrdinal δ ∧
        (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ V ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G θ ∧
        (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x L ∧ Rd_entry_d x y F) ∧
        M.IsCofinalSubset V δ := by
  let valid (a : M.Domain) : Prop := M.IsOrdinal a ∧
    ∃ A U L, Jh_value_d a A ∧ ∃ ha : Nonempty {x // M.mem x A},
      M.MemberSubset U A ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) L θ U ∧
      M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) L θ ∧
      SharpTailMoves_d (fun x : (rt_model_l A ha).Domain => M.mem x.val U)
  have minimalExists : ∀ a, valid a →
      ∃ a', valid a' ∧ ∀ β, M.mem β a' → ¬ valid β := by
    intro a
    induction (wf.apply a) with
    | intro a _ ih =>
      intro source
      by_cases earlier : ∃ β, M.mem β a ∧ valid β
      · obtain_dep ⟨β, ba, old⟩ := earlier
        exact ih β ba old
      · exact ⟨a, source, fun β ba h => earlier ⟨β, ba, h⟩⟩
  obtain_dep ⟨a, ⟨oa, A, U, L, stage, ha, sub, bij, increasing, slide⟩, least⟩ :=
    minimalExists α ⟨initial.1, C, H, E, initial.2, hc, inside, en, inc, moves⟩
  let S := rt_model_l A ha
  have tr := jh_value_transitive_l (ZF.models_kpi_l Z) stage
  have nonempty : ∃ x, M.mem x U := by
    obtain_dep ⟨i, hi⟩ := reg.isLimitOrdinal.2.1
    obtain_dep ⟨x, xu, _⟩ := bij.1.1.2.2 i hi
    exact ⟨x, xu⟩
  have limit : M.IsLimitOrdinal a := by
    rcases oa.classify Z.1 with empty | ⟨c, oc, step⟩ | lim
    · obtain_dep ⟨x, xu⟩ := nonempty
      exact (jh_zero_l (ZF.models_kpi_l Z) empty stage x (sub x xu)).elim
    · obtain_dep ⟨D, old⟩ := jh_value_exists_l (ZF.models_kpi_l Z) c
      have dA := jh_value_mem_l (ZF.models_kpi_l Z) step.predecessor_mem old stage
      have trD := jh_value_transitive_l (ZF.models_kpi_l Z) old
      have subD := sharp_tail_subset_predecessor_jensen_l Z hw oc step stage old
        reg.isLimitOrdinal sub bij increasing slide
      obtain_dep ⟨x, xu⟩ := nonempty
      let nd : Nonempty {x // M.mem x D} := ⟨⟨x, subD x xu⟩⟩
      let T := rt_model_l D nd
      let d : S.Domain := ⟨D, dA⟩
      let lift (y : T.Domain) : S.Domain := ⟨y.val, tr D dA y.val y.property⟩
      have restrictMoves : SharpTailMoves_d (fun y : T.Domain => M.mem y.val U) := by
        intro p q pu qu pq
        obtain_dep ⟨e, el, ep, lower, later⟩ := slide (lift p) (lift q) pu qu pq
        have fixed : e d = d := sharp_predecessor_jensen_fixed_l (ZF.models_kpi_l Z) oc step stage old el
        obtain_dep ⟨f, fe, reads⟩ := sharp_fixed_layer_elementary_l tr d trD nd el fixed
        refine ⟨f, fe, Subtype.ext ((reads p).trans (congrArg Subtype.val ep)), ?_, ?_⟩
        · intro y yp
          exact Subtype.ext ((reads y).trans (congrArg Subtype.val (lower (lift y) yp)))
        · intro y yu qy
          exact Subtype.ext ((reads y).trans (congrArg Subtype.val (later (lift y) yu qy)))
      exact (least c step.predecessor_mem
        ⟨oc, D, U, L, old, nd, subD, bij, increasing, restrictMoves⟩).elim
    · exact lim
  have inhabited : ∃ x, M.mem x A := ha.elim fun x => ⟨x.val, x.property⟩
  obtain_dep ⟨b, hb, min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) inhabited
  have empty (x : M.Domain) : ¬ M.mem x b := fun h => min x (tr b hb x h) h
  have excluded β D (ba : M.mem β a) (lev : Jh_value_d β D)
      (nd : Nonempty {x // M.mem x D}) (V G : M.Domain) (subV : M.MemberSubset V D)
      (bijV : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ V) (incV : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G θ)
      (moveV : SharpTailMoves_d (fun x : (rt_model_l D nd).Domain => M.mem x.val V)) : False :=
    least β ba ⟨oa.mem ba, D, V, G, lev, nd, subV, bijV, incV, moveV⟩
  obtain_dep ⟨X, shell, hullCofinal, termCofinal⟩ :=
    sharp_minimal_jensen_hull_cofinal_l (hn := ha) Z hw standard limit stage hb empty sub
      reg bij increasing slide excluded
  obtain_dep ⟨β, B, F, δ, V, G, level, iso, ord, height, bijG, incG, graph, cofinal⟩ :=
    shell.collapse_coordinates_l Z oa stage reg.isLimitOrdinal bij increasing
  exact ⟨a, A, U, L, b, X, β, B, F, δ, V, G, limit, stage, ha, hb, sub, bij,
    increasing, slide, empty, shell, hullCofinal, termCofinal, level, iso, ord, height,
    bijG, incG, graph, cofinal.mp hullCofinal⟩

end YesMetaZFC.SetTheory.InnerModel
