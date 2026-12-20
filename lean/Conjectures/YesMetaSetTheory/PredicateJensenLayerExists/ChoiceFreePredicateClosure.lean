import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClosure
import Conjectures.YesMetaSetTheory.PredicateJensenLayerExists.ChoiceFreeOmega
import Conjectures.YesMetaSetTheory.PredicateJensenLayerExists.ChoiceFreeRecursion
import Conjectures.YesMetaSetTheory.PredicateJensenLayerExists.ChoiceFreeRud

/-! # 带谓词的 rud 闭包

按原公式解释每一步扩张，并在原递归关系中取内部自然数集处的值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private def ra_choice_free_env_l (A U : M.Domain) : Env M 2 :=
  ⟨Fin.cases A (fun _ => U), fun _ => U⟩

/-- `Ra_closure_d` 所用的递归算子在基线模块内是私有的。这里用原公式给出同一个算子。 -/
private noncomputable def ra_choice_free_iter_op_s : S1_binary 2 where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]]
      Formula.existsMem .newest (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
        (Formula.existsMem (.bound 3)
          (.conj (rd_graph_m .range (.bound 6) (.bound 6) (.bound 6) (.bound 3))
            (.conj (rd_graph_m .union (.bound 3) (.bound 3) (.bound 3) (.bound 2))
              (.conj (join0_m (.bound 1) (.bound 8) (.bound 2))
                (.conj (rd_step_m (.bound 1) .newest)
                  (ra_extend_m (.bound 7) (.bound 1) .newest (.bound 5)))))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (rd_graph_delta_l ..) (.conj (rd_graph_delta_l ..) (.conj (join0_delta_l ..)
        (.conj (rd_step_delta_l ..) (ra_extend_delta_l ..)))))))) }

private theorem ra_choice_free_iter_op_sat_l (K : M.Models KP) (A U F Y : M.Domain) :
    ra_choice_free_iter_op_s.schema.denote (ra_choice_free_env_l A U) F Y ↔ ∃ R W H,
      Rd_fun_d .range F F F R ∧ Rd_fun_d .union R R R W ∧ M.IsUnionOfTwo H U W ∧ Ra_step_d A H Y := by
  rw [S1_binary.sat_l]
  simp only [schema_read, ra_choice_free_iter_op_s, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, rd_graph_sat_l K, join0_sat_l, rd_step_sat_choice_free_l K,
    ra_extend_sat_l]
  change (∃ T R, M.mem R T ∧ ∃ W, M.mem W T ∧ ∃ H, M.mem H T ∧ ∃ V, M.mem V T ∧
    Rd_fun_d .range F F F R ∧ Rd_fun_d .union R R R W ∧ M.IsUnionOfTwo H U W ∧
    Rd_step_d H V ∧ Ra_extend_d A H V Y) ↔ _
  constructor
  · rintro ⟨_, R, _, W, _, H, _, V, _, hr, hw, hh, hv, hy⟩
    exact ⟨R, W, H, hr, hw, hh, (ra_step_iff_l K hv).mp hy⟩
  · rintro ⟨R, W, H, hr, hw, hh, hy⟩
    obtain ⟨V, hv⟩ := rd_step_exists_l K H
    obtain ⟨T, ht⟩ := kp_finite_cover_l K [R, W, H, V]
    exact ⟨T, R, (ht R (by simp)).2, W, (ht W (by simp)).2, H,
      (ht H (by simp)).2, V, (ht V (by simp)).2, hr, hw, hh, hv, (ra_step_iff_l K hv).mpr hy⟩

private theorem ra_choice_free_iter_op_total_l (K : M.Models KP) (A U F : M.Domain) :
    ∃ Y, ra_choice_free_iter_op_s.schema.denote (ra_choice_free_env_l A U) F Y := by
  obtain ⟨R, hr⟩ := rd_fun_exists_l K .range F F F
  obtain ⟨W, hw⟩ := rd_fun_exists_l K .union R R R
  obtainₛ H, hh := ⟪U ∪ W⟫
  obtain ⟨V, hv⟩ := rd_step_exists_l K H
  obtain ⟨Y, hy⟩ := ra_extend_exists_l K A H V
  exact ⟨Y, (ra_choice_free_iter_op_sat_l K A U F Y).mpr ⟨R, W, H, hr, hw, hh,
    (ra_step_iff_l K hv).mp hy⟩⟩

private theorem ra_choice_free_iter_op_unique_l (K : M.Models KP) (A U F Y Z : M.Domain)
    (hy : ra_choice_free_iter_op_s.schema.denote (ra_choice_free_env_l A U) F Y)
    (hz : ra_choice_free_iter_op_s.schema.denote (ra_choice_free_env_l A U) F Z) : Y = Z := by
  obtain ⟨R, W, H, hr, hw, hh, hy⟩ := (ra_choice_free_iter_op_sat_l K A U F Y).mp hy
  obtain ⟨R', W', H', hr', hw', hh', hz⟩ := (ra_choice_free_iter_op_sat_l K A U F Z).mp hz
  have sameRange := rd_fun_unique_l K.1 hr hr'
  subst R'
  have sameUnion := rd_fun_unique_l K.1 hw hw'
  subst W'
  have sameBase := K.1.eq_of_same_members H H' (fun t => (hh t).trans (hh' t).symm)
  subst H'
  exact K.1.eq_of_same_members Y Z (fun t => (hy t).trans (hz t).symm)

theorem ra_closure_exists_choice_free_l (K : M.Models KPi) (A U : M.Domain) :
    ∃ C, Ra_closure_d A U C := by
  have hKP := (KPi.models_iff_l.mp K).1
  obtain ⟨ω, hω⟩ := omega0_exists_choice_free_l K
  obtain ⟨C, hC⟩ := rc_value_exists_choice_free_l K ra_choice_free_iter_op_s (ra_choice_free_env_l A U)
    (ra_choice_free_iter_op_total_l hKP A U) (ra_choice_free_iter_op_unique_l hKP A U) ω
  refine ⟨C, ω, hω, ?_⟩
  change Rc_value_d ra_choice_free_iter_op_s (ra_choice_free_env_l A U) ω C
  exact hC

theorem ra_closure_unique_choice_free_l (K : M.Models KPi) {A U C D : M.Domain}
    (hC : Ra_closure_d A U C) (hD : Ra_closure_d A U D) : C = D := by
  obtain ⟨ω, hω, hC⟩ := hC
  obtain ⟨ν, hν, hD⟩ := hD
  have sameOmega := omega0_unique_choice_free_l K hω hν
  subst ν
  change Rc_value_d ra_choice_free_iter_op_s (ra_choice_free_env_l A U) ω C at hC
  change Rc_value_d ra_choice_free_iter_op_s (ra_choice_free_env_l A U) ω D at hD
  exact rc_value_unique_l K ra_choice_free_iter_op_s (ra_choice_free_env_l A U)
    (ra_choice_free_iter_op_unique_l (KPi.models_iff_l.mp K).1 A U) hC hD

end YesMetaZFC.SetTheory.InnerModel
