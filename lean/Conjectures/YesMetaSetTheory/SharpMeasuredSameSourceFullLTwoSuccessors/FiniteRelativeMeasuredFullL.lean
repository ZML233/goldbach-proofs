import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredTwoSuccessorsExist.FiniteRelativeMeasuredSuccessorExistence
import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.MeasuredJensenGenerators

/-! # 同一可测源的全 L 移位与两条有限锐锋后继 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 两张原历史的实际底行都是读取全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C))) 真值的纯码。第一条后继以上述底行为
    谓词，第二条以后继所得实数为谓词。两条后继沿同一正规测度的同一临界图读取。 -/
theoremₛ sharp_measured_same_source_full_l_two_successors_l {ω κ : M.Domain}
    (hw : M.IsOmega ω) (meas : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (wf : WellFounded M.mem) :
    ∃ source : Sharp_measurable_source_m C ω κ,
      source.a = κ ∧ (∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x) ∧
      M.IsCofinalSubset source.H κ ∧
      ∃ (j : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C))).Domain) (g : ({i : M.Domain // M.IsOrdinal i}) → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C))).Domain) (critical : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C))).Domain),
        Pe_d (M := (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C)))) (N := (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C)))) j ∧ M.IsOrdinal critical.val ∧
        M.mem critical.val (j critical).val ∧
        (∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C))).Domain, M.mem x.val critical.val → j x = x) ∧
        (∀ i k : ({i : M.Domain // M.IsOrdinal i}), M.SuccessorOf k.val i.val → j (g i) = g k) ∧
        (let relation := fun i x : M.Domain => ∃ oi : M.IsOrdinal i, (g ⟨i, oi⟩).val = x
         M.IsNormalOrdinalFunction relation ∧
         (∀ x, M.IsOrdinal x → ∃ y, M.mem x y ∧ ∃ i, relation i y) ∧
         (∀ δ, M.IsLimitOrdinal δ →
           (∀ x, M.mem x δ → ∃ y, M.mem y δ ∧ M.mem x y ∧ ∃ i, relation i y) →
           ∃ i, relation i δ)) ∧
        ∃ zero one two n m F G A₁ A₂,
          (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧
          M.SuccessorOf n two ∧ M.SuccessorOf m n ∧
          SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ source.U zero source.real n F ∧
          SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ source.U zero source.real m G ∧
          M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n ∧
          M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ F ∧
          M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ G ∧
          (∀ A, (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) zero A F ↔ A = source.real) ∧
            (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) zero A G ↔ A = source.real)) ∧
          (∀ A, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) zero A F ∨ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) zero A G →
            ∀ {arity : Nat} (φ : Formula 0 arity), φ.FreeClosed → ∀ a : Fin arity → ({i : M.Domain // M.IsOrdinal i}),
              (∀ i k, i < k → M.mem (a i).val (a k).val) → ∀ z : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C))).Domain,
              Sharp_formula_truth_d (ZFC.models_zf_l C) ω A φ ↔
                (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => g (a i), fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l C))) arity) φ) ∧
          ∃ δ J O, SharpMeasuredCriticalGraph_d (ZFC.models_zf_l C) ω κ source.U δ J O source.measure ∧
            ∃ (first : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ source.U zero source.real A₁ source.measure)
              (second : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ source.U zero A₁ A₂ source.measure),
              (∀ (p : LpExpandedFormula 1), p.FreeClosed →
                Sharp_measured_successor_critical_read_d (ZFC.models_zf_l C) first p) ∧
              (∀ (p : LpExpandedFormula 1), p.FreeClosed →
                Sharp_measured_successor_critical_read_d (ZFC.models_zf_l C) second p) ∧
              (∀ {arity : Nat} (p : LpExpandedFormula arity), p.FreeClosed →
                Sharp_measured_graph_truth_d (ZFC.models_zf_l C) first O p) ∧
              (∀ {arity : Nat} (p : LpExpandedFormula arity), p.FreeClosed →
                Sharp_measured_graph_truth_d (ZFC.models_zf_l C) second O p) := by
  obtain ⟨source, index, height, cofinal, zero, one, two, n, m, F, G, A₁, A₂,
    empty, nextOne, nextTwo, nextN, nextM, short, long, cut, rowOne, rowTwo, rowOneG, rowTwoG,
    δ, J, O, orbit, first, second, firstCritical, secondCritical, firstGraph, secondGraph⟩ :=
    sharp_measured_two_successors_exist_l C hw meas wf
  obtain ⟨shift⟩ := source.full_l_successor_l C wf height
  have bottom (A : M.Domain) : (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) zero A F ↔ A = source.real) ∧
      (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) zero A G ↔ A = source.real) :=
    ⟨⟨fun row => short.sequence.2.1.2 zero A source.real row short.start,
       fun eq => eq.symm ▸ short.start⟩,
     ⟨fun row => long.sequence.2.1.2 zero A source.real row long.start,
       fun eq => eq.symm ▸ long.start⟩⟩
  refine ⟨source, index, height, cofinal, shift.map, shift.generator, shift.critical,
    shift.elementary, shift.critical_ordinal, shift.critical_move, shift.critical_fixed,
    shift.successor, ⟨shift.generator_normal_l, shift.generator_range_club_l⟩,
    zero, one, two, n, m, F, G, A₁, A₂, empty, nextOne, nextTwo, nextN, nextM,
    short, long, cut, rowOne, rowTwo, rowOneG, rowTwoG, bottom, ?_,
    δ, J, O, orbit, first, second, firstCritical, secondCritical, @firstGraph, @secondGraph⟩
  intro A row arity φ closed a ordered z
  have same : A = source.real := row.elim (bottom A).1.mp (bottom A).2.mp
  subst A
  exact shift.truth φ closed a ordered z

end YesMetaZFC.SetTheory.InnerModel
