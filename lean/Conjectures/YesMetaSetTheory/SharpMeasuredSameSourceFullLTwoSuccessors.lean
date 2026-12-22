import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredTwoSuccessorsExist.FiniteRelativeMeasuredSuccessorExistence
import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.FiniteRelativeMeasuredFullL

theorem Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let ordinalNames := {i : M.Domain // M.IsOrdinal i}
  ∀ {ω κ : M.Domain}, M.IsOmega ω →
    YesMetaZFC.SetTheory.LargeCardinal.Measurable_d I κ → WellFounded M.mem →
    ∃ source : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m C ω κ,
      source.a = κ ∧ (∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x) ∧
      M.IsCofinalSubset source.H κ ∧
      ∃ (j : L.Domain → L.Domain) (g : ordinalNames → L.Domain) (critical : L.Domain),
        YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) j ∧ M.IsOrdinal critical.val ∧
        M.mem critical.val (j critical).val ∧
        (∀ x : L.Domain, M.mem x.val critical.val → j x = x) ∧
        (∀ i k : ordinalNames, M.SuccessorOf k.val i.val → j (g i) = g k) ∧
        (let relation := fun i x : M.Domain => ∃ oi : M.IsOrdinal i, (g ⟨i, oi⟩).val = x
         M.IsNormalOrdinalFunction relation ∧
         (∀ x, M.IsOrdinal x → ∃ y, M.mem x y ∧ ∃ i, relation i y) ∧
         (∀ δ, M.IsLimitOrdinal δ →
           (∀ x, M.mem x δ → ∃ y, M.mem y δ ∧ M.mem x y ∧ ∃ i, relation i y) →
           ∃ i, relation i δ)) ∧
        ∃ zero one two n m F G A₁ A₂,
          (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧
          M.SuccessorOf n two ∧ M.SuccessorOf m n ∧
          YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ source.U zero source.real n F ∧
          YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ source.U zero source.real m G ∧
          M.IsRestrictionOf I F G n ∧
          M.PairMember I one A₁ F ∧ M.PairMember I two A₂ F ∧
          M.PairMember I one A₁ G ∧ M.PairMember I two A₂ G ∧
          (∀ A, (M.PairMember I zero A F ↔ A = source.real) ∧
            (M.PairMember I zero A G ↔ A = source.real)) ∧
          (∀ A, M.PairMember I zero A F ∨ M.PairMember I zero A G →
            ∀ {arity : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 arity), φ.FreeClosed → ∀ a : Fin arity → ordinalNames,
              (∀ i k, i < k → M.mem (a i).val (a k).val) → ∀ z : L.Domain,
              YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω A φ ↔
                YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
                  YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
                  (⟨fun i => g (a i), fun _ => z⟩ : YesMetaZFC.SetTheory.Env L arity) φ) ∧
          ∃ δ J O, YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCriticalGraph_d Z ω κ source.U δ J O source.measure ∧
            ∃ (first : YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_readback_m Z ω κ source.U zero source.real A₁ source.measure)
              (second : YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_readback_m Z ω κ source.U zero A₁ A₂ source.measure),
              (∀ (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula 1), p.FreeClosed →
                YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_critical_read_d Z first p) ∧
              (∀ (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula 1), p.FreeClosed →
                YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_critical_read_d Z second p) ∧
              (∀ {arity : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula arity), p.FreeClosed →
                YesMetaZFC.SetTheory.InnerModel.Sharp_measured_graph_truth_d Z first O p) ∧
              (∀ {arity : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula arity), p.FreeClosed →
                YesMetaZFC.SetTheory.InnerModel.Sharp_measured_graph_truth_d Z second O p) := by
  intro M C Z I L ordinalNames ω κ hw meas wf
  exact YesMetaZFC.SetTheory.InnerModel.sharp_measured_same_source_full_l_two_successors_l C hw meas wf
