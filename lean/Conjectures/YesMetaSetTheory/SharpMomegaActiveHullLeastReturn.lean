import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullLeastReturn.ActiveHullLeast
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullLeastReturn.ActiveHullRecordTable

theorem Conjectures.YesMetaSetTheory.SharpMomegaActiveHullLeastReturn :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {X A u W T S : M.Domain},
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let value := fun (a i s w x : M.Domain) =>
    ∃ v : Fin 5 → M.Domain,
      YesMetaZFC.SetTheory.InnerModel.Momega_witness_record_d Kp A u a i s w v ∧ v 0 = x
  M.IsSetCodedWellOrder I W X →
    ∃ D G, M.IsSetFunctionFromTo I G D X ∧
      (∀ p x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p x G ↔
        M.mem x X ∧ ∃ t, M.mem t T ∧ ∃ s, M.mem s S ∧ ∃ a i,
          YesMetaZFC.SetTheory.KPair_d M p t s ∧ YesMetaZFC.SetTheory.KPair_d M t a i ∧
          ∃ w, M.mem w X ∧ value a i s w x ∧
            ∀ w', M.mem w' X → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w' w W →
              ¬ ∃ y, M.mem y X ∧ value a i s w' y) ∧
      ∀ p, M.mem p D ↔
        ∃ t, M.mem t T ∧ ∃ s, M.mem s S ∧ ∃ a i,
          YesMetaZFC.SetTheory.KPair_d M p t s ∧ YesMetaZFC.SetTheory.KPair_d M t a i ∧
          ∃ w, M.mem w X ∧ ∃ v : Fin 5 → M.Domain,
            YesMetaZFC.SetTheory.InnerModel.Momega_witness_record_d Kp A u a i s w v ∧ M.mem (v 0) X := by
  intro M Z X A u W T S
  dsimp only
  intro order
  obtain ⟨D, G, graph, read, dom⟩ :=
    @YesMetaZFC.SetTheory.InnerModel.momega_record_table_l M Z X A u W T S order
  refine ⟨D, G, graph, ?_, dom⟩
  intro p x
  simpa only [YesMetaZFC.SetTheory.InnerModel.Momega_record_select_d,
    YesMetaZFC.SetTheory.InnerModel.momega_record_value_iff_l] using read p x
