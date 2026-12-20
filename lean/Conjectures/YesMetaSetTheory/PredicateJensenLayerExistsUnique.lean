import Conjectures.YesMetaSetTheory.PredicateJensenLayerExists

theorem Conjectures.YesMetaSetTheory.PredicateJensenLayerExistsUnique :
    ∀ {M : YesMetaZFC.SetTheory.Structure}, M.Models YesMetaZFC.SetTheory.KPi → ∀ (A a : M.Domain), ∃ Y, YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a Y ∧ ∀ Z, YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a Z → Z = Y := by
  intro M hKP A a
  obtain ⟨Y, hY⟩ := @Conjectures.YesMetaSetTheory.PredicateJensenLayerExists M hKP A a
  exact ⟨Y, hY, fun _ hZ => YesMetaZFC.SetTheory.InnerModel.ja_value_unique_choice_free_l hKP hZ hY⟩
