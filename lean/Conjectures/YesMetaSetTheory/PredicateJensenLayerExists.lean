import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import Conjectures.YesMetaSetTheory.PredicateJensenLayerExists.ChoiceFreeJensenUnique

theorem Conjectures.YesMetaSetTheory.PredicateJensenLayerExists :
    ∀ {M : YesMetaZFC.SetTheory.Structure}, M.Models YesMetaZFC.SetTheory.KPi → ∀ (A a : M.Domain), ∃ Y, YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a Y :=
  @YesMetaZFC.SetTheory.InnerModel.ja_value_exists_choice_free_l
