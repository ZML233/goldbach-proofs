import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenFullL
import Conjectures.YesMetaSetTheory.SharpDerivedUltrapowerFactorTruth.MeasuredJensenFullL
import Conjectures.YesMetaSetTheory.SharpDevlinFullLRealUniqueness.DevlinPureRealExtensionality
import Conjectures.YesMetaSetTheory.SharpDevlinFullLRealUniqueness.DevlinFullLRealUniqueness

theorem Conjectures.YesMetaSetTheory.SharpDevlinFullLRealUniqueness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC)
  {ω κ₀ κ₁ : M.Domain} (wf : WellFounded M.mem),
  (∀ (left : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m C ω κ₀)
    (right : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m C ω κ₁)
    (leftShift : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m C left)
    (rightShift : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m C right),
    left.real = right.real) ∧
  (∀ (left : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m C ω κ₀)
    (right : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m C ω κ₁)
    (leftShift : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m C left)
    (rightShift : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_l_shift_m C right),
    left.real = right.real) := by
  intro M C ω κ₀ κ₁ wf
  constructor
  · intro left right leftShift rightShift
    exact YesMetaZFC.SetTheory.InnerModel.sharp_devlin_cofinal_real_unique_l C left right leftShift rightShift wf
  · intro left right leftShift rightShift
    exact YesMetaZFC.SetTheory.InnerModel.sharp_devlin_cofinal_measurable_real_eq_l C left right leftShift rightShift wf
