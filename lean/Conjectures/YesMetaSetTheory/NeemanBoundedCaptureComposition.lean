import YesMetaZFC.SetTheory.LargeCardinal.Extender.Value
import Conjectures.YesMetaSetTheory.NeemanBoundedCaptureComposition.BoundedCaptureName
import Conjectures.YesMetaSetTheory.NeemanBoundedCaptureComposition.BoundedCaptureCombine

theorem Conjectures.YesMetaSetTheory.NeemanBoundedCaptureComposition :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {A R z C D F G W V X Y f a q g : M.Domain},
  YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) F A C →
  YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) G A D →
  (∀ (p q : M.Domain),
  M.mem q A →
  YesMetaZFC.Model.Forcing.Internal.Below_d M A R z p q →
  ∀ (x : M.Domain),
  (∃ a,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q a F ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a W) →
  ∃ a,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p a F ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a W) →
  (∀ (p q : M.Domain),
  M.mem q A →
  YesMetaZFC.Model.Forcing.Internal.Below_d M A R z p q →
  ∀ (x : M.Domain),
  (∃ a,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q a G ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a V) →
  ∃ a,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p a G ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a V) →
  ∃ P J U,
  YesMetaZFC.SetTheory.Structure.IsCartesianProduct
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) P C D ∧
  YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) J A P ∧
  (∀ (p q : M.Domain),
  M.mem q A →
  YesMetaZFC.Model.Forcing.Internal.Below_d M A R z p q →
  ∀ (x : M.Domain),
  (∃ a,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q a J ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a U) →
  ∃ a,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p a J ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a U) ∧
  ∀ {H : M.Domain → Prop},
  YesMetaZFC.Model.Forcing.Internal.Generic_d M A R z H →
  ∀ (x y : M.Domain),
  (∃ p,
  H p ∧
  ∃ a,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p a J ∧
  ∃ w,
  YesMetaZFC.SetTheory.KPair_d M w x y ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w a U) ↔
  M.mem x X ∧
  M.mem y Y ∧
  ∃ s t u v,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x s f ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x t a ∧
  YesMetaZFC.SetTheory.LargeCardinal.Ep_value_d q g v u y ∧
  (∃ p,
  H p ∧
  ∃ a,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p a F ∧
  ∃ w,
  YesMetaZFC.SetTheory.KPair_d M w s u ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w a W) ∧
  ∃ p,
  H p ∧
  ∃ a,
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p a G ∧
  ∃ w,
  YesMetaZFC.SetTheory.KPair_d M w t v ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w a V := by
  exact @YesMetaZFC.SetTheory.LargeCardinal.it_intermediary_successor_capture_l
