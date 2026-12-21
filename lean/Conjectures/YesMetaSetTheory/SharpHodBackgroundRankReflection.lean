import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.SetTheory.Cumulative
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula
import Conjectures.YesMetaSetTheory.SharpHodBackgroundRankReflection.BackgroundRankReflection

theorem Conjectures.YesMetaSetTheory.SharpHodBackgroundRankReflection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF), WellFounded M.mem → (∀ (a : Nat → M.Domain), (∀ (n : Nat), M.IsOrdinal (a n)) → ∃ δ, M.IsOrdinal δ ∧ ∀ (n : Nat), M.mem (a n) δ) → ∀ (g : M.Domain), ∃ δ W, YesMetaZFC.SetTheory.V_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) δ W ∧ M.IsLimitOrdinal δ ∧ M.mem g W ∧ ∃ (ne : Nonempty {x : M.Domain // M.mem x W}), YesMetaZFC.SetTheory.Pe_d (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l W ne) (N := M) Subtype.val := by
  exact @YesMetaZFC.SetTheory.InnerModel.hod_background_rank_reflection_l
