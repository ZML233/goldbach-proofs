import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveMeasureRows.TopExtenderPredicate

theorem Conjectures.YesMetaSetTheory.SharpNondomesticActiveMeasureRows :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω μ K H R κ K' X S F L : M.Domain},
  YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω μ K H R →
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ K' X S →
      M.mem X H →
        M.mem F H →
          YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F →
            ∃ A c Rₐ,
              M.mem A H ∧
                (∀ (p : M.Domain), M.mem p A ↔ M.mem p X ∧ ∃ a B U, YesMetaZFC.SetTheory.KPair_d M p a B ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F ∧ M.mem B U) ∧
                  YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X A Rₐ ∧
                    ∀ (n a : M.Domain),
                      M.mem n ω →
                        YesMetaZFC.SetTheory.InnerModel.Fn0_d n L a →
                          M.mem a X →
                            ∃ U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F ∧ ∀ (B : M.Domain), M.mem B X → ∃ p, M.mem p X ∧ YesMetaZFC.SetTheory.KPair_d M p a B ∧ (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p p Rₐ ↔ M.mem B U) := by
  exact @YesMetaZFC.SetTheory.LargeCardinal.nd_top_active_target_l
