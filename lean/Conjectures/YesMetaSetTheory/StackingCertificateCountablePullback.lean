import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.CertificationAssembly
import Conjectures.YesMetaSetTheory.StackingCertificateCountablePullback.CertificationCountablePattern

theorem Conjectures.YesMetaSetTheory.StackingCertificateCountablePullback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC) {ω κ γ cutoff Stack E F U W : M.Domain},
  M.IsOmega ω →
    M.mem ω κ →
      YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_collapse_cert_d (YesMetaZFC.SetTheory.ZFC.models_zf_l C) ω κ γ cutoff Stack E F →
        YesMetaZFC.SetTheory.Structure.CardinalLessOrEqual (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l C))) U ω →
          YesMetaZFC.SetTheory.Structure.CardinalLessOrEqual (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l C))) W ω →
            M.MemberSubset U cutoff →
              (∀ (x : M.Domain), M.mem x W → M.mem x Stack ∧ M.MemberSubset x κ) →
                ∃ τ,
                  YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l C))) τ U κ ∧
                    (∀ (a b x y : M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x τ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b y τ → (M.mem x y ↔ M.mem a b)) ∧
                      ∀ (a x X Y : M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x τ → M.mem X W → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d X Y F → (M.mem x X ↔ M.mem a Y) := by
  exact @YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_collapse_cert_countable_pullback_l
