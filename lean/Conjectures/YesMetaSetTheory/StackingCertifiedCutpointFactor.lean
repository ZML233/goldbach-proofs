import Conjectures.YesMetaSetTheory.StackingKunenClaimThree
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor
import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.ExtenderPrincipalTrace
import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.CertifiedCutpointRestriction

theorem Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  ∀ {ω κ X lam α Y j A E G T L Full Q B : M.Domain} {P : M.Domain → Prop}
    (long : YesMetaZFC.SetTheory.InnerModel.Dj_real_d K κ X lam lam Y j A G T L)
    (oκ : M.IsOrdinal κ) (olam : M.IsOrdinal lam)
    (cut : YesMetaZFC.SetTheory.InnerModel.Je_cutpoint_d X κ lam j α) (above : M.mem κ α)
    (joint : YesMetaZFC.SetTheory.InnerModel.Dj_directed_d κ α j) (choice : YesMetaZFC.SetTheory.InnerModel.Dj_choice_d κ X G)
    (pool : YesMetaZFC.SetTheory.InnerModel.Dj_stock_d κ A G P) (sq : M.IsCartesianProduct I Q κ κ)
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (cover : P B) (atB : M.MemberSubset A B) (κA : M.mem κ A)
    (inside : M.MemberSubset κ A) (const : ∀ x, M.mem x A → P x)
    (fixed : ∀ x, M.mem x κ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j)
    (cert : YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree.Stacking_collapse_cert_d Z ω κ lam lam A E Full)
    (rows : ∀ x v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x v Full ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j ∧ ∀ t, M.mem t v ↔ M.mem t y ∧ M.mem t lam),
      ∃ V F e p q D H, YesMetaZFC.SetTheory.InnerModel.Dj_real_d K κ X lam α Y j A G V F ∧
      M.IsSetInjectionFromTo I e V T ∧
      YesMetaZFC.SetTheory.InnerModel.Dj_principal_d κ α A G V F p ∧ YesMetaZFC.SetTheory.InnerModel.Dj_principal_d κ lam A G T L q ∧
      (∀ x u v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x v q → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u v e) ∧
      (∀ ξ, M.mem ξ α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ ξ e) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α lam e ∧
      M.IsSetInjectionFromTo I p A V ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ α p ∧
      (∀ ξ, M.mem ξ κ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ ξ p) ∧
      (∀ {n} {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ (ρ σ : YesMetaZFC.SetTheory.Env M n),
        (∀ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (ρ.bound i) (σ.bound i) p) → (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies σ φ)) ∧
      (∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ) ∧
      M.IsRestrictionOf I H p D ∧ YesMetaZFC.SetTheory.InnerModel.Je_fragment_d α Full H ∧
      YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree.Stacking_collapse_cert_d Z ω κ lam α A E H := by
  intro M Z K I ω κ X lam α Y j A E G T L Full Q B P long oκ olam cut above joint choice
    pool sq cq full cover atB κA inside const fixed cert rows
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_certified_cutpoint_factor_l Z long oκ olam cut above joint choice pool sq cq full cover atB κA inside const fixed cert rows
