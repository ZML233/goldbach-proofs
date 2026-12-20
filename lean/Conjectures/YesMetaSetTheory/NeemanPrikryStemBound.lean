import Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail.PrikryBranchFilter
import Conjectures.YesMetaSetTheory.NeemanPrikryStemBound.PrikryStemBound

theorem Conjectures.YesMetaSetTheory.NeemanPrikryStemBound :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω X F T B G P R A W : M.Domain} {path : M.Domain → Prop},
  M.IsOmega ω →
    YesMetaZFC.SetTheory.Fseq_space_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω X F →
      YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω F T B G →
        YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F T path →
          YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R P →
            (∀ (p : M.Domain), M.mem p P ↔ ∃ c C, YesMetaZFC.SetTheory.KPair_d M p c C ∧ YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω F T G c C) →
              (∀ (p q : M.Domain), YesMetaZFC.Model.Forcing.Internal.Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ YesMetaZFC.SetTheory.LargeCardinal.PrikryLe_d p q) →
                (YesMetaZFC.Model.Forcing.Internal.Generic_d M P R P fun p => M.mem p P ∧ ∃ c C, YesMetaZFC.SetTheory.KPair_d M p c C ∧ path c ∧ ∀ (t : M.Domain), path t → M.mem t C) →
                  (∀ (c a : M.Domain), path c → M.mem a c → M.mem a A → M.mem a W) →
                    ∃ p,
                      (M.mem p P ∧ ∃ c C, YesMetaZFC.SetTheory.KPair_d M p c C ∧ path c ∧ ∀ (t : M.Domain), path t → M.mem t C) ∧
                        ∀ (q c C : M.Domain), YesMetaZFC.Model.Forcing.Internal.Below_d M P R P q p → YesMetaZFC.SetTheory.KPair_d M q c C → ∀ (s : M.Domain), M.mem s C → ∀ (a : M.Domain), M.mem a s → M.mem a A → M.mem a W := by
  exact @YesMetaZFC.SetTheory.LargeCardinal.prikry_branch_stem_bound_l
