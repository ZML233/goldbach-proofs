import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportTransport
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderEmptySupport
import Conjectures.YesMetaSetTheory.StackingFullSupportDelta0Los.FullSupportChoice
import Conjectures.YesMetaSetTheory.StackingFullSupportDelta0Los.FullSupportLos

theorem Conjectures.YesMetaSetTheory.StackingFullSupportDelta0Los :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {κ lam A B j a E G D V R T F p h : M.Domain},
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := fun (x y r : M.Domain) => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y r
  let factor := ∀ x y, entry x y h ↔ ∃ t, M.mem t D ∧ entry t x F ∧ entry t y V
  let eval := ∀ t y, entry t y V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧
    YesMetaZFC.SetTheory.KPair_d M t f ξ ∧ ∃ g, entry f g j ∧ entry ξ y g
  YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_stack_map_d K κ lam A B j →
  M.IsOrdinal a →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d E a A →
  YesMetaZFC.SetTheory.InnerModel.Dj_stock_d κ A G (fun f => M.mem f A) →
  YesMetaZFC.SetTheory.InnerModel.Dj_real_d K κ A lam lam B j A G T F →
  YesMetaZFC.SetTheory.Wc_map_d D R T F →
  YesMetaZFC.SetTheory.InnerModel.Dj_principal_d κ lam A G T F p →
  M.IsSetInjectionFromTo I h T B →
  (factor ∧ eval) →
  (∀ {n : Nat} {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n}, φ.IsDelta0 → φ.FreeClosed →
    ∀ ρ σ : YesMetaZFC.SetTheory.Env M n,
      (∀ i, entry (ρ.bound i) (σ.bound i) p) →
      (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies σ φ)) ∧
  (∀ {n : Nat} {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n}, φ.IsDelta0 → φ.FreeClosed →
    ∀ ρ σ : YesMetaZFC.SetTheory.Env M n,
      (∀ i, entry (ρ.bound i) (σ.bound i) h) →
      (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies σ φ)) := by
  intro M Z κ lam A B j a E G D V R T F p h
  dsimp only
  intro stack ordinal layer pool real collapse principal injection
  intro graphs
  exact @YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_full_support_elementary_l M Z κ lam A B j a E G D V R T F p h
    stack ordinal layer pool real collapse principal injection graphs.1 graphs.2
