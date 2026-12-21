import Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail.PrikryBranchFilter
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPredicateAtoms
import Conjectures.YesMetaSetTheory.NeemanPrikryGenericOfSupportedDenseStems.PrikrySupportedDense

theorem Conjectures.YesMetaSetTheory.NeemanPrikryGenericOfSupportedDenseStems :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {K : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω X F T B G P R : M.Domain} {path : M.Domain → Prop},
  M.IsOmega ω →
    YesMetaZFC.SetTheory.Fseq_space_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω X F →
      YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω F T B G →
        YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F T path →
          YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R P →
            (∀ (p : M.Domain), M.mem p P ↔ ∃ c C, YesMetaZFC.SetTheory.KPair_d M p c C ∧ YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω F T G c C) →
              (∀ (p q : M.Domain), YesMetaZFC.Model.Forcing.Internal.Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ YesMetaZFC.SetTheory.LargeCardinal.PrikryLe_d p q) →
                ∀ (prefixAt value : Nat → M.Domain),
                  (∀ (s : M.Domain), path s ↔ ∃ n, prefixAt n = s) →
                    (∀ (n : Nat), M.mem (prefixAt n) F) →
                      (∀ (n : Nat), YesMetaZFC.SetTheory.Fseq_end_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω (prefixAt (n + 1)) (prefixAt n) (value n)) →
                        ∀ (first : Nat) (L : Nat → YesMetaZFC.SetTheory.Structure),
                          (∀ (n : Nat), (L n).Models YesMetaZFC.SetTheory.ZF) →
                            ∀ (j : (n : Nat) → (L n).Domain → M.Domain),
                              (∀ (n : Nat), YesMetaZFC.SetTheory.Pe_d (j n)) →
                                (∀ (m n : Nat), first ≤ m → m ≤ n → ∀ (a : (L m).Domain), ∃ b, j n b = j m a) →
                                  ((∀ (n : Nat), first ≤ n → ∃ a, j n a = ω) ∧
                                    (∀ (n : Nat), first ≤ n → ∃ a, j n a = prefixAt n)) →
                                      ∀ (ground : K.Domain → M.Domain),
                                        (∀ (a : K.Domain) (y : M.Domain), M.mem y (ground a) ↔ ∃ t, K.mem t a ∧ ground t = y) →
                                          ∀ (support : Nat → K.Domain → Prop),
                                            (∀ (n : Nat) (a : K.Domain), first ≤ n → ((∃ b, j n b = ground a) ↔ support n a)) →
                                              (∀ (n : Nat) (U : M.Domain), YesMetaZFC.SetTheory.Structure.PairMember (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) (prefixAt n) U G → ∃ U₀, ground U₀ = U) →
                                                (∀ (n : Nat) (U A : K.Domain),
                                                    first ≤ n →
                                                      YesMetaZFC.SetTheory.Structure.PairMember (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) (prefixAt n) (ground U) G →
                                                        K.mem A U → support n A → M.mem (value n) (ground A)) →
                                                  (∀ (D : M.Domain),
                                                      (∀ (q : M.Domain), M.mem q P → ∃ r, YesMetaZFC.Model.Forcing.Internal.Below_d M P R P r q ∧ M.mem r D) →
                                                        ∃ n, first ≤ n ∧ (∃ p₀, j n p₀ = P) ∧ (∃ d₀, j n d₀ = D) ∧ ∃ p C, M.mem p P ∧ M.mem p D ∧ YesMetaZFC.SetTheory.KPair_d M p (prefixAt n) C) →
                                                    YesMetaZFC.Model.Forcing.Internal.Generic_d M P R P fun p => M.mem p P ∧ ∃ c C, YesMetaZFC.SetTheory.KPair_d M p c C ∧ path c ∧ ∀ (t : M.Domain), path t → M.mem t C := by
  intro M K Z ω X F T B G P R path hw space pair branch order members below
  intro prefixAt value pathRead nodes step first L ZL j elementary increasing
  intro images ground full support trace measureIn hit stemHit
  exact @YesMetaZFC.SetTheory.LargeCardinal.prikry_branch_generic_of_supported_stems_l M K Z ω X F T B G P R path hw space pair branch order members below
    prefixAt value pathRead nodes step first L ZL j elementary increasing
    images.1 images.2 ground full support trace measureIn hit stemHit
