import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryMeasure
import Conjectures.YesMetaSetTheory.NeemanPrikryStrategyDenseStem.PrikryStrategyCondition
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakBranchPredicateAtoms
import Conjectures.YesMetaSetTheory.NeemanPrikryRankedControlHitsDenseStem.PrikryRankedGame

theorem Conjectures.YesMetaSetTheory.NeemanPrikryRankedControlHitsDenseStem :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {K : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω X F J L G σ R e α H P D : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let Append := fun (t h a : M.Domain) =>
    ∃ n m : M.Domain, M.IsFiniteSequenceLastDecomposition I ω t n m h a
  M.IsOmega ω →
    YesMetaZFC.SetTheory.Descriptive.Cg_control_d I Bool.false ω e X F L G J σ R →
      YesMetaZFC.SetTheory.Descriptive.Cg_rank_d ω X R α H →
        WellFounded M.mem →
          ∀ (start : Nat) (prefixAt value : Nat → M.Domain) (supports : Nat → YesMetaZFC.SetTheory.Structure),
            (∀ (n : Nat), (supports n).Models YesMetaZFC.SetTheory.ZF) →
              ∀ (j : (n : Nat) → (supports n).Domain → M.Domain),
                (∀ (n : Nat), YesMetaZFC.SetTheory.Pe_d (j n)) →
                  (∀ (n : Nat) (a : (supports n).Domain), ∃ b, j (n + 1) b = j n a) →
                    (∀ (n : Nat), start ≤ n → ∃ a, j n a = ω) →
                      (∀ (n : Nat), start ≤ n → ∃ a, j n a = F) →
                        (∀ (n : Nat), start ≤ n → ∃ a, j n a = σ) →
                          (∀ (n : Nat), start ≤ n → ∃ b, j (n + 1) b = value n) →
                            ∀ (ground : K.Domain → M.Domain),
                              (∀ (a : K.Domain) (y : M.Domain), M.mem y (ground a) ↔ ∃ t, K.mem t a ∧ ground t = y) →
                                ∀ (support : Nat → K.Domain → Prop),
                                  (∀ (n : Nat) (a : K.Domain), (∃ b, j n b = ground a) ↔ support n a) →
                                    ∀ (measure : Nat → K.Domain) (successors : Nat → M.Domain),
                                      (∀ (n : Nat), start ≤ n → ∃ a, j n a = ground (measure n)) →
                                        (∀ (n : Nat), start ≤ n → YesMetaZFC.SetTheory.LargeCardinal.PrikryMeasureComplete_d (successors n) (ground (measure n))) →
                                          (∀ (n : Nat), start ≤ n → M.MemberSubset (ground (measure n)) X) →
                                            (∀ (n : Nat) (A : K.Domain), start ≤ n → K.mem A (measure n) → support n A → M.mem (value n) (ground A)) →
                                              ∀ (tracks : Nat → M.Domain → Prop),
                                                tracks start e →
                                                  (∃ a, j start a = e) →
                                                    (∀ (n : Nat) (h i m : M.Domain), tracks n h → YesMetaZFC.SetTheory.InnerModel.Fn0_d i X h → M.SuccessorOf m i → M.mem i J ∧ ¬M.mem m J) →
                                                      (∀ (n : Nat) (h A t : M.Domain),
                                                          tracks n h →
                                                            (¬∃ p C, M.mem p P ∧ M.mem p D ∧ YesMetaZFC.SetTheory.KPair_d M p (prefixAt n) C) →
                                                              M.mem A (ground (measure n)) → Append t h A → M.mem t L) →
                                                        (∀ (n : Nat) (h A x : M.Domain),
                                                            tracks n h →
                                                              (¬∃ p C, M.mem p P ∧ M.mem p D ∧ YesMetaZFC.SetTheory.KPair_d M p (prefixAt n) C) →
                                                                M.mem A (ground (measure n)) →
                                                                  (∃ t,
                                                                      M.mem t F ∧
                                                                        Append t h A ∧
                                                                          YesMetaZFC.Model.Forcing.Internal.Entry_d M t x σ) →
                                                                    M.mem x (successors n) ∧ M.mem x A) →
                                                          (∀ (n : Nat) (h A t u : M.Domain),
                                                              tracks n h →
                                                                M.mem A (ground (measure n)) →
                                                                  Append t h A →
                                                                    Append u t (value n) → tracks (n + 1) u) →
                                                            ∃ n, start ≤ n ∧ ∃ p C, M.mem p P ∧ M.mem p D ∧ YesMetaZFC.SetTheory.KPair_d M p (prefixAt n) C := by
  exact @YesMetaZFC.SetTheory.LargeCardinal.prikry_ranked_strategy_dense_stem_l
