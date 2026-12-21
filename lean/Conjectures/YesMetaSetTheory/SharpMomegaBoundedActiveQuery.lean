import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import Conjectures.YesMetaSetTheory.SharpMomegaBoundedActiveQuery.ActivePredicate

theorem Conjectures.YesMetaSetTheory.SharpMomegaBoundedActiveQuery :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω E B P Q α β X Y j κ k L S F zero one A c R n a U : M.Domain},
  M.IsOmega ω →
    M.IsOrdinal α →
      M.IsOrdinal β →
        YesMetaZFC.SetTheory.InnerModel.Ja_value_d E α X →
          YesMetaZFC.SetTheory.InnerModel.Ja_value_d B β Y →
            YesMetaZFC.SetTheory.Internal.Spred_emb_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω X P Y Q j →
              YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) X j κ k →
                M.MemberSubset L k →
                  M.MemberSubset L X →
                    YesMetaZFC.SetTheory.LargeCardinal.Es_family_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) j κ L S F →
                      YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F →
                        (∀ (p : M.Domain),
                            M.mem p A ↔
                              M.mem p X ∧
                                ((∃ x, M.mem x X ∧ M.mem x E ∧ YesMetaZFC.SetTheory.KPair_d M p zero x) ∨
                                  ∃ a T q U, M.mem a X ∧ M.mem T X ∧ YesMetaZFC.SetTheory.KPair_d M p one q ∧ YesMetaZFC.SetTheory.KPair_d M q a T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F ∧ M.mem T U)) →
                          YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X A R →
                            M.mem one X →
                              zero ≠ one →
                                M.mem n ω →
                                  YesMetaZFC.SetTheory.InnerModel.Fn0_d n L a →
                                    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F →
                                      ∀ {r : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Delta0UnarySchema r) (ρ η : YesMetaZFC.SetTheory.Env M r),
                                        (∀ (i : Fin r), YesMetaZFC.SetTheory.Structure.PairMember (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) (ρ.bound i) (η.bound i) j) →
                                          ∃ T p q,
                                            M.mem T X ∧
                                              M.mem p X ∧
                                                YesMetaZFC.SetTheory.KPair_d M p one q ∧
                                                  YesMetaZFC.SetTheory.KPair_d M q a T ∧
                                                    (∀ (s : M.Domain), M.mem s T ↔ YesMetaZFC.SetTheory.InnerModel.Fn0_d n κ s ∧ φ.denote ρ s) ∧
                                                      (YesMetaZFC.SetTheory.Structure.PairMember (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) p p R ↔ φ.denote η a) := by
  exact @YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_active_delta_l
