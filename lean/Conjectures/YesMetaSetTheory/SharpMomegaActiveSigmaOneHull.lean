import YesMetaZFC.Model.SetTheory.Internal.SigmaOneProgram
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderRecursion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import Conjectures.YesMetaSetTheory.SharpMomegaActiveSigmaOneHull.ActiveHull

theorem Conjectures.YesMetaSetTheory.SharpMomegaActiveSigmaOneHull :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC) {ω E α X κ L F : M.Domain},
  M.IsOmega ω →
    M.IsOrdinal α →
      (∃ x, M.mem x X) →
        YesMetaZFC.SetTheory.InnerModel.Ja_value_d E α X →
          YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F →
            have I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC));
            ∃ zero one A c R H B D f j,
              (∀ (x : M.Domain), ¬M.mem x zero) ∧
                M.SuccessorOf one zero ∧
                  (∀ (p : M.Domain),
                      M.mem p A ↔
                        M.mem p X ∧
                          ((∃ x, M.mem x X ∧ M.mem x E ∧ YesMetaZFC.SetTheory.KPair_d M p zero x) ∨
                            ∃ a T q U, M.mem a X ∧ M.mem T X ∧ YesMetaZFC.SetTheory.KPair_d M p one q ∧ YesMetaZFC.SetTheory.KPair_d M q a T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F ∧ M.mem T U)) ∧
                    YesMetaZFC.SetTheory.Internal.Spred_d I c X A R ∧
                      (∃ β W C T S U G,
                          M.IsOrdinal β ∧
                            YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d E β X W ∧
                              (∀ (a : M.Domain), M.mem a C ↔ ∃ n P r, YesMetaZFC.SetTheory.Internal.Ss1_formula_d I ω a n P r) ∧
                                YesMetaZFC.SetTheory.Structure.IsCartesianProduct I T C ω ∧
                                  YesMetaZFC.SetTheory.Fseq_space_d I ω X S ∧
                                    YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo I G U X ∧
                                      (∀ (p x : M.Domain),
                                          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p x G ↔
                                            M.mem x X ∧
                                              ∃ t,
                                                M.mem t T ∧
                                                  ∃ s,
                                                    M.mem s S ∧
                                                      ∃ a i,
                                                        YesMetaZFC.SetTheory.KPair_d M p t s ∧
                                                          YesMetaZFC.SetTheory.KPair_d M t a i ∧
                                                            YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c X zero a i s x ∧
                                                              ∀ (y : M.Domain), M.mem y X → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y x W → ¬YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c X zero a i s y) ∧
                                        YesMetaZFC.SetTheory.Fc_hull_d I ω X T G ω H ∧ YesMetaZFC.SetTheory.Internal.Ssk_closed_d I ω c X zero C H) ∧
                        YesMetaZFC.SetTheory.InnerModel.Rd_closed_d H ∧
                          M.TransitiveSet B ∧
                            YesMetaZFC.SetTheory.Structure.CardinalLessOrEqual I B ω ∧
                              YesMetaZFC.SetTheory.Mc_iso_d H B f ∧
                                YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I B D X A j ∧
                                  YesMetaZFC.SetTheory.Structure.IsSetBijectionFromTo I j B H ∧
                                    (∀ (x y : M.Domain), YesMetaZFC.SetTheory.Structure.PairMember I y x j ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f) ∧
                                      (∀ (y : M.Domain), M.mem y D ↔ ∃ x, M.mem x A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f) ∧
                                        (∀ (n : M.Domain), M.mem n ω → YesMetaZFC.SetTheory.Structure.PairMember I n n j) ∧
                                          (∀ (x : M.Domain), M.mem x H → ∃ p y, M.mem p H ∧ YesMetaZFC.SetTheory.KPair_d M p zero x ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p y f ∧ (M.mem y D ↔ M.mem x E)) ∧
                                            ∀ (n a T U : M.Domain),
                                              M.mem n ω →
                                                YesMetaZFC.SetTheory.InnerModel.Fn0_d n L a →
                                                  M.mem a H →
                                                    M.mem T H →
                                                      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F →
                                                        ∃ p q y,
                                                          M.mem p H ∧ M.mem q H ∧ YesMetaZFC.SetTheory.KPair_d M p one q ∧ YesMetaZFC.SetTheory.KPair_d M q a T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p y f ∧ (M.mem y D ↔ M.mem T U) := by
  exact @YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_active_hull_l
