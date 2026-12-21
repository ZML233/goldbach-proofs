import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemTable
import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.PredicateHullReductInDef

theorem Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω A α c C R ρ p T m : M.Domain},
  M.IsOmega ω →
    M.IsOrdinal α →
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C →
        YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c C A R →
          YesMetaZFC.SetTheory.InnerModel.Ra_p1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω c C ρ p →
            M.MemberSubset T C →
              M.MemberSubset ρ T →
                M.mem ρ T →
                  M.mem p T →
                    M.mem m T →
                      M.mem m A →
                        have k := YesMetaZFC.SetTheory.ZF.modelsKP Z;
                        have I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k;
                        ∃ γ L H B D F j b u d S β V Q e P,
                          (M.IsOrdinal γ ∧ YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ C L ∧ YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d k ω A C L T H) ∧
                            (M.IsOrdinal b ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d D b B ∧ M.MemberSubset b α) ∧
                              (YesMetaZFC.SetTheory.Mc_iso_d H B F ∧
                                  YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I B D C A j ∧
                                    YesMetaZFC.SetTheory.Structure.IsSetBijectionFromTo I j B H ∧
                                      (∀ (x y : M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y x j ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y F) ∧
                                        ∀ (y : M.Domain), M.mem y D ↔ ∃ x, M.mem x A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y F) ∧
                                (YesMetaZFC.SetTheory.Internal.Spred_d I d B D S ∧
                                    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ρ ρ j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u p j ∧ ∃ y, M.mem y D ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y m j) ∧
                                  (YesMetaZFC.SetTheory.InnerModel.Ra_r1_d k ω A α c C ρ p β V Q e P ∧
                                      YesMetaZFC.SetTheory.InnerModel.Ra_r1_d k ω D b d B ρ u β V Q e P ∧
                                        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d V V j ∧
                                          (∀ (x : M.Domain), M.mem x V → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j) ∧ ∃ U, YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A V U ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d D V U) ∧
                                    (¬M.mem Q C ∧ ¬M.mem Q B) ∧
                                      (∃ E a W,
                                          (∀ (Y : M.Domain),
                                              M.mem Y E ↔
                                                (∀ (value : M.Domain), M.mem value Y → M.mem value C) ∧
                                                  ((∀ (x : M.Domain), ¬M.mem x Y) ∨
                                                    ∃ c R a i u s,
                                                      YesMetaZFC.SetTheory.Internal.Spred_d I c C A R ∧
                                                        (∃ n F r, YesMetaZFC.SetTheory.Internal.Sformula_d I ω a n F r) ∧
                                                          M.mem i ω ∧ M.mem u C ∧ ∀ (x : M.Domain), M.mem x C → (M.mem x Y ↔ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c C u a i s x))) ∧
                                            M.mem Q E ∧ M.IsOrdinal a ∧ M.SuccessorOf a α ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a W ∧ M.mem Q W) ∧
                                        ∃ E a W,
                                          (∀ (Y : M.Domain),
                                              M.mem Y E ↔
                                                (∀ (value : M.Domain), M.mem value Y → M.mem value B) ∧
                                                  ((∀ (x : M.Domain), ¬M.mem x Y) ∨
                                                    ∃ c R a i u s,
                                                      YesMetaZFC.SetTheory.Internal.Spred_d I c B D R ∧
                                                        (∃ n F r, YesMetaZFC.SetTheory.Internal.Sformula_d I ω a n F r) ∧
                                                          M.mem i ω ∧ M.mem u B ∧ ∀ (x : M.Domain), M.mem x B → (M.mem x Y ↔ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c B u a i s x))) ∧
                                            M.mem Q E ∧ M.IsOrdinal a ∧ M.SuccessorOf a b ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d D a W ∧ M.mem Q W := by
  exact @YesMetaZFC.SetTheory.InnerModel.Ra_p1_d.skolem_hull_shared_reduct_in_def_l
