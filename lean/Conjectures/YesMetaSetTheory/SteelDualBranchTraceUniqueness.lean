import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import Conjectures.YesMetaSetTheory.SteelDualBranchTraceUniqueness.DualBranchTrace

theorem Conjectures.YesMetaSetTheory.SteelDualBranchTraceUniqueness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω α T Q G B C d N W P e U S H s t r q c X R a b a' b' A D δ K z₀ κ₀ : M.Domain},
  M.IsOmega ω →
    YesMetaZFC.SetTheory.LargeCardinal.It_diagram_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω α T Q G →
      YesMetaZFC.SetTheory.LargeCardinal.It_branch_d α T B →
        YesMetaZFC.SetTheory.LargeCardinal.It_branch_d α T C →
          YesMetaZFC.SetTheory.LargeCardinal.It_cone_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω B Q G d N W P →
            YesMetaZFC.SetTheory.LargeCardinal.It_cone_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω C Q G e U S H →
              YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d N W →
                YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) e U S →
                  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s r P →
                    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t q H →
                      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t c Q →
                        YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R →
                          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a A r →
                            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b D r →
                              YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a' A q →
                                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b' D q →
                                  (∀ (x : M.Domain), M.mem x κ₀ → (M.mem x a' ↔ M.mem x b')) →
                                    (∀ (x : M.Domain), M.mem x κ₀ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x q) →
                                      (∀ (x : M.Domain), ¬M.mem x z₀) →
                                        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z₀ κ₀ K →
                                          YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) K ω δ →
                                            (∀ (x : M.Domain), M.mem x δ → ∃ n κ, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n κ K ∧ M.mem x κ) →
                                              (∀ (n m κ κ' : M.Domain),
                                                  M.mem n ω →
                                                    M.SuccessorOf m n →
                                                      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n κ K →
                                                        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m κ' K →
                                                          ∃ L μ L',
                                                            (∃ i j c d X R Y S f p q F Γ,
                                                                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t i T ∧
                                                                  YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f ∧
                                                                    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q ∧
                                                                      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j d Q ∧
                                                                        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p H ∧
                                                                          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j q H ∧
                                                                            YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R ∧
                                                                              M.TransitiveSet X ∧
                                                                                YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S ∧
                                                                                  YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ L F c d f ∧
                                                                                    YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) X f κ Γ ∧
                                                                                      M.MemberSubset κ L ∧ M.MemberSubset L Γ ∧ ∀ (x : M.Domain), M.mem x L → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x q) ∧
                                                              (∃ i j c d X R Y S f p q F Γ,
                                                                  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s i T ∧
                                                                    YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f ∧
                                                                      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q ∧
                                                                        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j d Q ∧
                                                                          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p P ∧
                                                                            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j q P ∧
                                                                              YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R ∧
                                                                                M.TransitiveSet X ∧
                                                                                  YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S ∧
                                                                                    YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω μ L' F c d f ∧
                                                                                      YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) X f μ Γ ∧
                                                                                        M.MemberSubset μ L' ∧ M.MemberSubset L' Γ ∧ ∀ (x : M.Domain), M.mem x L' → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x q) ∧
                                                                M.MemberSubset μ L ∧ M.MemberSubset κ' L') →
                                                M.MemberSubset A δ → M.MemberSubset D δ → A = D := by
  exact @YesMetaZFC.SetTheory.InnerModel.NatWoodin.steel_dual_branch_trace_unique_l
