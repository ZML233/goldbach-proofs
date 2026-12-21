import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderClassLimit

theorem Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω c₀ α T Q G E C : M.Domain}
  (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ α T Q G E)
  (linear : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d α T α)
  (criticals : M.IsOrdinalValuedSequence (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) C α)
  (stages : ∀ i a c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q →
    ∃ X R, YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R ∧ M.TransitiveSet X ∧ M.mem a X)
  (predicate_maps : ∀ i j f a b, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j b C →
    ∃ c d X R Y S K K' L L' F F' A B,
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j d Q ∧ YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R ∧ YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω a K X R ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω b K' Y S ∧
      YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω a L X F ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω b L' Y F' ∧
      M.IsOrdinal L ∧ M.IsOrdinal L' ∧ M.mem a L ∧ M.mem b L' ∧
      (∀ p, M.mem p A ↔ M.mem p X ∧
        ∃ s b u, YesMetaZFC.SetTheory.KPair_d M p s b ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s u F ∧ M.mem b u) ∧ (∀ p, M.mem p B ↔ M.mem p Y ∧
        ∃ s b u, YesMetaZFC.SetTheory.KPair_d M p s b ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s u F' ∧ M.mem b u) ∧
      (∀ p, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p a L F) ∧
      (∀ p, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j p E → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p b L' F') ∧
      YesMetaZFC.SetTheory.Internal.Spred_emb_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω X A Y B f)
  (top : ∀ i j a c d X R f, M.SuccessorOf j i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j d Q → YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f →
    ∃ K L F p, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E ∧ YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p a L F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω a K X R ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω a L X F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω a L X F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ea_atoms_d ω a L F ∧ YesMetaZFC.SetTheory.LargeCardinal.En_source_d ω a L X F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_positive_d ω a X F ∧
      M.IsOrdinal L ∧ M.mem a L ∧ YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω a L F c d f)
  (lim : M.IsLimitOrdinal α)
  (wf : YesMetaZFC.SetTheory.LargeCardinal.It_wf_branch_d Z ω α T Q G α),
    ∃ d N W P ν J Λ A e V F,
      YesMetaZFC.SetTheory.LargeCardinal.It_cone_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω α Q G d N W P ∧
        YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d N W ∧
          YesMetaZFC.SetTheory.Structure.IsCofinalOrdinalSequence (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) C α ν ∧
            YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω ν J N W ∧
              M.IsOrdinal Λ ∧
                M.mem ν Λ ∧
                  M.MemberSubset Λ N ∧
                    YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) e N A V ∧
                      (∀ (y : M.Domain),
                          M.mem y A ↔
                            M.mem y N ∧
                              ∃ i f x,
                                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ∧
                                  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f ∧
                                    ∃ p κ L F a B U,
                                      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E ∧
                                        YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F ∧ YesMetaZFC.SetTheory.KPair_d M x a B ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F ∧ M.mem B U) ∧
                        YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν Λ N F ∧
                          YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω ν Λ N F ∧
                            (∀ (p : M.Domain), M.mem p A ↔ M.mem p N ∧ ∃ a B U, YesMetaZFC.SetTheory.KPair_d M p a B ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F ∧ M.mem B U) ∧
                              (∀ (i f x y p κ L F₀ : M.Domain),
                                  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P →
                                    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F₀ → (M.mem x L ↔ M.mem y Λ)) ∧
                                (∀ (a : M.Domain), (∃ U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n Λ a) ∧
                                  ∀ (a U : M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F → ∀ (B : M.Domain), M.mem B U ↔ M.mem B N ∧ ∃ p, M.mem p A ∧ YesMetaZFC.SetTheory.KPair_d M p a B := by
  intro M Z ω c₀ α T Q G E C tree linear criticals stages predicateMaps top lim wf
  exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.well_founded_limit_long_family_l M Z ω c₀ α T Q G E C
    ⟨tree, linear, criticals, stages, predicateMaps, top⟩ lim wf
