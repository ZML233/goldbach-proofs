import Conjectures.YesMetaSetTheory.NeemanBoundedCaptureComposition.BoundedCaptureCombine
import Conjectures.YesMetaSetTheory.NeemanBoundedCaptureCollapse.BoundedCaptureCollapse

theorem Conjectures.YesMetaSetTheory.NeemanBoundedCaptureCollapse :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω c d X R Y S j B f T A O z F P W D : M.Domain} {H : M.Domain → Prop},
  M.IsOmega ω →
    M.TransitiveSet X →
      M.TransitiveSet Y →
        YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R →
          YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S →
            YesMetaZFC.SetTheory.Internal.Smap_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω c d X Y j →
              YesMetaZFC.SetTheory.Mc_iso_d B X f →
                (∀ (x y : M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y x f) →
                  M.TransitiveSet T →
                    M.MemberSubset T B →
                      M.MemberSubset P T →
                        YesMetaZFC.SetTheory.Structure.IsSetFunctionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) F A P →
                          M.mem W B →
                            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d D D j →
                              (∀ (x : M.Domain), M.mem x D → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j) →
                                YesMetaZFC.SetTheory.LargeCardinal.It_capture_monotone_d A O z F W →
                                  (∀ (p : M.Domain), H p → ∀ (x y : M.Domain), YesMetaZFC.SetTheory.LargeCardinal.It_capture_graph_at_d F W x y p → M.mem x D) →
                                    (∀ (p : M.Domain), H p → ∀ (x y v : M.Domain), YesMetaZFC.SetTheory.LargeCardinal.It_capture_graph_at_d F W x y p → YesMetaZFC.SetTheory.LargeCardinal.It_capture_graph_at_d F W x v p → y = v) →
                                      ∃ U,
                                        M.mem U X ∧
                                          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d W U f ∧
                                            YesMetaZFC.SetTheory.LargeCardinal.It_capture_monotone_d A O z F U ∧
                                              ∀ (p : M.Domain),
                                                H p →
                                                  ∀ (x y' : M.Domain),
                                                    YesMetaZFC.SetTheory.LargeCardinal.It_capture_graph_at_d F W x y' p ↔
                                                      ∃ y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y' y f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_capture_graph_at_d F U x y p := by
  exact @YesMetaZFC.SetTheory.LargeCardinal.it_capture_collapse_l
