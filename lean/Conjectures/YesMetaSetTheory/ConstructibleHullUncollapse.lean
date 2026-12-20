import YesMetaZFC.SetTheory.InnerModel.GCH.Model
import YesMetaZFC.SetTheory.InnerModel.Jensen.Definable
import YesMetaZFC.SetTheory.Collapse.OrdinalParameter
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import Conjectures.YesMetaSetTheory.ConstructibleHullUncollapse.Proof

theorem Conjectures.YesMetaSetTheory.ConstructibleHullUncollapse :
    ∀ {M : YesMetaZFC.SetTheory.Structure} {C X : M.Domain}
  (ZC : M.Models YesMetaZFC.SetTheory.ZFC) {ω κ : M.Domain},
  M.IsOmega ω →
    @YesMetaZFC.SetTheory.Structure.IsCardinal M YesMetaZFC.SetTheory.kpair_convention_l
        (@YesMetaZFC.SetTheory.InnerModel.kp_pair_l M
          (@YesMetaZFC.SetTheory.ZF.modelsKP M (@YesMetaZFC.SetTheory.ZFC.models_zf_l M ZC)))
        κ →
      M.mem ω κ →
        @YesMetaZFC.SetTheory.InnerModel.Jh_value_d M κ C →
          (∀ (x : M.Domain), M.IsOrdinal x → Iff (M.mem x C) (M.mem x κ)) →
            ∀ (hX : Nonempty (@Subtype M.Domain fun x => M.mem x X))
              (hC : Nonempty (@Subtype M.Domain fun x => M.mem x C)) (sub : M.MemberSubset X C),
              (@YesMetaZFC.SetTheory.Pe_d (@YesMetaZFC.SetTheory.InnerModel.rt_model_l M X hX)
                  (@YesMetaZFC.SetTheory.InnerModel.rt_model_l M C hC) fun x =>
                  @Subtype.mk M.Domain (fun x => M.mem x C) (@Subtype.val M.Domain (fun x => M.mem x X) x)
                    (sub (@Subtype.val M.Domain (fun x => M.mem x X) x)
                      (@Subtype.property M.Domain (fun x => M.mem x X) x))) →
                @YesMetaZFC.SetTheory.Structure.CardinalLessOrEqual M YesMetaZFC.SetTheory.kpair_convention_l
                    (@YesMetaZFC.SetTheory.InnerModel.kp_pair_l M
                      (@YesMetaZFC.SetTheory.ZF.modelsKP M (@YesMetaZFC.SetTheory.ZFC.models_zf_l M ZC)))
                    κ X →
                  @Exists M.Domain fun F =>
                    And (@YesMetaZFC.SetTheory.Mc_iso_d M X C F)
                      (@Exists
                        ((@YesMetaZFC.SetTheory.InnerModel.rt_model_l M C hC).Domain →
                          (@YesMetaZFC.SetTheory.InnerModel.rt_model_l M C hC).Domain)
                        fun j =>
                        And
                          (@YesMetaZFC.SetTheory.Pe_d (@YesMetaZFC.SetTheory.InnerModel.rt_model_l M C hC)
                            (@YesMetaZFC.SetTheory.InnerModel.rt_model_l M C hC) j)
                          (∀ (x : (@YesMetaZFC.SetTheory.InnerModel.rt_model_l M C hC).Domain),
                            @YesMetaZFC.SetTheory.InnerModel.Rd_entry_d M
                              (@Subtype.val M.Domain (fun x => M.mem x C) (j x))
                              (@Subtype.val M.Domain (fun x => M.mem x C) x) F)) :=
  @YesMetaZFC.SetTheory.InnerModel.sharp_hull_uncollapse_l
