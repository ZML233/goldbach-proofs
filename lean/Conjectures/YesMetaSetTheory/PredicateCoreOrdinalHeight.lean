import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth
import YesMetaZFC.Model.SetTheory.Relations.BoundedInterpretation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInitialAgreement
import Conjectures.YesMetaSetTheory.PredicateCoreOrdinalHeight.Proof

theorem Conjectures.YesMetaSetTheory.PredicateCoreOrdinalHeight :
    ∀ {M : YesMetaZFC.SetTheory.Structure}
  (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω A α c C R ρ p H B D j b : M.Domain},
  M.IsOmega ω →
    M.IsOrdinal α →
      @YesMetaZFC.SetTheory.InnerModel.Ja_value_d M A α C →
        @YesMetaZFC.SetTheory.Internal.Spred_d M YesMetaZFC.SetTheory.kpair_convention_l
            (@YesMetaZFC.SetTheory.InnerModel.kp_pair_l M (@YesMetaZFC.SetTheory.ZF.modelsKP M Z)) c C A R →
          @YesMetaZFC.SetTheory.InnerModel.Ra_p1_d M (@YesMetaZFC.SetTheory.ZF.modelsKP M Z) ω c C ρ p →
            @YesMetaZFC.SetTheory.InnerModel.Ra_c1_d M (@YesMetaZFC.SetTheory.ZF.modelsKP M Z) ω A α C ρ p H B D j b →
              Not (M.mem ρ C) →
                And (@Eq M.Domain b α)
                  (And (@Eq M.Domain B C)
                    (And (@Eq M.Domain D A)
                      (And (@Eq M.Domain H C)
                        (∀ (x : M.Domain), M.mem x C → @YesMetaZFC.SetTheory.InnerModel.Rd_entry_d M x x j)))) :=
  @YesMetaZFC.SetTheory.InnerModel.Ra_c1_d.sound_at_ordinal_height_l
