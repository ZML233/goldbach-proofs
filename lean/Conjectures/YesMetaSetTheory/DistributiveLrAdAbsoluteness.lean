import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffQuerySound
import YesMetaZFC.Model.Forcing.Distributive.NoNewCountable
import Conjectures.YesMetaSetTheory.DistributiveLrAdAbsoluteness.SeedDefTransport
import Conjectures.YesMetaSetTheory.DistributiveLrAdAbsoluteness.DistributiveRealModel

theorem Conjectures.YesMetaSetTheory.DistributiveLrAdAbsoluteness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {P R z : M.Domain} {G : M.Domain → Prop}
    (O : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R z) (Z : M.Models YesMetaZFC.SetTheory.ZF) (generic : YesMetaZFC.Model.Forcing.Internal.Generic_d M P R z G)
    {ω B S p : M.Domain}
    (seed : YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S) (dist : YesMetaZFC.Model.Forcing.Internal.Distributive_d (M := M) P R z ω) (hp : G p),
    M.SatisfiesSentence YesMetaZFC.SetTheory.Axioms.lr_ad ↔ (YesMetaZFC.Model.Forcing.Internal.extension_l M Z P R z G).SatisfiesSentence YesMetaZFC.SetTheory.Axioms.lr_ad := by
  intro M P R z G O Z generic ω B S p seed dist hp
  exact YesMetaZFC.SetTheory.InnerModel.Relative.distributive_lr_ad_absolute_l O Z generic seed dist hp
