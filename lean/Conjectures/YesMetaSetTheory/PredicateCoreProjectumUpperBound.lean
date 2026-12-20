import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreTruth
import Conjectures.YesMetaSetTheory.PredicateCoreOrdinalHeight
import Conjectures.YesMetaSetTheory.PredicateCoreProjectumUpperBound.Proof

theorem Conjectures.YesMetaSetTheory.PredicateCoreProjectumUpperBound :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω A α c C R ρ p H B D j b : M.Domain},
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  ∀ (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (hC : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C)
    (hs : YesMetaZFC.SetTheory.Internal.Spred_d I c C A R)
    (hp : YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k ω c C ρ p)
    (h : YesMetaZFC.SetTheory.InnerModel.Ra_c1_d k ω A α C ρ p H B D j b),
    ∃ d S σ, YesMetaZFC.SetTheory.Internal.Spred_d I d B D S ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d k ω d B σ ∧ M.MemberSubset σ ρ :=
  @YesMetaZFC.SetTheory.InnerModel.Ra_c1_d.projectum_upper_bound_l
