import YesMetaZFC.SetTheory.Ideal.CardinalSquareTransfer
import YesMetaZFC.SetTheory.Ideal.ClubLimits
import Conjectures.YesMetaSetTheory.SquareThreadAbsoluteness.Proof

theorem Conjectures.YesMetaSetTheory.SquareThreadAbsoluteness :
    ∀ {M : YesMetaZFC.SetTheory.Structure} {N : YesMetaZFC.SetTheory.Structure} (K : M.Models YesMetaZFC.SetTheory.KP) (L : N.Models YesMetaZFC.SetTheory.KP) (e : M.Domain → N.Domain), Function.Injective e → (∀ (a : M.Domain) (y : N.Domain), N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) → ∀ {ν F D : M.Domain}, YesMetaZFC.SetTheory.Structure.IsSetRelation (YesMetaZFC.SetTheory.InnerModel.kp_pair_l K) F → (YesMetaZFC.SetTheory.Ideal.Oc_square_thread_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l L) (e ν) (e F) (e D) ↔ YesMetaZFC.SetTheory.Ideal.Oc_square_thread_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l K) ν F D) :=
  @YesMetaZFC.SetTheory.Ideal.oc_square_thread_image_iff_l
