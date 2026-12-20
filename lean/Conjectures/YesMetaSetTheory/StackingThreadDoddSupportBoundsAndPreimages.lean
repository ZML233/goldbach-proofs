import YesMetaZFC.SetTheory.Ideal.ClubLimits
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.JointFiber
import Conjectures.YesMetaSetTheory.StackingThreadDoddSupportBoundsAndPreimages.ThreadSupportBound
import Conjectures.YesMetaSetTheory.StackingThreadDoddSupportBoundsAndPreimages.ThreadDoddSupportBound
import Conjectures.YesMetaSetTheory.StackingThreadDoddSupportBoundsAndPreimages.ThreadDoddSupport

theorem Conjectures.YesMetaSetTheory.StackingThreadDoddSupportBoundsAndPreimages :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω κ ν B L J d F ξ : M.Domain}
    (hw : M.IsOmega ω) (cf : M.IsCofinality (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) κ ν)
    (small : M.mem ω κ) (club : YesMetaZFC.SetTheory.Ideal.Oc_club_d ν B) (after : M.mem ξ ν)
    (supports : ∀ a, M.mem a J → YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω L a) (seq : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω J F)
    (split : ∀ i a n x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n x a → M.mem x ν ∨ M.mem x d),
    ∃ j, M.mem j B ∧ M.mem ξ j ∧
      (∀ i a n x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n x a → M.mem x ν → M.mem x j) ∧
      ∀ i a n x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n x a → M.mem x j ∨ M.mem x d) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω τ X A c R Y B d S j L L' e e' : M.Domain}
    (hw : M.IsOmega ω)
    (sx : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X A R)
    (sy : YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y B S)
    (σ : YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d X)
    (nat : M.MemberSubset ω X)
    {J J' F : M.Domain}
    (low : M.MemberSubset τ L) (high : M.MemberSubset e L)
    (ee : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d e e' j) (fin : YesMetaZFC.SetTheory.Finite_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω e)
    (fixed : ∀ z, M.mem z τ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z z j)
    (indices : ∀ b, M.mem b J ↔ YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω L b)
    (indices' : ∀ a, M.mem a J' ↔ YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω L' a)
    (seq : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω J' F)
    (split : ∀ i a n y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n y a → M.mem y τ ∨ M.mem y e'),
    ∃ G, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω J G ∧
      ∀ i b a, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b G → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a F →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b a j ∧ ∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n L b ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n L' a ∧
          ∀ m x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m x b → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m y a →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j ∧ (M.mem y τ → x = y) ∧ (M.mem x e ↔ M.mem y e')) := by
  constructor
  · exact @YesMetaZFC.SetTheory.Ideal.stacking_thread_dodd_support_bound_l
  · exact @YesMetaZFC.SetTheory.Ideal.stacking_thread_dodd_support_sequence_l
