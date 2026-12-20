import YesMetaZFC.SetTheory.Ideal.ClubLimits
import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate
import Conjectures.YesMetaSetTheory.StackingCanonicalThreadLimit.CanonicalThreadLimit

theorem Conjectures.YesMetaSetTheory.StackingCanonicalThreadLimit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω κ ν S S₀ S₁ F D : M.Domain}
    (hw : M.IsOmega ω) (small : M.mem ω κ)
    (cf : M.IsCofinality (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) κ ν)
    (dc : YesMetaZFC.SetTheory.Dc_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω)
    (index : YesMetaZFC.SetTheory.Ideal.Oc_club_d ν S) (thread : YesMetaZFC.SetTheory.Ideal.Oc_club_d ν D)
    (graph : M.IsSetFunction (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) F)
    (traces : ∀ β, M.mem β ν → M.mem β S → YesMetaZFC.SetTheory.Ideal.Oc_acc_d D β →
      ∃ C, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β C F ∧ ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x β)
    (sides : ∀ β C, M.mem β S → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β C F →
      (M.mem β S₀ ∧ M.MemberSubset C S₀) ∨ (M.mem β S₁ ∧ M.MemberSubset C S₁))
    (disjoint : ∀ β, M.mem β S₀ → ¬ M.mem β S₁)
    (build : ∀ B L, YesMetaZFC.SetTheory.Ideal.Oc_club_d ν B → (M.MemberSubset B S₀ ∨ M.MemberSubset B S₁) →
      (∀ β, M.mem β B → ∃ C, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β C F ∧ ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x β) →
      (∀ α β A C, M.mem α B → M.mem β B → M.mem α β → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α A F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β C F →
        M.mem α C ∧ ∀ x, M.mem x A ↔ M.mem x C ∧ M.mem x α) →
      YesMetaZFC.SetTheory.Internal.Di_order_d B L →
      (∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j)) →
      ∃ A p T R, YesMetaZFC.SetTheory.Internal.Di_system_d B L A p T R ∧ (∃ x, M.mem x A) ∧
        ∀ i, M.mem i B → ∃ X E Y G, (∀ x, M.mem x X ↔ M.mem x A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i p) ∧
          YesMetaZFC.SetTheory.Wc_iso_d X E Y G ∧
          ∀ x y, M.mem x X → M.mem y X → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R ∧ x ≠ y)),
    ∃ B L A p T R Y U c P H,
      YesMetaZFC.SetTheory.Ideal.Oc_club_d ν B ∧ (M.MemberSubset B S₀ ∨ M.MemberSubset B S₁) ∧
      (∀ β, M.mem β B ↔ M.mem β ν ∧ YesMetaZFC.SetTheory.Ideal.Oc_acc_d S β ∧ YesMetaZFC.SetTheory.Ideal.Oc_acc_d D β) ∧
      YesMetaZFC.SetTheory.Internal.Di_system_d B L A p T R ∧ M.TransitiveSet Y ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A p T R H Y P ∧ YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c Y U P ∧
      (∀ x y u v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y T → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y v H → u = v) ∧
      ∀ i x y u v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y i p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y v H →
        (M.mem u v ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R ∧ x ≠ y) ∧ (M.mem u U ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x R) := by
  exact @YesMetaZFC.SetTheory.Ideal.stacking_canonical_thread_limit_l
