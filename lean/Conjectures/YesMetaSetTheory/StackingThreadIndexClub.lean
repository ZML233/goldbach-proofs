import YesMetaZFC.SetTheory.Ideal.ClubLimits
import Conjectures.YesMetaSetTheory.StackingThreadIndexClub.IndexClub

theorem Conjectures.YesMetaSetTheory.StackingThreadIndexClub :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {𝒞 : YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention} (I : 𝒞.Interpretation M)
      (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω κ ν S S₀ S₁ F D : M.Domain}
      (hw : M.IsOmega ω) (wκ : M.mem ω κ) (cf : M.IsCofinality I κ ν)
      (index : YesMetaZFC.SetTheory.Ideal.Oc_club_d ν S) (thread : YesMetaZFC.SetTheory.Ideal.Oc_club_d ν D)
      (graph : M.IsSetFunction I F)
      (traces : ∀ β, M.mem β ν → M.mem β S → YesMetaZFC.SetTheory.Ideal.Oc_acc_d D β →
        ∃ C, M.PairMember I β C F ∧ ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x β)
      (side : ∀ β C, M.mem β S → M.PairMember I β C F →
        (M.mem β S₀ ∧ M.MemberSubset C S₀) ∨ (M.mem β S₁ ∧ M.MemberSubset C S₁))
      (disjoint : ∀ β, M.mem β S₀ → ¬ M.mem β S₁),
      ∃ B, YesMetaZFC.SetTheory.Ideal.Oc_club_d ν B ∧
        (∀ β, M.mem β B ↔ M.mem β ν ∧ YesMetaZFC.SetTheory.Ideal.Oc_acc_d S β ∧ YesMetaZFC.SetTheory.Ideal.Oc_acc_d D β) ∧
        (M.MemberSubset B S₀ ∨ M.MemberSubset B S₁) ∧
        (∀ β, M.mem β B → ∃ C, M.PairMember I β C F ∧
          ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x β) ∧
        ∀ α β A C, M.mem α B → M.mem β B → M.mem α β →
          M.PairMember I α A F → M.PairMember I β C F →
            M.mem α C ∧ ∀ x, M.mem x A ↔ M.mem x C ∧ M.mem x α := by
  exact @YesMetaZFC.SetTheory.Ideal.stacking_thread_index_club_l
