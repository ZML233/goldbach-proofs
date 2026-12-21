import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Ideal.Club
import Conjectures.YesMetaSetTheory.SharpDevlinFirstDerivativeClubPrefix.DevlinPrefixClub

theorem Conjectures.YesMetaSetTheory.SharpDevlinFirstDerivativeClubPrefix :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {𝒞 : YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention}
    (I : 𝒞.Interpretation M) (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {θ U F κ γ b i j U₀ U₁ α : M.Domain}
    (sequence : M.IsSequenceOfLength I F θ)
    (read : ∀ l W, M.PairMember I l W F → ∀ x,
      M.mem x W ↔ M.mem x U ∧
        ∀ k V, M.mem k l → M.PairMember I k V F →
          M.mem x V ∧ ∃ A : M.Domain,
            (∀ y, M.mem y A ↔ M.mem y V ∧ M.mem y x) ∧ M.CardinalLessOrEqual I x A)
    (ord : M.IsOrdinal κ)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ M.IsLimitCardinal I x ∧
      ∃ μ, M.mem γ μ ∧ M.IsCofinality I μ x)
    (zero : ∀ x, ¬ M.mem x i) (step : M.SuccessorOf j i)
    (iU₀ : M.PairMember I i U₀ F) (jU₁ : M.PairMember I j U₁ F) (hα : M.mem α U₁),
  ∃ A G μ f R : M.Domain,
    (∀ x, M.mem x A ↔ M.mem x α ∧ M.mem b x ∧ M.IsLimitCardinal I x ∧
      ∃ ν, M.mem γ ν ∧ M.IsCofinality I ν x) ∧
    M.IsSetBijectionFromTo I G α A ∧ M.IsCofinality I μ α ∧ M.mem γ μ ∧
    M.IsCofinalOrdinalSequence I f μ α ∧ M.IsContinuousOrdinalSequence I f μ ∧
    M.IsRangeOf I R f ∧ YesMetaZFC.SetTheory.Ideal.Oc_club_d α R ∧
    (∀ k x, M.PairMember I k x f → ¬ M.IsLimitOrdinal k → M.mem x A) ∧
    ∀ k x ν, M.PairMember I k x f → M.IsCofinality I ν k → M.mem γ ν → M.mem x A := by
  intro M 𝒞 I Z θ U F κ γ b i j U₀ U₁ α sequence read ord base zero step iU₀ jU₁ hα
  have history : YesMetaZFC.SetTheory.InnerModel.SharpTailHistory_d I θ U F := ⟨sequence, read⟩
  exact YesMetaZFC.SetTheory.InnerModel.SharpTailHistory_d.first_prefix_club_l I Z
    history ord base zero step iU₀ jU₁ hα
