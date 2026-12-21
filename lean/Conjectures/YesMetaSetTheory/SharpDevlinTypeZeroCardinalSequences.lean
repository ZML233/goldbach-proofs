import YesMetaZFC.SetTheory.Card.Properties.Basic
import Conjectures.YesMetaSetTheory.SharpDevlinTypeZeroCardinalSequences.DevlinCardinalSequence

theorem Conjectures.YesMetaSetTheory.SharpDevlinTypeZeroCardinalSequences :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {𝒞 : YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention}
    (I : 𝒞.Interpretation M) (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let typed := fun γ x : M.Domain =>
    M.IsLimitCardinal I x ∧ ∃ μ, M.mem γ μ ∧ M.IsCofinality I μ x
  (∀ {γ b θ : M.Domain}, M.IsOrdinal γ → M.IsOrdinal b → M.IsOrdinal θ →
    ∃ F : M.Domain, M.IsIncreasingOrdinalSequence I F θ ∧
      ∀ i x, M.PairMember I i x F → M.mem b x ∧ typed γ x) ∧
  (∀ {γ b θ μ : M.Domain}, M.IsOrdinal b → M.IsCofinality I μ θ → M.mem γ μ →
    ∃ F κ : M.Domain, M.IsIncreasingOrdinalSequence I F θ ∧ M.IsOrdinalSequenceLimit I κ F θ ∧
      (∀ i x, M.PairMember I i x F → M.mem b x ∧ typed γ x) ∧ M.mem b κ ∧ typed γ κ) := by
  exact fun {M 𝒞} I ZC =>
    ⟨@YesMetaZFC.SetTheory.InnerModel.sharp_gamma_zero_sequence_l M 𝒞 I ZC,
      @YesMetaZFC.SetTheory.InnerModel.sharp_gamma_zero_sequence_limit_l M 𝒞 I ZC⟩
