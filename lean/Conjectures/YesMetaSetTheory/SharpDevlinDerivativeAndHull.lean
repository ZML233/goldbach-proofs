import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Ord.SubsetRank
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeCapacity
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeClosure
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeClub
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeGrowth
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeHull
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeIteration
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativePrefix
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeReadback
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeReal
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeUnbounded
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.OrdinalSectionOrder
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinHullUncollapse
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinHullLater
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinHullReadback

theorem Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull :
  ∀ {M : YesMetaZFC.SetTheory.Structure}
    {𝒞 : YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention}
    (I : 𝒞.Interpretation M) (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {γ b i₀ i₁ : M.Domain} (og : M.IsOrdinal γ) (ob : M.IsOrdinal b)
    (zero : ∀ x, ¬ M.mem x i₀) (step : M.SuccessorOf i₁ i₀),
  let typeZero := fun x : M.Domain =>
    M.IsLimitCardinal I x ∧ ∃ μ, M.mem γ μ ∧ M.IsCofinality I μ x
  let tailSuccessor := fun V x : M.Domain =>
    M.mem x V ∧ ∃ A : M.Domain,
      (∀ y, M.mem y A ↔ M.mem y V ∧ M.mem y x) ∧ M.CardinalLessOrEqual I x A
  ∃ κ τ χ U F V W : M.Domain,
    M.mem b κ ∧ typeZero κ ∧ M.SuccessorOf τ i₁ ∧ M.SuccessorOf χ κ ∧ M.IsOrdinal χ ∧
    (∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ x ∧ typeZero x) ∧
    M.IsSequenceOfLength I F τ ∧
    (∀ i B, M.PairMember I i B F → ∀ x,
      M.mem x B ↔ M.mem x U ∧
        ∀ j T, M.mem j i → M.PairMember I j T F → tailSuccessor T x) ∧
    M.PairMember I i₀ V F ∧ M.PairMember I i₁ W F ∧ M.mem κ W ∧
    ∃ A r μ f R : M.Domain,
      (∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x κ) ∧
      YesMetaZFC.SetTheory.Or_subset_rank_d I A κ r ∧
      M.IsCofinalSubset A κ ∧ M.IsCofinality I μ κ ∧ M.mem γ μ ∧
      M.IsCofinalOrdinalSequence I f μ κ ∧ M.IsContinuousOrdinalSequence I f μ ∧
      M.IsRangeOf I R f ∧ YesMetaZFC.SetTheory.Ideal.Oc_club_d κ R ∧
      (∀ k x, M.PairMember I k x f → ¬ M.IsLimitOrdinal k → M.mem x A) ∧
      ∀ k x ν, M.PairMember I k x f → M.IsCofinality I ν k → M.mem γ ν → M.mem x A := by
  intro M 𝒞 I ZC γ b i₀ i₁ og ob zero step
  obtain ⟨κ, τ, χ, U, F, V, W, above, typed, length, bound, oχ, base,
      history, rootRow, firstRow, point, prefixData⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_gamma_first_derivative_unbounded_l
      I ZC og ob zero step
  exact ⟨κ, τ, χ, U, F, V, W, above, typed, length, bound, oχ, base,
    history.sequence, history.read, rootRow, firstRow, point, prefixData⟩
