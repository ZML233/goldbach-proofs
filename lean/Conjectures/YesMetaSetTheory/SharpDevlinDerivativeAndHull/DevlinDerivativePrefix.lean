import Conjectures.YesMetaSetTheory.SharpDevlinFirstDerivativeClubPrefix.DevlinCardinalPrefixes
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! # Devlin V.4.2 的导集前缀与阶型 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

namespace SharpTailHistory_d

/-- 后一级的点以下，较早行的完整前缀与该点等势，并在其中严格共尾。 -/
theoremₛ derivative_prefix_l (Z : M.Models ZF)
    {θ U F κ γ b i j V W : M.Domain} (history : SharpTailHistory_d I θ U F)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (ij : M.mem i j) (iV : M.PairMember I i V F) (jW : M.PairMember I j W F)
    (α : M.Domain) (hα : M.mem α W) :
    ∃ A G, (∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x α) ∧
      M.IsSetBijectionFromTo I G α A ∧ M.IsCofinalSubset A α := by
  obtain ⟨_, A, cut, large⟩ := history.edge_l ij iV jW hα
  have typed := ((base α).mp ((history.read j W jW α).mp hα).1).2.2
  have sub : M.MemberSubset A α := fun x hx => ((cut x).mp hx).2
  obtain ⟨G, bij⟩ := ZF.equinumerous_of_cardinalLessOrEqual Z I large
    (ZF.exists_inclusionInjection Z I sub)
  obtain ⟨_, _, cf⟩ := typed.2
  obtain ⟨_, sequence⟩ := cf.hasCofinalSequence
  have lim := sequence.isLimitOrdinal
  rcases Structure.bounded_or_cofinalSubset Z lim sub with bounded | cofinal
  · obtain ⟨d, dα, upper⟩ := bounded.exists_bound
    obtain ⟨e, eα, de⟩ := lim.2.2 d dα
    have inside : M.MemberSubset A e := fun x hx =>
      (upper x hx).elim (fun same => same.symm ▸ de)
        (fun xd => (lim.1.mem eα).transitive d de x xd)
    obtain ⟨J, inj⟩ := ZF.exists_inclusionInjection Z I inside
    exact (ZF.cardinal_not_le_member_l I Z typed.1.1 eα
      (ZF.exists_compositionInjection Z I bij.1 inj)).elim
  · exact ⟨A, G, cut, bij, cofinal⟩

/-- 相邻后继行以同一原前缀的内部双射刻画。 -/
theoremₛ derivative_successor_l (Z : M.Models ZF)
    {θ U F κ γ b i j V W : M.Domain} (history : SharpTailHistory_d I θ U F)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (step : M.SuccessorOf j i) (iV : M.PairMember I i V F) (jW : M.PairMember I j W F)
    (α : M.Domain) :
    M.mem α W ↔ M.mem α V ∧ ∃ A G,
      (∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x α) ∧
      M.IsSetBijectionFromTo I G α A ∧ M.IsCofinalSubset A α := by
  have read := history.successor_l Z step iV jW α
  refine ⟨fun h => ⟨(read.mp h).1,
    derivative_prefix_l I Z history base step.predecessor_mem iV jW α h⟩, ?_⟩
  rintro ⟨hV, A, G, cut, bij, _⟩
  exact read.mpr ⟨hV, A, cut, G, bij.1⟩

/-- 较早行前缀的成员序型正是后一级点本身。 -/
theoremₛ derivative_prefix_order_l (Z : M.Models ZF)
    {θ U F κ γ b i j V W : M.Domain} (history : SharpTailHistory_d I θ U F)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (ij : M.mem i j) (iV : M.PairMember I i V F) (jW : M.PairMember I j W F)
    (α : M.Domain) (hα : M.mem α W) :
    ∃ A r, (∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x α) ∧
      M.IsCofinalSubset A α ∧ Or_subset_rank_d I A α r := by
  obtain ⟨A, G, cut, bij, cofinal⟩ := derivative_prefix_l I Z history base ij iV jW α hα
  have card := ((base α).mp ((history.read j W jW α).mp hα).1).2.2.1.1
  obtain ⟨τ, r, rank⟩ := or_subset_rank_l I Z card.1 cofinal.2.1
  have sub := (or_subset_rank_below_l I Z card.1 cofinal.2.1 rank).2
  have same : τ = α := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) rank.1 card.1 with eq | low | high
    · exact eq
    · exact (ZF.cardinal_not_le_member_l I Z card low
        (ZF.exists_compositionInjection Z I bij.1 rank.2.1.1)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) α (sub α high)).elim
  exact ⟨A, r, cut, cofinal, same ▸ rank⟩

end SharpTailHistory_d
end YesMetaZFC.SetTheory.InnerModel
