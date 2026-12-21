import Conjectures.YesMetaSetTheory.SharpDevlinTypeZeroCardinalSequences.DevlinCardinalTypes
import Conjectures.YesMetaSetTheory.SharpDevlinFirstDerivativeClubPrefix.DevlinCardinalPrefixes

/-! # 实际导集历史的高共尾度闭性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theoremₛ derivative_prefix_size_of_acc_l (Z : M.Models ZF)
    {θ U F i V j W α : M.Domain} (history : SharpTailHistory_d I θ U F)
    (ji : M.mem j i) (iV : M.PairMember I i V F) (jW : M.PairMember I j W F)
    (oα : M.IsOrdinal α) (cards : ∀ x, M.mem x V → M.IsCardinal I x)
    (acc : Ideal.Oc_acc_d V α) :
    ∃ A, (∀ x, M.mem x A ↔ M.mem x W ∧ M.mem x α) ∧ M.CardinalLessOrEqual I α A := by
  obtainₛ A, cut := ⟪x ∈ α | x ∈ W⟫
  have sub : M.MemberSubset A α := fun x hx => ((cut x).mp hx).1
  obtain ⟨ν, G, card, bij⟩ := ZF.bounded_cardinal_l I Z oα
    (ZF.exists_inclusionInjection Z I sub)
  refine ⟨A, fun x => (cut x).trans
    ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩, ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oα card.1 with same | low | high
  · subst ν
    exact ⟨G, bij.1⟩
  · obtain ⟨J, inj⟩ := ZF.exists_inclusionInjection Z I (card.1.transitive α low)
    exact ZF.exists_compositionInjection Z I inj bij.1
  · obtain ⟨x, xα, νx, xV⟩ := acc.2 ν high
    obtain ⟨_, B, read, J, inj⟩ := history.edge_l ji jW iV xV
    have BA : M.MemberSubset B A := fun y hy =>
      (cut y).mpr ⟨oα.transitive x xα y ((read y).mp hy).2, ((read y).mp hy).1⟩
    obtain ⟨L, incl⟩ := ZF.exists_inclusionInjection Z I BA
    obtain ⟨H, inv⟩ := ZF.exists_inverseBijection Z I bij
    obtain ⟨_, intoA⟩ := ZF.exists_compositionInjection Z I inj incl
    exact (ZF.cardinal_not_le_member_l I Z (cards x xV) νx
      (ZF.exists_compositionInjection Z I intoA inv.1)).elim

private set_predicate Sharp_derivative_absent_d / sharp_derivative_absent_m (F α i) in M using I :=
  ⟪∃ V, Formula.satisfies_orderedPairMem_iff(i,V,F) ∧ ¬ (α ∈ V)⟫

namespace SharpTailHistory_d

/-- 每一行在共尾度大于 γ 的内部累积点处闭合。用内部最小反例遍历实际历史。 -/
theoremₛ derivative_acc_l (Z : M.Models ZF)
    {θ U F κ γ b i V α μ : M.Domain} (history : SharpTailHistory_d I θ U F)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (iV : M.PairMember I i V F) (ακ : M.mem α κ)
    (cf : M.IsCofinality I μ α) (high : M.mem γ μ) (acc : Ideal.Oc_acc_d V α) :
    M.mem α V := by
  let k := ZF.modelsKP Z
  let order := history.sequence.1
  have inBase {x : M.Domain} (hx : M.mem x V) : M.mem x U :=
    ((history.read i V iV x).mp hx).1
  have accBase : Ideal.Oc_acc_d U α :=
    ⟨acc.1.imp (fun _ h => ⟨h.1, inBase h.2⟩),
      fun x hx => (acc.2 x hx).imp fun _ h => ⟨h.1, h.2.1, inBase h.2.2⟩⟩
  have αU := sharp_gamma_zero_tail_acc_l I Z base ακ cf high accBase
  have oα := ((base α).mp αU).2.2.1.1.1
  have cards (x : M.Domain) (hx : M.mem x V) : M.IsCardinal I x :=
    ((base x).mp (inBase hx)).2.2.1.1
  obtainₛ D, absent := ⟪j ∈ θ | Sharp_derivative_absent_d(F, α, j)⟫ using I
  apply Classical.byContradiction
  intro no
  have iθ := (history.sequence.2.2 i).mpr ⟨V, iV⟩
  have iD := (absent i).mpr ⟨iθ, V, iV, no⟩
  obtain ⟨j, jD, least⟩ := order.least_eq_l Z.1 (fun a ha => ((absent a).mp ha).1) ⟨i, iD⟩
  obtain ⟨jθ, W, jW, noW⟩ := (absent j).mp jD
  apply noW
  refine (history.read j W jW α).mpr ⟨αU, ?_⟩
  intro l T lj lT
  have lθ := order.transitive j jθ l lj
  have αT : M.mem α T := by
    apply Classical.byContradiction
    intro noT
    rcases least l ((absent l).mpr ⟨lθ, T, lT, noT⟩) with eq | jl
    · subst l
      exact KP.mem_irrefl_d k j lj
    · exact KP.mem_irrefl_d k j ((order.mem jθ).transitive l lj j jl)
  have li : M.mem l i := (least i iD).elim (fun eq => eq ▸ lj)
    (fun ji => (order.mem iθ).transitive j ji l lj)
  obtain ⟨A, cut, large⟩ := derivative_prefix_size_of_acc_l I Z history li iV lT oα cards acc
  exact ⟨αT, A, cut, large⟩

/-- 非零极限行是此前各行的交，且保留同一高共尾度闭性。 -/
theoremₛ derivative_limit_l (Z : M.Models ZF)
    {θ U F κ γ b j W : M.Domain} (history : SharpTailHistory_d I θ U F)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (lim : M.IsLimitOrdinal j) (jW : M.PairMember I j W F) :
    (∀ x, M.mem x W ↔ ∀ i V, M.mem i j → M.PairMember I i V F → M.mem x V) ∧
      ∀ α μ, M.mem α κ → M.IsCofinality I μ α → M.mem γ μ →
        Ideal.Oc_acc_d W α → M.mem α W :=
  ⟨history.limit_l lim jW, fun _ _ bound cf high acc =>
    derivative_acc_l I Z history base jW bound cf high acc⟩

/-- 高共尾度长度的实际共尾列给出该行的极限点。 -/
theoremₛ derivative_cofinal_limit_l (Z : M.Models ZF)
    {θ U F κ γ b i V α G η μ : M.Domain} (history : SharpTailHistory_d I θ U F)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (iV : M.PairMember I i V F) (ακ : M.mem α κ) (cfη : M.IsCofinality I μ η)
    (high : M.mem γ μ) (seq : M.IsCofinalOrdinalSequence I G η α)
    (values : ∀ l x, M.PairMember I l x G → M.mem x V) : M.mem α V := by
  have nondesc : M.IsCofinalNondecreasingOrdinalSequence I G η α :=
    ⟨seq.isLimitOrdinal,
      ⟨seq.isIncreasing.1, fun a ha b hb ab x y ax by' =>
        Or.inr (seq.isIncreasing.2 a ha b hb ab x y ax by')⟩,
      seq.isLimit, seq.2.2.2⟩
  obtain ⟨ν, cfα⟩ := ZF.cofinality_exists_l I Z seq.isLimitOrdinal
  have same := nondesc.cofinality_eq_lengthCofinality Z I cfη cfα
  obtain ⟨R, range, union⟩ := seq.isLimit.2.2
  have inside := (seq.range_isCofinalSubset Z.1 range).2.1
  have above (x : M.Domain) (hx : M.mem x α) : ∃ y, M.mem y α ∧ M.mem x y ∧ M.mem y V := by
    obtain ⟨y, hy, xy⟩ := (union x).mp hx
    obtain ⟨j, jy⟩ := (range y).mp hy
    exact ⟨y, inside y hy, xy, values j y jy⟩
  obtain ⟨x, hx⟩ := seq.isLimitOrdinal.2.1
  exact derivative_acc_l I Z history base iV ακ cfα (same ▸ high)
    ⟨(above x hx).imp (fun _ h => ⟨h.1, h.2.2⟩), above⟩

end SharpTailHistory_d
end YesMetaZFC.SetTheory.InnerModel
