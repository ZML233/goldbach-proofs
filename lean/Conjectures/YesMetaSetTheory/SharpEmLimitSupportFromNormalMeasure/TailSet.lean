import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence
import YesMetaZFC.Model.SetTheory.EM.InitialSegment
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # Devlin §4.2 的截尾及对象模型中的序数枚举 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal

derive_free_closed Formula.isLimitCardinal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- γ 型 0 指共尾度严格大于 γ 的极限基数。 -/
set_predicate Sharp_gamma_zero_d / sharp_gamma_zero_m (γ x) in M using I :=
  ⟪Formula.satisfies_isLimitCardinal_iff(x) ∧
    ∃ μ, γ ∈ μ ∧ Formula.satisfies_isCofinality_iff(μ, x)⟫

/-- 后继型在原尾集上保留与交集等势的点。交集到该点的反向单射由包含给出。 -/
set_predicate Sharp_tail_successor_d / sharp_tail_successor_m (U x) in M using I :=
  ⟪x ∈ U ∧ ∃ A, (∀ y, y ∈ A ↔ y ∈ U ∧ y ∈ x) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(x, A)⟫

/-- 给定序数上界和截点，分离出实际 γ 型 0 尾集。 -/
theoremₛ sharp_gamma_zero_tail_exists_l (z : M.Models ZF) (κ γ b : M.Domain) :
    ∃ T, (∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      ∀ x, M.mem x T → M.IsCardinal I x := by
  obtainₛ T, spec := ⟪x ∈ κ |
    b ∈ x ∧ YesMetaZFC.SetTheory.InnerModel.Sharp_gamma_zero_d(γ, x)⟫ using I
  exact ⟨T, spec, fun x hx => ((spec x).mp hx).2.2.1.1⟩

variable {κ U b : M.Domain}

/-- 严格共尾集在任意内部截点之后仍是实际共尾集。 -/
theoremₛ sharp_cofinal_tail_exists_l (z : M.Models ZF)
    (cofinal : M.IsCofinalSubset U κ) (cut : M.mem b κ) :
    ∃ T, M.IsCofinalSubset T κ ∧ ∀ x, M.mem x T ↔ M.mem x U ∧ M.mem b x := by
  obtainₛ T, spec := ⟪x ∈ U | b ∈ x⟫
  have sub : M.MemberSubset T κ := fun x hx => cofinal.2.1 x ((spec x).mp hx).1
  refine ⟨T, ⟨cofinal.1, sub, ?_⟩, spec⟩
  intro x
  constructor
  · intro hx
    obtain_dep ⟨y, hy, hxy⟩ := (cofinal.2.2 x).mp hx
    obtain_dep ⟨v, hv, hbv⟩ := (cofinal.2.2 b).mp cut
    rcases Structure.IsOrdinal.compare_eq_l z.1 cofinal.1.1 (cofinal.2.1 y hy)
      (cofinal.2.1 v hv) with eq | yv | vy
    · exact ⟨v, (spec v).mpr ⟨hv, hbv⟩, eq ▸ hxy⟩
    · exact ⟨v, (spec v).mpr ⟨hv, hbv⟩,
        (cofinal.1.1.mem (cofinal.2.1 v hv)).transitive y yv x hxy⟩
    · exact ⟨y, (spec y).mpr ⟨hy,
        (cofinal.1.1.mem (cofinal.2.1 y hy)).transitive v vy b hbv⟩, hxy⟩
  · rintro ⟨y, hy, hxy⟩
    exact cofinal.1.1.transitive y (sub y hy) x hxy

/-- 给定内部长度 δ ≤ cf(κ)，在严格截尾中构造实际 δ 长递增枚举及其精确值域。 -/
theoremₛ sharp_cofinal_tail_coordinates_l (z : M.Models ZF) {μ δ : M.Domain}
    (cofinal : M.IsCofinalSubset U κ) (cut : M.mem b κ) (cf : M.IsCofinality I μ κ)
    (ord : M.IsOrdinal δ) (length : M.MemberSubset δ μ) :
    ∃ T H E, (∀ x, M.mem x T ↔ M.mem x U ∧ M.mem b x) ∧
      M.IsCofinalSubset T κ ∧ M.MemberSubset H T ∧
      M.IsSetBijectionFromTo I E δ H ∧ M.IsIncreasingOrdinalSequence I E δ := by
  obtain_dep ⟨T, hT, spec⟩ := sharp_cofinal_tail_exists_l z cofinal cut
  obtain_dep ⟨G, inc, hits⟩ := ZF.cofinal_subset_sequence_l I z cf hT
  have f := inc.isSetFunctionFromTo
  have inTail : M.IsSetFunctionFromTo I G μ T := ⟨f.1, f.2.1, fun i hi => by
    obtain_dep ⟨x, _, ix⟩ := f.2.2 i hi
    exact ⟨x, hits i x ix, ix⟩⟩
  obtain_dep ⟨H, E, _, HT, _, bij, increasing⟩ :=
    bp_initial_exists_l I z ord length inTail inc.isIncreasing
  exact ⟨T, H, E, spec, hT, HT, bij, increasing⟩

end YesMetaZFC.SetTheory.InnerModel
