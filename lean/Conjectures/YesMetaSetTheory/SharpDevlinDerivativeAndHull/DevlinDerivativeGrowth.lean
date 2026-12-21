import Conjectures.YesMetaSetTheory.SharpDevlinTypeZeroCardinalSequences.DevlinCardinalSequence

/-! # Devlin 首导集无界性所需的零型前缀增长

指定长度的零型递增列在高共尾度处取并，所得零型点以下容纳整个原列。
随后依赖选择使每个新点的零型前缀都容纳此前的每个基数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 截点以上存在零型点，其完整零型前缀容纳给定长度。单射由实际零型列给出。 -/
theoremₛ sharp_gamma_zero_dense_extension_l (ZC : M.Models ZFC) {γ b η μ : M.Domain}
    (ob : M.IsOrdinal b) (cf : M.IsCofinality I μ η) (high : M.mem γ μ) :
    ∃ κ A, M.mem b κ ∧ Sharp_gamma_zero_d I γ κ ∧
      (∀ x, M.mem x A ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      M.CardinalLessOrEqual I η A := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨_, indices⟩ := cf.hasCofinalSequence
  have lim := indices.isLimitOrdinal
  obtain ⟨S, κ, increasing, sup, values, bκ, typed⟩ :=
    sharp_gamma_zero_sequence_limit_l I ZC ob cf high
  obtain ⟨R, range, union⟩ := sup.2.2
  have inside {i x : M.Domain} (ix : M.PairMember I i x S) : M.mem x κ := by
    have hi := (increasing.1.1.2.2 i).mpr ⟨x, ix⟩
    obtain ⟨j, hj, ij⟩ := lim.2.2 i hi
    obtain ⟨y, jy⟩ := (increasing.1.1.2.2 j).mp hj
    exact (union x).mpr ⟨y, (range y).mpr ⟨j, jy⟩, increasing.2 i hi j hj ij x y ix jy⟩
  obtain ⟨_, cfκ⟩ := typed.2
  obtain ⟨_, witness⟩ := cfκ.2.hasCofinalSequence
  have cofinal : M.IsCofinalOrdinalSequence I S η κ :=
    ⟨witness.isLimitOrdinal, increasing, sup, fun _ _ _ ix => inside ix⟩
  obtain ⟨A, cut, _⟩ := sharp_gamma_zero_tail_exists_l I Z κ γ b
  have into : M.IsSetFunctionFromTo I S η A :=
    ⟨cofinal.isSetFunctionFromTo.1, cofinal.isSetFunctionFromTo.2.1, fun i hi => by
      obtain ⟨x, _, ix⟩ := cofinal.isSetFunctionFromTo.2.2 i hi
      exact ⟨x, (cut x).mpr ⟨inside ix, values i x ix⟩, ix⟩⟩
  exact ⟨κ, A, bκ, typed, cut, S, into, (cofinal.isSetInjectionFromTo Z I).2⟩

private set_predicate Sharp_zero_dense_step_d / sharp_zero_dense_step_m (γ b H x) in M using I :=
  ⟪b ∈ x ∧ Sharp_gamma_zero_d(γ, x) ∧ ∃ A,
    (∀ z, z ∈ A ↔ z ∈ x ∧ b ∈ z ∧ Sharp_gamma_zero_d(γ, z)) ∧
    ∀ j y, Formula.satisfies_orderedPairMem_iff(j,y,H) → y ∈ x ∧
      Formula.satisfies_cardinalLessOrEqual_iff(y,A)⟫

/-- 每个新零型点以下的完整前缀容纳每个较早点。原图保留所有后续比较所需的条目。 -/
theoremₛ sharp_gamma_zero_dense_sequence_l (ZC : M.Models ZFC) {γ b η : M.Domain}
    (og : M.IsOrdinal γ) (ob : M.IsOrdinal b) (length : M.IsOrdinal η) :
    ∃ S, M.IsIncreasingOrdinalSequence I S η ∧
      (∀ i x, M.PairMember I i x S → M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      ∀ i j x y, M.mem i j → M.PairMember I i x S → M.PairMember I j y S →
        ∃ A, (∀ z, M.mem z A ↔ M.mem z y ∧ M.mem b z ∧ Sharp_gamma_zero_d I γ z) ∧
          M.CardinalLessOrEqual I x A := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨ω, hw⟩ := ZF.exists_omega Z
  let φ : BinarySchema 2 := {
    code := closedₛ sharp_zero_dense_step_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ := (⟨fun _ => γ, fun _ => γ⟩ : Env M 1).push b
  have sat H x : φ.denote ρ H x ↔ Sharp_zero_dense_step_d I γ b H x :=
    readₛ sharp_zero_dense_step_sat_l I Z.1 ..
  have row {i H j x : M.Domain} (run : M.IsRecursiveSequence I (φ.denote ρ) H i)
      (jx : M.PairMember I j x H) :
      ∃ P, M.IsRestrictionOf I P H j ∧ Sharp_zero_dense_step_d I γ b P x := by
    obtain ⟨P, restriction, value⟩ := run.2 j ((run.1.2.2 j).mpr ⟨x, jx⟩) x jx
    exact ⟨P, restriction, (sat P x).mp value⟩
  have extend i H (_hi : M.mem i η) (run : M.IsRecursiveSequence I (φ.denote ρ) H i) :
      ∃ x, φ.denote ρ H x := by
    obtainₛ R, range := ⟪ranₛ(H)⟫ via run.1.2
    obtainₛ B, singleton := ⟪{b}⟫
    obtainₛ T, pair := ⟪{R, B}⟫
    obtain ⟨a, oa, bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) T
    have ba := bound B ((pair B).mpr (Or.inr rfl)) b ((singleton b).mpr rfl) ob
    obtain ⟨ν, aν, νtyped⟩ := sharp_gamma_zero_unbounded_l I ZC og oa
    obtain ⟨μ, high, cf⟩ := νtyped.2
    obtain ⟨κ, D, aκ, typed, dcut, f, inject⟩ :=
      sharp_gamma_zero_dense_extension_l I ZC oa cf high
    have bκ := typed.1.1.1.transitive a aκ b ba
    obtain ⟨A, cut, _⟩ := sharp_gamma_zero_tail_exists_l I Z κ γ b
    have sub : M.MemberSubset D A := fun z hz => by
      obtain ⟨zκ, az, ztyped⟩ := (dcut z).mp hz
      exact (cut z).mpr ⟨zκ, ztyped.1.1.1.transitive a az b ba, ztyped⟩
    obtain ⟨J, incl⟩ := ZF.exists_inclusionInjection Z I sub
    obtain ⟨g, gInject⟩ := ZF.exists_compositionInjection Z I inject incl
    refine ⟨κ, (sat H κ).mpr ⟨bκ, typed, A, cut, ?_⟩⟩
    intro j y jy
    obtain ⟨_, _, prior⟩ := row run jy
    have ya := bound R ((pair R).mpr (Or.inl rfl)) y ((range y).mpr ⟨j, jy⟩) prior.2.1.1.1.1
    have yν := νtyped.1.1.1.transitive a aν y ya
    obtain ⟨K, first⟩ := ZF.exists_inclusionInjection Z I (νtyped.1.1.1.transitive y yν)
    exact ⟨typed.1.1.1.transitive a aκ y ya,
      ZF.exists_compositionInjection Z I first gInject⟩
  obtain ⟨S, run⟩ := ZFC.transfinite_dependent_choice_l I ZC hw length φ ρ extend
  have values (i x : M.Domain) (ix : M.PairMember I i x S) :
      M.mem b x ∧ Sharp_gamma_zero_d I γ x := by
    obtain ⟨_, _, h⟩ := row run ix
    exact ⟨h.1, h.2.1⟩
  have edge {i j x y : M.Domain} (ij : M.mem i j)
      (ix : M.PairMember I i x S) (jy : M.PairMember I j y S) :
      M.mem x y ∧ ∃ A,
        (∀ z, M.mem z A ↔ M.mem z y ∧ M.mem b z ∧ Sharp_gamma_zero_d I γ z) ∧
          M.CardinalLessOrEqual I x A := by
    obtain ⟨P, restriction, _, _, A, cut, previous⟩ := row run jy
    obtain ⟨xy, large⟩ := previous i x ((restriction.2 i x).mpr ⟨ij, ix⟩)
    exact ⟨xy, A, cut, large⟩
  refine ⟨S, ⟨⟨run.1, fun i _ x ix => (values i x ix).2.1.1.1⟩, ?_⟩, values, ?_⟩
  · intro i _ j _ ij x y ix jy
    exact (edge ij ix jy).1
  · intro i j x y ij ix jy
    exact (edge ij ix jy).2

end YesMetaZFC.SetTheory.InnerModel
