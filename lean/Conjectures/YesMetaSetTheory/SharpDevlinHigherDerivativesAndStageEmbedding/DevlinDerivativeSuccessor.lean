import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinDerivativeGrowthSequence

/-! # γ 型的后继级无界性
实际递增列的较晚点包含一个足以容纳较早点的同型前缀。
对该列取高共尾度上确界，基数初始性把这些局部单射提升到完整前缀。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sharp_type_dense_step_d / sharp_type_dense_step_m (γ i b H x) in M using I :=
  ⟪b ∈ x ∧ Sharp_gamma_type_d(γ, i, x) ∧ ∃ A,
    (∀ z, z ∈ A ↔ z ∈ x ∧ Sharp_gamma_type_d(γ, i, z)) ∧
    ∀ j y, Formula.satisfies_orderedPairMem_iff(j, y, H) → y ∈ x ∧
      Formula.satisfies_cardinalLessOrEqual_iff(y, A)⟫

private theoremₛ sharp_gamma_type_dense_sequence_l (ZC : M.Models ZFC)
    {γ i b η : M.Domain} (og : M.IsOrdinal γ) (oi : M.IsOrdinal i) (ob : M.IsOrdinal b)
    (length : M.IsOrdinal η)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ x, M.mem a x ∧ Sharp_gamma_type_d I γ i x) :
    ∃ S, M.IsIncreasingOrdinalSequence I S η ∧
      (∀ j x, M.PairMember I j x S → M.mem b x ∧ Sharp_gamma_type_d I γ i x) ∧
      ∀ j l x y, M.mem j l → M.PairMember I j x S → M.PairMember I l y S →
        ∃ A, (∀ z, M.mem z A ↔ M.mem z y ∧ Sharp_gamma_type_d I γ i z) ∧
          M.CardinalLessOrEqual I x A := by
  let Z := ZFC.models_zf_l ZC
  let φ : BinarySchema 3 := {
    code := closedₛ sharp_type_dense_step_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ := ((⟨fun _ => γ, fun _ => γ⟩ : Env M 1).push i).push b
  have sat H x : φ.denote ρ H x ↔ Sharp_type_dense_step_d I γ i b H x :=
    readₛ sharp_type_dense_step_sat_l I Z.1 ..
  have ord H x (hx : φ.denote ρ H x) : M.IsOrdinal x :=
    (sharp_gamma_type_zero_of_l I ((sat H x).mp hx).2.1).1.1.1
  have grows H x (hx : φ.denote ρ H x) (j y : M.Domain) (jy : M.PairMember I j y H) :
      M.mem y x := by
    obtain ⟨_, _, A, _, all⟩ := (sat H x).mp hx
    exact (all j y jy).1
  have extend j H (_ : M.mem j η) (run : M.IsRecursiveSequence I (φ.denote ρ) H j) :
      ∃ x, φ.denote ρ H x := by
    obtain ⟨a, oa, ba, upper⟩ := sharp_derivative_previous_bound_l I Z run.1.2.1 ob
    obtain ⟨ν, aν, νtyped⟩ := sharp_gamma_zero_unbounded_l I ZC og oa
    obtain ⟨μ, high, cf⟩ := νtyped.2
    obtain ⟨x, A, S, ax, typed, cut, _, inject⟩ :=
      sharp_gamma_type_dense_extension_l I ZC oi oa cf high unbounded
    have ox := (sharp_gamma_type_zero_of_l I typed).1.1.1
    refine ⟨x, (sat H x).mpr ⟨ox.transitive a ax b ba, typed, A, cut, ?_⟩⟩
    intro l y ly
    obtain ⟨P, _, value⟩ := run.2 l ((run.1.2.2 l).mpr ⟨y, ly⟩) y ly
    have ya := upper l y ly (ord P y value)
    have yν := νtyped.1.1.1.transitive a aν y ya
    obtain ⟨J, incl⟩ := ZF.exists_inclusionInjection Z I (νtyped.1.1.1.transitive y yν)
    exact ⟨ox.transitive a ax y ya, ZF.exists_compositionInjection Z I incl inject⟩
  obtain ⟨S, inc, row⟩ := sharp_derivative_growth_sequence_l I ZC length φ ρ ord grows extend
  refine ⟨S, inc, fun j x jx => ?_, ?_⟩
  · obtain ⟨P, _, value⟩ := row j x jx
    exact ⟨((sat P x).mp value).1, ((sat P x).mp value).2.1⟩
  · intro j l x y jl jx ly
    obtain ⟨P, restriction, value⟩ := row l y ly
    obtain ⟨_, _, A, cut, all⟩ := (sat P y).mp value
    exact ⟨A, cut, (all j x ((restriction.2 j x).mpr ⟨jl, jx⟩)).2⟩

/-- 在原共尾界上保留实际增长列，并从其上确界取得后继型前缀。 -/
theoremₛ sharp_gamma_type_successor_growth_l (ZC : M.Models ZFC)
    {γ i j b η μ : M.Domain} (oi : M.IsOrdinal i) (ob : M.IsOrdinal b)
    (step : M.SuccessorOf j i) (cf : M.IsCofinality I μ η) (high : M.mem γ μ)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ x, M.mem a x ∧ Sharp_gamma_type_d I γ i x) :
    ∃ S κ, M.IsCofinalOrdinalSequence I S η κ ∧ M.IsCofinality I μ κ ∧
      M.mem b κ ∧ Sharp_gamma_type_d I γ j κ ∧
      (∀ l x, M.PairMember I l x S → M.mem b x ∧ Sharp_gamma_type_d I γ i x) ∧
      ∀ l q x y, M.mem l q → M.PairMember I l x S → M.PairMember I q y S →
        ∃ A, (∀ z, M.mem z A ↔ M.mem z y ∧ Sharp_gamma_type_d I γ i z) ∧
          M.CardinalLessOrEqual I x A := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  obtain ⟨_, indices⟩ := cf.hasCofinalSequence
  have lim := indices.isLimitOrdinal
  obtain ⟨S, inc, values, growth⟩ := sharp_gamma_type_dense_sequence_l I ZC
    (cf.isCardinal.1.mem high) oi ob lim.1 unbounded
  obtain ⟨κ, seq⟩ := sharp_derivative_sequence_union_l I Z lim inc
  have seqFn := seq.isSetFunctionFromTo
  have oκ := seq.isLimitOrdinal.1
  have cfκ := sharp_derivative_sequence_cofinality_l I Z seq cf
  obtain ⟨R, range, union⟩ := seq.isLimit.2.2
  have typed : Sharp_gamma_type_d I γ i κ := by
    apply sharp_gamma_type_acc_l I Z oi cfκ high
    intro a ha
    obtain ⟨x, xR, ax⟩ := (union a).mp ha
    obtain ⟨l, lx⟩ := (range x).mp xR
    exact ⟨x, seqFn.output_mem_of_pairMember lx, ax, (values l x lx).2⟩
  obtain ⟨l, lη⟩ := lim.2.1
  obtain ⟨x, xκ, lx⟩ := seqFn.2.2 l lη
  have bκ := oκ.transitive x xκ b (values l x lx).1
  obtainₛ A, cut := ⟪z ∈ κ | Sharp_gamma_type_d(γ, i, z)⟫ using I
  have sub : M.MemberSubset A κ := fun z hz => ((cut z).mp hz).1
  obtain ⟨ν, F, card, bij⟩ := ZF.bounded_cardinal_l I Z oκ
    (ZF.exists_inclusionInjection Z I sub)
  refine ⟨S, κ, seq, cfκ, bκ, (sharp_gamma_type_successor_l I Z oi oκ step).mpr
    ⟨typed, A, cut, ?_⟩, values, growth⟩
  rcases KP.ordinal_trichotomy_l k oκ card.1 with same | κν | νκ
  · subst ν
    exact ⟨F, bij.1⟩
  · obtain ⟨H, incl⟩ := ZF.exists_inclusionInjection Z I (card.1.transitive κ κν)
    exact ZF.exists_compositionInjection Z I incl bij.1
  · obtain ⟨y, yR, νy⟩ := (union ν).mp νκ
    obtain ⟨h, hy⟩ := (range y).mp yR
    have hη := seqFn.input_mem_of_pairMember hy
    obtain ⟨q, qη, hq⟩ := lim.2.2 h hη
    obtain ⟨w, wκ, qw⟩ := seqFn.2.2 q qη
    obtain ⟨B, rowCut, large⟩ := growth h q y w hq hy qw
    have BA : M.MemberSubset B A := fun z hz => by
      obtain ⟨zw, ztype⟩ := (rowCut z).mp hz
      exact (cut z).mpr ⟨oκ.transitive w wκ z zw, ztype⟩
    obtain ⟨G, inj⟩ := large
    obtain ⟨H, incl⟩ := ZF.exists_inclusionInjection Z I BA
    obtain ⟨J, intoA⟩ := ZF.exists_compositionInjection Z I inj incl
    obtain ⟨K, inv⟩ := ZF.exists_inverseBijection Z I bij
    have yCard := (sharp_gamma_type_zero_of_l I (values h y hy).2).1.1
    exact (ZF.cardinal_not_le_member_l I Z yCard νy
      (ZF.exists_compositionInjection Z I intoA inv.1)).elim

end YesMetaZFC.SetTheory.InnerModel
