import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinDerivativeTypes
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 内部增长列及其实际共尾上确界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 旧图的序数值与给定截点同有一个内部严格序数上界。 -/
theoremₛ sharp_derivative_previous_bound_l (Z : M.Models ZF) {H b : M.Domain}
    (graph : M.IsSetFunction I H) (ob : M.IsOrdinal b) :
    ∃ a, M.IsOrdinal a ∧ M.mem b a ∧
      ∀ j x, M.PairMember I j x H → M.IsOrdinal x → M.mem x a := by
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => b⟩
  have readFirst (row first : M.Domain) :
      (BinarySchema.orderedPairFirst 𝒞).denote ρ row first ↔
        ∃ second, I.Codes row first second :=
    Formula.denote_orderedPairFirst_iff I ρ row first
  obtain ⟨A, firsts⟩ := ZF.exists_functionalImageOn Z (BinarySchema.orderedPairFirst 𝒞) ρ H
    (by
      intro row rowIn
      obtain ⟨first, second, code⟩ := graph.1 row rowIn
      exact ⟨first, (readFirst row first).mpr ⟨second, code⟩⟩)
    (by
      intro row _ x y hx hy
      obtain ⟨_, xCode⟩ := (readFirst row x).mp hx
      obtain ⟨_, yCode⟩ := (readFirst row y).mp hy
      exact (I.injective xCode yCode).1)
  have domain : M.IsDomainOf I A H := by
    intro x
    constructor
    · intro xIn
      obtain ⟨row, rowIn, read⟩ := (firsts x).mp xIn
      obtain ⟨y, code⟩ := (readFirst row x).mp read
      exact ⟨y, row, code, rowIn⟩
    · rintro ⟨y, row, code, rowIn⟩
      exact (firsts x).mpr ⟨row, rowIn, (readFirst row x).mpr ⟨y, code⟩⟩
  obtain ⟨R, range⟩ := ZF.exists_range_of_setFunction Z I graph domain
  obtainₛ B, singleton := ⟪{b}⟫
  obtainₛ D, pair := ⟪{R, B}⟫
  obtain ⟨a, oa, bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) D
  exact ⟨a, oa, bound B ((pair B).mpr (.inr rfl)) b ((singleton b).mpr rfl) ob,
    fun j x jx ox => bound R ((pair R).mpr (.inl rfl)) x ((range x).mpr ⟨j, jx⟩) ox⟩

/-- 超限依赖选择保留实际图以及每一项的真实前缀。 -/
theoremₛ sharp_derivative_growth_sequence_l (ZC : M.Models ZFC)
    {η : M.Domain} {n : Nat} (length : M.IsOrdinal η)
    (φ : BinarySchema n) (ρ : Env M n)
    (ordinal : ∀ H x, φ.denote ρ H x → M.IsOrdinal x)
    (grows : ∀ H x, φ.denote ρ H x → ∀ j y, M.PairMember I j y H → M.mem y x)
    (extend : ∀ i H, M.mem i η → M.IsRecursiveSequence I (φ.denote ρ) H i →
      ∃ x, φ.denote ρ H x) :
    ∃ S, M.IsIncreasingOrdinalSequence I S η ∧
      ∀ i x, M.PairMember I i x S →
        ∃ P, M.IsRestrictionOf I P S i ∧ φ.denote ρ P x := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨ω, hw⟩ := ZF.exists_omega Z
  obtain ⟨S, run⟩ := ZFC.transfinite_dependent_choice_l I ZC hw length φ ρ extend
  have row i x (ix : M.PairMember I i x S) :=
    run.2 i ((run.1.2.2 i).mpr ⟨x, ix⟩) x ix
  refine ⟨S, ⟨⟨run.1, fun i _ x ix => ?_⟩, ?_⟩, row⟩
  · obtain ⟨P, _, value⟩ := row i x ix
    exact ordinal P x value
  · intro i _ j _ ij x y ix jy
    obtain ⟨P, restriction, value⟩ := row j y jy
    exact grows P y value i x ((restriction.2 i x).mpr ⟨ij, ix⟩)

/-- 非零极限长度的实际递增列在其值域并上严格共尾。 -/
theoremₛ sharp_derivative_sequence_union_l (Z : M.Models ZF) {S η : M.Domain}
    (lim : M.IsLimitOrdinal η) (inc : M.IsIncreasingOrdinalSequence I S η) :
    ∃ κ, M.IsCofinalOrdinalSequence I S η κ := by
  obtainₛ R, range := ⟪ranₛ(S)⟫ via inc.1.1.2
  obtainₛ κ, union := ⟪⋃R⟫
  have ord := Structure.IsOrdinal.of_union (ZF.modelsKP Z) union (fun x hx => by
    obtain ⟨i, ix⟩ := (range x).mp hx
    exact inc.1.2 i ((inc.1.1.2.2 i).mpr ⟨x, ix⟩) x ix)
  have inside : M.MemberSubset R κ := by
    intro x hx
    obtain ⟨i, ix⟩ := (range x).mp hx
    have hi := (inc.1.1.2.2 i).mpr ⟨x, ix⟩
    obtain ⟨j, hj, ij⟩ := lim.2.2 i hi
    obtain ⟨y, jy⟩ := (inc.1.1.2.2 j).mp hj
    exact (union x).mpr ⟨y, (range y).mpr ⟨j, jy⟩, inc.2 i hi j hj ij x y ix jy⟩
  obtain ⟨i, hi⟩ := lim.2.1
  obtain ⟨x, ix⟩ := (inc.1.1.2.2 i).mp hi
  have klim : M.IsLimitOrdinal κ := ⟨ord, ⟨x, inside x ((range x).mpr ⟨i, ix⟩)⟩,
    fun a ha => ((union a).mp ha).imp fun y hy => ⟨inside y hy.1, hy.2⟩⟩
  exact ⟨κ, klim, inc, ⟨ord, inc.1, R, range, union⟩,
    fun j _ y jy => inside y ((range y).mpr ⟨j, jy⟩)⟩

/-- 同一张实际增长图保持原长度的共尾度。 -/
theoremₛ sharp_derivative_sequence_cofinality_l (Z : M.Models ZF)
    {S η κ μ : M.Domain} (seq : M.IsCofinalOrdinalSequence I S η κ)
    (cf : M.IsCofinality I μ η) : M.IsCofinality I μ κ := by
  have nondecreasing : M.IsCofinalNondecreasingOrdinalSequence I S η κ :=
    ⟨seq.isLimitOrdinal,
      ⟨seq.isIncreasing.1, fun a ha b hb ab x y ax by' =>
        Or.inr (seq.isIncreasing.2 a ha b hb ab x y ax by')⟩,
      seq.isLimit, seq.2.2.2⟩
  obtain ⟨ν, cfκ⟩ := ZF.cofinality_exists_l I Z seq.isLimitOrdinal
  exact (nondecreasing.cofinality_eq_lengthCofinality Z I cf cfκ).symm ▸ cfκ

private set_predicate Sharp_type_step_d / sharp_type_step_m (γ i b H x) in M using I :=
  ⟪b ∈ x ∧ Sharp_gamma_type_d(γ, i, x) ∧
    ∀ j y, Formula.satisfies_orderedPairMem_iff(j, y, H) → y ∈ x⟫

/-- 各项均属于同一原类型的任意长度内部严格递增列。 -/
private theoremₛ sharp_gamma_type_sequence_l (ZC : M.Models ZFC)
    {γ i b η : M.Domain} (ob : M.IsOrdinal b) (length : M.IsOrdinal η)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ x, M.mem a x ∧ Sharp_gamma_type_d I γ i x) :
    ∃ S, M.IsIncreasingOrdinalSequence I S η ∧
      ∀ j x, M.PairMember I j x S → M.mem b x ∧ Sharp_gamma_type_d I γ i x := by
  let Z := ZFC.models_zf_l ZC
  let φ : BinarySchema 3 := {
    code := closedₛ sharp_type_step_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ := ((⟨fun _ => γ, fun _ => γ⟩ : Env M 1).push i).push b
  have sat H x : φ.denote ρ H x ↔ Sharp_type_step_d I γ i b H x :=
    readₛ sharp_type_step_sat_l I Z.1 ..
  have ord H x (hx : φ.denote ρ H x) : M.IsOrdinal x :=
    (sharp_gamma_type_zero_of_l I ((sat H x).mp hx).2.1).1.1.1
  have grows H x (hx : φ.denote ρ H x) := ((sat H x).mp hx).2.2
  have extend j H (_ : M.mem j η) (run : M.IsRecursiveSequence I (φ.denote ρ) H j) :
      ∃ x, φ.denote ρ H x := by
    obtain ⟨a, oa, ba, upper⟩ := sharp_derivative_previous_bound_l I Z run.1.2.1 ob
    obtain ⟨x, ax, typed⟩ := unbounded a oa
    have ox := (sharp_gamma_type_zero_of_l I typed).1.1.1
    refine ⟨x, (sat H x).mpr ⟨ox.transitive a ax b ba, typed, ?_⟩⟩
    intro l y ly
    obtain ⟨P, _, value⟩ := run.2 l ((run.1.2.2 l).mpr ⟨y, ly⟩) y ly
    exact ox.transitive a ax y (upper l y ly (ord P y value))
  obtain ⟨S, inc, row⟩ := sharp_derivative_growth_sequence_l I ZC length φ ρ ord grows extend
  refine ⟨S, inc, fun j x jx => ?_⟩
  obtain ⟨P, _, value⟩ := row j x jx
  exact ⟨((sat P x).mp value).1, ((sat P x).mp value).2.1⟩

/-- 高共尾度长度给出同一类型点及其原列到完整前缀的内部单射。 -/
theoremₛ sharp_gamma_type_dense_extension_l (ZC : M.Models ZFC)
    {γ i b η μ : M.Domain} (oi : M.IsOrdinal i) (ob : M.IsOrdinal b)
    (cf : M.IsCofinality I μ η) (high : M.mem γ μ)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ x, M.mem a x ∧ Sharp_gamma_type_d I γ i x) :
    ∃ κ A S, M.mem b κ ∧ Sharp_gamma_type_d I γ i κ ∧
      (∀ x, M.mem x A ↔ M.mem x κ ∧ Sharp_gamma_type_d I γ i x) ∧
      M.IsCofinalOrdinalSequence I S η κ ∧ M.IsSetInjectionFromTo I S η A := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨_, indices⟩ := cf.hasCofinalSequence
  have lim := indices.isLimitOrdinal
  obtain ⟨S, inc, values⟩ := sharp_gamma_type_sequence_l I ZC ob lim.1 unbounded
  obtain ⟨κ, seq⟩ := sharp_derivative_sequence_union_l I Z lim inc
  have seqFn := seq.isSetFunctionFromTo
  obtain ⟨R, range, union⟩ := seq.isLimit.2.2
  have cfκ := sharp_derivative_sequence_cofinality_l I Z seq cf
  have typed : Sharp_gamma_type_d I γ i κ := by
    apply sharp_gamma_type_acc_l I Z oi cfκ high
    intro a ha
    obtain ⟨x, xR, ax⟩ := (union a).mp ha
    obtain ⟨j, jx⟩ := (range x).mp xR
    exact ⟨x, seqFn.output_mem_of_pairMember jx, ax, (values j x jx).2⟩
  obtain ⟨j, jη⟩ := lim.2.1
  obtain ⟨x, xκ, jx⟩ := seqFn.2.2 j jη
  have bκ := seq.isLimitOrdinal.1.transitive x xκ b (values j x jx).1
  obtainₛ A, cut := ⟪x ∈ κ | Sharp_gamma_type_d(γ, i, x)⟫ using I
  have into : M.IsSetFunctionFromTo I S η A := ⟨seqFn.1, seqFn.2.1, fun j hj => by
    obtain ⟨x, xκ, jx⟩ := seqFn.2.2 j hj
    exact ⟨x, (cut x).mpr ⟨xκ, (values j x jx).2⟩, jx⟩⟩
  exact ⟨κ, A, S, bκ, typed, cut, seq, into, (seq.isSetInjectionFromTo Z I).2⟩

end YesMetaZFC.SetTheory.InnerModel
