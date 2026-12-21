import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinDerivativeGrowthSequence

/-! # 极限型的内部共尾对角列
每一步在同一个旧值界以上收集此前各型的点。下一项统一超过这些见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sharp_type_above_d / sharp_type_above_m (γ a i x) in M using I :=
  ⟪a ∈ x ∧ Sharp_gamma_type_d(γ, i, x)⟫

private set_predicate Sharp_type_limit_step_d / sharp_type_limit_step_m (γ j b H x) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(x) ∧ b ∈ x ∧
    (∀ l y, Formula.satisfies_orderedPairMem_iff(l, y, H) → y ∈ x) ∧
    ∀ i ∈ j, ∃ z ∈ x, Sharp_gamma_type_d(γ, i, z) ∧
      ∀ l y, Formula.satisfies_orderedPairMem_iff(l, y, H) → y ∈ z⟫

/-- 每一先前类型在原共尾图的上确界以下严格共尾，故该点属于该极限型。 -/
theoremₛ sharp_gamma_type_limit_growth_l (ZC : M.Models ZFC)
    {γ j b η μ : M.Domain} (lim : M.IsLimitOrdinal j) (ob : M.IsOrdinal b)
    (cf : M.IsCofinality I μ η) (high : M.mem γ μ)
    (unbounded : ∀ i, M.mem i j → ∀ a, M.IsOrdinal a →
      ∃ x, M.mem a x ∧ Sharp_gamma_type_d I γ i x) :
    ∃ S κ, M.IsCofinalOrdinalSequence I S η κ ∧ M.IsCofinality I μ κ ∧
      M.mem b κ ∧ Sharp_gamma_type_d I γ j κ ∧
      ∀ i, M.mem i j → ∀ a, M.mem a κ →
        ∃ l x z, M.PairMember I l x S ∧ M.mem z x ∧ M.mem a z ∧ Sharp_gamma_type_d I γ i z := by
  let Z := ZFC.models_zf_l ZC
  let φ : BinarySchema 3 := {
    code := closedₛ sharp_type_limit_step_m (𝒞 := 𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ := ((⟨fun _ => γ, fun _ => γ⟩ : Env M 1).push j).push b
  have sat H x : φ.denote ρ H x ↔ Sharp_type_limit_step_d I γ j b H x :=
    readₛ sharp_type_limit_step_sat_l I Z.1 ..
  have ord H x (hx : φ.denote ρ H x) : M.IsOrdinal x := ((sat H x).mp hx).1
  have grows H x (hx : φ.denote ρ H x) := ((sat H x).mp hx).2.2.1
  obtain ⟨_, indices⟩ := cf.hasCofinalSequence
  have seqLimit := indices.isLimitOrdinal
  have extend l H (_ : M.mem l η) (run : M.IsRecursiveSequence I (φ.denote ρ) H l) :
      ∃ x, φ.denote ρ H x := by
    obtain ⟨a, oa, ba, upper⟩ := sharp_derivative_previous_bound_l I Z run.1.2.1 ob
    let ψ : BinarySchema 2 := {
      code := closedₛ sharp_type_above_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest }
    let σ := (⟨fun _ => γ, fun _ => γ⟩ : Env M 1).push a
    have reads i z : ψ.denote σ i z ↔ Sharp_type_above_d I γ a i z :=
      readₛ sharp_type_above_sat_l I Z.1 ..
    obtain ⟨B, collect⟩ := ZF.collection_exists_d Z ψ σ j (by
      intro i ij
      obtain ⟨z, az, typed⟩ := unbounded i ij a oa
      exact ⟨z, (reads i z).mpr ⟨az, typed⟩⟩)
    obtainₛ A, one := ⟪{a}⟫
    obtainₛ D, pair := ⟪{B, A}⟫
    obtain ⟨x, ox, bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) D
    have ax := bound A ((pair A).mpr (.inr rfl)) a ((one a).mpr rfl) oa
    have old (p y : M.Domain) (py : M.PairMember I p y H) : M.mem y a := by
      obtain ⟨P, _, value⟩ := run.2 p ((run.1.2.2 p).mpr ⟨y, py⟩) y py
      exact upper p y py (ord P y value)
    refine ⟨x, (sat H x).mpr ⟨ox, ox.transitive a ax b ba,
      fun p y py => ox.transitive a ax y (old p y py), ?_⟩⟩
    intro i ij
    obtain ⟨z, zB, hz⟩ := collect i ij
    obtain ⟨az, typed⟩ := (reads i z).mp hz
    have oz := (sharp_gamma_type_zero_of_l I typed).1.1.1
    exact ⟨z, bound B ((pair B).mpr (.inl rfl)) z zB oz, typed,
      fun p y py => oz.transitive a az y (old p y py)⟩
  obtain ⟨S, inc, row⟩ := sharp_derivative_growth_sequence_l I ZC seqLimit.1 φ ρ ord grows extend
  obtain ⟨κ, seq⟩ := sharp_derivative_sequence_union_l I Z seqLimit inc
  have seqFn := seq.isSetFunctionFromTo
  have oκ := seq.isLimitOrdinal.1
  have cfκ := sharp_derivative_sequence_cofinality_l I Z seq cf
  obtain ⟨R, range, union⟩ := seq.isLimit.2.2
  obtain ⟨l, lη⟩ := seqLimit.2.1
  obtain ⟨x, xκ, lx⟩ := seqFn.2.2 l lη
  obtain ⟨P, _, value⟩ := row l x lx
  have hits i (ij : M.mem i j) a (aκ : M.mem a κ) :
      ∃ l x z, M.PairMember I l x S ∧ M.mem z x ∧ M.mem a z ∧ Sharp_gamma_type_d I γ i z := by
    obtain ⟨y, yR, ay⟩ := (union a).mp aκ
    obtain ⟨h, hy⟩ := (range y).mp yR
    obtain ⟨q, qη, hq⟩ := seqLimit.2.2 h (seqFn.input_mem_of_pairMember hy)
    obtain ⟨w, wκ, qw⟩ := seqFn.2.2 q qη
    obtain ⟨Q, restriction, step⟩ := row q w qw
    obtain ⟨z, zw, typed, later⟩ := ((sat Q w).mp step).2.2.2 i ij
    have yz := later h y ((restriction.2 h y).mpr ⟨hq, hy⟩)
    have zκ := oκ.transitive w wκ z zw
    exact ⟨q, w, z, qw, zw, (oκ.mem zκ).transitive y yz a ay, typed⟩
  refine ⟨S, κ, seq, cfκ, oκ.transitive x xκ b ((sat P x).mp value).2.1, ?_, hits⟩
  apply (sharp_gamma_type_limit_l I Z lim oκ).mpr
  intro i ij
  apply sharp_gamma_type_acc_l I Z (lim.1.mem ij) cfκ high
  intro a aκ
  obtain ⟨q, w, z, qw, zw, az, typed⟩ := hits i ij a aκ
  exact ⟨z, oκ.transitive w (seqFn.output_mem_of_pairMember qw) z zw, az, typed⟩

end YesMetaZFC.SetTheory.InnerModel
