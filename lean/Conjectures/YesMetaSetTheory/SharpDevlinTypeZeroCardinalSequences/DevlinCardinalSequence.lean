import Conjectures.YesMetaSetTheory.SharpDevlinTypeZeroCardinalSequences.DevlinCardinalTypes
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 递归选择 Devlin 的 γ 型 0 基数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sharp_zero_sequence_step_d / sharp_zero_sequence_step_m (γ b H x) in M using I :=
  ⟪b ∈ x ∧ Sharp_gamma_zero_d(γ, x) ∧
    ∀ j y, Formula.satisfies_orderedPairMem_iff(j,y,H) → y ∈ x⟫

/-- 从任意截点开始，递归选取任意给定序数长度的 γ 型 0 基数列。 -/
theoremₛ sharp_gamma_zero_sequence_l (ZC : M.Models ZFC) {γ b θ : M.Domain}
    (og : M.IsOrdinal γ) (ob : M.IsOrdinal b) (ot : M.IsOrdinal θ) :
    ∃ F, M.IsIncreasingOrdinalSequence I F θ ∧
      ∀ i x, M.PairMember I i x F → M.mem b x ∧ Sharp_gamma_zero_d I γ x := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨ω, hw⟩ := ZF.exists_omega Z
  let φ : BinarySchema 2 := {
    code := closedₛ sharp_zero_sequence_step_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ := (⟨fun _ => γ, fun _ => γ⟩ : Env M 1).push b
  have sat H x : φ.denote ρ H x ↔ Sharp_zero_sequence_step_d I γ b H x :=
    readₛ sharp_zero_sequence_step_sat_l I Z.1 ..
  have row {i H j x : M.Domain} (run : M.IsRecursiveSequence I (φ.denote ρ) H i)
      (jx : M.PairMember I j x H) :
      ∃ R, M.IsRestrictionOf I R H j ∧ Sharp_zero_sequence_step_d I γ b R x := by
    have ji := (run.1.2.2 j).mpr ⟨x, jx⟩
    obtain ⟨R, restriction, value⟩ := run.2 j ji x jx
    exact ⟨R, restriction, (sat R x).mp value⟩
  have extend i H (_hi : M.mem i θ) (run : M.IsRecursiveSequence I (φ.denote ρ) H i) :
      ∃ x, φ.denote ρ H x := by
    obtainₛ R, range := ⟪ranₛ(H)⟫ via run.1.2
    obtainₛ B, singleton := ⟪{b}⟫
    obtainₛ T, pair := ⟪{R, B}⟫
    obtain ⟨a, oa, bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) T
    have ba := bound B ((pair B).mpr (Or.inr rfl)) b ((singleton b).mpr rfl) ob
    obtain ⟨x, ax, typed⟩ := sharp_gamma_zero_unbounded_l I ZC og oa
    have ox := typed.1.1.1
    refine ⟨x, (sat H x).mpr ⟨ox.transitive a ax b ba, typed, fun j y jy => ?_⟩⟩
    obtain ⟨_, _, h⟩ := row run jy
    have ya := bound R ((pair R).mpr (Or.inl rfl)) y ((range y).mpr ⟨j, jy⟩) h.2.1.1.1.1
    exact ox.transitive a ax y ya
  obtain ⟨F, run⟩ := ZFC.transfinite_dependent_choice_l I ZC hw ot φ ρ extend
  have values i x (ix : M.PairMember I i x F) : M.mem b x ∧ Sharp_gamma_zero_d I γ x :=
    (row run ix).elim fun _ h => ⟨h.2.1, h.2.2.1⟩
  refine ⟨F, ⟨⟨run.1, fun i _ x ix => (values i x ix).2.1.1.1⟩, ?_⟩, values⟩
  intro i _ j _ ij x y ix jy
  obtain ⟨R, restriction, h⟩ := row run jy
  exact h.2.2 i x ((restriction.2 i x).mpr ⟨ij, ix⟩)

/-- 同一递归列在高共尾度长度上产生 γ 型 0 上确界。 -/
theoremₛ sharp_gamma_zero_sequence_limit_l (ZC : M.Models ZFC) {γ b θ μ : M.Domain}
    (ob : M.IsOrdinal b) (cf : M.IsCofinality I μ θ) (high : M.mem γ μ) :
    ∃ F κ, M.IsIncreasingOrdinalSequence I F θ ∧ M.IsOrdinalSequenceLimit I κ F θ ∧
      (∀ i x, M.PairMember I i x F → M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      M.mem b κ ∧ Sharp_gamma_zero_d I γ κ := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨_, indices⟩ := cf.hasCofinalSequence
  have lim := indices.isLimitOrdinal
  obtain ⟨F, inc, values⟩ := sharp_gamma_zero_sequence_l I ZC (cf.isCardinal.1.mem high) ob lim.1
  obtainₛ R, range := ⟪ranₛ(F)⟫ via inc.1.1.2
  obtainₛ κ, union := ⟪⋃R⟫
  have ord := Structure.IsOrdinal.of_union (ZF.modelsKP Z) union (fun x hx => by
    obtain ⟨i, ix⟩ := (range x).mp hx
    exact (values i x ix).2.1.1.1)
  have sup : M.IsOrdinalSequenceLimit I κ F θ := ⟨ord, inc.1, R, range, union⟩
  obtain ⟨i, hi⟩ := lim.2.1
  obtain ⟨x, ix⟩ := (inc.1.1.2.2 i).mp hi
  exact ⟨F, κ, inc, sup, values, (union b).mpr ⟨x, (range x).mpr ⟨i, ix⟩, (values i x ix).1⟩,
    sharp_gamma_zero_limit_l I Z cf high inc sup (fun i x ix => (values i x ix).2)⟩

end YesMetaZFC.SetTheory.InnerModel
