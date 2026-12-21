import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeUnbounded
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinDerivativeSuccessor
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinDerivativeLimit

/-! # Devlin V.4.2 的一般类型无界性与 ω₁ 顶行 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sharp_type_unbounded_d / sharp_type_unbounded_m (γ i) in M using I :=
  ⟪∀ a, Formula.satisfies_isOrdinal_iff(a) → ∃ x, a ∈ x ∧ Sharp_gamma_type_d(γ, i, x)⟫

/-- 每个内部序数指标处的 γ 型基数构成无界类。 -/
theoremₛ sharp_gamma_type_unbounded_l (ZC : M.Models ZFC) {γ θ : M.Domain}
    (og : M.IsOrdinal γ) (oθ : M.IsOrdinal θ) :
    ∀ b, M.IsOrdinal b → ∃ κ, M.mem b κ ∧ Sharp_gamma_type_d I γ θ κ := by
  let Z := ZFC.models_zf_l ZC
  obtainₛ D, counterexamples := ⟪i ∈ θ | ¬ Sharp_type_unbounded_d(γ, i)⟫ using I
  have progressive : ∀ j, M.IsOrdinal j →
      (∀ i, M.mem i j → Sharp_type_unbounded_d I γ i) → Sharp_type_unbounded_d I γ j := by
    intro j oj previous b ob
    rcases Structure.IsOrdinal.classify Z.1 oj with empty | successor | limit
    · obtain ⟨κ, bκ, typed⟩ := sharp_gamma_zero_unbounded_l I ZC og ob
      exact ⟨κ, bκ, (sharp_gamma_type_root_l I Z empty).mpr typed⟩
    · obtain ⟨i, oi, step⟩ := successor
      by_cases root : ∀ a, ¬ M.mem a i
      · obtain ⟨κ, A, F, bκ, typed, cut, bij, _⟩ := sharp_gamma_first_type_unbounded_l I ZC og ob
        have same (x : M.Domain) := sharp_gamma_type_root_l I Z (γ := γ) (x := x) root
        exact ⟨κ, bκ, (sharp_gamma_type_successor_l I Z oi typed.1.1.1 step).mpr
          ⟨(same κ).mpr typed, A, fun x => (cut x).trans (and_congr Iff.rfl (same x).symm), F, bij.1⟩⟩
      · obtain ⟨η, _, ηtyped⟩ := sharp_gamma_zero_unbounded_l I ZC og ob
        obtain ⟨μ, high, cf⟩ := ηtyped.2
        obtain ⟨_, κ, _, _, bκ, typed, _, _⟩ := sharp_gamma_type_successor_growth_l I ZC oi ob step cf high
          (previous i step.predecessor_mem)
        exact ⟨κ, bκ, typed⟩
    · obtain ⟨η, _, ηtyped⟩ := sharp_gamma_zero_unbounded_l I ZC og ob
      obtain ⟨μ, high, cf⟩ := ηtyped.2
      obtain ⟨_, κ, _, _, bκ, typed, _⟩ :=
        sharp_gamma_type_limit_growth_l I ZC limit ob cf high previous
      exact ⟨κ, bκ, typed⟩
  exact oθ.induction (Sharp_type_unbounded_d I γ) ⟨D, counterexamples⟩ progressive

/-- 在已选定的类型点上重新打开原历史的顶行。 -/
theoremₛ sharp_gamma_type_frame_l (Z : M.Models ZF) {γ θ κ : M.Domain}
    (typed : Sharp_gamma_type_d I γ θ κ) :
    ∃ τ χ U F W, M.SuccessorOf τ θ ∧ M.SuccessorOf χ κ ∧ M.IsOrdinal χ ∧
      (∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ x ∧ Sharp_gamma_zero_d I γ x) ∧
      SharpTailHistory_d I τ U F ∧ M.PairMember I θ W F ∧ M.mem κ W := by
  have oκ := (sharp_gamma_type_zero_of_l I typed).1.1.1
  obtain ⟨τ, χ, U, F, W, sτ, sχ, base, graph, top, point⟩ := typed
  exact ⟨τ, χ, U, F, W, sτ, sχ, KP.successor_isOrdinal (ZF.modelsKP Z) oκ sχ,
    base, ⟨graph.1, graph.2⟩, top, point⟩

/-- V.4.3 可在任意指定下界以上选取 V.4.2 所用的实际 ω₁ 型顶部。 -/
theoremₛ sharp_gamma_omegaOne_type_unbounded_l (ZC : M.Models ZFC)
    {ω γ b : M.Domain} (hw : M.IsOmega ω) (og : M.IsOrdinal γ) (ob : M.IsOrdinal b) :
    ∃ θ κ, M.IsHartogsNumber I θ ω ∧ M.IsLimitOrdinal θ ∧ M.mem ω κ ∧
      M.mem b κ ∧ Sharp_gamma_type_d I γ θ κ := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  obtain ⟨θ, hartogs⟩ := ZF.exists_hartogsNumber Z I ω
  have ωω : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have infinite : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I Z hw, ωω⟩
  have limit := (ZFC.hartogs_regular_l I ZC hw infinite hartogs).isLimitOrdinal
  obtainₛ A, one := ⟪{ω, b}⟫
  obtainₛ B, two := ⟪{A}⟫
  obtain ⟨a, oa, bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) B
  have AB := (two A).mpr rfl
  have ωa := bound A AB ω ((one ω).mpr (.inl rfl)) (hw.isOrdinal k)
  have ba := bound A AB b ((one b).mpr (.inr rfl)) ob
  obtain ⟨κ, aκ, typed⟩ := sharp_gamma_type_unbounded_l I ZC og limit.1 a oa
  have oκ := (sharp_gamma_type_zero_of_l I typed).1.1.1
  exact ⟨θ, κ, hartogs, limit, oκ.transitive a aκ ω ωa, oκ.transitive a aκ b ba, typed⟩

/-- 为 V.4.3 的下一基数及嵌入构造取得同一个实际顶部、指标和原历史。 -/
theoremₛ sharp_gamma_omegaOne_frame_above_l (ZC : M.Models ZFC)
    {ω γ b : M.Domain} (hw : M.IsOmega ω) (og : M.IsOrdinal γ) (ob : M.IsOrdinal b) :
    ∃ θ κ τ χ U F W, M.IsHartogsNumber I θ ω ∧ M.IsLimitOrdinal θ ∧ M.mem ω κ ∧
      M.mem b κ ∧ Sharp_gamma_type_d I γ θ κ ∧
      M.SuccessorOf τ θ ∧ M.SuccessorOf χ κ ∧ M.IsOrdinal χ ∧
      (∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ x ∧ Sharp_gamma_zero_d I γ x) ∧
      SharpTailHistory_d I τ U F ∧ M.PairMember I θ W F ∧ M.mem κ W ∧
      ∃ Λ, M.IsCardinalSuccessor I Λ κ ∧ M.IsRegularCardinal I Λ ∧ M.mem γ Λ := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨θ, κ, hartogs, limit, ωκ, bκ, typed⟩ := sharp_gamma_omegaOne_type_unbounded_l I ZC hw og ob
  obtain ⟨τ, χ, U, F, W, sτ, sχ, oχ, base, history, top, point⟩ := sharp_gamma_type_frame_l I Z typed
  have zero := sharp_gamma_type_zero_of_l I typed
  obtain ⟨Λ, succ, _⟩ := ZF.cardinalSuccessor_existsUnique Z I zero.1.1.1
  have infinite : M.IsInfiniteCardinal I ω κ :=
    ⟨zero.1.1, ZF.exists_inclusionInjection Z I (zero.1.1.1.transitive ω ωκ)⟩
  exact ⟨θ, κ, τ, χ, U, F, W, hartogs, limit, ωκ, bκ, typed, sτ, sχ, oχ, base, history, top, point,
    Λ, succ, ZFC.cardinal_succ_regular_l I ZC hw infinite succ,
    succ.1.1.transitive κ succ.2.1 γ (sharp_gamma_zero_above_l I Z zero)⟩

end YesMetaZFC.SetTheory.InnerModel
