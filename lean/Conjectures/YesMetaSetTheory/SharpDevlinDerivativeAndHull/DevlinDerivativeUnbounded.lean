import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeGrowth
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeCapacity
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeClub

/-! # Devlin γ 型首导集的全局无界性

增长列的上确界以下若只有较小基数个零型点，就在共尾列中取一个超过该基数的点。
下一项的零型前缀使这个较大基数单射到较小基数，产生矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 高共尾度增长列的上确界，其零型前缀具有上确界本身的基数。 -/
theoremₛ sharp_gamma_zero_dense_limit_l (ZC : M.Models ZFC) {γ b η μ : M.Domain}
    (og : M.IsOrdinal γ) (ob : M.IsOrdinal b)
    (cf : M.IsCofinality I μ η) (high : M.mem γ μ) :
    ∃ κ A, M.mem b κ ∧ Sharp_gamma_zero_d I γ κ ∧
      (∀ z, M.mem z A ↔ M.mem z κ ∧ M.mem b z ∧ Sharp_gamma_zero_d I γ z) ∧
      M.CardinalLessOrEqual I κ A := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  obtain ⟨_, indices⟩ := cf.hasCofinalSequence
  have lim := indices.isLimitOrdinal
  obtain ⟨S, inc, values, grows⟩ := sharp_gamma_zero_dense_sequence_l I ZC og ob lim.1
  obtainₛ R, range := ⟪ranₛ(S)⟫ via inc.1.1.2
  obtainₛ κ, union := ⟪⋃R⟫
  have oκ := Structure.IsOrdinal.of_union k union (fun x hx => by
    obtain ⟨i, ix⟩ := (range x).mp hx
    exact (values i x ix).2.1.1.1)
  have sup : M.IsOrdinalSequenceLimit I κ S η := ⟨oκ, inc.1, R, range, union⟩
  have typed := sharp_gamma_zero_limit_l I Z cf high inc sup (fun i x ix => (values i x ix).2)
  have inside {i x : M.Domain} (ix : M.PairMember I i x S) : M.mem x κ := by
    have hi := (inc.1.1.2.2 i).mpr ⟨x, ix⟩
    obtain ⟨j, hj, ij⟩ := lim.2.2 i hi
    obtain ⟨y, jy⟩ := (inc.1.1.2.2 j).mp hj
    exact (union x).mpr ⟨y, (range y).mpr ⟨j, jy⟩, inc.2 i hi j hj ij x y ix jy⟩
  obtain ⟨i, hi⟩ := lim.2.1
  obtain ⟨x, ix⟩ := (inc.1.1.2.2 i).mp hi
  have bκ := oκ.transitive x (inside ix) b (values i x ix).1
  obtain ⟨A, cut, _⟩ := sharp_gamma_zero_tail_exists_l I Z κ γ b
  have sub : M.MemberSubset A κ := fun z hz => ((cut z).mp hz).1
  obtain ⟨ν, G, card, bij⟩ := ZF.bounded_cardinal_l I Z oκ
    (ZF.exists_inclusionInjection Z I sub)
  refine ⟨κ, A, bκ, typed, cut, ?_⟩
  rcases KP.ordinal_trichotomy_l k oκ card.1 with same | low | νκ
  · subst ν
    exact ⟨G, bij.1⟩
  · obtain ⟨J, incl⟩ := ZF.exists_inclusionInjection Z I (card.1.transitive κ low)
    exact ZF.exists_compositionInjection Z I incl bij.1
  · obtain ⟨x, xR, νx⟩ := (union ν).mp νκ
    obtain ⟨i, ix⟩ := (range x).mp xR
    have hi := (inc.1.1.2.2 i).mpr ⟨x, ix⟩
    obtain ⟨j, hj, ij⟩ := lim.2.2 i hi
    obtain ⟨y, jy⟩ := (inc.1.1.2.2 j).mp hj
    obtain ⟨B, pref, large⟩ := grows i j x y ij ix jy
    have BA : M.MemberSubset B A := fun z hz => by
      obtain ⟨zy, bz, ztyped⟩ := (pref z).mp hz
      exact (cut z).mpr ⟨oκ.transitive y (inside jy) z zy, bz, ztyped⟩
    obtain ⟨J, inject⟩ := large
    obtain ⟨K, incl⟩ := ZF.exists_inclusionInjection Z I BA
    obtain ⟨L, intoA⟩ := ZF.exists_compositionInjection Z I inject incl
    obtain ⟨P, inverse⟩ := ZF.exists_inverseBijection Z I bij
    exact (ZF.cardinal_not_le_member_l I Z (values i x ix).2.1.1 νx
      (ZF.exists_compositionInjection Z I intoA inverse.1)).elim

/-- 任意截点以上都有零型点，其以下的完整零型尾集与它等势。 -/
theoremₛ sharp_gamma_first_prefix_unbounded_l (ZC : M.Models ZFC) {γ b : M.Domain}
    (og : M.IsOrdinal γ) (ob : M.IsOrdinal b) :
    ∃ κ A, M.mem b κ ∧ Sharp_gamma_zero_d I γ κ ∧
      (∀ z, M.mem z A ↔ M.mem z κ ∧ M.mem b z ∧ Sharp_gamma_zero_d I γ z) ∧
      M.CardinalLessOrEqual I κ A := by
  obtain ⟨η, _, typed⟩ := sharp_gamma_zero_unbounded_l I ZC og ob
  obtain ⟨μ, high, cf⟩ := typed.2
  exact sharp_gamma_zero_dense_limit_l I ZC og ob cf high

/-- 在任意下界以上取得首导集点。历史以 γ 为固定截点，零行保留
    原文的全部零型点。顶行的实际 κ 点产生其零行前缀及连续共尾枚举。 -/
theoremₛ sharp_gamma_first_derivative_unbounded_l (ZC : M.Models ZFC)
    {γ b i₀ i₁ : M.Domain} (og : M.IsOrdinal γ) (ob : M.IsOrdinal b)
    (zero : ∀ x, ¬ M.mem x i₀) (step : M.SuccessorOf i₁ i₀) :
    ∃ κ τ χ U F V W, M.mem b κ ∧ Sharp_gamma_zero_d I γ κ ∧
      M.SuccessorOf τ i₁ ∧ M.SuccessorOf χ κ ∧ M.IsOrdinal χ ∧
      (∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ x ∧ Sharp_gamma_zero_d I γ x) ∧
      SharpTailHistory_d I τ U F ∧ M.PairMember I i₀ V F ∧ M.PairMember I i₁ W F ∧ M.mem κ W ∧
      ∃ A r μ f R,
        (∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x κ) ∧ Or_subset_rank_d I A κ r ∧
        M.IsCofinalSubset A κ ∧ M.IsCofinality I μ κ ∧ M.mem γ μ ∧
        M.IsCofinalOrdinalSequence I f μ κ ∧ M.IsContinuousOrdinalSequence I f μ ∧
        M.IsRangeOf I R f ∧ Ideal.Oc_club_d κ R ∧
        (∀ k x, M.PairMember I k x f → ¬ M.IsLimitOrdinal k → M.mem x A) ∧
        ∀ k x ν, M.PairMember I k x f → M.IsCofinality I ν k → M.mem γ ν → M.mem x A := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  obtain ⟨κ, A, bκ, typed, cut, large⟩ := sharp_gamma_first_prefix_unbounded_l I ZC og ob
  have γκ := sharp_gamma_zero_above_l I Z typed
  obtain ⟨B, pref, _⟩ := sharp_gamma_zero_tail_exists_l I Z κ γ γ
  have sub : M.MemberSubset A B := fun x hx => by
    obtain ⟨xκ, _, xTyped⟩ := (cut x).mp hx
    exact (pref x).mpr ⟨xκ, sharp_gamma_zero_above_l I Z xTyped, xTyped⟩
  obtain ⟨J, inclusion⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨G, injection⟩ := large
  have fullLarge := ZF.exists_compositionInjection Z I injection inclusion
  have o₁ := KP.successor_isOrdinal k (Structure.IsOrdinal.of_no_members zero) step
  obtain ⟨τ, χ, U, F, W, length, bound, oχ, base, history, top⟩ :=
    sharp_gamma_derivative_frame_l I Z (γ := γ) (b := γ) o₁ typed.1.1.1
  have i₀τ := history.sequence.1.transitive i₁ length.predecessor_mem i₀ step.predecessor_mem
  obtain ⟨V, root⟩ := (history.sequence.2.2 i₀).mp i₀τ
  have atRoot (x : M.Domain) := history.root_l zero root x
  have point : M.mem κ W := by
    apply (history.successor_l Z step root top κ).mpr
    refine ⟨(atRoot κ).mpr ((base κ).mpr ⟨bound.predecessor_mem, γκ, typed⟩), B, ?_, fullLarge⟩
    intro x
    refine (pref x).trans ⟨fun h => ?_, fun h => ?_⟩
    · exact ⟨(atRoot x).mpr ((base x).mpr
        ⟨oχ.transitive κ bound.predecessor_mem x h.1, h.2⟩), h.1⟩
    · exact ⟨h.2, ((base x).mp ((atRoot x).mp h.1)).2⟩
  exact ⟨κ, τ, χ, U, F, V, W, bκ, typed, length, bound, oχ, base, history, root, top, point,
    SharpTailHistory_d.derivative_prefix_club_l I Z history oχ base step.predecessor_mem root top point⟩

/-- 原文的 γ 型 1 基数全局无界。完整零型前缀带有内部双射，
    所需首行指标和历史均在证明内实际构造。 -/
theoremₛ sharp_gamma_first_type_unbounded_l (ZC : M.Models ZFC) {γ b : M.Domain}
    (og : M.IsOrdinal γ) (ob : M.IsOrdinal b) :
    ∃ κ A G, M.mem b κ ∧ Sharp_gamma_zero_d I γ κ ∧
      (∀ x, M.mem x A ↔ M.mem x κ ∧ Sharp_gamma_zero_d I γ x) ∧
      M.IsSetBijectionFromTo I G κ A ∧ M.IsCofinalSubset A κ := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  obtain ⟨i₀, zero⟩ := KP.exists_empty k
  obtain ⟨i₁, step⟩ := KP.exists_successor k i₀
  obtain ⟨κ, τ, χ, U, F, V, W, bκ, typed, _, bound, oχ, base, history, root, _, _,
      A, r, μ, f, R, cut, rank, cofinal, _⟩ :=
    sharp_gamma_first_derivative_unbounded_l I ZC og ob zero step
  obtain ⟨G, bij⟩ := ZF.exists_inverseBijection Z I rank.2.1
  have atRoot (x : M.Domain) := history.root_l zero root x
  refine ⟨κ, A, G, bκ, typed, ?_, bij, cofinal⟩
  intro x
  refine (cut x).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨h.2, ((base x).mp ((atRoot x).mp h.1)).2.2⟩
  · exact ⟨(atRoot x).mpr ((base x).mpr
      ⟨oχ.transitive κ bound.predecessor_mem x h.1,
        sharp_gamma_zero_above_l I Z h.2, h.2⟩), h.1⟩

end YesMetaZFC.SetTheory.InnerModel
