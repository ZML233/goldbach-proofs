import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailHistory
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # Devlin 第 V 章 §4 的 γ 型 1 前缀 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 对含有零级的实际尾集历史，读取首个后继级中每个点的共尾前缀及其内部双射。 -/
theoremₛ SharpTailHistory_d.first_prefix_l (Z : M.Models ZF) {θ U F κ γ b i j U₀ U₁ : M.Domain}
    (history : SharpTailHistory_d I θ U F)
    (ord : M.IsOrdinal κ)
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (zero : ∀ x, ¬ M.mem x i) (step : M.SuccessorOf j i)
    (iU₀ : M.PairMember I i U₀ F) (jU₁ : M.PairMember I j U₁ F) (α : M.Domain) :
    M.mem α U₁ ↔
      M.mem α U ∧ ∃ A G,
        (∀ x, M.mem x A ↔ M.mem x α ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
        M.IsSetBijectionFromTo I G α A ∧ M.IsCofinalSubset A α := by
  have root x := history.root_l zero iU₀ x
  have read := history.successor_l Z step iU₀ jU₁ α
  constructor
  · intro hα
    obtain ⟨h₀, A, exactPrefix, large⟩ := read.mp hα
    have hU := (root α).mp h₀
    have hακ := ((base α).mp hU).1
    have typed := ((base α).mp hU).2.2
    have prefixSpec x :
        M.mem x A ↔ M.mem x α ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x := by
      constructor
      · intro hx
        obtain ⟨xU₀, xα⟩ := (exactPrefix x).mp hx
        exact ⟨xα, ((base x).mp ((root x).mp xU₀)).2⟩
      · rintro ⟨xα, bx, typedX⟩
        have xκ := ord.transitive α hακ x xα
        exact (exactPrefix x).mpr ⟨(root x).mpr ((base x).mpr ⟨xκ, bx, typedX⟩), xα⟩
    have sub : M.MemberSubset A α := fun x hx => ((prefixSpec x).mp hx).1
    obtain ⟨G, bij⟩ := ZF.equinumerous_of_cardinalLessOrEqual Z I large
      (ZF.exists_inclusionInjection Z I sub)
    obtain ⟨_, _, cf⟩ := typed.2
    obtain ⟨_, sequence⟩ := cf.hasCofinalSequence
    rcases Structure.bounded_or_cofinalSubset Z sequence.isLimitOrdinal sub with bounded | cofinal
    · obtain ⟨d, dα, upper⟩ := bounded.exists_bound
      obtain ⟨e, eα, de⟩ := sequence.isLimitOrdinal.2.2 d dα
      have inside : M.MemberSubset A e := fun x hx =>
        (upper x hx).elim (fun same => same.symm ▸ de)
          (fun xd => (sequence.isLimitOrdinal.1.mem eα).transitive d de x xd)
      obtain ⟨J, inj⟩ := ZF.exists_inclusionInjection Z I inside
      exact (ZF.cardinal_not_le_member_l I Z typed.1.1 eα
        (ZF.exists_compositionInjection Z I bij.1 inj)).elim
    · exact ⟨hU, A, G, prefixSpec, bij, cofinal⟩
  · rintro ⟨hU, A, G, prefixSpec, bij, _⟩
    have hακ := ((base α).mp hU).1
    refine read.mpr ⟨(root α).mpr hU, A, fun x => ?_, ⟨G, bij.1⟩⟩
    constructor
    · intro hx
      obtain ⟨xα, bx, typed⟩ := (prefixSpec x).mp hx
      have xκ := ord.transitive α hακ x xα
      exact ⟨(root x).mpr ((base x).mpr ⟨xκ, bx, typed⟩), xα⟩
    · rintro ⟨xU₀, xα⟩
      exact (prefixSpec x).mpr ⟨xα, ((base x).mp ((root x).mp xU₀)).2⟩

/-- 用 γ 型 0 集合启动递归，并从同一历史取出首个导集的精确成员判据。 -/
theoremₛ sharp_gamma_first_level_exists_l (Z : M.Models ZF) {θ κ γ b i j : M.Domain}
    (length : M.IsOrdinal θ) (ord : M.IsOrdinal κ) (zero : ∀ x, ¬ M.mem x i)
    (step : M.SuccessorOf j i) (hj : M.mem j θ) :
    ∃ U F U₀ U₁, SharpTailHistory_d I θ U F ∧
      (∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      M.PairMember I i U₀ F ∧ M.PairMember I j U₁ F ∧
      ∀ α, M.mem α U₁ ↔ M.mem α U ∧ ∃ A G,
        (∀ x, M.mem x A ↔ M.mem x α ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
        M.IsSetBijectionFromTo I G α A ∧ M.IsCofinalSubset A α := by
  obtain ⟨U, F, base, history⟩ := sharp_gamma_tail_history_l I Z length κ γ b
  have hi := length.transitive j hj i step.predecessor_mem
  obtain ⟨U₀, iU₀⟩ := (history.sequence.2.2 i).mp hi
  obtain ⟨U₁, jU₁⟩ := (history.sequence.2.2 j).mp hj
  exact ⟨U, F, U₀, U₁, history, base, iU₀, jU₁,
    fun α => SharpTailHistory_d.first_prefix_l I Z history ord base zero step iU₀ jU₁ α⟩

end YesMetaZFC.SetTheory.InnerModel
