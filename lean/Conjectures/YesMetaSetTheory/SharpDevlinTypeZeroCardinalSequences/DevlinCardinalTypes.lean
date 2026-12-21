import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailSet
import YesMetaZFC.SetTheory.Card.Aleph.Index
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Cofinality.NormalFunction
import YesMetaZFC.SetTheory.Card.Cofinality.RegularLength
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Ideal.Club

/-! # Devlin 第 V 章 §4 的 γ 型 0 基数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 任意序数上方都有 γ 型 0 基数。极限指标取同时超过给定界和 γ 的正则基数。 -/
theoremₛ sharp_gamma_zero_unbounded_l (ZC : M.Models ZFC) {γ a : M.Domain}
    (og : M.IsOrdinal γ) (oa : M.IsOrdinal a) :
    ∃ κ, M.mem a κ ∧ Sharp_gamma_zero_d I γ κ := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨ω, hw⟩ := ZF.exists_omega Z
  obtainₛ B, union := ⟪a ∪ γ⟫
  obtainₛ D, bound := ⟪B ∪ ω⟫
  obtain ⟨μ, hartogs⟩ := ZF.exists_hartogsNumber Z I D
  have above {x : M.Domain} (ox : M.IsOrdinal x) (sub : M.MemberSubset x D) : M.mem x μ :=
    (hartogs.2 x ox).mpr (ZF.exists_inclusionInjection Z I sub)
  have aμ := above oa fun x hx => (bound x).mpr (.inl ((union x).mpr (.inl hx)))
  have γμ := above og fun x hx => (bound x).mpr (.inl ((union x).mpr (.inr hx)))
  have ωμ := above (hw.isOrdinal (ZF.modelsKP Z)) fun x hx => (bound x).mpr (.inr hx)
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨hartogs.isCardinal Z I, ZF.exists_inclusionInjection Z I (hartogs.1.transitive ω ωμ)⟩
  obtain ⟨σ, next⟩ := ZF.exists_hartogsNumber Z I μ
  have μσ := (next.2 μ hartogs.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have reg := ZFC.hartogs_regular_l I ZC hw inf next
  have wc := ZF.omega_cardinal_l I Z hw
  obtain ⟨κ, aleph, _⟩ := ZF.aleph_existsUnique Z I ω reg.isCardinal.1
  have card := ZF.aleph_limit_cardinal_l I Z wc reg.isLimitOrdinal aleph
  obtain ⟨F, cofinal, _⟩ := ZF.aleph_limit_cofinal_l I Z wc reg.isLimitOrdinal aleph
  have cf := cf_regular_length_l I ZC reg cofinal
  have aσ := next.1.transitive μ μσ a aμ
  have aκ : M.mem a κ := (ZF.aleph_index_le_l I Z wc reg.isCardinal.1 aleph).elim
    (fun e => e ▸ aσ) (fun sκ => card.1.1.transitive σ sκ a aσ)
  exact ⟨κ, aκ, card, σ, next.1.transitive μ μσ γ γμ, cf⟩

/-- 在共尾度超过 γ 的序数中，共尾的 γ 型 0 子集给出极限基数性质。 -/
theoremₛ sharp_gamma_zero_of_cofinal_subset_l (Z : M.Models ZF) {γ κ μ A : M.Domain}
    (cf : M.IsCofinality I μ κ) (threshold : M.mem γ μ) (cofinal : M.IsCofinalSubset A κ)
    (values : ∀ x, M.mem x A → Sharp_gamma_zero_d I γ x) : Sharp_gamma_zero_d I γ κ := by
  have cards x (hx : M.mem x A) : M.IsCardinal I x := (values x hx).1.1
  refine ⟨⟨Structure.IsUnionOf.isCardinal_of_members Z I cofinal.2.2 cards, ?_⟩, μ, threshold, cf⟩
  intro a ha
  obtain ⟨x, hx, ax⟩ := (cofinal.2.2 a).mp ha
  exact ⟨x, cofinal.2.1 x hx, cards x hx, ax⟩

/-- γ 型 0 基数对严格递增且指标共尾度大于 γ 的实际序列上确界闭合。 -/
theoremₛ sharp_gamma_zero_limit_l (Z : M.Models ZF) {γ θ κ μ F : M.Domain}
    (cfθ : M.IsCofinality I μ θ) (threshold : M.mem γ μ)
    (inc : M.IsIncreasingOrdinalSequence I F θ) (sup : M.IsOrdinalSequenceLimit I κ F θ)
    (values : ∀ i x, M.PairMember I i x F → Sharp_gamma_zero_d I γ x) :
    Sharp_gamma_zero_d I γ κ := by
  obtain ⟨_, sequence⟩ := cfθ.hasCofinalSequence
  have sequenceLimit := sequence.isLimitOrdinal
  obtain ⟨R, range, union⟩ := sup.2.2
  have inside : M.MemberSubset R κ := by
    intro x hx
    obtain ⟨i, ix⟩ := (range x).mp hx
    have hi := (inc.1.1.2.2 i).mpr ⟨x, ix⟩
    obtain ⟨j, hj, ij⟩ := sequenceLimit.2.2 i hi
    obtain ⟨y, jy⟩ := (inc.1.1.2.2 j).mp hj
    exact (union x).mpr ⟨y, (range y).mpr ⟨j, jy⟩, inc.2 i hi j hj ij x y ix jy⟩
  obtain ⟨i, hi⟩ := sequenceLimit.2.1
  obtain ⟨x, ix⟩ := (inc.1.1.2.2 i).mp hi
  have klim : M.IsLimitOrdinal κ := ⟨sup.1, ⟨x, inside x ((range x).mpr ⟨i, ix⟩)⟩,
    fun a ha => ((union a).mp ha).imp fun y hy => ⟨inside y hy.1, hy.2⟩⟩
  have nondecreasing : M.IsCofinalNondecreasingOrdinalSequence I F θ κ :=
    ⟨klim, ⟨inc.1, fun i hi j hj ij x y ix jy => .inr (inc.2 i hi j hj ij x y ix jy)⟩,
      sup, fun i _ x ix => inside x ((range x).mpr ⟨i, ix⟩)⟩
  obtain ⟨ν, cfκ⟩ := ZF.cofinality_exists_l I Z klim
  have same := nondecreasing.cofinality_eq_lengthCofinality Z I cfθ cfκ
  apply sharp_gamma_zero_of_cofinal_subset_l I Z cfκ (same ▸ threshold) ⟨klim, inside, union⟩
  intro x hx
  obtain ⟨i, ix⟩ := (range x).mp hx
  exact values i x ix

/-- 截尾零级在共尾度超过 γ 的内部累积点处闭合。 -/
theoremₛ sharp_gamma_zero_tail_acc_l (Z : M.Models ZF) {γ κ b U α μ : M.Domain}
    (base : ∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x)
    (aκ : M.mem α κ) (cf : M.IsCofinality I μ α) (threshold : M.mem γ μ)
    (acc : Ideal.Oc_acc_d U α) : M.mem α U := by
  obtainₛ A, cutSpec := ⟪x ∈ α | x ∈ U⟫
  obtain ⟨_, sequence⟩ := cf.hasCofinalSequence
  have lim := sequence.isLimitOrdinal
  have sub : M.MemberSubset A α := fun x hx => ((cutSpec x).mp hx).1
  have cofinal : M.IsCofinalSubset A α := ⟨lim, sub, fun x =>
    ⟨fun hx => (acc.2 x hx).imp fun y hy => ⟨(cutSpec y).mpr ⟨hy.1, hy.2.2⟩, hy.2.1⟩,
      fun ⟨y, hy, xy⟩ => lim.1.transitive y (sub y hy) x xy⟩⟩
  have typed := sharp_gamma_zero_of_cofinal_subset_l I Z cf threshold cofinal
    (fun x hx => ((base x).mp ((cutSpec x).mp hx).2).2.2)
  obtain ⟨y, yα, yU⟩ := acc.1
  exact (base α).mpr ⟨aκ, lim.1.transitive y yα b ((base y).mp yU).2.1, typed⟩

end YesMetaZFC.SetTheory.InnerModel
