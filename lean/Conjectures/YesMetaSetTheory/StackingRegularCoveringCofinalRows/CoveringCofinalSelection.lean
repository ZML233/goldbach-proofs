import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.Properties.Regularity

/-! # Stacking 3.4 中不同共尾数的选行

从原进入阶段函数分离实际指标集。较短的指标域在比较阶段中有界；反向
不等式时，沿比较阶段的短共尾列收集各初段的原指标。若每个初段的指标有界，
正则性会使整个指标序数有界。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Stacking_stage_fibre_d / stacking_stage_fibre_m (η f a U) in M :=
  ⟪∀ i, i ∈ U ↔ i ∈ η ∧ ∃ s ∈ a, Rd_entry_d(i, s, f)⟫

/-- Stacking 定理 3.4 的选段。保留原阶段函数的边，选出严格早于同一阶段的
    共尾指标集，两种共尾数不等情形均在对象模型内收集函数和集合。 -/
theoremₛ stacking_covering_stage_fibre_l {η rowHeight β ν f : M.Domain}
    (rowCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) η rowHeight) (stageCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν β)
    (different : ν ≠ η) (stages : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f η β) :
    ∃ a U, M.mem a β ∧ M.IsCofinalSubset U η ∧
      ∀ i, M.mem i U ↔ M.mem i η ∧ ∃ s, M.mem s a ∧ Rd_entry_d i s f := by
  have regular := rowCf.isRegularCardinal Z (kp_pair_l (ZF.modelsKP Z))
  have limη := regular.isLimitOrdinal
  obtain ⟨g, cofinal⟩ := stageCf.hasCofinalSequence
  have limβ := cofinal.isLimitOrdinal
  have gf := cofinal.isSetFunctionFromTo
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) stageCf.isCardinal.1 rowCf.isCardinal.1 with
    same | smallStage | smallRows
  · exact (different same).elim
  · have existsFibre (a : M.Domain) : ∃ U, Stacking_stage_fibre_d η f a U := by
      obtainₛ U, read := ⟪i ∈ η | ∃ s ∈ a, Rd_entry_d(i, s, f)⟫
      exact ⟨U, read⟩
    apply Classical.byContradiction
    intro noCofinal
    obtainₛ powers, powerSpec := ⟪𝒫(η)⟫
    obtainₛ family, ff, read := ⟪j ∈ ν ↦ U ∈ powers |
      ∃ a, Rd_entry_d(j, a, g) ∧ Stacking_stage_fibre_d(η, f, a, U)⟫ using (kp_pair_l (ZF.modelsKP Z))
    case total =>
      intro j jν
      obtain ⟨a, _, ja⟩ := gf.2.2 j jν
      obtain ⟨U, hU⟩ := existsFibre a
      exact ⟨U, a, ja, hU⟩
    case unique =>
      intro j _ U V hU hV
      obtain ⟨a, ja, u⟩ := hU
      obtain ⟨b, jb, v⟩ := hV
      have same := gf.1.2 j a b ja jb
      subst b
      exact Z.1.eq_of_same_members U V (fun i => (u i).trans (v i).symm)
    case bound =>
      intro j U _ hU
      obtain ⟨_, _, u⟩ := hU
      exact (powerSpec U).mpr (fun i iU => ((u i).mp iU).1)
    obtainₛ rg, rgRead := ⟪ranₛ(g)⟫
    obtainₛ rf, rfRead := ⟪ranₛ(family)⟫
    have union : M.IsUnionOf η rf := by
      intro i
      constructor
      · intro iη
        obtain ⟨s, sβ, is⟩ := stages.2.2 i iη
        obtain ⟨a, ar, sa⟩ := ((cofinal.range_isCofinalSubset Z.1 rgRead).2.2 s).mp sβ
        obtain ⟨j, ja⟩ := (rgRead a).mp ar
        obtain ⟨U, _, jU⟩ := ff.2.2 j (gf.input_mem_of_pairMember ja)
        obtain ⟨_, b, jb, u⟩ := (read j U).mp jU
        have same := gf.1.2 j a b ja jb
        subst b
        exact ⟨U, (rfRead U).mpr ⟨j, jU⟩, (u i).mpr ⟨iη, s, sa, is⟩⟩
      · rintro ⟨U, ur, iU⟩
        obtain ⟨j, jU⟩ := (rfRead U).mp ur
        obtain ⟨_, _, _, u⟩ := (read j U).mp jU
        exact ((u i).mp iU).1
    have allBounded : ∀ j, M.mem j ν → ∀ U, M.PairMember (kp_pair_l (ZF.modelsKP Z)) j U family →
        M.IsBoundedSubsetOfOrdinal U η := by
      intro j _ U jU
      obtain ⟨_, a, ja, u⟩ := (read j U).mp jU
      rcases Structure.bounded_or_cofinalSubset Z limη (fun i iU => ((u i).mp iU).1) with bound | cof
      · exact bound
      · exact (noCofinal ⟨a, U, gf.output_mem_of_pairMember ja, cof, u⟩).elim
    have seq : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) family ν := ⟨stageCf.isCardinal.1, ff.1, ff.2.1⟩
    have bounded := regular.familyUnion_bounded_of_length_mem Z (kp_pair_l (ZF.modelsKP Z)) smallStage seq rfRead union allBounded
    exact Structure.IsBoundedSubsetOfOrdinal.not_self limη bounded
  · obtainₛ r, range := ⟪ranₛ(f)⟫
    obtain ⟨b, bβ, bound⟩ := (stageCf.range_bounded_of_domain_mem Z (kp_pair_l (ZF.modelsKP Z)) smallRows stages range).exists_bound
    obtain ⟨a, aβ, ba⟩ := limβ.2.2 b bβ
    have all : M.IsCofinalSubset η η := by
      refine ⟨limη, fun _ h => h, fun i => ⟨limη.2.2 i, ?_⟩⟩
      rintro ⟨s, sη, is⟩
      exact limη.1.transitive s sη i is
    refine ⟨a, η, aβ, all, fun i => ⟨?_, ?_⟩⟩
    · intro iη
      obtain ⟨s, _, is⟩ := stages.2.2 i iη
      have sa := (bound s ((range s).mpr ⟨i, is⟩)).elim
        (fun same => same.symm ▸ ba) (fun sb => (limβ.1.mem aβ).transitive b ba s sb)
      exact ⟨iη, s, sa, is⟩
    · exact fun h => h.1

end YesMetaZFC.SetTheory.InnerModel.Stacking
