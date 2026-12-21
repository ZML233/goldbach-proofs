import YesMetaZFC.SetTheory.InnerModel.Jensen.Definable
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaMeasurableHeight
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.TermPrefixCardinality

/-! # 共尾生成元枚举在不可数基数处的实际 Jensen 层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 取 α 为不可数基数时，极限初段的基数界把共尾枚举的序数高度定为 α，
    再由实际 Jensen 层级识别同一个坍塌载体。 -/
theoremₛ sharp_em_jensen_layer_of_cardinal_enum_l {ω α b U E H δ : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α) (layer : J_d b U)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α H) (normal : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α)
    (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H E) (prefixCover : Sharp_em_prefix_cover_d (ZFC.models_zf_l ZC) ω α E)
    (cofinal : M.IsCofinalSubset H δ)
    (cut : ∀ x, M.mem x δ ↔ M.mem x U ∧ M.IsOrdinal x) : Jh_value_d α U := by
  let K := ZF.models_kpi_l (ZFC.models_zf_l ZC)
  have oa := card.1.1
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  have ltCard {x ν : M.Domain} (ox : M.IsOrdinal x) (νa : M.mem ν α)
      (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x ν) : M.mem x α := by
    have deny := ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 νa
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) ox oa with eq | lt | gt
    · exact (deny (eq ▸ small)).elim
    · exact lt
    · obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ox.transitive α gt)
      obtain ⟨f, hf⟩ := small
      exact (deny (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hg hf)).elim
  have prefixSize {i x ν : M.Domain} (lim : M.IsLimitOrdinal i) (ix : Rd_entry_d i x E)
      (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i ν) :
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x ν := by
    obtain_dep ⟨c, X, B, C, S, T, D, K, Δ, B₀, A, W, F, o, p, V, g,
      weak, empty, base, alphabet, words, terms, values, qM, nu, j, read, coordinate, capture⟩ := prefixCover
    let k : {t // M.mem t α} := ⟨i, fn.input_mem_of_pairMember ix⟩
    have same := coordinate k x ix
    exact qM.pure_prefix_cardinal_bound_l (ZFC.models_zf_l ZC) j hw oa weak empty base alphabet words terms values read
      (fun y hy => capture k lim y (same.symm ▸ hy)) inf small
  have Hα : M.MemberSubset H α := by
    intro x hx
    obtain ⟨i, ix⟩ := (range x).mp hx
    have hi := fn.input_mem_of_pairMember ix
    obtain_dep ⟨ν, νa, inf, iν, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oa card.2 hi hi
    obtain_dep ⟨j, sum, _⟩ := ZF.ordinalAddition_existsUnique (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i ow
    have lim := (ZF.ordinalAddition_isNormalOrdinalFunction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (oa.mem hi)).limit_value
      (hw.isLimitOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))) sum
    obtain_dep ⟨zero, empty, zw⟩ := hw.1.1
    have ij := (ZF.ordinalAddition_mem_iff (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ow sum).mpr
      (Or.inr ⟨zero, zw, (ZF.ordinalAddition_zero_iff (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) empty).mpr rfl⟩)
    have jν := ZF.oa_omega_size_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw inf iν sum
    have ja := ltCard lim.1 νa jν
    obtain_dep ⟨y, _, jy⟩ := fn.2.2 j ja
    have ya := ltCard (normal.1.1.2 j ja y jy) νa (prefixSize lim jy inf jν)
    exact oa.transitive y ya x (normal.1.2 i hi j ja ij x y ix jy)
  have noDrop := nm_no_drop_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oa fn (fun i k x y ik ix ky =>
    normal.1.2 i (fn.input_mem_of_pairMember ix) k (fn.input_mem_of_pairMember ky) ik x y ix ky)
  have exactCut (x : M.Domain) : M.mem x α ↔ M.mem x U ∧ M.IsOrdinal x := by
    refine ⟨fun hx => (cut x).mp ?_, fun hx => ?_⟩
    · obtain_dep ⟨y, hy, xy⟩ := fn.2.2 x hx
      have yd := cofinal.2.1 y hy
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (oa.mem hx) (normal.1.1.2 x hx y xy) with eq | lt | gt
      · exact eq.symm ▸ yd
      · exact cofinal.1.1.transitive y yd x lt
      · exact (noDrop x y xy gt).elim
    · obtain ⟨y, hy, xy⟩ := (cofinal.2.2 x).mp ((cut x).mpr hx)
      exact oa.transitive y (Hα y hy) x xy
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) layer.1 oa with eq | lt | gt
  · exact eq ▸ layer.2
  · obtain_dep ⟨ν, νa, inf, bν, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oa card.2 lt lt
    obtain_dep ⟨f, small⟩ := jh_cardinal_bound_l ZC hw inf layer.1 bν layer.2
    have αU : M.MemberSubset α U := fun x hx => ((exactCut x).mp hx).1
    obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) αU
    exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 νa (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hg small)).elim
  · obtain ⟨X, hX⟩ := jh_value_exists_l K α
    have cutX := jh_uncountable_cardinal_height_l ZC hw card.1 card.2 hX
    obtain_dep ⟨s, _, step⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l ZC)) oa
    obtain ⟨Y, hY⟩ := jh_value_exists_l K s
    have sSub : M.MemberSubset s b := fun x hx => ((step x).mp hx).elim
      (layer.1.transitive α gt x) (fun same => ((ZFC.models_zf_l ZC).1.eq_of_same_members x α same).symm ▸ gt)
    have ωX := ((cutX ω).mp card.2).1
    let nx : Nonempty {x // M.mem x X} := ⟨⟨ω, ωX⟩⟩
    let ψ : UnarySchema 0 := { code := closedₛ Formula.isOrdinal .newest }
    let ρ : Env (rt_model_l X nx) 0 := ⟨Fin.elim0, fun _ => ⟨ω, ωX⟩⟩
    obtain_dep ⟨A, AY, spec⟩ := jh_definable_l K oa step hX hY nx ψ ρ
    have read (x : M.Domain) (hx : M.mem x X) : ψ.denote ρ ⟨x, hx⟩ ↔ M.IsOrdinal x :=
      (UnarySchema.denote_iff ψ ρ ⟨x, hx⟩).trans
        ((Formula.satisfies_isOrdinal_iff (ρ.push ⟨x, hx⟩) .newest).trans
          (rt_ordinal_iff_l (jh_value_transitive_l K hX) nx (ZF.modelsKP (ZFC.models_zf_l ZC)) ⟨x, hx⟩))
    have same : A = α := (ZFC.models_zf_l ZC).1.eq_of_same_members A α fun x => (spec x).trans
      ((show (∃ hx : M.mem x X, ψ.denote ρ ⟨x, hx⟩) ↔ M.mem x X ∧ M.IsOrdinal x from
        ⟨fun ⟨hx, ho⟩ => ⟨hx, (read x hx).mp ho⟩, fun ⟨hx, ho⟩ => ⟨hx, (read x hx).mpr ho⟩⟩).trans
        (cutX x).symm)
    have αU : M.mem α U := same ▸ jh_value_mono_l K sSub hY layer.2 A AY
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) α ((exactCut α).mpr ⟨αU, oa⟩)).elim

end YesMetaZFC.SetTheory.InnerModel
