import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefHierarchyLaws
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 实际 Def 层的内部基数界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) (ext : Extensional M) in
private set_predicate Def_subset_parameter_d / def_subset_parameter_m (ω c X p Y) in M using I, ext :=
  ⟪∃ a i u s t q, OrderedPairConvention.Interpretation.satisfies_code_iff(t, a, i) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q, u, s) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, t, q) ∧
    ∀ x, (x ∈ Y ↔ x ∈ X ∧ ssk_wit_sat_l(ω, c, X, u, a, i, s, x))⟫

variable (Z : M.Models ZF)

/-- 每个非空 Def 子集由一个内部公式码、一个变量槽、一个默认点和一列有限参数产生。 -/
private theoremₛ def_step_cardinal_bound_l {ω μ X T D : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω μ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X μ) (marked : M.MemberSubset T X)
    (step : Jpdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω X T D) : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D μ := by
  classical
  obtain_dep ⟨e, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  by_cases nonempty : ∃ x, M.mem x X
  · obtain_dep ⟨c, R, src⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z nonempty marked
    obtain_dep ⟨C, code⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw
    obtain_dep ⟨S, space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw X
    obtainₛ A, labels := ⟪C × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
    obtainₛ B, params := ⟪X × S⟫ using (kp_pair_l (ZF.modelsKP Z))
    obtainₛ P, product := ⟪A × B⟫ using (kp_pair_l (ZF.modelsKP Z))
    obtain_dep ⟨f, fInj⟩ := scode_countable_l (kp_pair_l (ZF.modelsKP Z)) Z hw code
    obtain_dep ⟨g, gInj⟩ := inf.2
    have codeSmall := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) fInj gInj
    have smallA := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf codeSmall ⟨g, gInj⟩ labels
    have smallB := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf small
      (ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf small space) params
    have smallP := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf smallA smallB product
    obtainₛ F, fn, graph := ⟪p ∈ P ↦ Y ∈ D | Def_subset_parameter_d(ω, c, X, p, Y)⟫ using (kp_pair_l (ZF.modelsKP Z))
    case total =>
      intro p hp
      obtain_dep ⟨t, ht, q, hq, pq⟩ := (product p).mp hp
      obtain_dep ⟨a, _, i, _, ti⟩ := (labels t).mp ht
      obtain_dep ⟨u, _, s, _, qs⟩ := (params q).mp hq
      obtainₛ Y, cut := ⟪x ∈ X | Ssk_wit_d(ω, c, X, u, a, i, s, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
      exact ⟨Y, a, i, u, s, t, q, ti, qs, pq, cut⟩
    case unique =>
      intro p _ Y W hy hz
      obtain_dep ⟨a, i, u, s, t, q, ti, qs, pq, hY⟩ := hy
      obtain_dep ⟨b, j, v, r, l, h, lj, hr, pl, hW⟩ := hz
      obtain ⟨left, right⟩ := (kp_pair_l (ZF.modelsKP Z)).injective pq pl
      subst l
      subst h
      obtain ⟨formula, slot⟩ := (kp_pair_l (ZF.modelsKP Z)).injective ti lj
      subst b
      subst j
      obtain ⟨default, args⟩ := (kp_pair_l (ZF.modelsKP Z)).injective qs hr
      subst v
      subst r
      exact Z.1.eq_of_same_members Y W (fun x => (hY x).trans (hW x).symm)
    case bound =>
      intro p Y hp row
      obtain_dep ⟨a, i, u, s, t, q, ti, qs, pq, cut⟩ := row
      obtain_dep ⟨l, hl, k', hk, pk⟩ := (product p).mp hp
      obtain ⟨left, right⟩ := (kp_pair_l (ZF.modelsKP Z)).injective pq pk
      subst l
      subst k'
      obtain_dep ⟨b, hb, j, hj, tj⟩ := (labels t).mp hl
      obtain_dep ⟨v, hv, r, _, qr⟩ := (params q).mp hk
      obtain ⟨formula, slot⟩ := (kp_pair_l (ZF.modelsKP Z)).injective ti tj
      subst b
      subst j
      obtain ⟨default, args⟩ := (kp_pair_l (ZF.modelsKP Z)).injective qs qr
      subst v
      subst r
      refine (step Y).mpr ⟨fun x hx => ((cut x).mp hx).1,
        Or.inr ⟨c, R, a, i, u, s, src, (code a).mp hb, hj, hv, ?_⟩⟩
      exact fun x hx => (cut x).trans (and_iff_right hx)
    obtainₛ U, range := ⟪ranₛ(F)⟫
    have fnU : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F P U := ⟨fn.1, fn.2.1, fun p hp => by
      obtain_dep ⟨y, _, py⟩ := fn.2.2 p hp
      exact ⟨y, (range y).mpr ⟨p, py⟩, py⟩⟩
    have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) F P U := by
      intro y hy
      obtain_dep ⟨p, py⟩ := (range y).mp hy
      exact ⟨p, fn.input_mem_of_pairMember py, py⟩
    have smallU := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z inf.1.1 smallP fnU onto
    obtainₛ W, extend := ⟪U ∪ {e}⟫
    have sub : M.MemberSubset D W := by
      intro y hy
      apply (extend y).mpr
      obtain_dep ⟨inside, description⟩ := (step y).mp hy
      by_cases hit : ∃ x, M.mem x y
      · rcases description with no | ⟨d, Q, a, i, u, s, dst, hc, hi, hu, cut⟩
        · exact (hit.elim fun x hx => no x hx).elim
        obtain_dep ⟨x, hx⟩ := hit
        obtain_dep ⟨n, _, _, hn, hs, _⟩ := (cut x (inside x hx)).mp hx
        have eqR : Q = R := Structure.IsSetRelation.eq_of_pairMember_iff Z.1
          dst.1.2.2.1 src.1.2.2.1 (fun v w => (dst.2.2 v w).trans (src.2.2 v w).symm)
        subst Q
        have eqC := (kp_pair_l (ZF.modelsKP Z)).unique src.1.1 dst.1.1
        subst d
        obtain_dep ⟨t, ti⟩ := (kp_pair_l (ZF.modelsKP Z)).total a i
        obtain_dep ⟨q, qs⟩ := (kp_pair_l (ZF.modelsKP Z)).total u s
        obtain_dep ⟨p, pq⟩ := (kp_pair_l (ZF.modelsKP Z)).total t q
        have hp := (product p).mpr ⟨t, (labels t).mpr ⟨a, (code a).mpr hc, i, hi, ti⟩,
          q, (params q).mpr ⟨u, hu, s, (space s).mpr ⟨n, hn, hs⟩, qs⟩, pq⟩
        have read (x : M.Domain) : M.mem x y ↔ M.mem x X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x :=
          ⟨fun hx => ⟨inside x hx, (cut x (inside x hx)).mp hx⟩, fun ⟨hx, test⟩ => (cut x hx).mpr test⟩
        exact Or.inl ((range y).mpr ⟨p, (graph p y).mpr ⟨hp, a, i, u, s, t, q, ti, qs, pq, read⟩⟩)
      · exact Or.inr (Z.1.eq_of_empty_l (fun x hx => hit ⟨x, hx⟩) empty)
    obtain_dep ⟨l, inc⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) sub
    obtain_dep ⟨v, bound⟩ := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf smallU extend
    exact ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc bound
  · have singleton (x : M.Domain) : M.mem x D ↔ M.mem x e ∨ x = e := by
      refine ⟨fun hx => Or.inr (Z.1.eq_of_empty_l
        (fun y hy => nonempty ⟨y, ((step x).mp hx).1 y hy⟩) empty), ?_⟩
      rintro (hx | same)
      · exact (empty x hx).elim
      · subst x
        exact (step e).mpr ⟨fun y hy => (empty y hy).elim, Or.inl empty⟩
    exact ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf (ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z))
      (fun x hx => (empty x hx).elim)) singleton

variable (ZC : M.Models ZFC)

/-- 按原 Def 历史取前驱的实际值域。每个后继层和极限层继承同一个基数界。 -/
theoremₛ jpdef_cardinal_bound_l {n : Nat} (P : UnarySchema n) (ρ : Env M n)
    {ω μ a X : M.Domain} (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ) (oa : M.IsOrdinal a)
    (aμ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) a μ) (level : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) P ρ ω a X) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) X μ := by
  have below {i b : M.Domain} (ob : M.IsOrdinal b) (ib : M.mem i b)
      (bμ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b μ) : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i μ := by
    obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ob.transitive i ib)
    obtain_dep ⟨g, hg⟩ := bμ
    exact ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hf hg
  have bound (b : M.Domain) : M.IsOrdinal b → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b μ →
      ∀ Y, Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) P ρ ω b Y → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Y μ := by
    induction b using wf.induction with
    | h b ih =>
      intro ob bμ Y hY
      rcases Structure.IsOrdinal.classify (ZFC.models_zf_l ZC).1 ob with empty | ⟨i, oi, succ⟩ | lim
      · exact ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun x hx => (jpdef_value_zero_l (ZFC.models_zf_l ZC) P ρ empty hY x hx).elim)
      · obtain_dep ⟨U, hU⟩ := jpdef_value_exists_l (ZFC.models_zf_l ZC) P ρ ω oi
        have small := ih i succ.predecessor_mem oi (below ob succ.predecessor_mem bμ) U hU
        obtain_dep ⟨T, trace, step⟩ := jpdef_value_successor_zf_l (ZFC.models_zf_l ZC) P ρ hw succ hU hY
        exact def_step_cardinal_bound_l (ZFC.models_zf_l ZC) hw inf small (fun x hx => ((trace x).mp hx).1) step
      · obtain_dep ⟨F, history, last⟩ := hY
        obtain_dep ⟨R, range⟩ := ZF.exists_range_of_setFunction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) history.1.2.1 history.1.2.2
        have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F b R := ⟨history.1.2.1, history.1.2.2, fun i hi => by
          obtain_dep ⟨U, iu⟩ := (history.1.2.2 i).mp hi
          exact ⟨U, (range U).mpr ⟨i, iu⟩, iu⟩⟩
        have smallR := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) inf.1.1 bμ fn (fun U hu => by
          obtain_dep ⟨i, iu⟩ := (range U).mp hu
          exact ⟨i, fn.input_mem_of_pairMember iu, iu⟩)
        have union : M.IsUnionOf Y R := by
          intro x
          refine (jpdef_value_limit_l (ZFC.models_zf_l ZC) P ρ lim ⟨F, history, last⟩ x).trans ⟨?_, ?_⟩
          · rintro ⟨i, hi, U, hU, xu⟩
            obtain_dep ⟨V, iv⟩ := (history.1.2.2 i).mp hi
            have same := jpdef_value_unique_l (ZFC.models_zf_l ZC) P ρ (history.recursionValue_of_pairMember hi iv) hU
            subst V
            exact ⟨U, (range U).mpr ⟨i, iv⟩, xu⟩
          · rintro ⟨U, hu, xu⟩
            obtain_dep ⟨i, iu⟩ := (range U).mp hu
            have hi := fn.input_mem_of_pairMember iu
            exact ⟨i, hi, U, history.recursionValue_of_pairMember hi iu, xu⟩
        exact ZFC.infinite_union_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw inf smallR union (fun U hu => by
          obtain_dep ⟨i, iu⟩ := (range U).mp hu
          have hi := fn.input_mem_of_pairMember iu
          exact ih i hi (ob.mem hi) (below ob hi bμ) U (history.recursionValue_of_pairMember hi iu))
  exact bound a oa aμ X level

end YesMetaZFC.SetTheory.InnerModel
