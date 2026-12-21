import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DefJensenCollection
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefOrdinals
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.SetPredicateDef
import YesMetaZFC.SetTheory.Ord.Arithmetic.Normal

/-! # Jensen 层在纯 Def 层中的实际序数界

在 ω·β 处有容纳所有旧宏层的极限 Def 载体。在两个直接 Def 后继
中用有界的历史校验收集原 Jensen 层 Jβ。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ def_jensen_product_limit_l {ω a p : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (ha : ∃ x, M.mem x a)
    (prod : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) p ω a) : M.IsLimitOrdinal p := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  rcases oa.classify Z.1 with empty | ⟨b, ob, next⟩ | lim
  · exact (ha.elim fun x hx => empty x hx).elim
  · obtain_dep ⟨q, mul, add⟩ := (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ow ob next).mp prod
    exact (ZF.ordinalAddition_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z))
      (ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow ob mul)).limit_value (hw.isLimitOrdinal (ZF.modelsKP Z)) add
  · obtain_dep ⟨e, _, ew⟩ := hw.1.1
    exact (ZF.ordinalMultiplication_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) ow ⟨e, ew⟩).limit_value lim prod

include Z in
private theoremₛ def_jensen_two_below_l {ω a b p q r s : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (ab : M.mem a b)
    (pa : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) p ω a) (sb : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) s ω b)
    (qp : M.SuccessorOf q p) (rq : M.SuccessorOf r q) : M.mem r s := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have oa := ob.mem ab
  have op := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow oa pa
  obtain_dep ⟨zero, empty, zw⟩ := hw.1.1
  obtain_dep ⟨one, next₁, ow'⟩ := hw.1.2 zero zw
  obtain_dep ⟨two, next₂, tw⟩ := hw.1.2 one ow'
  obtain_dep ⟨c, oc, ca⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain_dep ⟨d, dc, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oc
  obtain_dep ⟨p₀, pa₀, add⟩ := (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ow oa ca).mp dc
  obtain_dep ⟨_, _, same⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oa
  have e : p₀ = p := (same p₀ pa₀).trans (same p pa).symm
  subst p₀
  have add₀ : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) p p zero := (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) empty).mpr rfl
  have add₁ : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) q p one :=
    (ZF.ordinalAddition_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem zw) next₁).mpr ⟨p, add₀, qp⟩
  have add₂ : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) r p two :=
    (ZF.ordinalAddition_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem ow') next₂).mpr ⟨q, add₁, rq⟩
  have rd := ZF.ordinalAddition_isIncreasingOnOrdinals Z (kp_pair_l (ZF.modelsKP Z)) op two ω (ow.mem tw) ow tw r d add₂ add
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oc ob with e | cb | bc
  · subst c
    obtain_dep ⟨_, _, same⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω ob
    exact ((same d dc).trans (same s sb).symm) ▸ rd
  · exact (ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow ob sb).transitive d
      (ZF.ordinalMultiplication_isIncreasingOnOrdinals Z (kp_pair_l (ZF.modelsKP Z)) ow ⟨zero, zw⟩ c b oc ob cb d s dc sb) r rd
  · rcases (ca b).mp bc with ba | eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) b (ob.transitive a ab b ba)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (Z.1.eq_of_same_members b a eq ▸ ab)).elim

variable (h : M.Models KP) in
private set_predicate Def_jensen_room_d / def_jensen_room_m (ω a p q r) in M
    using h, h.1, (kp_pair_l h) :=
  ⟪Formula.satisfies_isOrdinalMultiplication_iff(p, ω, a) ∧
    KP.succ0_sat_l(q, p) ∧ KP.succ0_sat_l(r, q)⟫

/-- 以空集合为谓词的原 Def 层在 ω·β 后两个紧邻后继内包含同一个
    Jensen 宏层 Jβ。归纳及校验均在背景模型的内部序数上进行。 -/
theoremₛ jpdef_jensen_ordinal_bound_l {ω E β J : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ t, ¬ M.mem t E)
    (ob : M.IsOrdinal β) (level : Ja_value_d E β J) :
    ∃ p q r D, M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) p ω β ∧ M.SuccessorOf q p ∧ M.SuccessorOf r q ∧
      Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) lp_set_membership_schema (lp_set_membership_env_l E) ω r D ∧ M.mem J D := by
  let P := lp_set_membership_schema
  let ρ := lp_set_membership_env_l E
  let env : Env M 2 := ⟨Fin.cases E (fun _ => ω), fun _ => E⟩
  let value : Formula 1 8 := jpdef_value_m (𝒞 := kpair_convention_l) P (fun _ => .bound 6)
    (.bound 7) (.bound 1) .newest
  let body : Formula 1 8 := .conj (def_jensen_room_m (.bound 7) (.bound 5) (.bound 3) (.bound 2) (.bound 1))
    (.conj value (.mem (.bound 4) .newest))
  let progress : Formula 1 4 := .existsE (.existsE (.existsE (.existsE body)))
  let claim : Formula 1 3 := .imp (KP.ord0_m .newest)
    (.forallE (.imp (ja_value_m (.bound 2) (.bound 1) .newest) progress))
  have cbody : body.FreeClosed := ⟨def_jensen_room_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
    jpdef_value_m_freeClosed P _ _ _ _ (fun _ => rfl) rfl rfl rfl, ⟨rfl, rfl⟩⟩
  have cclaim : claim.FreeClosed := ⟨KP.ord0_m_freeClosed _ rfl,
    ja_value_m_freeClosed _ _ _ rfl rfl rfl, cbody⟩
  let φ : UnarySchema 2 := ⟨closedₛ[cclaim] claim⟩
  have read (a : M.Domain) : φ.denote env a ↔ M.IsOrdinal a → ∀ U, Ja_value_d E a U →
      ∃ p q r D, M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) p ω a ∧ M.SuccessorOf q p ∧ M.SuccessorOf r q ∧
        Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) P ρ ω r D ∧ M.mem U D := by
    refine (UnarySchema.read_open claim cclaim env a).trans ?_
    simp only [claim, progress, body, value, Formula.satisfies_imp_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      KP.ord0_sat_l (ZF.modelsKP Z), ja_value_sat_l, def_jensen_room_sat_l (ZF.modelsKP Z), jpdef_value_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1,
      Def_jensen_room_d, and_assoc] <;> rfl
  have advance (a : M.Domain) (ih : ∀ b, M.mem b a → φ.denote env b) : φ.denote env a := by
    apply (read a).mpr
    intro oa U lev
    have ow := hw.isOrdinal (ZF.modelsKP Z)
    obtain_dep ⟨p, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oa
    have op := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow oa mul
    obtain_dep ⟨q, oq, qp⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) op
    obtain_dep ⟨r, oR, rq⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oq
    obtain ⟨D, hD⟩ := jpdef_value_exists_l Z P ρ ω oR
    refine ⟨p, q, r, D, mul, qp, rq, hD, ?_⟩
    by_cases nonzero : ∃ x, M.mem x a
    · have plim := def_jensen_product_limit_l Z hw oa nonzero mul
      obtain ⟨C, hC⟩ := jpdef_value_exists_l Z P ρ ω op
      obtain ⟨B, hB⟩ := jpdef_value_exists_l Z P ρ ω oq
      have eC := (jpdef_ordinal_height_zf_l Z P ρ hw op hC (Structure.IsOrdinal.of_no_members empty)).mpr
        (op.empty_mem_of_nonempty (ZF.modelsKP Z) plim.2.1 empty)
      have closed : Ra_closed_d E C :=
        ⟨jpdef_value_limit_rud_closed_l Z P ρ hw plim hC,
          fun x _ y cut => (Z.1.eq_of_empty_l (fun t ht => empty t (cut.1 t ht).2) empty).symm ▸ eC⟩
      have earlier (b X : M.Domain) (ba : M.mem b a) (level : Ja_value_d E b X) : M.mem X C := by
        obtain_dep ⟨pb, qb, rb, D₀, m, s₁, s₂, lev₀, hr⟩ :=
          (read b).mp (ih b ba) (oa.mem ba) X level
        have rbp := def_jensen_two_below_l Z hw oa ba m mul s₁ s₂
        exact jpdef_value_mono_l Z P ρ (op.transitive rb rbp) lev₀ hC X hr
      rcases oa.classify Z.1 with he | ⟨b, ob, suc⟩ | lim
      · exact (nonzero.elim fun x hx => he x hx).elim
      · obtain ⟨X, hX⟩ := ja_value_exists_l (ZF.models_kpi_l Z) E b
        exact jpdef_jensen_macro_mem_l Z P ρ hw hC hB hD qp rq closed eC
          (earlier b X suc.predecessor_mem hX) (ja_value_trans_l (ZF.models_kpi_l Z) hX)
          (ja_successor_l (ZF.models_kpi_l Z) ob suc hX lev)
      · obtain_dep ⟨zero, _, zw⟩ := hw.1.1
        have aq : M.mem a q :=
          (ZF.ordinalMultiplication_right_eq_or_mem Z (kp_pair_l (ZF.modelsKP Z)) ow ⟨zero, zw⟩ oa mul).elim
            (fun eq => eq.symm ▸ qp.predecessor_mem) (fun lt => (qp a).mpr (Or.inl lt))
        have aB := (jpdef_ordinal_height_zf_l Z P ρ hw oq hB oa).mpr aq
        exact jpdef_jensen_limit_mem_l Z P ρ hw hC hB hD qp rq closed eC aB lim lev earlier
    · have hzero : ∀ x, ¬ M.mem x a := fun x hx => nonzero ⟨x, hx⟩
      have emptyU := ja_zero_l (ZF.models_kpi_l Z) hzero lev
      exact (jpdef_ordinal_height_zf_l Z P ρ hw oR hD (Structure.IsOrdinal.of_no_members emptyU)).mpr
        (oR.empty_mem_of_nonempty (ZF.modelsKP Z) ⟨q, rq.predecessor_mem⟩ emptyU)
  exact (read β).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 φ env advance β) ob J level

/-- 如果 Jensen 层的序数高度严格低于原 Def 极限，原集合本身
    属于该 Def 层。其元素随即由原层的传递性纳入。 -/
theoremₛ jpdef_jensen_below_limit_l {ω E α A β J δ : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ t, ¬ M.mem t E)
    (lim : M.IsLimitOrdinal α)
    (source : Jpdef_value_d (kp_pair_l (ZF.modelsKP Z)) lp_set_membership_schema (lp_set_membership_env_l E) ω α A)
    (level : J_d β J)
    (mul : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) δ ω β) (dα : M.mem δ α) : M.mem J A := by
  obtain ⟨H, hH⟩ := ja_value_exists_l (ZF.models_kpi_l Z) E β
  have sameLayer := jh_value_unique_l (ZF.models_kpi_l Z) (ja_empty_l (ZF.models_kpi_l Z) empty hH) level.2
  obtain_dep ⟨p, q, r, D, prod, qp, rq, lev, inside⟩ := jpdef_jensen_ordinal_bound_l Z hw empty level.1 hH
  obtain_dep ⟨_, _, same⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω level.1
  have eq := (same p prod).trans (same δ mul).symm
  subst p
  have stays {a b : M.Domain} (aα : M.mem a α) (suc : M.SuccessorOf b a) : M.mem b α := by
    obtain ⟨c, cα, ac⟩ := lim.2.2 a aα
    refine ordinal_down_l (ZF.modelsKP Z) (KP.successor_isOrdinal (ZF.modelsKP Z) (lim.1.mem aα) suc) lim.1 ?_ cα
    intro x xb
    rcases (suc x).mp xb with xa | eq'
    · exact (lim.1.mem cα).transitive a ac x xa
    · exact (Z.1.eq_of_same_members x a eq').symm ▸ ac
  exact sameLayer ▸ jpdef_value_mono_l Z lp_set_membership_schema (lp_set_membership_env_l E)
    (lim.1.transitive r (stays (stays dα qp) rq)) lev source H inside

end YesMetaZFC.SetTheory.InnerModel
