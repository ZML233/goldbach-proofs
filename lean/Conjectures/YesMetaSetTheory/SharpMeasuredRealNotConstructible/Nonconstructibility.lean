import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.InternalJensenStage
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.MeasuredJensenUnion
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaDiagram
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.Uniqueness

/-! # 实数码在构造宇宙内实现时的首个不可数基数矛盾

Devlin 第 V 章 2.9、2.12–2.13、3.2。构造层可以同时包含首个不可数
基数以下各序数的可数性见证。若同一实数在更高层的正规枚举上实现，
其一元公式在首个不可数基数及更高坐标上分别读出真和假。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def sharp_first_uncountable_native_m : Formula 1 1 :=
  .existsE (.conj (Formula.isOmega .newest)
    (.conj (.mem .newest (.bound 1))
      (.conj (.neg (Formula.cardinalLessOrEqual kpair_convention_l (.bound 1) .newest))
        (Formula.forallMem (.bound 1)
          (Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 1))))))

/-- 在指定序数处询问它是否为首个不可数序数。 -/
noncomputable def sharp_first_uncountable_m : Formula 0 1 :=
  source_core_l sharp_first_uncountable_native_m

private theoremₛ sharp_first_uncountable_closed_l : sharp_first_uncountable_m.FreeClosed := by
  apply source_core_closed_l
  refine ⟨Formula.isOmega_freeClosed _ rfl, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl⟩, ?_⟩
  all_goals apply Formula.cardinalLessOrEqual_freeClosed <;> rfl

private theoremₛ sharp_countable_in_stage_l {X : M.Domain} {hn : Nonempty {x // M.mem x X}}
    (tr : M.TransitiveSet X) {d} (ρ : Env (rt_model_l X hn) d) (a w : Term d) :
    Formula.satisfies ρ (Formula.cardinalLessOrEqual kpair_convention_l a w) ↔
      ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f (a.eval ρ).val (w.eval ρ).val := by
  have read (f : (rt_model_l X hn).Domain) :
      Formula.satisfies (ρ.push f)
        (Formula.isInjectionFromTo kpair_convention_l .newest a.weaken w.weaken) ↔
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val (a.eval ρ).val (w.eval ρ).val := by
    simpa only [kp_pair_l, Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using
      (rt_injection_formula_l tr hn Z.1 (KP.exists_pair (ZF.modelsKP Z)) (ρ.push f) .newest a.weaken w.weaken)
  rw [Formula.cardinalLessOrEqual, Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.val, f.property, (read f).mp hf⟩
  · rintro ⟨f, fX, hf⟩
    let g : (rt_model_l X hn).Domain := ⟨f, fX⟩
    exact ⟨g, (read g).mpr hf⟩

private theoremₛ sharp_first_uncountable_in_stage_l
    {ω X : M.Domain} {hn : Nonempty {x // M.mem x X}}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (wX : M.mem ω X)
    (ρ : Env (rt_model_l X hn) 1) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ sharp_first_uncountable_m ↔
      M.mem ω (ρ.bound 0).val ∧
      (¬ ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f (ρ.bound 0).val ω) ∧
      ∀ b, M.mem b (ρ.bound 0).val →
        ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f b ω := by
  let W : (rt_model_l X hn).Domain := ⟨ω, wX⟩
  have omegaW := rt_omega_l tr hn Z.1 W hw
  refine (source_core_sat_l sharp_first_uncountable_native_m ρ).trans ?_
  change Formula.satisfies ρ sharp_first_uncountable_native_m ↔ _
  simp only [sharp_first_uncountable_native_m, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_isOmega_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_forallMem_iff, sharp_countable_in_stage_l Z tr,
    Definitional.Term.eval_newest, Term.eval_bound_one_push]
  constructor
  · rintro ⟨w, homega, below, no, all⟩
    have eq := homega.eq_l (rt_model_ext_l Z.1 tr hn) omegaW
    subst w
    exact ⟨below, no, fun b hb => all ⟨b, tr _ (ρ.bound 0).property b hb⟩ hb⟩
  · rintro ⟨below, no, all⟩
    exact ⟨W, omegaW, below, no, fun b hb => all b.val hb⟩

/-- 首个不可数基数下的每个序数都有见证，ZF 在该模型内收集所有见证。 -/
private theoremₛ sharp_first_uncountable_pool_l {ω δ : M.Domain}
    (first : M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP Z)) δ ω) :
    ∃ W, ∀ b, M.mem b δ → ∃ f, M.mem f W ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f b ω := by
  let query : BinarySchema 1 :=
    { code := closedₛ Formula.isInjectionFromTo kpair_convention_l .newest (.bound 1) (.bound 2) }
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat (b f : M.Domain) : query.denote ρ b f ↔ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f b ω :=
    readₛ Formula.satisfies_isInjectionFromTo_iff (kp_pair_l (ZF.modelsKP Z)) Z.1 ((ρ.push b).push f) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨W, rows⟩ := ZF.collection_exists_d Z query ρ δ
    (fun b hb => (ZF.cardinal_succ_bound_l (kp_pair_l (ZF.modelsKP Z)) Z first hb).imp fun f hf => (sat b f).mpr hf)
  exact ⟨W, fun b hb => (rows b hb).imp fun f hf => ⟨hf.1, (sat b f).mp hf.2⟩⟩

/-- 两个实际不可辨识元解读同一公式码。局部可数性见证足以在首个
    不可数基数处得到真。较高坐标读到假，因为其下有首个不可数基数。 -/
theoremₛ Sharp_pure_real_d.first_uncountable_conflict_l
    {ω δ κ X c R B u H E D : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D) (hw : M.IsOmega ω)
    (first : M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP Z)) δ ω) (lim : M.IsLimitOrdinal κ) (δκ : M.mem δ κ)
    (tr : M.TransitiveSet X) (wX : M.mem ω X)
    (pool : ∀ b, M.mem b δ → ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f b ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (sub : M.MemberSubset H X) (BX : M.MemberSubset B X)
    (uX : M.mem u X) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E κ H) (normal : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E κ)
    (size : ∀ β a ν, M.IsLimitOrdinal β → M.PairMember (kp_pair_l (ZF.modelsKP Z)) β a E →
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) β ν →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) a ν) : False := by
  have δentry := sharp_uncountable_coordinate_fixed_l Z hw en.1.1 normal size
    (show M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω δ from ⟨first.1, first.2.1⟩) δκ
  have δH := en.1.1.output_mem_of_pairMember δentry
  obtain_dep ⟨i, iκ, δi⟩ := lim.2.2 δ δκ
  obtain_dep ⟨a, aH, ia⟩ := en.1.1.2.2 i iκ
  have δa := normal.1.2 δ δκ i iκ δi δ a δentry ia
  obtain_dep ⟨height, ord, ordinalPart⟩ := KP.ordinal_part_l (ZF.modelsKP Z) tr
  have heightX : M.MemberSubset height X := fun b hb => ((ordinalPart b).mp hb).1
  have cap : M.MemberSubset H height := by
    intro b hb
    obtain_dep ⟨j, jκ, jb⟩ := en.2 b hb
    exact (ordinalPart b).mpr ⟨sub b hb, normal.1.1.2 j jκ b jb⟩
  have cover : M.MemberSubset ω κ := fun b hb =>
    lim.1.transitive δ δκ b (first.1.1.transitive ω first.2.1 b hb)
  have hn : Nonempty {x : M.Domain // M.mem x X} := ⟨⟨u, uX⟩⟩
  let N := rt_model_l X hn
  let t : N.Domain := ⟨u, uX⟩
  let left : N.Domain := ⟨δ, sub δ δH⟩
  let right : N.Domain := ⟨a, sub a aH⟩
  let env (x : N.Domain) : Env N 1 := ⟨fun _ => x, fun _ => t⟩
  have read (x : N.Domain) (hx : M.mem x.val H) :
      Sharp_formula_truth_d Z ω D sharp_first_uncountable_m ↔
        Definitional.Semantics.satisfies Semantics.interpretation (env x)
          sharp_first_uncountable_m :=
    code.formula_truth_on_tuple_l Z hw source sub uX ind ord cap heightX BX
      cover en.1.1 normal.1 sharp_first_uncountable_m sharp_first_uncountable_closed_l
      (fun _ => x) (fun _ => hx) (fun i j lt => by
        have hj := j.isLt
        change i.val < j.val at lt
        omega) t
  have uncountable := ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z first.1 first.2.1
  have positive := (sharp_first_uncountable_in_stage_l Z hw tr wX (env left)).mpr
    ⟨first.2.1, fun ⟨f, _, hf⟩ => uncountable ⟨f, hf⟩, pool⟩
  have bit := (read left δH).mpr positive
  have negative := (sharp_first_uncountable_in_stage_l Z hw tr wX (env right)).mp
    ((read right aH).mp bit)
  obtain_dep ⟨f, _, hf⟩ := negative.2.2 δ δa
  exact uncountable ⟨f, hf⟩

/-- 同一实数在任意给定序数之上的实际 Jensen 层有正规坐标实现。
    基数界对应无基集参数时的极限初段大小。 -/
noncomputable def Sharp_pure_jensen_tails_d (ω D : M.Domain) : Prop :=
  ∀ γ, M.IsOrdinal γ →
    ∃ κ X c R B u H E, M.IsLimitOrdinal κ ∧ M.mem γ κ ∧ Jh_value_d κ X ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.MemberSubset H X ∧ M.MemberSubset B X ∧ M.mem u X ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E κ H ∧ M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E κ ∧
      ∀ β a ν, M.IsLimitOrdinal β → M.PairMember (kp_pair_l (ZF.modelsKP Z)) β a E →
        M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) β ν →
        M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) a ν

/-- 在满足 V=L 的对象模型内，先给可数性见证定一个共同构造层，再
    从同一实数的层实现中取更高的一层，得到首个不可数基数矛盾。 -/
theoremₛ Sharp_pure_jensen_tails_d.false_of_vl_l {ω D : M.Domain}
    (tails : Sharp_pure_jensen_tails_d Z ω D) (hw : M.IsOmega ω)
    (vl : ∀ x : M.Domain, L_d x) : False := by
  let kpi := ZF.models_kpi_l Z
  obtain_dep ⟨δ, first, _⟩ := ZF.cardinalSuccessor_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) (hw.isOrdinal (ZF.modelsKP Z))
  obtain_dep ⟨W, witnesses⟩ := sharp_first_uncountable_pool_l Z first
  let params (i : Fin 2) : M.Domain := Fin.cases ω (fun _ => W) i
  have constructible : ∀ i, L_d (params i) :=
    Fin.cases (motive := fun i : Fin 2 => L_d (params i)) (vl ω) (fun _ => vl W)
  obtain_dep ⟨β, Y, level, contains⟩ := l_finite_bound_l kpi params constructible
  have above : ∃ γ, M.IsOrdinal γ ∧ (β = γ ∨ M.mem β γ) ∧
      (δ = γ ∨ M.mem δ γ) := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) level.1 first.1.1 with eq | lt | gt
    · exact ⟨δ, first.1.1, Or.inl eq, Or.inl rfl⟩
    · exact ⟨δ, first.1.1, Or.inr lt, Or.inl rfl⟩
    · exact ⟨β, level.1, Or.inl rfl, Or.inr gt⟩
  obtain_dep ⟨γ, ord, βγ, δγ⟩ := above
  obtain_dep ⟨κ, X, c, R, B, u, H, E, lim, γκ, layer, source, sub, BX, uX, ind, code, en, normal, size⟩ :=
    tails γ ord
  have below {b : M.Domain} (h : b = γ ∨ M.mem b γ) : M.mem b κ :=
    h.elim (fun eq => eq.symm ▸ γκ) (fun lt => lim.1.transitive γ γκ b lt)
  have YX := jh_value_mono_l kpi (lim.1.transitive β (below βγ)) level.2 layer
  have tr := jh_value_transitive_l kpi layer
  exact code.first_uncountable_conflict_l Z hw first lim (below δγ) tr (YX ω (contains 0))
    (fun b hb => (witnesses b hb).imp fun f hf => ⟨tr W (YX W (contains 1)) f hf.1, hf.2⟩)
    source sub BX uX ind en normal size

/-- 若每个构造内候选都能在实际 L 内满足该层实现条件，则该实数不可构造。
    输入是同一实数在 L 中的实际图和基数界。 -/
theoremₛ sharp4L_not_constructible_of_internal_tails_l {D : M.Domain}
    (realize : let L := l_model_l (ZF.models_kpi_l Z)
      ∀ (d w : L.Domain), d.val = D → L.IsOmega w →
        Sharp_pure_jensen_tails_d (l_model_zf_l Z) w d) :
    ¬ L_d D := by
  intro hD
  let kpi := ZF.models_kpi_l Z
  let L := l_model_l kpi
  let zL := l_model_zf_l Z
  let d : L.Domain := ⟨D, hD⟩
  obtain_dep ⟨w, hw, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l zL)
  exact Sharp_pure_jensen_tails_d.false_of_vl_l zL (realize d w rfl hw) hw
    (l_internal_constructible_l kpi)

section Measured

variable (ZC : M.Models ZFC)

/-- 同一正规测度实数的每个构造内候选在任意给定内部序数以上，
    由实际项商的构造内坍塌实现。 -/
theoremₛ Sharp_measurable_source_m.internal_pure_jensen_tails_l {ω κ : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x)
    (d w : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain) (dReal : d.val = source.real) (hw : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsOmega w) :
    Sharp_pure_jensen_tails_d (l_model_zf_l (ZFC.models_zf_l ZC)) w d := by
  intro γ ord
  let kpi := ZF.models_kpi_l (ZFC.models_zf_l ZC)
  obtain_dep ⟨α, above⟩ := sharp_measured_stage_cardinal_above_l source ((l_ordinal_iff_l kpi γ).mp ord)
  let a : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨α.val, l_ordinal_l kpi α.property.1.1⟩
  obtain_dep ⟨U, c, R, B, H, E, lim, layer, src, sub, BX, point, ind, code, enum, normal, size⟩ :=
    Sharp_measurable_source_m.constructible_jensen_stage_l ZC source wf height d w a dReal hw α.property
  exact ⟨a, U, c, R, B, B, H, E, lim, above, layer, src, sub, BX, point, ind, code, enum, normal, size⟩

/-- Devlin V.3.2. 精确可测高度的空参数源给出的同一纯公式实数不可构造。 -/
theoremₛ Sharp_measurable_source_m.pure_real_not_constructible_l {ω κ : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x) : ¬ L_d source.real :=
  sharp4L_not_constructible_of_internal_tails_l (ZFC.models_zf_l ZC)
    (fun d w dReal hw => Sharp_measurable_source_m.internal_pure_jensen_tails_l ZC source wf height d w dReal hw)

end Measured

end YesMetaZFC.SetTheory.InnerModel
