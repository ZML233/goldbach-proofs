import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredStageProducer
import YesMetaZFC.SetTheory.InnerModel.Relative.MeasurableLayer

/-! # 保留原正规测度的实数种子短阶段 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原正规测度同时齐化公式任务和尾部项检验。蓝图和递增枚举使用同一个细化大集。 -/
theorem sharp_seed_measured_basis_l {ω κ U μ c X B u₀ : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (measure : Nm_measure_d κ U)
    (below : M.mem μ κ) (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω μ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B μ) :
    ∃ H e A Q P₀ P₁ T J A₀ f D,
      M.mem H U ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e κ ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u₀ H ∧ Mc_family_d (ZF.modelsKP Z) ω κ c X B u₀ A Q P₀ P₁ T J A₀ f ∧
      Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u₀ H J D ∧ Ep_ready_d (kp_pair_l (ZF.modelsKP Z)) ω κ c X B u₀ H := by
  obtain_dep ⟨H₀, large₀, ind₀⟩ := mc_indiscernibles_l Z hw ord measure.ultra measure.normal
    measure.complete below infinite c X B u₀ small
  obtain_dep ⟨A, Q, P₀, P₁, T, J, A₀, f, family⟩ := mc_family_exists_l Z hw κ c X B u₀
  obtain_dep ⟨V, o, p, W, H, alphabet, words, large, sub, hom⟩ :=
    ep_homogeneous_l Z hw ord measure large₀ below infinite small family.codes family.labels
  have ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u₀ H := by
    intro a l F r n m p s t form hn hm hp hs ht incs inct
    exact ind₀ a l F r n m p s t form hn hm hp (hs.mono_target_l sub) (ht.mono_target_l sub) incs inct
  obtain_dep ⟨D, bp⟩ := bp_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ω c X B u₀ H J
  obtain_dep ⟨e, en, inc⟩ := nm_large_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z ord measure.ultra measure.nonprincipal measure.complete large
  exact ⟨H, e, A, Q, P₀, P₁, T, J, A₀, f, D, large, en, inc, ind, family, bp,
    A, T, V, o, p, W, family.codes, family.labels, alphabet, words, hom⟩

/-- 同一评价层和不可分辨集上的实际公式任务族与蓝图。 -/
structure SharpSeedMeasuredBlueprint_d {ω B S u₀ : M.Domain}
    (W : SharpSeedMeasuredWindow_m Z ω B S u₀) (D : M.Domain) : Prop where
  indiscernible : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω W.code W.target B u₀ W.indiscernibles
  tasks : ∃ A Q P₀ P₁ T J A₀ f,
    Mc_family_d (ZF.modelsKP Z) ω W.height W.code W.target B u₀ A Q P₀ P₁ T J A₀ f ∧
    Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω W.code W.target B u₀ W.indiscernibles J D

/-- 原正规测度同时产生蓝图、全窗及各极限短项商。输出的蓝图正用于这些坍塌。 -/
theorem sharp_lr_measured_stages_with_blueprint_at_layer_l {ω B S κ U μ X : M.Domain}
    (seed : Lr_seed_d Z ω B S) (standard : Omega_std_d ω)
    (lim : M.IsLimitOrdinal κ) (measure : Nm_measure_d κ U)
    (below : M.mem μ κ) (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω μ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B μ)
    (level : Ja_value_d S κ X) (cut : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (ωX : M.mem ω X) (BX : M.mem B X)
    (space : Baire_d (kp_pair_l (ZF.modelsKP native))
      (⟨ω, ωX⟩ : (rt_model_l X nx).Domain) ⟨B, BX⟩)
    (covers : ∀ x : (rt_model_l X nx).Domain, Op_d (⟨B, BX⟩ : (rt_model_l X nx).Domain) x) :
    ∃ (W : SharpSeedMeasuredWindow_m Z ω B S B) (D : M.Domain),
      W.height = κ ∧ W.measureSet = U ∧ W.target = X ∧ SharpSeedMeasuredBlueprint_d Z W D ∧
      ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d Z W δ C k E L := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) seed.2.1 level
  have base : M.MemberSubset B X := tr B BX
  have ordinals : M.MemberSubset κ X := fun x hx => ((cut x).mp hx).1
  obtain_dep ⟨c, R, smdl, mem⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨B, BX⟩
  let source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R := ⟨smdl, mem⟩
  obtain_dep ⟨H, e, A, Q, P₀, P₁, T, J, A₀, f, D, large, en, inc, ind, family, bp, ready⟩ :=
    sharp_seed_measured_basis_l Z (c := c) (X := X) (u₀ := B) seed.1.1 lim.1 measure below infinite small
  obtain_dep ⟨_, _, _, _, _, weak⟩ := wsk_exists_l (kp_pair_l (ZF.modelsKP Z)) Z seed.1.1 c BX
  have collapse {L V A T P D f} (sub : M.MemberSubset L H)
      (union : ∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L)
      (flat : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X B V A T P D f) :
      ∃ C k, SharpSeedTermCollapse_d Z S C X κ k D f R := by
    obtain_dep ⟨_, _, _, _, _, quotient⟩ := et_quotient_exists_l Z (fn0_of_function_l (ZF.modelsKP Z) flat.graph) R
    have lκ : M.MemberSubset L κ := fun x hx => measure.ultra.1.1 H large x (sub x hx)
    obtain_dep ⟨C, _, k, iso, kf, read, _, km, nc, zC, elem⟩ :=
      bq_collapse_l Z seed.1.1 lim.1 source tr ordinals base weak family bp ind sub lκ
        ωX native space covers standard flat union quotient
    exact ⟨C, k, sharp_lr_term_collapse_l Z seed standard source tr zC native ωX BX space flat
      (fun x hx => (union x).mpr (Or.inl hx)) quotient iso read kf km elem lim.1 cut level⟩
  obtain ⟨W, hκ, hU, _, hX, hc, hH, stages⟩ :=
    sharp_seed_measured_window_data_l Z seed.1.1 lim source tr BX base ordinals
      measure large ready en inc collapse
  have blueprint : SharpSeedMeasuredBlueprint_d Z W D := by
    constructor
    · simpa only [hc, hX, hH] using ind
    · refine ⟨A, Q, P₀, P₁, T, J, A₀, f, ?_, ?_⟩
      · simpa only [hκ, hc, hX] using family
      · simpa only [hc, hX, hH] using bp
  exact ⟨W, D, hκ, hU, hX, blueprint, stages⟩

/-- 用同一份原正规测度和原 Baire 空间，在实际评价层构造完整项商和每个极限短项商。 -/
theorem sharp_lr_measured_stages_at_layer_l {ω B S κ U μ X : M.Domain}
    (seed : Lr_seed_d Z ω B S) (standard : Omega_std_d ω)
    (lim : M.IsLimitOrdinal κ) (measure : Nm_measure_d κ U)
    (below : M.mem μ κ) (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω μ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B μ)
    (level : Ja_value_d S κ X) (cut : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (ωX : M.mem ω X) (BX : M.mem B X)
    (space : Baire_d (kp_pair_l (ZF.modelsKP native))
      (⟨ω, ωX⟩ : (rt_model_l X nx).Domain) ⟨B, BX⟩)
    (covers : ∀ x : (rt_model_l X nx).Domain, Op_d (⟨B, BX⟩ : (rt_model_l X nx).Domain) x) :
    ∃ W : SharpSeedMeasuredWindow_m Z ω B S B, W.height = κ ∧ W.measureSet = U ∧
      ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d Z W δ C k E L := by
  obtain ⟨W, _, hκ, hU, _, _, stages⟩ :=
    sharp_lr_measured_stages_with_blueprint_at_layer_l Z seed standard lim measure below infinite small
      level cut native ωX BX space covers
  exact ⟨W, hκ, hU, stages⟩

/-- 可测高度给出实际相对 Jensen 评价层、原测度窗口的蓝图和各极限短阶段。 -/
theorem sharp_lr_measured_stages_with_blueprint_l (ZC : M.Models ZFC) {ω B S κ U μ : M.Domain}
    (seed : Lr_seed_d (ZFC.models_zf_l ZC) ω B S) (standard : Omega_std_d ω)
    (measurable : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (measure : Nm_measure_d κ U) (below : M.mem μ κ)
    (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) B μ) :
    let z := ZFC.models_zf_l ZC
    ∃ (W : SharpSeedMeasuredWindow_m z ω B S B) (D : M.Domain),
      W.height = κ ∧ W.measureSet = U ∧ SharpSeedMeasuredBlueprint_d z W D ∧
      ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d z W δ C k E L := by
  let z := ZFC.models_zf_l ZC
  let J := kp_pair_l (ZF.modelsKP z)
  have hw := seed.1.1
  obtain ⟨w, _, hw', wk, _⟩ := measurable.2
  have wκ : M.mem ω κ := hw'.eq_l z.1 hw ▸ wk
  have reg := measurable.regular_l J z
  have strong := measurable.strong_limit_l J ZC
  have realFn x (hx : M.mem x B) : Fn0_d ω ω x := fn0_of_function_l (ZF.modelsKP z) ((seed.1.2 x).mp hx)
  obtain_dep ⟨X, level, cut, nx, native, s, sS, all⟩ :=
    ja_inaccessible_layer_l ZC hw seed.2 realFn wκ reg strong
  have tr := ja_transitive_l S (ZF.models_kpi_l z) seed.2.1 level
  have ωX := ((cut ω).mp wκ).1
  have BX := ja_seed_l S (ZF.models_kpi_l z) level B seed.2.2.1
  obtain ⟨space, covers⟩ := ja_rt_op_l z hw (fun x _ => seed.1.2 x) seed.2 tr nx native ωX BX s sS all
  obtain ⟨W, D, hκ, hU, _, blueprint, stages⟩ :=
    sharp_lr_measured_stages_with_blueprint_at_layer_l z seed standard reg.isLimitOrdinal measure below infinite
      small level cut native ωX BX space covers
  exact ⟨W, D, hκ, hU, blueprint, stages⟩

/-- 可测高度给出实际相对 Jensen 评价层。原正规测度 U 保留在产出的窗口中。 -/
theorem sharp_lr_measured_stages_l (ZC : M.Models ZFC) {ω B S κ U μ : M.Domain}
    (seed : Lr_seed_d (ZFC.models_zf_l ZC) ω B S) (standard : Omega_std_d ω)
    (measurable : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (measure : Nm_measure_d κ U) (below : M.mem μ κ)
    (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) B μ) :
    let z := ZFC.models_zf_l ZC
    ∃ W : SharpSeedMeasuredWindow_m z ω B S B, W.height = κ ∧ W.measureSet = U ∧
      ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d z W δ C k E L := by
  obtain ⟨W, _, hκ, hU, _, stages⟩ :=
    sharp_lr_measured_stages_with_blueprint_l ZC seed standard measurable measure below infinite small
  exact ⟨W, hκ, hU, stages⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
