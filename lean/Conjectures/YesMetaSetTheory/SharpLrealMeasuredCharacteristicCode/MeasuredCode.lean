import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredRealStages
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.CrossLayerCode

/-! # 实际测度短项商上的命名实数公式码 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 固定有限实参数列后，原蓝图给出一个码。其公式位可在指定窗口的每个实际短项商中读取。 -/
structure SharpSeedMeasuredRealCode_d {ω B S : M.Domain}
    (seed : Lr_seed_d Z ω B S) (W : SharpSeedMeasuredWindow_m Z ω B S B) (D : M.Domain)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B)
    (p V o x : M.Domain) : Prop where
  parameters : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p
  code : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p V
  one : M.IsOrdinalOne o
  real : M.mem x B
  belongs : Lr_d Z x
  fixed_full : Rd_entry_d x x W.inverse
  fixed_short : ∀ {δ C k E L : M.Domain}, SharpSeedMeasuredStage_d Z W δ C k E L → Rd_entry_d x x k
  bits : ∀ v, Rd_entry_d v o x ↔ M.mem v V
  read : ∀ {n : Nat} (φ : LpExpandedFormula (n + m)), φ.FreeClosed →
    ∃ v, M.mem v ω ∧
      ∀ {δ C k E L : M.Domain} (stage : SharpSeedMeasuredStage_d Z W δ C k E L)
        (indices : Fin n → M.Domain),
        (∀ i, M.mem (indices i) δ) → (∀ i j, i < j → M.mem (indices i) (indices j)) →
        ∃ (a s : Fin n → M.Domain) (edges : ∀ i, Rd_entry_d (s i) (a i) k),
          (∀ i, Rd_entry_d (indices i) (a i) E ∧ Rd_entry_d (indices i) (a i) W.enumeration) ∧
          (∀ i, Rd_entry_d (s i) (a i) W.inverse) ∧
          let d := stage.stage.layer_l Z
          let N := rt_model_l W.target d.target_nonempty
          let A := rt_model_l C d.source_nonempty
          let bb := d.seed_members B seed.2.2.1
          let bx := d.graph.output_mem_of_pairMember bb
          let bc := d.graph.input_mem_of_pairMember bb
          let η := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := W.relation) W.source.1.2.1 a r B
            (fun i => d.graph.output_mem_of_pairMember (edges i))
            (fun i => d.target_transitive B bx (r i) (rb i)) bx
          let τ : Env N (n + m) := ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
          let ρ : Env A (n + m) :=
            ⟨Fin.addCases (fun i => ⟨s i, d.graph.input_mem_of_pairMember (edges i)⟩)
              (fun i => ⟨r i, d.source_transitive B bc (r i) (rb i)⟩), fun _ => ⟨B, bc⟩⟩
          (Rd_entry_d v o x ↔ lp_expanded_satisfies_l (fun y : N.Domain => M.mem y.val B) τ φ) ∧
          (Rd_entry_d v o x ↔ lp_expanded_satisfies_l (fun y : A.Domain => M.mem y.val B) ρ φ)

/-- 保留实际测度实数码构造中的原特征函数图。 -/
structure SharpSeedMeasuredCharacteristicCode_d {ω B S : M.Domain}
    (seed : Lr_seed_d Z ω B S) (W : SharpSeedMeasuredWindow_m Z ω B S B) (D : M.Domain)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B)
    (p V o x : M.Domain) : Prop where
  measured : SharpSeedMeasuredRealCode_d Z seed W D r rb p V o x
  characteristic : ∃ z, (∀ y, ¬ M.mem y z) ∧ M.IsCharacteristicFunctionOf (kp_pair_l (ZF.modelsKP Z)) ω ω z o V x

/-- 从原公式任务蓝图构造实数码和特征函数证书。短阶段仍用同一份码读取。 -/
theorem SharpSeedMeasuredWindow_m.named_real_characteristic_code_l {ω B S D : M.Domain}
    (W : SharpSeedMeasuredWindow_m Z ω B S B) (seed : Lr_seed_d Z ω B S)
    (blueprint : SharpSeedMeasuredBlueprint_d Z W D)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) :
    ∃ p V o x, SharpSeedMeasuredCharacteristicCode_d Z seed W D r rb p V o x := by
  obtain ⟨_, _, _, _, _, _, _, _, family, bp⟩ := blueprint.tasks
  let full := W.fullChart.layer
  have hHκ := W.measure.ultra.1.1 W.indiscernibles W.large
  have hHX : M.MemberSubset W.indiscernibles W.target :=
    fun y hy => ((full.cut y).mp (hHκ y hy)).1
  have bx := full.graph.output_mem_of_pairMember (full.seed_members B seed.2.2.1)
  obtain_dep ⟨p, V, o, x, params, code, one, hx, hxS, hxR, characteristic, bits, _, read⟩ :=
    sharp_lr_named_blueprint_characteristic_code_l Z seed W.limit.1 W.source full.target_transitive hHκ hHX bx
      family bp blueprint.indiscernible r rb full.target_nonempty
  refine ⟨p, V, o, x, ⟨?_, characteristic⟩⟩
  refine ⟨params, code, one, hx, hxR, full.seed_members x hxS, ?_, bits, ?_⟩
  · intro δ C k E L stage
    exact (stage.stage.layer_l Z).seed_members x hxS
  · intro n φ closed
    obtain_dep ⟨v, vω, truth⟩ := read (n := n) φ closed
    refine ⟨v, vω, ?_⟩
    intro δ C k E L stage indices inside increasing
    have enum_total (j : Fin n) : ∃ y, Rd_entry_d (indices j) y E :=
      (stage.enumerates.1.1.2.2 (indices j) (inside j)).imp (fun _ hit => hit.2)
    obtain ⟨a, names⟩ := wt_collect_l enum_total
    have original j := ((stage.restrict.2 (indices j) (a j)).mp (names j)).2
    have ha j := W.enumerates.1.1.output_mem_of_pairMember (original j)
    have inc (i j : Fin n) (ij : i < j) : M.mem (a i) (a j) :=
      stage.increasing.2 (indices i) (inside i) (indices j) (inside j) (increasing i j ij)
        (a i) (a j) (names i) (names j)
    obtain ⟨s, edges⟩ := wt_collect_l (fun j =>
      stage.represented (a j) (stage.enumerates.1.1.output_mem_of_pairMember (names j)))
    have alongFull := stage.stage.into_full_l Z seed.1.1
    refine ⟨a, s, edges, (fun i => ⟨names i, original i⟩), (fun i => alongFull _ _ (edges i)), ?_⟩
    have target := truth a ha inc
    have transfer := sharp_lr_layer_parameter_truth_l Z seed (stage.stage.layer_l Z) W.source
      r rb φ closed s a edges
    exact ⟨target, target.trans transfer.symm⟩

/-- 从原公式任务蓝图构造实数码。短枚举给出目标坐标，原短商的逆图给出源坐标。 -/
theorem SharpSeedMeasuredWindow_m.named_real_code_l {ω B S D : M.Domain}
    (W : SharpSeedMeasuredWindow_m Z ω B S B) (seed : Lr_seed_d Z ω B S)
    (blueprint : SharpSeedMeasuredBlueprint_d Z W D)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) :
    ∃ p V o x, SharpSeedMeasuredRealCode_d Z seed W D r rb p V o x := by
  obtain ⟨p, V, o, x, code⟩ := W.named_real_characteristic_code_l Z seed blueprint r rb
  exact ⟨p, V, o, x, code.measured⟩

/-- 从原正规测度同时保留实际窗口、各极限短阶段和原实数特征图。 -/
theorem sharp_lr_measured_characteristic_code_l (ZC : M.Models ZFC) {ω B S κ U μ : M.Domain}
    (seed : Lr_seed_d (ZFC.models_zf_l ZC) ω B S) (standard : Omega_std_d ω)
    (measurable : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (measure : Nm_measure_d κ U) (below : M.mem μ κ)
    (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) B μ)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) :
    let z := ZFC.models_zf_l ZC
    ∃ (W : SharpSeedMeasuredWindow_m z ω B S B) (D : M.Domain),
      W.height = κ ∧ W.measureSet = U ∧ SharpSeedMeasuredBlueprint_d z W D ∧
      (∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d z W δ C k E L) ∧
      ∃ p V o x, SharpSeedMeasuredCharacteristicCode_d z seed W D r rb p V o x := by
  let z := ZFC.models_zf_l ZC
  obtain ⟨W, D, hκ, hU, blueprint, stages⟩ :=
    sharp_lr_measured_stages_with_blueprint_l ZC seed standard measurable measure below infinite small
  exact ⟨W, D, hκ, hU, blueprint, stages, W.named_real_characteristic_code_l z seed blueprint r rb⟩

/-- 同一原正规测度产生实际窗口、各极限短阶段及由这些图读取的实数码。 -/
theorem sharp_lr_measured_code_l (ZC : M.Models ZFC) {ω B S κ U μ : M.Domain}
    (seed : Lr_seed_d (ZFC.models_zf_l ZC) ω B S) (standard : Omega_std_d ω)
    (measurable : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (measure : Nm_measure_d κ U) (below : M.mem μ κ)
    (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) B μ)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) :
    let z := ZFC.models_zf_l ZC
    ∃ (W : SharpSeedMeasuredWindow_m z ω B S B) (D : M.Domain),
      W.height = κ ∧ W.measureSet = U ∧ SharpSeedMeasuredBlueprint_d z W D ∧
      (∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d z W δ C k E L) ∧
      ∃ p V o x, SharpSeedMeasuredRealCode_d z seed W D r rb p V o x := by
  obtain ⟨W, D, hκ, hU, blueprint, stages, p, V, o, x, code⟩ :=
    sharp_lr_measured_characteristic_code_l ZC seed standard measurable measure below infinite small r rb
  exact ⟨W, D, hκ, hU, blueprint, stages, p, V, o, x, code.measured⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
