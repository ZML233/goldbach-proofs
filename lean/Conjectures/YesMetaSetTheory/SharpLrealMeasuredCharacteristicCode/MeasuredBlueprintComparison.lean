import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredRealStages
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredStageComparison
import YesMetaZFC.Model.SetTheory.EM.ElementaryTruth
import YesMetaZFC.Model.SetTheory.EM.BlueprintComparison

/-! # 实际测度窗口的内部公式任务比较 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 两个窗口的原公式、有限实参数、标签和任务池由相同对象确定。 -/
theorem sharp_seed_measured_task_pools_eq_l {ω B u₀ κ κ' c c' X X' C C' Q Q' L L' P P'
    T T' J J' A A' F F' : M.Domain}
    (f : Mc_family_d (ZF.modelsKP Z) ω κ c X B u₀ C Q L P T J A F)
    (g : Mc_family_d (ZF.modelsKP Z) ω κ' c' X' B u₀ C' Q' L' P' T' J' A' F') :
    C = C' ∧ Q = Q' ∧ T = T' ∧ J = J' := by
  have codes := scode_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 f.codes g.codes
  have params := Z.1.eq_of_same_members Q Q' (fun p => (f.params p).trans (g.params p).symm)
  subst C' Q'
  have labels := Z.1.eq_of_same_members T T' (fun t => (f.labels t).trans (g.labels t).symm)
  subst T'
  exact ⟨rfl, rfl, rfl, Z.1.eq_of_same_members J J' (fun j => (f.domain j).trans (g.domain j).symm)⟩

/-- 原内部公式在同一实际元组和实参数图上的真值，沿评价模型的原值包含保持。 -/
theorem sharp_lr_measured_common_tuple_truth_l
    {ω B S L s n m p a l G v : M.Domain} {W W' : SharpSeedMeasuredWindow_m Z ω B S B}
    (seed : Lr_seed_d Z ω B S)
    (inclusion : ∃ F, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω W.code W'.code W.target W'.target F ∧
      ∀ x y, Rd_entry_d x y F → x = y)
    (row : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n L)
    (sub : M.MemberSubset L W.indiscernibles) (sub' : M.MemberSubset L W'.indiscernibles)
    (nω : M.mem n ω) (mω : M.mem m ω) (param : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) p m B)
    (formula : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l G v) :
    Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω W.code W.target B B n a p s ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω W'.code W'.target B B n a p s := by
  obtain ⟨F, map, diagonal⟩ := inclusion
  have fixed {x : M.Domain} (hx : M.mem x W.target) : Rd_entry_d x x F := by
    obtain ⟨y, _, xy⟩ := map.1.1.2.2 x hx
    exact (diagonal x y xy).symm ▸ xy
  have inTarget (w : SharpSeedMeasuredWindow_m Z ω B S B) :
      M.MemberSubset w.indiscernibles w.target := fun x hx =>
    ((w.fullChart.layer.cut x).mp (w.measure.ultra.1.1 w.indiscernibles w.large x hx)).1
  let d := W.fullChart.layer
  have bX := d.graph.output_mem_of_pairMember (d.seed_members B seed.2.2.1)
  exact map.mc_truth_l (kp_pair_l (ZF.modelsKP Z)) Z seed.1.1 (fun x hx => fixed (d.target_transitive B bX x hx)) (fixed bX)
    nω mω param (row.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun x hx => inTarget W x (sub x hx)))
    (row.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun x hx => inTarget W' x (sub' x hx)))
    (fun i _ x y ix xy => diagonal x y xy ▸ ix) formula

/-- 一个在两个原不可分辨集中实现的内部元组逐项比较其蓝图。 -/
private theorem measured_blueprint_compare_l
    {ω B S D D' : M.Domain} {W W' : SharpSeedMeasuredWindow_m Z ω B S B}
    (seed : Lr_seed_d Z ω B S)
    (left : SharpSeedMeasuredBlueprint_d Z W D) (right : SharpSeedMeasuredBlueprint_d Z W' D')
    (inclusion : ∃ F, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω W.code W'.code W.target W'.target F ∧
      ∀ x y, Rd_entry_d x y F → x = y)
    (rows : ∀ n, M.mem n ω → ∃ L s, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n L ∧
      M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n ∧
      M.MemberSubset L W.indiscernibles ∧ M.MemberSubset L W'.indiscernibles) : D = D' := by
  classical
  obtain ⟨C, Q, L, P, T, J, A, F, family, bp⟩ := left.tasks
  obtain ⟨C', Q', L', P', T', J', A', F', family', bp'⟩ := right.tasks
  obtain ⟨rfl, rfl, rfl, rfl⟩ := sharp_seed_measured_task_pools_eq_l Z family family'
  apply Z.1.eq_of_same_members D D'
  intro j
  by_cases hj : M.mem j J
  · obtain ⟨q, hq, p, hp, jp⟩ := (family.domain j).mp hj
    obtain ⟨a, ha, n, hn, aq⟩ := (family.labels q).mp hq
    obtain ⟨l, G, v, formula⟩ := (family.codes a).mp ha
    obtain ⟨m, hm, param⟩ := (family.params p).mp hp
    have task : Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j a n p := ⟨q, aq, jp⟩
    obtain ⟨N, s, row, inc, sub, sub'⟩ := rows n hn
    have seq := fn0_of_function_l (ZF.modelsKP Z) row
    have par := fn0_of_function_l (ZF.modelsKP Z) param
    have tr := sharp_lr_measured_common_tuple_truth_l Z seed inclusion row sub sub' hn hm param formula
    exact (bp.read_l (kp_pair_l (ZF.modelsKP Z)) left.indiscernible hj task formula hn hm par (seq.mono_target_l sub) inc).trans
      (tr.trans (bp'.read_l (kp_pair_l (ZF.modelsKP Z)) right.indiscernible hj task formula hn hm par (seq.mono_target_l sub') inc).symm)
  · exact ⟨fun hd => (hj ((bp j).mp hd).1).elim, fun hd => (hj ((bp' j).mp hd).1).elim⟩

/-- 公共指标覆盖对象模型的 ω 时，每个内部元数都有同一张比较图，故蓝图相等。 -/
theorem SharpSeedMeasuredBlueprint_d.compare_on_prefix_l
    {ω B S D D' δ C k E L C' k' E' L' : M.Domain}
    {W W' : SharpSeedMeasuredWindow_m Z ω B S B}
    (left : SharpSeedMeasuredBlueprint_d Z W D) (right : SharpSeedMeasuredBlueprint_d Z W' D')
    (seed : Lr_seed_d Z ω B S)
    (short : SharpSeedMeasuredStage_d Z W δ C k E L)
    (short' : SharpSeedMeasuredStage_d Z W' δ C' k' E' L')
    (extension : SharpSeedMeasuredExtension_d Z W W' δ) (long : M.MemberSubset ω δ) : D = D' := by
  refine measured_blueprint_compare_l Z seed left right extension.inclusion (fun n hn => ?_)
  have hw := seed.1.1
  obtain ⟨T, s, _, row, inc, sub, sub', _, _, _, _, _⟩ :=
    short.common_internal_tuple_l Z short' hw extension (hw.members_areOrdinals (ZF.modelsKP Z) n hn)
      (fun i hi => long i (hw.transitive (ZF.modelsKP Z) n hn i hi))
  exact ⟨T, s, row.1.1, inc, sub, sub'⟩

/-- 给定同一高度和同一原测度，比较列从两个实际齐化集的测度交集中取得。 -/
theorem SharpSeedMeasuredBlueprint_d.compare_same_measure_l
    {ω B S D D' : M.Domain} {W W' : SharpSeedMeasuredWindow_m Z ω B S B}
    (left : SharpSeedMeasuredBlueprint_d Z W D) (right : SharpSeedMeasuredBlueprint_d Z W' D')
    (seed : Lr_seed_d Z ω B S) (height : W.height = W'.height) (measure : W.measureSet = W'.measureSet)
    (long : M.MemberSubset ω W.height) : D = D' := by
  have level : Ja_value_d S W.height W'.target := height.symm ▸ W'.fullChart.layer.level
  have target := ja_value_unique_l S (ZF.models_kpi_l Z) W.fullChart.layer.level level
  have source : Smem_d (kp_pair_l (ZF.modelsKP Z)) W'.code W.target W'.relation := target.symm ▸ W'.source
  obtain ⟨code, _⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 W.source source
  obtain ⟨C, Q, L, P, T, J, A, F, family, bp⟩ := left.tasks
  obtain ⟨C', Q', L', P', T', J', A', F', family', bp'⟩ := right.tasks
  obtain ⟨rfl, rfl, rfl, rfl⟩ := sharp_seed_measured_task_pools_eq_l Z family family'
  have other : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω W.code W.target B B W'.indiscernibles J D' := by
    simpa only [code, target] using bp'
  have ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω W.code W.target B B W'.indiscernibles := by
    simpa only [code, target] using right.indiscernible
  have large : M.mem W'.indiscernibles W.measureSet := measure.symm ▸ W'.large
  exact bp_same_measure_eq_l Z seed.1.1 W.limit.1 long W.measure.ultra W.measure.nonprincipal
    W.measure.complete W.large large family bp other left.indiscernible ind

end YesMetaZFC.SetTheory.InnerModel.Relative
