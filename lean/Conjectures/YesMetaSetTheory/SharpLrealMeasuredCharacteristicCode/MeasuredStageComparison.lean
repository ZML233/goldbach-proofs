import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredStageProducer

/-! # 两份实际测度窗口在共同短阶段上的图 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

namespace SharpSeedMeasuredStage_d

variable {ω B S u₀ δ C k E L C' k' E' L' : M.Domain}
variable {W W' : SharpSeedMeasuredWindow_m Z ω B S u₀}

/-- 相同短长度和原值包含给出同一个实际短源层、逆坍塌图、短枚举和短取值集。 -/
theorem same_prefix_l (left : SharpSeedMeasuredStage_d Z W δ C k E L)
    (right : SharpSeedMeasuredStage_d Z W' δ C' k' E' L')
    (hw : M.IsOmega ω) (extension : SharpSeedMeasuredExtension_d Z W W' δ) :
    C = C' ∧ k = k' ∧ E = E' ∧ L = L' := by
  have aligned := left.stage.retarget_l Z hw right.stage.below extension
  obtain ⟨source, graph⟩ := aligned.choice_l Z right.stage
  have move {i x : M.Domain} (edge : Rd_entry_d i x E) : Rd_entry_d i x E' := by
    obtain ⟨hi, ix⟩ := (left.restrict.2 i x).mp edge
    exact (right.restrict.2 i x).mpr ⟨hi, extension.enumeration i x hi ix⟩
  have edges (i x : M.Domain) : Rd_entry_d i x E ↔ Rd_entry_d i x E' := by
    refine ⟨fun ix => move ix, fun ix => ?_⟩
    have hi := right.enumerates.1.1.input_mem_of_pairMember ix
    obtain ⟨y, _, iy⟩ := left.enumerates.1.1.2.2 i hi
    exact (right.enumerates.1.1.1.2 i y x (move iy) ix) ▸ iy
  have enum := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := (kp_pair_l (ZF.modelsKP Z))) Z.1
    left.restrict.1 right.restrict.1 edges
  refine ⟨source, graph, enum, Z.1.eq_of_same_members L L' (fun x => ⟨?_, ?_⟩)⟩
  · intro hx
    obtain ⟨i, _, ix⟩ := left.enumerates.2 x hx
    exact right.enumerates.1.1.output_mem_of_pairMember ((edges i x).mp ix)
  · intro hx
    obtain ⟨i, _, ix⟩ := right.enumerates.2 x hx
    exact left.enumerates.1.1.output_mem_of_pairMember ((edges i x).mpr ix)

/-- 沿短逆坍塌图的实际逆函数复合，得到内部源坐标图。 -/
theorem internal_pullback_l (stage : SharpSeedMeasuredStage_d Z W δ C k E L)
    {n s : M.Domain} (row : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n L) :
    ∃ t, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t n C ∧
      ∀ i x, Rd_entry_d i x t ↔ M.mem i n ∧ ∃ y, Rd_entry_d i y s ∧ Rd_entry_d x y k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, chart⟩ := stage.stage.realization
  let d := chart.layer
  obtain ⟨Y, range⟩ := ZF.exists_range_of_setFunction Z (kp_pair_l (ZF.modelsKP Z)) d.graph.1 d.graph.2.1
  have kf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) k C Y :=
    ⟨d.graph.1, d.graph.2.1, fun x hx =>
      (d.graph.2.2 x hx).imp fun y hy => ⟨(range y).mpr ⟨x, hy.2⟩, hy.2⟩⟩
  have kb : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C Y := ⟨⟨kf, chart.injection.2⟩,
    fun y hy => ((range y).mp hy).imp fun x xy => ⟨kf.input_mem_of_pairMember xy, xy⟩⟩
  obtain ⟨h, inverse, read⟩ := ZF.exists_inverseBijectionWithPairs Z (kp_pair_l (ZF.modelsKP Z)) kb
  have rowY := row.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun x hx => (range x).mpr (stage.represented x hx))
  obtain ⟨t, tf, tr⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) rowY inverse.1.1
  exact ⟨t, tf, fun i x => (tr i x).trans ⟨fun ⟨hi, y, iy, yx⟩ => ⟨hi, y, iy, (read y x).mp yx⟩,
    fun ⟨hi, y, iy, xy⟩ => ⟨hi, y, iy, (read y x).mpr xy⟩⟩⟩

/-- 共同短长度中的任意内部元数由同一个目标坐标图和同一个源坐标图实现。 -/
theorem common_internal_tuple_l (left : SharpSeedMeasuredStage_d Z W δ C k E L)
    (right : SharpSeedMeasuredStage_d Z W' δ C' k' E' L')
    (hw : M.IsOmega ω) (extension : SharpSeedMeasuredExtension_d Z W W' δ)
    {n : M.Domain} (hn : M.IsOrdinal n) (inside : M.MemberSubset n δ) :
    ∃ T s t, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) s n T ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n ∧
      M.MemberSubset T W.indiscernibles ∧ M.MemberSubset T W'.indiscernibles ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s E n ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s E' n ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t n C ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t n C' ∧
      (∀ i x, Rd_entry_d i x t ↔ M.mem i n ∧ ∃ y, Rd_entry_d i y s ∧ Rd_entry_d x y k) ∧
      (∀ i x, Rd_entry_d i x t ↔ M.mem i n ∧ ∃ y, Rd_entry_d i y s ∧ Rd_entry_d x y k') := by
  obtain ⟨sourceEq, graphEq, enumEq, rangeEq⟩ := left.same_prefix_l Z right hw extension
  subst C' k' E' L'
  obtain ⟨T, s, _, sub, cut, row, increasing⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hn inside left.enumerates.1.1 left.increasing
  obtain ⟨t, source, read⟩ := left.internal_pullback_l Z (row.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub)
  have inIndiscernibles {Q : SharpSeedMeasuredWindow_m Z ω B S u₀}
      (a : SharpSeedMeasuredStage_d Z Q δ C k E L) : M.MemberSubset T Q.indiscernibles := by
    intro x hx
    obtain ⟨i, _, ix⟩ := row.2 x hx
    have edge := ((cut.2 i x).mp ix).2
    exact Q.enumerates.1.1.output_mem_of_pairMember (((a.restrict.2 i x).mp edge).2)
  exact ⟨T, s, t, row, increasing, inIndiscernibles left, inIndiscernibles right,
    cut, cut, source, source, read, read⟩

end SharpSeedMeasuredStage_d
end YesMetaZFC.SetTheory.InnerModel.Relative
