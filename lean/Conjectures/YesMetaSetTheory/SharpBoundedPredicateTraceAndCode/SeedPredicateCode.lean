import Conjectures.YesMetaSetTheory.SharpBoundedPredicateTraceAndCode.BoundedPredicateShift
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeSharpCode
import Conjectures.YesMetaSetTheory.SharpRelativeDelta0ClassTruth.MeasuredNamedDelta0ClassTruth
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.SeedBlueprintCode

/-! # 同一蓝图的空附加参数码在原谓词并类中的读回 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 固定原命名集合后，种子蓝图在空附加参数处的实数就是相对谓词码。
    两种读取使用同一个公式、同一个自然数编号、同一个元数和同一个位。 -/
theoremₛ Sharp_seed_code_d.relative_real_l {ω κ c X B A H C Q S P T J N F D zero U : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x zero)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B A C Q S P T J N F)
    (blueprint : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H J D)
    (code : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D zero U) :
    Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero U := by
  have sequence := Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP Z)) empty
  have graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) zero zero B :=
    ⟨sequence.2.1, sequence.2.2, fun i hi => (empty i hi).elim⟩
  have zeroQ : M.mem zero Q := (family.params zero).mpr ⟨zero, hw.empty_mem_l Z.1 empty, graph⟩
  intro v
  constructor
  · intro hv
    obtain_dep ⟨vω, q, n, i, j, nω, number, pair, jD, task⟩ := (code v).mp hv
    obtain_dep ⟨jJ, q', n', zero', task', truth⟩ := (blueprint j).mp jD
    obtain ⟨hq, hn, hz⟩ := task'.unique_l (kp_pair_l (ZF.modelsKP Z)) task
    subst q'
    subst n'
    subst zero'
    have qC := (family.task_l Z jJ task).1
    obtain_dep ⟨l, F, r, form⟩ := (family.codes q).mp qC
    exact ⟨vω, q, n, l, F, r, i, nω, number, pair, form, truth⟩
  · rintro ⟨vω, q, n, l, F, r, i, nω, number, pair, form, truth⟩
    obtain_dep ⟨j, jJ, task, _⟩ := family.index_l Z ((family.codes q).mpr ⟨l, F, r, form⟩) nω zeroQ
    have jD : M.mem j D := (blueprint j).mpr ⟨jJ, q, n, zero, task, truth⟩
    exact (code v).mpr ⟨vω, q, n, i, j, nω, number, pair, jD, task⟩

/-- 同一个种子实数读取原集合谓词的全类公式，也读取相同参数的移位像。
    源窗口命名的是实际内模型迹，两个读回均解释原集合的谓词。 -/
theoremₛ Sharp_seed_code_d.read_predicate_class_l
    {ω κ c X R B A E H C Q S P T J N F D zero U : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x zero)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B A C Q S P T J N F)
    (blueprint : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H J D)
    (code : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D zero U)
    (oc : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H)
    (base : M.MemberSubset B X) (coords : M.MemberSubset H κ)
    (layer : Ja_member_d E X) (transitive : M.TransitiveSet X)
    {nx : Nonempty {x // M.mem x X}} (aX : M.mem A X)
    (trace : ∀ x : (ja_model_l Z E).Domain, M.mem x.val E ↔ M.mem x.val A)
    (inclusion : Pe_d (sharp_named_layer_class_map_l Z layer (nx := nx)))
    (e : (ja_model_l Z E).Domain → (ja_model_l Z E).Domain) (elem : Pe_d e)
    (fix : e ⟨A, layer.transitive_l Z aX⟩ = ⟨A, layer.transitive_l Z aX⟩)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r i v, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q i ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) i len v ∧ M.mem v ω ∧
      ∀ (g : Fin n → (rt_model_l X nx).Domain), (∀ j, M.mem (g j).val H) →
        (∀ j k, j < k → M.mem (g j).val (g k).val) →
        let ρ : Env (rt_model_l X nx) n := ⟨g, fun _ => ⟨A, aX⟩⟩
        let η := image_env_l (sharp_named_layer_class_map_l Z layer) ρ
        let pred (x : (ja_model_l Z E).Domain) := M.mem x.val E
        (M.mem v U ↔ lp_expanded_satisfies_l pred η p) ∧
        (M.mem v U ↔ lp_expanded_satisfies_l pred (image_env_l e η) p) := by
  let L := ja_model_l Z E
  let S₀ := rt_model_l X nx
  let a : S₀.Domain := ⟨A, aX⟩
  let name : L.Domain := ⟨A, layer.transitive_l Z aX⟩
  have relative := code.relative_real_l Z hw empty family blueprint
  obtain ⟨len, q, l, F, r, i, v, length, form, number, pair, natural, read⟩ :=
    relative.read_expanded_l Z hw oc source ind base coords empty aX
      (rt_model_ext_l Z.1 transitive nx) p closed
  refine ⟨len, q, l, F, r, i, v, length, form, number, pair, natural, ?_⟩
  intro g inH inc
  let ρ : Env S₀ n := ⟨g, fun _ => a⟩
  let η := image_env_l (sharp_named_layer_class_map_l Z layer) ρ
  have sourceRead := read g inH inc
  have includeRead := sharp_ja_trace_formula_image_l (S := S₀) Z (A := E)
    (rt_model_ext_l Z.1 transitive nx) a name trace
    (sharp_named_layer_class_map_l Z layer) inclusion rfl p closed ρ
  have shiftRead := sharp_ja_trace_truth_l Z name trace e elem fix p closed η
  exact ⟨sourceRead.trans includeRead, sourceRead.trans (includeRead.trans shiftRead)⟩

end YesMetaZFC.SetTheory.InnerModel
