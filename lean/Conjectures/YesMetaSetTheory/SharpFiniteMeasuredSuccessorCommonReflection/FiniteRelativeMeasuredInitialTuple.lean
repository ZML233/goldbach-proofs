import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCommonReflection.FiniteRelativeMeasuredInitialInclusion

/-! # 两条初等包含上的共同原尾元组 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 同一内部有限函数图提供两层的原坐标。任意命名公式在其两条实际包含像上读取同一个码位。 -/
theoremₛ Sharp_measured_successor_readback_m.read_common_initial_tuple_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure)
    (above : M.mem ω κ) {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    let A := edge.agreement.short_source
    let B := edge.agreement.long_source
    let X := rt_model_l A.X ⟨⟨a, A.name_mem⟩⟩
    let Y := rt_model_l B.X ⟨⟨a, B.name_mem⟩⟩
    let T := rt_model_l (edge.short_window.image A.X) ⟨⟨a, edge.short_window.name_mem⟩⟩
    let W := rt_model_l (edge.long_window.image B.X) ⟨⟨a, edge.long_window.name_mem⟩⟩
    ∃ len q l F r num bit S s,
      Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s len S ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s len ∧
      M.MemberSubset S A.H ∧ M.MemberSubset S B.H ∧
      ∃ (g : Fin n → X.Domain) (h : Fin n → Y.Domain),
        (∀ i, (g i).val = (h i).val ∧ ∃ j, Num_d i.val j ∧ Rd_entry_d j (g i).val s) ∧
        (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : T.Domain => M.mem x.val a)
          (image_env_l edge.short_window.source_inclusion_l ⟨g, fun _ => ⟨a, A.name_mem⟩⟩) p) ∧
        (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : W.Domain => M.mem x.val a)
          (image_env_l edge.long_window.source_inclusion_l ⟨h, fun _ => ⟨a, B.name_mem⟩⟩) p) := by
  dsimp only
  let A := edge.agreement.short_source
  let B := edge.agreement.long_source
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, short, long, _, _⟩ :=
    edge.read_initial_inclusions_l C above p closed
  have lenω := num_mem_l (ZFC.models_zf_l C).1 A.omega arity
  obtain ⟨S, s, tuple, increasing, sA, sB, _, _, _, _, _, _⟩ :=
    (edge.named_code_l C above).read_common_tuple_l lenω form number pair
  have numerals (i : Fin n) : ∃ j : M.Domain, Num_d i.val j := num_exists_l (ZF.modelsKP (ZFC.models_zf_l C)) i.val
  obtain ⟨index, indexed⟩ := Classical.axiomOfChoice numerals
  have inLen (i : Fin n) : M.mem (index i) len := num_lt_l (ZFC.models_zf_l C).1 (indexed i) arity i.isLt
  have rows (i : Fin n) : ∃ x, M.mem x S ∧ Rd_entry_d (index i) x s :=
    tuple.1.1.2.2 (index i) (inLen i)
  obtain ⟨point, live⟩ := Classical.axiomOfChoice rows
  have inA (i : Fin n) : M.mem (point i) A.H := sA _ (live i).1
  have inB (i : Fin n) : M.mem (point i) B.H := sB _ (live i).1
  let g (i : Fin n) : {x // M.mem x A.X} :=
    ⟨point i, ((A.height _).mp ((A.cofinal_l (ZFC.models_zf_l C)).2.1 _ (inA i))).1⟩
  let h (i : Fin n) : {x // M.mem x B.X} :=
    ⟨point i, ((B.height _).mp ((B.cofinal_l (ZFC.models_zf_l C)).2.1 _ (inB i))).1⟩
  have ordered (i j : Fin n) (lt : i < j) : M.mem (point i) (point j) :=
    increasing.2 (index i) (inLen i) (index j) (inLen j)
      (num_lt_l (ZFC.models_zf_l C).1 (indexed i) (indexed j) lt) _ _ (live i).2 (live j).2
  exact ⟨len, q, l, F, r, num, bit, S, s, arity, form, number, pair, nat,
    tuple, increasing, sA, sB, g, h,
    (fun i => ⟨rfl, index i, indexed i, (live i).2⟩), short g inA ordered, long h inB ordered⟩

end YesMetaZFC.SetTheory.InnerModel
