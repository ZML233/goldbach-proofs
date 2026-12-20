import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreTruth

/-! # 第一核上的任意参数查询

投影以下的查询元素、原生公式码、变量位置和内部有限赋值均由逆坍塌固定。
因此任意一对对应参数都在投影上定义同一个子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 内部有限赋值与程序编号在同一张逆坍塌图上固定。 -/
theoremₛ Ra_c1_d.fixes_query_parameters_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b a n F r i e s : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (iw : M.mem i ω) (ew : M.mem e ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s e ρ) :
    Rd_entry_d a a j ∧ Rd_entry_d i i j ∧ Rd_entry_d s s j := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨V, closed, low, fix⟩ := h.fixed_rud_l Z hw oa hC hs hp.1.transitive
  have nt : M.MemberSubset ω V := fun x hx => low x (ja_pr1_omega_l Z hw oa hC hp x hx)
  exact ⟨fix a (rd_sformula_mem_l Z hw closed nt ha.1), fix i (nt i iw),
    fix s (rd_finite_seq_mem_l Z hw closed (nt i iw) ew (fn.mono_target_l I low))⟩

/-- 任意参数和它的逆坍塌像在共同投影上给出同一个单参数 Σ₁ 定义。 -/
theoremₛ Ra_c1_d.one_parameter_subset_iff_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b d S q t W : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (hd : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B D S) (qt : Rd_entry_d q t j) :
    Ra_s1_p_subset_d (ZF.modelsKP Z) ω d B ρ q W ↔
      Ra_s1_p_subset_d (ZF.modelsKP Z) ω c C ρ t W := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨d', S', c', R', src, dst, f⟩ := h.embedding
  obtain ⟨ed, es⟩ := spred_unique_l I Z.1 src hd
  obtain ⟨ec, er⟩ := spred_unique_l I Z.1 dst hs
  subst d'
  subst S'
  subst c'
  subst R'
  have read {a n F r i e x : M.Domain} (ha : Ss1_formula_d I ω a n F r)
      (iw : M.mem i ω) (ew : M.mem e ω) (zero : Num_d 0 e) (xr : M.mem x ρ) :
      Ssk_wit_d I ω d B q a i e x ↔ Ssk_wit_d I ω c C t a i e x := by
    have emp := Structure.IsSequenceOfLength.empty I zero
    have fn : M.IsSetFunctionFromTo I e e ρ := ⟨emp.2.1, emp.2.2, fun x hx => (zero x hx).elim⟩
    obtain ⟨aa, ii, ee⟩ := h.fixes_query_parameters_l Z hw oa hC hs hp ha iw ew fn
    exact f.native_truth_l Z hw h.level.1 oa h.level.2.1 hC hd hs (h.fixed x xr) qt aa ii ee ha iw
  constructor
  · intro hW
    obtain_dep ⟨_, a, n, F, r, i, iw, e, ew, zero, ha, spec⟩ := hW
    exact ⟨f.inject.1.output_mem_of_pairMember qt, a, n, F, r, i, iw, e, ew, zero, ha,
      fun x => (spec x).trans (and_congr_right fun xr => read ha iw ew zero xr)⟩
  · intro hW
    obtain_dep ⟨_, a, n, F, r, i, iw, e, ew, zero, ha, spec⟩ := hW
    exact ⟨f.inject.1.input_mem_of_pairMember qt, a, n, F, r, i, iw, e, ew, zero, ha,
      fun x => (spec x).trans (and_congr_right fun xr => (read ha iw ew zero xr).symm)⟩

end YesMetaZFC.SetTheory.InnerModel
