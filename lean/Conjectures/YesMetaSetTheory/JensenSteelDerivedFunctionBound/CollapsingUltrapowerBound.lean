import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.DerivedCommonPoint
import YesMetaZFC.SetTheory.Card.Cofinality.Basic

/-! # 坍塌 weasel 最大基数以下的代表函数有界

Jensen–Steel Claim 5.12 的共尾列反证。逐点取得严格尾集，按共尾列将其收集成
实际函数图。若每行都属于派生超滤，共同点的函数值会严格超过一个更大的序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 代表函数值严格高于 b 的精确坐标集。 -/
set_predicate Js_value_tail_d / js_value_tail_m (D γ f b T) in M :=
  ⟪∀ x, x ∈ T ↔ x ∈ D ∧ ∃ y ∈ γ, rd_entry0_sat_l(x, y, f) ∧ b ∈ y⟫

/-- 在 ν 等于 γ 的背景共尾度且源对 ν 列封闭时，任何容许尾集的代表函数
    都在一个派生测度一集合上取值有界。尾集容许性由具体预鼠的幂集一致性给出。 -/
theoremₛ js_derived_function_bounded_l {ω N V A B π D D' a P U ν γ f : M.Domain}
    (hw : M.IsOmega ω) (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π)
    (algebra : Sc_algebra_d N) (closed : Ec_closed_d ν N)
    (lengthFixed : Rd_entry_d ν ν π)
    (indexFixed : ∀ i, M.mem i ν → Rd_entry_d i i π)
    (space : Rd_entry_d D D' π) (seed : M.mem a D')
    (derived : Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) π a D U) (ultra : FilterZF.Rel_ultra_d (ℳ := M) D P U)
    (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ) (fn : Fn0_d D γ f)
    (admissible : ∀ b, M.mem b γ → ∃ T, M.mem T P ∧ Js_value_tail_d D γ f b T) :
    ∃ b, M.mem b γ ∧ ∃ C, M.mem C U ∧
      ∀ x y, M.mem x C → Rd_entry_d x y f → M.mem y b := by
  apply Classical.byContradiction
  intro noBound
  obtain ⟨s, seq⟩ := cf.hasCofinalSequence
  have sequence := seq.isSetFunctionFromTo
  have measured i (hi : M.mem i ν) : ∃ T, M.mem T U ∧
      ∃ b, M.mem b γ ∧ Rd_entry_d i b s ∧ Js_value_tail_d D γ f b T := by
    obtain ⟨b, hb, ib⟩ := sequence.2.2 i hi
    obtain ⟨T, hT, tail⟩ := admissible b hb
    refine ⟨T, ?_, b, hb, ib, tail⟩
    obtain ⟨C, hC, complement⟩ := ultra.field.diff T hT
    rcases ultra.decides T C hT hC complement with inU | cinU
    · exact inU
    · exfalso
      obtain ⟨c, hc, bc⟩ := seq.isLimitOrdinal.2.2 b hb
      refine noBound ⟨c, hc, C, cinU, fun x y hx xy => ?_⟩
      obtain ⟨xD, outside⟩ := (complement x).mp hx
      have hy := (fn.bound_l xy).2
      rcases seq.isLimitOrdinal.1.compare_eq_l Z.1 hy hb with yb | yb | by'
      · exact yb.symm ▸ bc
      · exact (seq.isLimitOrdinal.1.mem hc).transitive b bc y yb
      · exact (outside ((tail x).mpr ⟨xD, y, hy, xy, by'⟩)).elim
  have unique i T S
      (left : ∃ b, M.mem b γ ∧ Rd_entry_d i b s ∧ Js_value_tail_d D γ f b T)
      (right : ∃ b, M.mem b γ ∧ Rd_entry_d i b s ∧ Js_value_tail_d D γ f b S) :
      T = S := by
    obtain ⟨b, _, ib, hT⟩ := left
    obtain ⟨c, _, ic, hS⟩ := right
    have eq := sequence.1.2 i b c ib ic
    subst c
    exact Z.1.eq_of_same_members T S (fun x => (hT x).trans (hS x).symm)
  obtainₛ F, graph, read := ⟪i ∈ ν ↦ T ∈ U |
    ∃ b ∈ γ, rd_entry0_sat_l(i, b, s) ∧ Js_value_tail_d(D, γ, f, b, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case bound =>
    intro i T hi tail
    obtain ⟨S, hS, cut⟩ := measured i hi
    exact (unique i T S tail cut).symm ▸ hS
  obtain ⟨x, hx, common⟩ := js_derived_common_point_l Z hw Ntrans Vtrans emb algebra closed
    lengthFixed indexFixed space seed derived (fn0_of_function_l (ZF.modelsKP Z) graph)
  obtain ⟨y, hy, xy⟩ := fn.2.1 x hx
  obtain ⟨R, range, union⟩ := seq.isLimit.2.2
  obtain ⟨b, hb, yb⟩ := (union y).mp hy
  obtain ⟨i, ib⟩ := (range b).mp hb
  obtain ⟨T, _, iT⟩ := graph.2.2 i (sequence.input_mem_of_pairMember ib)
  obtain ⟨_, c, _, ic, tail⟩ := (read i T).mp iT
  have eq := sequence.1.2 i b c ib ic
  subst c
  obtain ⟨_, z, _, xz, bz⟩ := (tail x).mp (common i T iT)
  have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 x y z xy xz
  subst z
  exact KP.mem_irrefl_d (ZF.modelsKP Z) y ((seq.isLimitOrdinal.1.mem hy).transitive b bz y yb)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
