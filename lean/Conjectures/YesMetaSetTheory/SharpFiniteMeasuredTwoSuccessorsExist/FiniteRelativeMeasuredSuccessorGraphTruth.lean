import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredTwoSuccessorsExist.FiniteRelativeMeasuredCriticalGraph
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredSuccessorOrbit

/-! # 由内部轨道图读取原后继实数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 每个原公式码位读取从内部图按任意递增自然数指标选择的坐标。
    这些坐标来自两条实际尾窗中的同一临界轨道。 -/
def Sharp_measured_graph_truth_d {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    (G : M.Domain) {n : Nat} (p : LpExpandedFormula n) : Prop :=
  let L := ja_model_l Z a
  let name : L.Domain := ⟨a, sharp_relative_em_real_in_l Z
    edge.agreement.short_source.omega edge.agreement.short_source.real⟩
  ∃ len q l P r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l P r ∧
    Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
    ∀ (index : Fin n → M.Domain), (∀ i, M.mem (index i) ω) →
      (∀ i j, i < j → M.mem (index i) (index j)) →
      ∃ coord : Fin n → L.Domain,
        (∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (index i) (coord i).val G) ∧
        (∀ i j, i < j → M.mem (coord i).val (coord j).val) ∧
        (∃ (k : Nat) (s : Fin n → Fin k), ∀ i,
          coord i = edge.short_window.critical_orbit_l (s i).val ∧
          coord i = edge.long_window.critical_orbit_l (s i).val ∧
          M.mem (coord i).val (edge.short_window.image_iterate_l edge.agreement.short_source.H k) ∧
          M.mem (coord i).val (edge.long_window.image_iterate_l edge.agreement.long_source.H k)) ∧
        (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a)
          ⟨coord, fun _ => name⟩ p)

private theorem finite_nat_tuple_bound_l {n : Nat} (t : Fin n → Nat) :
    ∃ k, ∀ i, t i < k := by
  revert t
  induction n with
  | zero =>
    intro t
    exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro t
    obtain ⟨k, bound⟩ := ih (fun i : Fin n => t i.succ)
    refine ⟨max (t 0 + 1) k, fun i => Fin.cases (motive := fun i => t i < max (t 0 + 1) k) ?_ ?_ i⟩
    · exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
    · intro j
      exact Nat.lt_of_lt_of_le (bound j) (Nat.le_max_right _ _)

variable (C : M.Models ZFC)

/-- 两个原窗口的全类真值读回沿同一内部 ω 图选取坐标。 -/
theoremₛ Sharp_measured_successor_readback_m.read_internal_critical_graph_l
    {ω κ U zero a D δ F G : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure)
    (orbit : SharpMeasuredCriticalGraph_d (ZFC.models_zf_l C) ω κ U δ F G measure)
    (above : M.mem ω κ) (wf : WellFounded M.mem)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    Sharp_measured_graph_truth_d (ZFC.models_zf_l C) edge G p := by
  obtain ⟨same, len, q, l, P, r, num, bit, arity, form, number, pair, bitω, read⟩ :=
    edge.read_mixed_critical_orbit_l C above p closed
  refine ⟨len, q, l, P, r, num, bit, arity, form, number, pair, bitω, ?_⟩
  intro index inOmega ordered
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l C)) edge.agreement.short_source.omega).mp (wf.apply ω)
  let t (i : Fin n) := Classical.choose (standard (index i) (inOmega i))
  have code (i : Fin n) : Num_d (t i) (index i) :=
    Classical.choose_spec (standard (index i) (inOmega i))
  obtain ⟨k, bound⟩ := finite_nat_tuple_bound_l t
  let s (i : Fin n) : Fin k := ⟨t i, bound i⟩
  have inc (i j : Fin n) (before : i < j) : s i < s j :=
    (num_lt_iff_l (ZF.modelsKP (ZFC.models_zf_l C)) (code i) (code j)).mp (ordered i j before)
  obtain ⟨tail, truth, _⟩ := read k s inc
  let coord (i : Fin n) := edge.short_window.critical_orbit_l (s i).val
  have row (i : Fin n) : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (index i) (coord i).val G :=
    orbit.num_row_l (ZFC.models_zf_l C) edge.short_window (code i)
  refine ⟨coord, row, ?_, ⟨k, s, ?_⟩, truth⟩
  · intro i j before
    exact orbit.increasing.2 (index i) (inOmega i) (index j) (inOmega j) (ordered i j before)
      (coord i).val (coord j).val (row i) (row j)
  · intro i
    have longTail : M.mem (coord i).val
        (edge.long_window.image_iterate_l edge.agreement.long_source.H k) :=
      Eq.mp (congrArg
        (fun x : (ja_model_l (ZFC.models_zf_l C) a).Domain =>
          M.mem x.val (edge.long_window.image_iterate_l edge.agreement.long_source.H k))
        (same (s i).val).symm) (tail i).2
    exact ⟨rfl, same (s i).val, (tail i).1, longTail⟩

end YesMetaZFC.SetTheory.InnerModel
