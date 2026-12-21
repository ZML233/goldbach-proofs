import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredCofinalTruth
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredOrbitTruth

/-! # 有限历史的原后继码由同一临界轨道解释 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 任取原全类自嵌入的有限递增临界轨道元组。两条原历史的实际尾窗均含这些
    坐标，并在同一 (L[a]) 中用原 (D) 的同一位解释扩充公式。 -/
theoremₛ Sharp_measured_successor_readback_m.read_mixed_critical_orbit_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure)
    (above : M.mem ω κ) {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    let L := ja_model_l (ZFC.models_zf_l C) a
    let name : L.Domain := ⟨a, sharp_relative_em_real_in_l (ZFC.models_zf_l C)
      edge.agreement.short_source.omega edge.agreement.short_source.real⟩
    (∀ k : Nat, edge.short_window.critical_orbit_l k = edge.long_window.critical_orbit_l k) ∧
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
      ∀ (k : Nat) (s : Fin n → Fin k), (∀ i j, i < j → s i < s j) →
        (∀ i, M.mem (edge.short_window.critical_orbit_l (s i).val).val
            (edge.short_window.image_iterate_l edge.agreement.short_source.H k) ∧
          M.mem (edge.long_window.critical_orbit_l (s i).val).val
            (edge.long_window.image_iterate_l edge.agreement.long_source.H k)) ∧
        (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a)
          ⟨fun i => edge.short_window.critical_orbit_l (s i).val, fun _ => name⟩ p) ∧
        (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a)
          ⟨fun i => edge.long_window.critical_orbit_l (s i).val, fun _ => name⟩ p) := by
  let A := edge.agreement.short_source
  let B := edge.agreement.long_source
  let left := edge.short_window
  let right := edge.long_window
  have same (k : Nat) : left.critical_orbit_l k = right.critical_orbit_l k := by
    induction k with
    | zero => exact Subtype.ext rfl
    | succ k ih =>
      change edge.short_window.shift (left.critical_orbit_l k) =
        edge.long_window.shift (right.critical_orbit_l k)
      rw [ih, edge.same_shift]
  obtain ⟨sle, lle, _, _⟩ := edge.cofinal_window_elementary_l C above
  obtain ⟨len, q, l, F, r, num, bit, arity, syntaxCode, number, pair, nat, fromLeft, fromRight, _, _⟩ :=
    edge.read p closed
  have fixedL : left.image D = D := by
    simpa only [edge.agreement.codes.1] using left.fixed_code
  have fixedR : right.image D = D := by
    simpa only [edge.agreement.codes.2] using right.fixed_code
  have leftTruth := left.read_iterated_tail_l sle fixedL nat p closed
    (fun g inH ordered => (fromLeft g inH ordered).1)
  have rightTruth := right.read_iterated_tail_l lle fixedR nat p closed
    (fun g inH ordered => (fromRight g inH ordered).1)
  refine ⟨same, len, q, l, F, r, num, bit, arity, syntaxCode, number, pair, nat, ?_⟩
  intro k s inc
  have inLeft (i : Fin n) : M.mem (left.critical_orbit_l (s i).val).val (left.image_iterate_l A.H k) :=
    left.critical_orbit_mem_l (s i).isLt
  have inRight (i : Fin n) : M.mem (right.critical_orbit_l (s i).val).val (right.image_iterate_l B.H k) :=
    right.critical_orbit_mem_l (s i).isLt
  exact ⟨fun i => ⟨inLeft i, inRight i⟩,
    leftTruth k (fun i => left.critical_orbit_l (s i).val) inLeft
      (fun i j ij => left.critical_orbit_increasing_l (inc i j ij)),
    rightTruth k (fun i => right.critical_orbit_l (s i).val) inRight
      (fun i j ij => right.critical_orbit_increasing_l (inc i j ij))⟩

end YesMetaZFC.SetTheory.InnerModel
