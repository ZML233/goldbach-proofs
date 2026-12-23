import Conjectures.TriangleLogSaving.Jg05.Data

namespace Conjectures.TriangleLogSaving.Jg05Proof

theorem colsK_ok :
    (List.range 175).all (fun x =>
      (colsK x).all fun r => decide (r < 177) && (kMask r).testBit x) = true := by
  decide +kernel

theorem colsK_nodup : (List.range 175).all (fun z => (colsK z).Nodup) = true := by decide +kernel

theorem rbIFast_eq : (List.range 175).all (fun i => rbIFast i == rbI i) = true := by decide +kernel

theorem bad0_in_B13 :
    (List.range 175).all (fun r =>
      (origToIdx r < 168 && (origId (origToIdx r) == r)) ||
      (List.range 175).all fun x => !((rbIFast r).testBit x) || B13List.contains x) = true := by
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem pI0 : ∀ y : Fin 175, y.val ≤ 0 ∨ pairTestI 0 y.val = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem pI1 : ∀ y : Fin 175, y.val ≤ 35 ∨ pairTestI 35 y.val = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem pI2 : ∀ y : Fin 175, y.val ≤ 70 ∨ pairTestI 70 y.val = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem pI3 : ∀ y : Fin 175, y.val ≤ 105 ∨ pairTestI 105 y.val = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem pI4 : ∀ y : Fin 175, y.val ≤ 140 ∨ pairTestI 140 y.val = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem b13_all_0 : ([2, 4, 6, 8] : List ℕ).all checkB13Pt = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem b13_all_1 : ([22, 23, 37, 39] : List ℕ).all checkB13Pt = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem b13_all_2 : ([41, 58, 74, 78, 92] : List ℕ).all checkB13Pt = true := by decide +kernel

end Conjectures.TriangleLogSaving.Jg05Proof
