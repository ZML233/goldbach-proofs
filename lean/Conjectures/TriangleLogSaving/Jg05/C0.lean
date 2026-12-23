import Conjectures.TriangleLogSaving.Jg05.Data

namespace Conjectures.TriangleLogSaving.Jg05Proof

theorem rawMask_match :
    (List.range 175).all (fun r =>
      (List.range 175).all fun x =>
        (rawMask r).testBit x == (decide (x ≠ 105 ∧ x ≠ 109 ∧ x ≠ 115 ∧ x ≠ 129) && hitBool x r)) = true := by
  decide +kernel

theorem masks_clean :
    (s0Mask &&& dMask == s0Mask) && (s0Mask < 2 ^ 175) && (cnt s0Mask 175 == 80) &&
    ((List.range 175).all fun r => (rawMask r &&& dMask == rawMask r) && (rawMask r < 2 ^ 175)) &&
    ((List.range 177).all fun i => (kMask i &&& dMask == kMask i) && (kMask i < 2 ^ 175) &&
      (kMask i != 0) && (kMask i != dMask) && (cnt (kMask i &&& s0Mask) 175 % 2 == 0)) &&
    ((List.range 168).all fun i => origId i < 175 && (kMask i == rawMask (origId i))) &&
    ((List.range 35).all fun p => origId p == p) = true := by
  decide +kernel

theorem masks_distinct :
    ((List.range 175).all fun r => (List.range 175).all fun s => decide (r = s) || (rawMask r != rawMask s)) &&
    ((List.range 177).all fun i => (List.range 177).all fun j => decide (i = j) || (kMask i != kMask j)) = true := by
  decide +kernel

theorem bad_check :
    ((List.range 175).filter fun r => cnt (rawMask r &&& s0Mask) 175 % 2 == 1).length = 7 ∧
    (List.range 175).all (fun r =>
      (cnt (rawMask r &&& s0Mask) 175 % 2 == 0) == (origToIdx r < 168 && (origId (origToIdx r) == r))) = true := by
  decide +kernel

theorem pivIdx_lt : ∀ r : Fin 171, pivIdx r < 177 := by decide +kernel
theorem dPt_inj_k : ∀ a b : Fin 171, dPt a = dPt b → a = b := by decide +kernel
theorem x_disj : ∀ k : Fin 171, xPos k &&& xNeg k = 0 := by decide +kernel
theorem mulRow3_check : ∀ r : Fin 171, mulRow3 r = (2 ^ r.val, 0) := by decide +kernel

theorem u_disjoint :
    (List.range 9).all (fun a => (List.range 9).all fun b =>
      decide (a = b) || ((kMask (168 + a) &&& kMask (168 + b)) == 0)) = true := by
  decide +kernel

theorem parent_prop :
    ((List.range 168).all fun i =>
      (label i < 35) && (label (label i) == label i) &&
      ((kMask i &&& kMask (label i)) == kMask i) &&
      (decide (i < 35) == decide (origId i < 35))) &&
    ((List.range 168).all fun i => (List.range 168).all fun j =>
      !((kMask i &&& kMask j) != 0) ||
        ((!(decide (35 ≤ i) && decide (35 ≤ j) && (label i == label j)) || decide (i = j)) &&
         (!(label i % 7 == label j % 7) || (label i == label j)) &&
         ((label i + 3) % 7 != label j % 7))) &&
    (dPtsList.all fun x => ((List.range 35).filter fun p => (kMask p).testBit x).length == 3) = true := by
  decide +kernel

theorem v5_orth_all : (List.finRange 5).all v5OrthCheckFast = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem digit_valid : ∀ r : Fin 177, digitOK r.val := by decide +kernel

theorem lanes_bound_nat : ∀ l : Fin 5, (lanes l).natAbs * (10 * 2 ^ 96) ≤ heads + steps := by decide +kernel

end Conjectures.TriangleLogSaving.Jg05Proof
