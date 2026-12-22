import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SpecGate
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Reflection

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def fGraphEdgeList (k l p q : Nat) : List (Nat × Nat) :=
  let addF (f x g y : Nat) : Nat × Nat := (4 * f + x, 4 * g + y)
  let localM (f d : Nat) : List (Nat × Nat) :=
    ((List.range 4).filterMap fun x =>
      let y := x ^^^ d
      if x < y then some (addF f x f y) else none)
  let eRetained := (List.range 4).map fun x => addF 0 x 1 x
  let eEndCaps := localM 0 1 ++ localM 1 2
  let eInternals :=
    ((List.range (k + l - 2)).map (· + 2)).flatMap fun f => localM f 1 ++ localM f 2
  let arcEdges (startF m h : Nat) : List (Nat × Nat) :=
    let arc := [0] ++ ((List.range (m - 1)).map (· + startF)) ++ [1]
    (List.range m).flatMap fun a =>
      let d := if a = m - 1 then h else 0
      let uF := arc.getD a 0
      let vF := arc.getD (a + 1) 0
      (List.range 4).map fun x => addF uF x vF (x ^^^ d)
  eRetained ++ eEndCaps ++ eInternals ++ arcEdges 2 k p ++ arcEdges (2 + (k - 1)) l q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def mkFGraph (k l p q : Nat)
    (hvalid : allLt (2 * (4 * (k + l))) (fun e =>
      let pr := getPair (fGraphEdgeList k l p q) e
      decide (pr.1 < 4 * (k + l)) && decide (pr.2 < 4 * (k + l)) && decide (pr.1 ≠ pr.2)) = true) :
    EdgeIdGraph (4 * (k + l)) (2 * (4 * (k + l))) where
  ends := fun e =>
    let pr := getPair (fGraphEdgeList k l p q) e.val
    have hp := (allLt_iff (2 * (4 * (k + l))) _).mp hvalid e.val e.isLt
    have hp' : pr.1 < 4 * (k + l) ∧ pr.2 < 4 * (k + l) ∧ pr.1 ≠ pr.2 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2⟩
    (⟨pr.1, hp'.1⟩, ⟨pr.2, hp'.2.1⟩)
  no_loops := fun e => by
    have hp := (allLt_iff (2 * (4 * (k + l))) _).mp hvalid e.val e.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    intro heq
    exact hp.2 (congrArg Fin.val heq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_0_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 16, 17, 19, 18, 14, 15, 11, 3, 7, 5, 1]
  v0Inv := [0, 19, 3, 16, 1, 18, 2, 17, 5, 6, 4, 15, 8, 7, 13, 14, 9, 10, 12, 11]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 32, 16, 19, 17, 34, 13, 31, 27, 3, 7, 1, 4]
  v1 := [0, 4, 16, 18, 6, 2, 3, 7, 19, 15, 13, 17, 5, 1, 9, 11, 10, 14, 12, 8]
  v1Inv := [0, 13, 5, 6, 1, 12, 4, 7, 19, 14, 16, 15, 18, 10, 17, 9, 2, 11, 3, 8]
  e1 := [20, 36, 18, 38, 22, 5, 23, 39, 35, 15, 33, 37, 21, 25, 11, 9, 30, 14, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 16), (0, 19), (1, 5), (0, 1), (0, 17), (0, 5), (1, 15), (0, 4), (1, 14), (0, 7), (0, 13), (1, 17), (1, 9), (0, 9), (0, 11), (1, 2), (0, 10), (1, 0), (1, 12), (1, 4), (1, 6), (1, 19), (1, 13), (0, 3), (0, 15), (1, 18), (0, 6), (1, 16), (0, 14), (0, 8), (1, 10), (0, 12), (1, 8), (1, 1), (1, 11), (1, 3), (1, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_0_0 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 0 0) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_0_0 : HasEdgeIdTwoDecomp (mkFGraph 1 4 0 0 seedValid_1_4_0_0) :=
  checkEdgeId2_sound _ seedCert_1_4_0_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_0_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 16, 17, 19, 18, 14, 15, 11, 3, 7, 5, 1]
  v0Inv := [0, 19, 3, 16, 1, 18, 2, 17, 5, 6, 4, 15, 8, 7, 13, 14, 9, 10, 12, 11]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 32, 16, 19, 17, 34, 13, 31, 27, 3, 7, 1, 4]
  v1 := [0, 4, 17, 13, 15, 19, 6, 2, 3, 7, 18, 16, 5, 1, 9, 11, 10, 14, 12, 8]
  v1Inv := [0, 13, 7, 8, 1, 12, 6, 9, 19, 14, 16, 15, 18, 3, 17, 4, 11, 2, 10, 5]
  e1 := [20, 37, 33, 15, 35, 39, 22, 5, 23, 38, 18, 36, 21, 25, 11, 9, 30, 14, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 16), (0, 19), (1, 7), (0, 1), (0, 17), (0, 5), (1, 15), (0, 4), (1, 14), (0, 7), (0, 13), (1, 17), (1, 3), (0, 9), (0, 11), (1, 10), (0, 10), (1, 0), (1, 12), (1, 6), (1, 8), (1, 19), (1, 13), (0, 3), (0, 15), (1, 18), (0, 6), (1, 16), (0, 14), (0, 8), (1, 2), (0, 12), (1, 4), (1, 11), (1, 1), (1, 9), (1, 5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_0_1 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 0 1) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_0_1 : HasEdgeIdTwoDecomp (mkFGraph 1 4 0 1 seedValid_1_4_0_1) :=
  checkEdgeId2_sound _ seedCert_1_4_0_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_0_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 18, 16, 17, 19, 15, 11, 3, 7, 5, 1]
  v0Inv := [0, 19, 3, 16, 1, 18, 2, 17, 5, 6, 4, 15, 8, 7, 9, 14, 11, 12, 10, 13]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 14, 34, 18, 16, 19, 35, 31, 27, 3, 7, 1, 4]
  v1 := [0, 4, 18, 19, 5, 1, 9, 11, 10, 14, 15, 13, 17, 7, 3, 2, 6, 16, 12, 8]
  v1Inv := [0, 5, 15, 14, 1, 4, 16, 13, 19, 6, 8, 7, 18, 11, 9, 10, 17, 12, 2, 3]
  e1 := [20, 38, 17, 39, 21, 25, 11, 9, 30, 13, 15, 33, 37, 23, 5, 22, 36, 32, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 16), (0, 19), (1, 14), (0, 1), (0, 17), (0, 5), (1, 7), (0, 4), (1, 6), (0, 7), (1, 9), (0, 8), (1, 10), (0, 11), (1, 2), (0, 10), (0, 12), (1, 0), (1, 4), (1, 15), (1, 13), (1, 19), (1, 5), (0, 3), (0, 15), (1, 18), (0, 6), (1, 8), (0, 14), (1, 17), (1, 11), (0, 9), (0, 13), (1, 16), (1, 12), (1, 1), (1, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_0_2 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 0 2) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_0_2 : HasEdgeIdTwoDecomp (mkFGraph 1 4 0 2 seedValid_1_4_0_2) :=
  checkEdgeId2_sound _ seedCert_1_4_0_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_0_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 18, 16, 17, 19, 15, 11, 3, 7, 5, 1]
  v0Inv := [0, 19, 3, 16, 1, 18, 2, 17, 5, 6, 4, 15, 8, 7, 9, 14, 11, 12, 10, 13]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 14, 34, 18, 16, 19, 35, 31, 27, 3, 7, 1, 4]
  v1 := [0, 4, 19, 18, 5, 1, 9, 11, 10, 14, 15, 13, 17, 6, 2, 3, 7, 16, 12, 8]
  v1Inv := [0, 5, 14, 15, 1, 4, 13, 16, 19, 6, 8, 7, 18, 11, 9, 10, 17, 12, 3, 2]
  e1 := [20, 39, 17, 38, 21, 25, 11, 9, 30, 13, 15, 33, 37, 22, 5, 23, 36, 32, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 16), (0, 19), (1, 14), (0, 1), (0, 17), (0, 5), (1, 7), (0, 4), (1, 6), (0, 7), (1, 9), (0, 8), (1, 10), (0, 11), (1, 2), (0, 10), (0, 12), (1, 0), (1, 4), (1, 13), (1, 15), (1, 19), (1, 5), (0, 3), (0, 15), (1, 18), (0, 6), (1, 8), (0, 14), (1, 17), (1, 11), (0, 9), (0, 13), (1, 16), (1, 12), (1, 3), (1, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_0_3 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 0 3) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_0_3 : HasEdgeIdTwoDecomp (mkFGraph 1 4 0 3 seedValid_1_4_0_3) :=
  checkEdgeId2_sound _ seedCert_1_4_0_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_1_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 16, 17, 19, 18, 14, 15, 11, 3, 7, 5, 1]
  v0Inv := [0, 19, 3, 16, 1, 18, 2, 17, 5, 6, 4, 15, 8, 7, 13, 14, 9, 10, 12, 11]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 32, 16, 19, 17, 34, 13, 31, 27, 3, 7, 1, 4]
  v1 := [0, 5, 17, 13, 15, 19, 7, 2, 3, 6, 18, 16, 4, 1, 9, 11, 10, 14, 12, 8]
  v1Inv := [0, 13, 7, 8, 12, 1, 9, 6, 19, 14, 16, 15, 18, 3, 17, 4, 11, 2, 10, 5]
  e1 := [20, 37, 33, 15, 35, 39, 22, 5, 23, 38, 18, 36, 21, 25, 11, 9, 30, 14, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 16), (0, 19), (1, 7), (0, 1), (0, 17), (0, 5), (1, 15), (0, 4), (1, 14), (0, 7), (0, 13), (1, 17), (1, 3), (0, 9), (0, 11), (1, 10), (0, 10), (1, 0), (1, 12), (1, 6), (1, 8), (1, 19), (1, 13), (0, 3), (0, 15), (1, 18), (0, 6), (1, 16), (0, 14), (0, 8), (1, 2), (0, 12), (1, 4), (1, 11), (1, 1), (1, 9), (1, 5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_1_0 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 1 0) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_1_0 : HasEdgeIdTwoDecomp (mkFGraph 1 4 1 0 seedValid_1_4_1_0) :=
  checkEdgeId2_sound _ seedCert_1_4_1_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_1_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 11, 9, 8, 10, 14, 15, 19, 17, 13, 12, 16, 18, 7, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 17, 7, 6, 8, 5, 14, 13, 9, 10, 15, 12, 16, 11]
  e0 := [0, 6, 2, 5, 27, 11, 8, 10, 30, 13, 35, 19, 33, 12, 32, 18, 38, 7, 1, 4]
  v1 := [0, 5, 16, 17, 4, 1, 9, 13, 15, 11, 10, 2, 7, 3, 6, 19, 18, 14, 12, 8]
  v1Inv := [0, 5, 11, 13, 4, 1, 14, 12, 19, 6, 10, 9, 18, 7, 17, 8, 2, 3, 16, 15]
  e1 := [20, 36, 16, 37, 21, 25, 29, 15, 31, 9, 26, 22, 3, 23, 39, 17, 34, 14, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (1, 12), (0, 19), (0, 3), (0, 1), (0, 17), (0, 6), (1, 9), (0, 7), (0, 5), (0, 13), (0, 9), (1, 17), (1, 7), (1, 2), (1, 15), (0, 15), (0, 11), (1, 0), (1, 4), (1, 11), (1, 13), (1, 19), (1, 5), (1, 10), (0, 4), (1, 18), (1, 6), (0, 8), (1, 8), (0, 14), (0, 12), (1, 16), (0, 10), (1, 1), (1, 3), (0, 16), (1, 14)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_1_1 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 1 1) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_1_1 : HasEdgeIdTwoDecomp (mkFGraph 1 4 1 1 seedValid_1_4_1_1) :=
  checkEdgeId2_sound _ seedCert_1_4_1_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_1_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 11, 9, 8, 10, 14, 12, 13, 15, 19, 18, 16, 17, 7, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 17, 7, 6, 8, 5, 10, 11, 9, 12, 15, 16, 14, 13]
  e0 := [0, 6, 2, 5, 27, 11, 8, 10, 30, 14, 12, 15, 35, 17, 18, 16, 37, 7, 1, 4]
  v1 := [0, 5, 19, 17, 13, 9, 1, 4, 18, 14, 15, 11, 10, 2, 7, 3, 6, 16, 12, 8]
  v1Inv := [0, 6, 13, 15, 7, 1, 16, 14, 19, 5, 12, 11, 18, 4, 9, 10, 17, 3, 8, 2]
  e1 := [20, 39, 19, 33, 29, 25, 21, 38, 34, 13, 31, 9, 26, 22, 3, 23, 36, 32, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (1, 14), (0, 19), (0, 3), (0, 1), (0, 17), (0, 6), (1, 11), (0, 7), (0, 5), (0, 10), (1, 9), (0, 9), (0, 11), (0, 15), (0, 13), (0, 14), (1, 2), (1, 0), (1, 6), (1, 13), (1, 15), (1, 19), (1, 5), (1, 12), (0, 4), (1, 18), (1, 4), (0, 8), (1, 10), (1, 17), (1, 3), (1, 8), (0, 12), (1, 16), (0, 16), (1, 7), (1, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_1_2 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 1 2) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_1_2 : HasEdgeIdTwoDecomp (mkFGraph 1 4 1 2 seedValid_1_4_1_2) :=
  checkEdgeId2_sound _ seedCert_1_4_1_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_1_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 18, 16, 17, 19, 15, 11, 3, 7, 5, 1]
  v0Inv := [0, 19, 3, 16, 1, 18, 2, 17, 5, 6, 4, 15, 8, 7, 9, 14, 11, 12, 10, 13]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 14, 34, 18, 16, 19, 35, 31, 27, 3, 7, 1, 4]
  v1 := [0, 5, 18, 19, 4, 1, 9, 11, 10, 14, 15, 13, 17, 6, 3, 2, 7, 16, 12, 8]
  v1Inv := [0, 5, 15, 14, 4, 1, 13, 16, 19, 6, 8, 7, 18, 11, 9, 10, 17, 12, 2, 3]
  e1 := [20, 38, 17, 39, 21, 25, 11, 9, 30, 13, 15, 33, 37, 23, 5, 22, 36, 32, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 16), (0, 19), (1, 14), (0, 1), (0, 17), (0, 5), (1, 7), (0, 4), (1, 6), (0, 7), (1, 9), (0, 8), (1, 10), (0, 11), (1, 2), (0, 10), (0, 12), (1, 0), (1, 4), (1, 15), (1, 13), (1, 19), (1, 5), (0, 3), (0, 15), (1, 18), (0, 6), (1, 8), (0, 14), (1, 17), (1, 11), (0, 9), (0, 13), (1, 16), (1, 12), (1, 1), (1, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_1_3 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 1 3) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_1_3 : HasEdgeIdTwoDecomp (mkFGraph 1 4 1 3 seedValid_1_4_1_3) :=
  checkEdgeId2_sound _ seedCert_1_4_1_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_2_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 19, 18, 14, 10, 8, 9, 11, 15, 13, 12, 16, 17, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 5, 10, 11, 9, 12, 15, 14, 8, 13, 16, 17, 7, 6]
  e0 := [0, 6, 2, 5, 3, 39, 17, 34, 30, 10, 8, 11, 31, 15, 12, 32, 16, 37, 1, 4]
  v1 := [0, 6, 18, 16, 4, 2, 10, 11, 3, 5, 7, 1, 9, 13, 17, 19, 15, 14, 12, 8]
  v1Inv := [0, 11, 5, 8, 4, 9, 1, 10, 19, 12, 6, 7, 18, 13, 17, 16, 3, 14, 2, 15]
  e1 := [20, 38, 18, 36, 22, 26, 9, 27, 23, 7, 21, 25, 29, 33, 19, 35, 13, 14, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 4), (0, 19), (0, 3), (0, 1), (1, 9), (0, 10), (1, 6), (0, 9), (0, 11), (0, 14), (1, 16), (1, 17), (0, 13), (0, 16), (0, 6), (1, 2), (1, 14), (1, 0), (1, 10), (1, 4), (1, 8), (1, 19), (1, 11), (1, 5), (1, 7), (1, 18), (1, 12), (0, 8), (0, 12), (0, 15), (1, 13), (0, 7), (1, 15), (1, 3), (0, 17), (1, 1), (0, 5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_2_0 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 2 0) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_2_0 : HasEdgeIdTwoDecomp (mkFGraph 1 4 2 0 seedValid_1_4_2_0) :=
  checkEdgeId2_sound _ seedCert_1_4_2_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_2_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 18, 19, 15, 11, 9, 8, 10, 14, 12, 13, 17, 16, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 5, 11, 10, 12, 9, 14, 15, 13, 8, 17, 16, 6, 7]
  e0 := [0, 6, 2, 5, 3, 38, 17, 35, 31, 11, 8, 10, 30, 14, 12, 33, 16, 36, 1, 4]
  v1 := [0, 6, 19, 17, 4, 2, 10, 11, 3, 5, 7, 1, 9, 13, 15, 14, 18, 16, 12, 8]
  v1Inv := [0, 11, 5, 8, 4, 9, 1, 10, 19, 12, 6, 7, 18, 13, 15, 14, 17, 3, 16, 2]
  e1 := [20, 39, 19, 37, 22, 26, 9, 27, 23, 7, 21, 25, 29, 15, 13, 34, 18, 32, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 4), (0, 19), (0, 3), (0, 1), (1, 9), (0, 10), (1, 6), (0, 11), (0, 9), (0, 14), (1, 14), (0, 13), (1, 13), (0, 16), (0, 6), (1, 16), (1, 2), (1, 0), (1, 10), (1, 4), (1, 8), (1, 19), (1, 11), (1, 5), (1, 7), (1, 18), (1, 12), (0, 12), (0, 8), (1, 17), (0, 15), (1, 15), (0, 7), (0, 17), (1, 3), (0, 5), (1, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_2_1 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 2 1) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_2_1 : HasEdgeIdTwoDecomp (mkFGraph 1 4 2 1 seedValid_1_4_2_1) :=
  checkEdgeId2_sound _ seedCert_1_4_2_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_2_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 17, 16, 12, 13, 15, 11, 9, 8, 10, 14, 18, 19, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 5, 13, 12, 14, 11, 8, 9, 15, 10, 7, 6, 16, 17]
  e0 := [0, 6, 2, 5, 3, 37, 16, 32, 12, 15, 31, 11, 8, 10, 30, 34, 17, 39, 1, 4]
  v1 := [0, 6, 16, 18, 4, 2, 10, 11, 3, 5, 7, 1, 9, 13, 17, 19, 15, 14, 12, 8]
  v1Inv := [0, 11, 5, 8, 4, 9, 1, 10, 19, 12, 6, 7, 18, 13, 17, 16, 2, 14, 3, 15]
  e1 := [20, 36, 18, 38, 22, 26, 9, 27, 23, 7, 21, 25, 29, 33, 19, 35, 13, 14, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 4), (0, 19), (0, 3), (0, 1), (1, 9), (0, 12), (1, 6), (0, 13), (0, 11), (0, 8), (1, 16), (1, 17), (0, 9), (0, 6), (0, 16), (1, 2), (1, 14), (1, 0), (1, 10), (1, 4), (1, 8), (1, 19), (1, 11), (1, 5), (1, 7), (1, 18), (1, 12), (0, 14), (0, 10), (0, 7), (1, 13), (0, 15), (1, 15), (1, 1), (0, 5), (1, 3), (0, 17)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_2_2 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 2 2) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_2_2 : HasEdgeIdTwoDecomp (mkFGraph 1 4 2 2 seedValid_1_4_2_2) :=
  checkEdgeId2_sound _ seedCert_1_4_2_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_2_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 16, 17, 13, 12, 14, 10, 8, 9, 11, 15, 19, 18, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 5, 12, 13, 11, 14, 9, 8, 10, 15, 6, 7, 17, 16]
  e0 := [0, 6, 2, 5, 3, 36, 16, 33, 12, 14, 30, 10, 8, 11, 31, 35, 17, 38, 1, 4]
  v1 := [0, 6, 17, 19, 4, 2, 10, 11, 3, 5, 7, 1, 9, 13, 15, 14, 18, 16, 12, 8]
  v1Inv := [0, 11, 5, 8, 4, 9, 1, 10, 19, 12, 6, 7, 18, 13, 15, 14, 17, 2, 16, 3]
  e1 := [20, 37, 19, 39, 22, 26, 9, 27, 23, 7, 21, 25, 29, 15, 13, 34, 18, 32, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 4), (0, 19), (0, 3), (0, 1), (1, 9), (0, 12), (1, 6), (0, 11), (0, 13), (0, 8), (1, 14), (0, 9), (1, 13), (0, 6), (0, 16), (1, 16), (1, 2), (1, 0), (1, 10), (1, 4), (1, 8), (1, 19), (1, 11), (1, 5), (1, 7), (1, 18), (1, 12), (0, 10), (0, 14), (1, 17), (0, 7), (1, 15), (0, 15), (0, 5), (1, 1), (0, 17), (1, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_2_3 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 2 3) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_2_3 : HasEdgeIdTwoDecomp (mkFGraph 1 4 2 3 seedValid_1_4_2_3) :=
  checkEdgeId2_sound _ seedCert_1_4_2_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_3_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 19, 18, 14, 10, 8, 9, 11, 15, 13, 12, 16, 17, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 5, 10, 11, 9, 12, 15, 14, 8, 13, 16, 17, 7, 6]
  e0 := [0, 6, 2, 5, 3, 39, 17, 34, 30, 10, 8, 11, 31, 15, 12, 32, 16, 37, 1, 4]
  v1 := [0, 7, 5, 2, 10, 11, 3, 4, 16, 18, 6, 1, 9, 13, 17, 19, 15, 14, 12, 8]
  v1Inv := [0, 11, 3, 6, 7, 2, 10, 1, 19, 12, 4, 5, 18, 13, 17, 16, 8, 14, 9, 15]
  e1 := [20, 7, 22, 26, 9, 27, 23, 36, 18, 38, 21, 25, 29, 33, 19, 35, 13, 14, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 4), (0, 19), (0, 3), (0, 1), (1, 1), (0, 10), (1, 4), (0, 9), (0, 11), (0, 14), (1, 16), (1, 17), (0, 13), (0, 16), (0, 6), (1, 8), (1, 14), (1, 0), (1, 10), (1, 2), (1, 6), (1, 19), (1, 11), (1, 3), (1, 5), (1, 18), (1, 12), (0, 8), (0, 12), (0, 15), (1, 13), (0, 7), (1, 15), (1, 7), (0, 17), (1, 9), (0, 5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_3_0 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 3 0) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_3_0 : HasEdgeIdTwoDecomp (mkFGraph 1 4 3 0 seedValid_1_4_3_0) :=
  checkEdgeId2_sound _ seedCert_1_4_3_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_3_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 18, 19, 15, 11, 9, 8, 10, 14, 12, 13, 17, 16, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 5, 11, 10, 12, 9, 14, 15, 13, 8, 17, 16, 6, 7]
  e0 := [0, 6, 2, 5, 3, 38, 17, 35, 31, 11, 8, 10, 30, 14, 12, 33, 16, 36, 1, 4]
  v1 := [0, 7, 5, 2, 10, 11, 3, 4, 17, 19, 6, 1, 9, 13, 15, 14, 18, 16, 12, 8]
  v1Inv := [0, 11, 3, 6, 7, 2, 10, 1, 19, 12, 4, 5, 18, 13, 15, 14, 17, 8, 16, 9]
  e1 := [20, 7, 22, 26, 9, 27, 23, 37, 19, 39, 21, 25, 29, 15, 13, 34, 18, 32, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 4), (0, 19), (0, 3), (0, 1), (1, 1), (0, 10), (1, 4), (0, 11), (0, 9), (0, 14), (1, 14), (0, 13), (1, 13), (0, 16), (0, 6), (1, 16), (1, 8), (1, 0), (1, 10), (1, 2), (1, 6), (1, 19), (1, 11), (1, 3), (1, 5), (1, 18), (1, 12), (0, 12), (0, 8), (1, 17), (0, 15), (1, 15), (0, 7), (0, 17), (1, 7), (0, 5), (1, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_3_1 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 3 1) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_3_1 : HasEdgeIdTwoDecomp (mkFGraph 1 4 3 1 seedValid_1_4_3_1) :=
  checkEdgeId2_sound _ seedCert_1_4_3_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_3_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 17, 16, 12, 13, 15, 11, 9, 8, 10, 14, 18, 19, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 5, 13, 12, 14, 11, 8, 9, 15, 10, 7, 6, 16, 17]
  e0 := [0, 6, 2, 5, 3, 37, 16, 32, 12, 15, 31, 11, 8, 10, 30, 34, 17, 39, 1, 4]
  v1 := [0, 7, 5, 2, 10, 11, 3, 4, 18, 16, 6, 1, 9, 13, 17, 19, 15, 14, 12, 8]
  v1Inv := [0, 11, 3, 6, 7, 2, 10, 1, 19, 12, 4, 5, 18, 13, 17, 16, 9, 14, 8, 15]
  e1 := [20, 7, 22, 26, 9, 27, 23, 38, 18, 36, 21, 25, 29, 33, 19, 35, 13, 14, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 4), (0, 19), (0, 3), (0, 1), (1, 1), (0, 12), (1, 4), (0, 13), (0, 11), (0, 8), (1, 16), (1, 17), (0, 9), (0, 6), (0, 16), (1, 8), (1, 14), (1, 0), (1, 10), (1, 2), (1, 6), (1, 19), (1, 11), (1, 3), (1, 5), (1, 18), (1, 12), (0, 14), (0, 10), (0, 7), (1, 13), (0, 15), (1, 15), (1, 9), (0, 5), (1, 7), (0, 17)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_3_2 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 3 2) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_3_2 : HasEdgeIdTwoDecomp (mkFGraph 1 4 3 2 seedValid_1_4_3_2) :=
  checkEdgeId2_sound _ seedCert_1_4_3_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_4_3_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 16, 17, 13, 12, 14, 10, 8, 9, 11, 15, 19, 18, 5, 1]
  v0Inv := [0, 19, 3, 4, 1, 18, 2, 5, 12, 13, 11, 14, 9, 8, 10, 15, 6, 7, 17, 16]
  e0 := [0, 6, 2, 5, 3, 36, 16, 33, 12, 14, 30, 10, 8, 11, 31, 35, 17, 38, 1, 4]
  v1 := [0, 7, 5, 2, 10, 11, 3, 4, 19, 17, 6, 1, 9, 13, 15, 14, 18, 16, 12, 8]
  v1Inv := [0, 11, 3, 6, 7, 2, 10, 1, 19, 12, 4, 5, 18, 13, 15, 14, 17, 9, 16, 8]
  e1 := [20, 7, 22, 26, 9, 27, 23, 39, 19, 37, 21, 25, 29, 15, 13, 34, 18, 32, 28, 24]
  owner := [(0, 0), (0, 18), (0, 2), (0, 4), (0, 19), (0, 3), (0, 1), (1, 1), (0, 12), (1, 4), (0, 11), (0, 13), (0, 8), (1, 14), (0, 9), (1, 13), (0, 6), (0, 16), (1, 16), (1, 8), (1, 0), (1, 10), (1, 2), (1, 6), (1, 19), (1, 11), (1, 3), (1, 5), (1, 18), (1, 12), (0, 10), (0, 14), (1, 17), (0, 7), (1, 15), (0, 15), (0, 5), (1, 9), (0, 17), (1, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_4_3_3 : allLt (2 * (4 * (1 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 4 3 3) e
    decide (pr.1 < 4 * (1 + 4)) && decide (pr.2 < 4 * (1 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_4_3_3 : HasEdgeIdTwoDecomp (mkFGraph 1 4 3 3 seedValid_1_4_3_3) :=
  checkEdgeId2_sound _ seedCert_1_4_3_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_0_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 18, 22, 23, 7, 3, 11, 15, 19, 17, 16, 20, 21, 5, 1]
  v0Inv := [0, 23, 3, 14, 1, 22, 2, 13, 5, 6, 4, 15, 8, 7, 9, 16, 19, 18, 10, 17, 20, 21, 11, 12]
  e0 := [0, 6, 2, 30, 10, 8, 33, 12, 14, 38, 42, 21, 47, 3, 31, 35, 39, 19, 16, 40, 20, 45, 1, 4]
  v1 := [0, 4, 20, 22, 6, 2, 3, 7, 5, 1, 9, 11, 10, 14, 15, 13, 17, 21, 23, 19, 18, 16, 12, 8]
  v1Inv := [0, 9, 5, 6, 1, 8, 4, 7, 23, 10, 12, 11, 22, 15, 13, 14, 21, 16, 20, 19, 2, 17, 3, 18]
  e1 := [24, 44, 22, 46, 26, 5, 27, 7, 25, 29, 11, 9, 34, 13, 15, 37, 41, 23, 43, 17, 18, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 13), (0, 23), (1, 5), (0, 1), (1, 7), (0, 5), (1, 11), (0, 4), (1, 10), (0, 7), (1, 13), (0, 8), (1, 14), (0, 18), (1, 19), (1, 20), (0, 17), (0, 20), (0, 11), (1, 2), (1, 17), (1, 0), (1, 8), (1, 4), (1, 6), (1, 23), (1, 9), (0, 3), (0, 14), (1, 22), (0, 6), (1, 12), (0, 15), (1, 21), (1, 15), (0, 9), (0, 16), (0, 19), (1, 16), (0, 10), (1, 18), (1, 1), (0, 21), (1, 3), (0, 12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_0_0 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 0 0) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_0_0 : HasEdgeIdTwoDecomp (mkFGraph 1 5 0 0 seedValid_1_5_0_0) :=
  checkEdgeId2_sound _ seedCert_1_5_0_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_0_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 18, 16, 17, 21, 20, 22, 23, 19, 15, 11, 3, 7, 5, 1]
  v0Inv := [0, 23, 3, 20, 1, 22, 2, 21, 5, 6, 4, 19, 8, 7, 9, 18, 11, 12, 10, 17, 14, 13, 15, 16]
  e0 := [0, 6, 2, 30, 10, 8, 33, 12, 14, 38, 18, 16, 41, 20, 22, 21, 43, 39, 35, 31, 3, 7, 1, 4]
  v1 := [0, 4, 21, 23, 6, 2, 3, 7, 22, 18, 19, 17, 13, 15, 14, 10, 11, 9, 1, 5, 20, 16, 12, 8]
  v1Inv := [0, 18, 5, 6, 1, 19, 4, 7, 23, 17, 15, 16, 22, 12, 14, 13, 21, 11, 9, 10, 20, 2, 8, 3]
  e1 := [24, 45, 23, 47, 26, 5, 27, 46, 42, 17, 19, 37, 15, 13, 34, 9, 11, 29, 25, 44, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 20), (0, 23), (1, 5), (0, 1), (0, 21), (0, 5), (1, 15), (0, 4), (1, 16), (0, 7), (1, 13), (0, 8), (1, 12), (0, 11), (1, 9), (0, 10), (1, 10), (0, 13), (0, 15), (0, 14), (1, 2), (1, 0), (1, 18), (1, 4), (1, 6), (1, 23), (1, 17), (0, 3), (0, 19), (1, 22), (0, 6), (1, 14), (0, 18), (1, 21), (1, 11), (0, 9), (0, 17), (1, 20), (0, 12), (1, 8), (0, 16), (1, 19), (1, 1), (1, 7), (1, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_0_1 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 0 1) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_0_1 : HasEdgeIdTwoDecomp (mkFGraph 1 5 0 1 seedValid_1_5_0_1) :=
  checkEdgeId2_sound _ seedCert_1_5_0_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_0_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 18, 16, 17, 21, 20, 22, 23, 19, 15, 11, 3, 7, 5, 1]
  v0Inv := [0, 23, 3, 20, 1, 22, 2, 21, 5, 6, 4, 19, 8, 7, 9, 18, 11, 12, 10, 17, 14, 13, 15, 16]
  e0 := [0, 6, 2, 30, 10, 8, 33, 12, 14, 38, 18, 16, 41, 20, 22, 21, 43, 39, 35, 31, 3, 7, 1, 4]
  v1 := [0, 4, 22, 18, 19, 17, 13, 15, 14, 10, 11, 9, 1, 5, 23, 21, 7, 3, 2, 6, 20, 16, 12, 8]
  v1Inv := [0, 12, 18, 17, 1, 13, 19, 16, 23, 11, 9, 10, 22, 6, 8, 7, 21, 5, 3, 4, 20, 15, 2, 14]
  e1 := [24, 46, 42, 17, 19, 37, 15, 13, 34, 9, 11, 29, 25, 47, 23, 45, 27, 5, 26, 44, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 20), (0, 23), (1, 17), (0, 1), (0, 21), (0, 5), (1, 9), (0, 4), (1, 10), (0, 7), (1, 7), (0, 8), (1, 6), (0, 11), (1, 3), (0, 10), (1, 4), (0, 13), (0, 15), (0, 14), (1, 14), (1, 0), (1, 12), (1, 18), (1, 16), (1, 23), (1, 11), (0, 3), (0, 19), (1, 22), (0, 6), (1, 8), (0, 18), (1, 21), (1, 5), (0, 9), (0, 17), (1, 20), (0, 12), (1, 2), (0, 16), (1, 19), (1, 15), (1, 1), (1, 13)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_0_2 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 0 2) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_0_2 : HasEdgeIdTwoDecomp (mkFGraph 1 5 0 2 seedValid_1_5_0_2) :=
  checkEdgeId2_sound _ seedCert_1_5_0_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_0_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 18, 16, 17, 21, 20, 7, 3, 11, 15, 19, 23, 22, 5, 1]
  v0Inv := [0, 23, 3, 16, 1, 22, 2, 15, 5, 6, 4, 17, 8, 7, 9, 18, 11, 12, 10, 19, 14, 13, 21, 20]
  e0 := [0, 6, 2, 30, 10, 8, 33, 12, 14, 38, 18, 16, 41, 20, 44, 3, 31, 35, 39, 43, 21, 46, 1, 4]
  v1 := [0, 4, 23, 21, 6, 2, 3, 7, 5, 1, 9, 11, 10, 14, 15, 13, 17, 19, 18, 22, 20, 16, 12, 8]
  v1Inv := [0, 9, 5, 6, 1, 8, 4, 7, 23, 10, 12, 11, 22, 15, 13, 14, 21, 16, 18, 17, 20, 3, 19, 2]
  e1 := [24, 47, 23, 45, 26, 5, 27, 7, 25, 29, 11, 9, 34, 13, 15, 37, 19, 17, 42, 22, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 15), (0, 23), (1, 5), (0, 1), (1, 7), (0, 5), (1, 11), (0, 4), (1, 10), (0, 7), (1, 13), (0, 8), (1, 14), (0, 11), (1, 17), (0, 10), (1, 16), (0, 13), (0, 20), (1, 19), (1, 2), (1, 0), (1, 8), (1, 4), (1, 6), (1, 23), (1, 9), (0, 3), (0, 16), (1, 22), (0, 6), (1, 12), (0, 17), (1, 21), (1, 15), (0, 9), (0, 18), (1, 20), (0, 12), (1, 18), (0, 19), (0, 14), (1, 3), (0, 21), (1, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_0_3 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 0 3) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_0_3 : HasEdgeIdTwoDecomp (mkFGraph 1 5 0 3 seedValid_1_5_0_3) :=
  checkEdgeId2_sound _ seedCert_1_5_0_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_1_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 11, 9, 8, 10, 14, 12, 13, 15, 19, 18, 22, 20, 16, 17, 21, 23, 7, 5, 1]
  v0Inv := [0, 23, 3, 4, 1, 22, 2, 21, 7, 6, 8, 5, 10, 11, 9, 12, 17, 18, 14, 13, 16, 19, 15, 20]
  e0 := [0, 6, 2, 5, 31, 11, 8, 10, 34, 14, 12, 15, 39, 17, 42, 22, 40, 16, 41, 23, 47, 7, 1, 4]
  v1 := [0, 5, 21, 20, 4, 1, 9, 13, 17, 19, 23, 22, 6, 3, 7, 2, 10, 11, 15, 14, 18, 16, 12, 8]
  v1Inv := [0, 5, 15, 13, 4, 1, 12, 14, 23, 6, 16, 17, 22, 7, 19, 18, 21, 8, 20, 9, 3, 2, 11, 10]
  e1 := [24, 45, 20, 44, 25, 29, 33, 37, 19, 43, 21, 46, 27, 3, 26, 30, 9, 35, 13, 38, 18, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (1, 13), (0, 23), (0, 3), (0, 1), (0, 21), (0, 6), (1, 16), (0, 7), (0, 5), (0, 10), (1, 18), (0, 9), (0, 11), (0, 17), (0, 13), (1, 20), (1, 8), (1, 2), (1, 10), (0, 15), (0, 19), (1, 0), (1, 4), (1, 14), (1, 12), (1, 23), (1, 5), (1, 15), (0, 4), (1, 22), (1, 6), (0, 8), (1, 17), (1, 21), (1, 7), (1, 19), (0, 12), (0, 16), (0, 18), (0, 14), (1, 9), (1, 3), (1, 1), (1, 11), (0, 20)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_1_0 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 1 0) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_1_0 : HasEdgeIdTwoDecomp (mkFGraph 1 5 1 0 seedValid_1_5_1_0) :=
  checkEdgeId2_sound _ seedCert_1_5_1_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_1_1 : QuarticCert where
  v0 := [0, 4, 6, 3, 2, 10, 8, 9, 11, 15, 13, 12, 14, 18, 19, 23, 21, 17, 16, 20, 22, 7, 5, 1]
  v0Inv := [0, 23, 4, 3, 1, 22, 2, 21, 6, 7, 5, 8, 11, 10, 12, 9, 18, 17, 13, 14, 19, 16, 20, 15]
  e0 := [0, 6, 27, 5, 30, 10, 8, 11, 35, 15, 12, 14, 38, 17, 43, 23, 41, 16, 40, 22, 46, 7, 1, 4]
  v1 := [0, 5, 20, 21, 4, 1, 9, 13, 17, 19, 15, 14, 10, 11, 3, 7, 2, 6, 23, 22, 18, 16, 12, 8]
  v1Inv := [0, 5, 16, 14, 4, 1, 17, 15, 23, 6, 12, 13, 22, 7, 11, 10, 21, 8, 20, 9, 2, 3, 19, 18]
  e1 := [24, 44, 20, 45, 25, 29, 33, 37, 19, 39, 13, 34, 9, 31, 3, 26, 2, 47, 21, 42, 18, 36, 32, 28]
  owner := [(0, 0), (0, 22), (1, 16), (1, 14), (0, 23), (0, 3), (0, 1), (0, 21), (0, 6), (1, 12), (0, 5), (0, 7), (0, 10), (1, 10), (0, 11), (0, 9), (0, 17), (0, 13), (1, 20), (1, 8), (1, 2), (1, 18), (0, 19), (0, 15), (1, 0), (1, 4), (1, 15), (0, 2), (1, 23), (1, 5), (0, 4), (1, 13), (1, 22), (1, 6), (1, 11), (0, 8), (1, 21), (1, 7), (0, 12), (1, 9), (0, 18), (0, 16), (1, 19), (0, 14), (1, 1), (1, 3), (0, 20), (1, 17)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_1_1 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 1 1) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_1_1 : HasEdgeIdTwoDecomp (mkFGraph 1 5 1 1 seedValid_1_5_1_1) :=
  checkEdgeId2_sound _ seedCert_1_5_1_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_1_2 : QuarticCert where
  v0 := [0, 4, 6, 3, 2, 10, 8, 9, 11, 15, 13, 12, 14, 18, 16, 17, 19, 23, 22, 20, 21, 7, 5, 1]
  v0Inv := [0, 23, 4, 3, 1, 22, 2, 21, 6, 7, 5, 8, 11, 10, 12, 9, 14, 15, 13, 16, 19, 20, 18, 17]
  e0 := [0, 6, 27, 5, 30, 10, 8, 11, 35, 15, 12, 14, 38, 18, 16, 19, 43, 21, 22, 20, 45, 7, 1, 4]
  v1 := [0, 5, 23, 21, 17, 13, 9, 1, 4, 22, 18, 19, 15, 14, 10, 11, 3, 7, 2, 6, 20, 16, 12, 8]
  v1Inv := [0, 7, 18, 16, 8, 1, 19, 17, 23, 6, 14, 15, 22, 5, 13, 12, 21, 4, 10, 11, 20, 3, 9, 2]
  e1 := [24, 47, 23, 41, 37, 33, 29, 25, 46, 42, 17, 39, 13, 34, 9, 31, 3, 26, 2, 44, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (1, 18), (1, 16), (0, 23), (0, 3), (0, 1), (0, 21), (0, 6), (1, 14), (0, 5), (0, 7), (0, 10), (1, 12), (0, 11), (0, 9), (0, 14), (1, 10), (0, 13), (0, 15), (0, 19), (0, 17), (0, 18), (1, 2), (1, 0), (1, 7), (1, 17), (0, 2), (1, 23), (1, 6), (0, 4), (1, 15), (1, 22), (1, 5), (1, 13), (0, 8), (1, 21), (1, 4), (0, 12), (1, 11), (1, 20), (1, 3), (1, 9), (0, 16), (1, 19), (0, 20), (1, 8), (1, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_1_2 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 1 2) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_1_2 : HasEdgeIdTwoDecomp (mkFGraph 1 5 1 2 seedValid_1_5_1_2) :=
  checkEdgeId2_sound _ seedCert_1_5_1_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_1_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 11, 9, 8, 10, 14, 12, 13, 15, 19, 23, 21, 17, 16, 18, 22, 20, 7, 5, 1]
  v0Inv := [0, 23, 3, 4, 1, 22, 2, 21, 7, 6, 8, 5, 10, 11, 9, 12, 17, 16, 18, 13, 20, 15, 19, 14]
  e0 := [0, 6, 2, 5, 31, 11, 8, 10, 34, 14, 12, 15, 39, 43, 23, 41, 16, 18, 42, 22, 44, 7, 1, 4]
  v1 := [0, 5, 22, 23, 4, 1, 9, 13, 17, 19, 18, 14, 15, 11, 10, 2, 7, 3, 6, 21, 20, 16, 12, 8]
  v1Inv := [0, 5, 15, 17, 4, 1, 18, 16, 23, 6, 14, 13, 22, 7, 11, 12, 21, 8, 10, 9, 20, 19, 2, 3]
  e1 := [24, 46, 21, 47, 25, 29, 33, 37, 19, 17, 38, 13, 35, 9, 30, 26, 3, 27, 45, 20, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (1, 16), (0, 23), (0, 3), (0, 1), (0, 21), (0, 6), (1, 13), (0, 7), (0, 5), (0, 10), (1, 11), (0, 9), (0, 11), (0, 16), (1, 9), (0, 17), (1, 8), (1, 19), (1, 2), (0, 19), (0, 14), (1, 0), (1, 4), (1, 15), (1, 17), (1, 23), (1, 5), (1, 14), (0, 4), (1, 22), (1, 6), (0, 8), (1, 12), (1, 21), (1, 7), (1, 10), (0, 12), (1, 20), (0, 15), (0, 18), (0, 13), (0, 20), (1, 18), (1, 1), (1, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_1_3 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 1 3) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_1_3 : HasEdgeIdTwoDecomp (mkFGraph 1 5 1 3 seedValid_1_5_1_3) :=
  checkEdgeId2_sound _ seedCert_1_5_1_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_2_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 23, 19, 15, 11, 9, 8, 10, 14, 12, 13, 17, 16, 18, 22, 20, 21, 5, 1]
  v0Inv := [0, 23, 3, 4, 1, 22, 2, 5, 11, 10, 12, 9, 14, 15, 13, 8, 17, 16, 18, 7, 20, 21, 19, 6]
  e0 := [0, 6, 2, 5, 3, 47, 43, 39, 35, 11, 8, 10, 34, 14, 12, 37, 16, 18, 42, 22, 20, 45, 1, 4]
  v1 := [0, 6, 22, 23, 21, 17, 19, 18, 14, 15, 13, 9, 1, 7, 5, 3, 11, 10, 2, 4, 20, 16, 12, 8]
  v1Inv := [0, 12, 18, 15, 19, 14, 1, 13, 23, 11, 17, 16, 22, 10, 8, 9, 21, 5, 7, 6, 20, 4, 2, 3]
  e1 := [24, 46, 21, 23, 41, 19, 17, 38, 13, 15, 33, 29, 25, 7, 27, 31, 9, 30, 26, 44, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 4), (0, 23), (0, 3), (0, 1), (1, 13), (0, 10), (1, 16), (0, 11), (0, 9), (0, 14), (1, 8), (0, 13), (1, 9), (0, 16), (1, 6), (0, 17), (1, 5), (0, 20), (1, 2), (0, 19), (1, 3), (1, 0), (1, 12), (1, 18), (1, 14), (1, 23), (1, 11), (1, 17), (1, 15), (1, 22), (1, 10), (0, 12), (0, 8), (1, 21), (0, 15), (1, 7), (0, 7), (1, 20), (1, 4), (0, 18), (0, 6), (1, 19), (0, 21), (1, 1), (0, 5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_2_0 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 2 0) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_2_0 : HasEdgeIdTwoDecomp (mkFGraph 1 5 2 0 seedValid_1_5_2_0) :=
  checkEdgeId2_sound _ seedCert_1_5_2_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_2_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 15, 13, 12, 14, 18, 16, 17, 19, 23, 21, 20, 22, 7, 3, 5, 1]
  v0Inv := [0, 23, 3, 21, 1, 22, 2, 20, 5, 6, 4, 7, 10, 9, 11, 8, 13, 14, 12, 15, 18, 17, 19, 16]
  e0 := [0, 6, 2, 30, 10, 8, 11, 35, 15, 12, 14, 38, 18, 16, 19, 43, 23, 20, 22, 46, 3, 27, 1, 4]
  v1 := [0, 6, 23, 22, 18, 19, 15, 14, 10, 11, 3, 2, 4, 21, 17, 13, 9, 1, 7, 5, 20, 16, 12, 8]
  v1Inv := [0, 17, 11, 10, 12, 19, 1, 18, 23, 16, 8, 9, 22, 15, 7, 6, 21, 14, 4, 5, 20, 13, 3, 2]
  e1 := [24, 47, 21, 42, 17, 39, 13, 34, 9, 31, 5, 26, 45, 41, 37, 33, 29, 25, 7, 44, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 20), (0, 23), (1, 10), (0, 1), (1, 18), (0, 5), (1, 8), (0, 4), (0, 6), (0, 9), (1, 6), (0, 10), (0, 8), (0, 13), (1, 4), (0, 12), (0, 14), (0, 17), (1, 2), (0, 18), (0, 16), (1, 0), (1, 17), (1, 11), (0, 21), (1, 23), (1, 16), (0, 3), (1, 9), (1, 22), (1, 15), (1, 7), (0, 7), (1, 21), (1, 14), (0, 11), (1, 5), (1, 20), (1, 13), (1, 3), (0, 15), (1, 19), (1, 12), (0, 19), (1, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_2_1 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 2 1) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_2_1 : HasEdgeIdTwoDecomp (mkFGraph 1 5 2 1 seedValid_1_5_2_1) :=
  checkEdgeId2_sound _ seedCert_1_5_2_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_2_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 15, 13, 12, 14, 18, 19, 17, 16, 20, 22, 23, 21, 7, 3, 5, 1]
  v0Inv := [0, 23, 3, 21, 1, 22, 2, 20, 5, 6, 4, 7, 10, 9, 11, 8, 15, 14, 12, 13, 16, 19, 17, 18]
  e0 := [0, 6, 2, 30, 10, 8, 11, 35, 15, 12, 14, 38, 17, 19, 16, 40, 22, 21, 23, 45, 3, 27, 1, 4]
  v1 := [0, 6, 20, 21, 17, 13, 9, 1, 7, 5, 23, 19, 15, 14, 10, 11, 3, 2, 4, 22, 18, 16, 12, 8]
  v1Inv := [0, 7, 17, 16, 18, 9, 1, 8, 23, 6, 14, 15, 22, 5, 13, 12, 21, 4, 20, 11, 2, 3, 19, 10]
  e1 := [24, 44, 20, 41, 37, 33, 29, 25, 7, 47, 43, 39, 13, 34, 9, 31, 5, 26, 46, 42, 18, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 20), (0, 23), (1, 16), (0, 1), (1, 8), (0, 5), (1, 14), (0, 4), (0, 6), (0, 9), (1, 12), (0, 10), (0, 8), (0, 14), (0, 12), (1, 20), (0, 13), (1, 2), (0, 17), (0, 16), (0, 18), (1, 0), (1, 7), (1, 17), (0, 21), (1, 23), (1, 6), (0, 3), (1, 15), (1, 22), (1, 5), (1, 13), (0, 7), (1, 21), (1, 4), (0, 11), (1, 11), (0, 15), (1, 3), (1, 19), (1, 10), (1, 1), (0, 19), (1, 18), (1, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_2_2 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 2 2) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_2_2 : HasEdgeIdTwoDecomp (mkFGraph 1 5 2 2 seedValid_1_5_2_2) :=
  checkEdgeId2_sound _ seedCert_1_5_2_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_2_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 20, 21, 23, 19, 15, 11, 9, 8, 10, 14, 12, 13, 17, 16, 18, 22, 5, 1]
  v0Inv := [0, 23, 3, 4, 1, 22, 2, 5, 13, 12, 14, 11, 16, 17, 15, 10, 19, 18, 20, 9, 6, 7, 21, 8]
  e0 := [0, 6, 2, 5, 3, 44, 20, 23, 43, 39, 35, 11, 8, 10, 34, 14, 12, 37, 16, 18, 42, 46, 1, 4]
  v1 := [0, 6, 21, 17, 19, 18, 14, 15, 13, 9, 1, 7, 5, 3, 11, 10, 2, 4, 23, 22, 20, 16, 12, 8]
  v1Inv := [0, 10, 16, 13, 17, 12, 1, 11, 23, 9, 15, 14, 22, 8, 6, 7, 21, 3, 5, 4, 20, 2, 19, 18]
  e1 := [24, 45, 41, 19, 17, 38, 13, 15, 33, 29, 25, 7, 27, 31, 9, 30, 26, 47, 21, 22, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 4), (0, 23), (0, 3), (0, 1), (1, 11), (0, 12), (1, 14), (0, 13), (0, 11), (0, 16), (1, 6), (0, 15), (1, 7), (0, 18), (1, 4), (0, 19), (1, 3), (0, 6), (1, 18), (1, 19), (0, 7), (1, 0), (1, 10), (1, 16), (1, 12), (1, 23), (1, 9), (1, 15), (1, 13), (1, 22), (1, 8), (0, 14), (0, 10), (1, 21), (0, 17), (1, 5), (0, 9), (1, 20), (1, 2), (0, 20), (0, 8), (0, 5), (1, 1), (0, 21), (1, 17)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_2_3 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 2 3) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_2_3 : HasEdgeIdTwoDecomp (mkFGraph 1 5 2 3 seedValid_1_5_2_3) :=
  checkEdgeId2_sound _ seedCert_1_5_2_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_3_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 11, 9, 8, 10, 14, 15, 13, 12, 16, 18, 22, 20, 21, 17, 19, 23, 7, 5, 1]
  v0Inv := [0, 23, 3, 4, 1, 22, 2, 21, 7, 6, 8, 5, 12, 11, 9, 10, 13, 18, 14, 19, 16, 17, 15, 20]
  e0 := [0, 6, 2, 5, 31, 11, 8, 10, 34, 13, 15, 12, 36, 18, 42, 22, 20, 41, 19, 43, 47, 7, 1, 4]
  v1 := [0, 7, 3, 4, 20, 16, 17, 13, 9, 1, 6, 22, 23, 21, 5, 2, 10, 11, 15, 19, 18, 14, 12, 8]
  v1Inv := [0, 9, 15, 2, 3, 14, 10, 1, 23, 8, 16, 17, 22, 7, 21, 18, 5, 6, 20, 19, 4, 13, 11, 12]
  e1 := [24, 3, 27, 44, 40, 16, 37, 33, 29, 25, 46, 21, 23, 45, 26, 30, 9, 35, 39, 17, 38, 14, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (1, 1), (0, 23), (0, 3), (0, 1), (0, 21), (0, 6), (1, 16), (0, 7), (0, 5), (0, 11), (0, 9), (1, 21), (0, 10), (1, 5), (1, 19), (0, 13), (0, 18), (0, 16), (1, 11), (0, 15), (1, 12), (1, 0), (1, 9), (1, 14), (1, 2), (1, 23), (1, 8), (1, 15), (0, 4), (1, 22), (1, 7), (0, 8), (1, 17), (0, 12), (1, 6), (1, 20), (1, 18), (1, 4), (0, 17), (0, 14), (0, 19), (1, 3), (1, 13), (1, 10), (0, 20)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_3_0 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 3 0) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_3_0 : HasEdgeIdTwoDecomp (mkFGraph 1 5 3 0 seedValid_1_5_3_0) :=
  checkEdgeId2_sound _ seedCert_1_5_3_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_3_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 22, 18, 16, 17, 13, 12, 14, 10, 8, 9, 11, 15, 19, 23, 21, 20, 5, 1]
  v0Inv := [0, 23, 3, 4, 1, 22, 2, 5, 14, 15, 13, 16, 11, 10, 12, 17, 8, 9, 7, 18, 21, 20, 6, 19]
  e0 := [0, 6, 2, 5, 3, 46, 42, 18, 16, 37, 12, 14, 34, 10, 8, 11, 35, 39, 43, 23, 20, 44, 1, 4]
  v1 := [0, 7, 5, 2, 10, 11, 3, 4, 21, 17, 19, 18, 14, 15, 13, 9, 1, 6, 23, 22, 20, 16, 12, 8]
  v1Inv := [0, 16, 3, 6, 7, 2, 17, 1, 23, 15, 4, 5, 22, 14, 12, 13, 21, 9, 11, 10, 20, 8, 19, 18]
  e1 := [24, 7, 26, 30, 9, 31, 27, 45, 41, 19, 17, 38, 13, 15, 33, 29, 25, 47, 21, 22, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 4), (0, 23), (0, 3), (0, 1), (1, 1), (0, 14), (1, 4), (0, 13), (0, 15), (0, 10), (1, 12), (0, 11), (1, 13), (0, 8), (1, 10), (0, 7), (1, 9), (0, 20), (1, 18), (1, 19), (0, 19), (1, 0), (1, 16), (1, 2), (1, 6), (1, 23), (1, 15), (1, 3), (1, 5), (1, 22), (1, 14), (0, 12), (0, 16), (1, 21), (0, 9), (1, 11), (0, 17), (1, 20), (1, 8), (0, 6), (0, 18), (0, 21), (1, 7), (0, 5), (1, 17)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_3_1 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 3 1) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_3_1 : HasEdgeIdTwoDecomp (mkFGraph 1 5 3 1 seedValid_1_5_3_1) :=
  checkEdgeId2_sound _ seedCert_1_5_3_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_3_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 7, 21, 20, 22, 18, 16, 17, 13, 12, 14, 10, 8, 9, 11, 15, 19, 23, 5, 1]
  v0Inv := [0, 23, 3, 4, 1, 22, 2, 5, 16, 17, 15, 18, 13, 12, 14, 19, 10, 11, 9, 20, 7, 6, 8, 21]
  e0 := [0, 6, 2, 5, 3, 45, 20, 22, 42, 18, 16, 37, 12, 14, 34, 10, 8, 11, 35, 39, 43, 47, 1, 4]
  v1 := [0, 7, 5, 2, 10, 11, 3, 4, 22, 23, 21, 17, 19, 18, 14, 15, 13, 9, 1, 6, 20, 16, 12, 8]
  v1Inv := [0, 18, 3, 6, 7, 2, 19, 1, 23, 17, 4, 5, 22, 16, 14, 15, 21, 11, 13, 12, 20, 10, 8, 9]
  e1 := [24, 7, 26, 30, 9, 31, 27, 46, 21, 23, 41, 19, 17, 38, 13, 15, 33, 29, 25, 44, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (0, 4), (0, 23), (0, 3), (0, 1), (1, 1), (0, 16), (1, 4), (0, 15), (0, 17), (0, 12), (1, 14), (0, 13), (1, 15), (0, 10), (1, 12), (0, 9), (1, 11), (0, 6), (1, 8), (0, 7), (1, 9), (1, 0), (1, 18), (1, 2), (1, 6), (1, 23), (1, 17), (1, 3), (1, 5), (1, 22), (1, 16), (0, 14), (0, 18), (1, 21), (0, 11), (1, 13), (0, 19), (1, 20), (1, 10), (0, 8), (0, 20), (1, 19), (0, 5), (1, 7), (0, 21)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_3_2 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 3 2) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_3_2 : HasEdgeIdTwoDecomp (mkFGraph 1 5 3 2 seedValid_1_5_3_2) :=
  checkEdgeId2_sound _ seedCert_1_5_3_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_1_5_3_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 3, 11, 9, 8, 10, 14, 12, 13, 15, 19, 23, 22, 18, 16, 17, 21, 20, 7, 5, 1]
  v0Inv := [0, 23, 3, 4, 1, 22, 2, 21, 7, 6, 8, 5, 10, 11, 9, 12, 17, 18, 16, 13, 20, 19, 15, 14]
  e0 := [0, 6, 2, 5, 31, 11, 8, 10, 34, 14, 12, 15, 39, 43, 21, 42, 18, 16, 41, 20, 44, 7, 1, 4]
  v1 := [0, 7, 3, 4, 23, 21, 6, 1, 9, 13, 17, 19, 18, 14, 15, 11, 10, 2, 5, 22, 20, 16, 12, 8]
  v1Inv := [0, 7, 17, 2, 3, 18, 6, 1, 23, 8, 16, 15, 22, 9, 13, 14, 21, 10, 12, 11, 20, 5, 19, 4]
  e1 := [24, 3, 27, 47, 23, 45, 25, 29, 33, 37, 19, 17, 38, 13, 35, 9, 30, 26, 46, 22, 40, 36, 32, 28]
  owner := [(0, 0), (0, 22), (0, 2), (1, 1), (0, 23), (0, 3), (0, 1), (0, 21), (0, 6), (1, 15), (0, 7), (0, 5), (0, 10), (1, 13), (0, 9), (0, 11), (0, 17), (1, 11), (0, 16), (1, 10), (0, 19), (0, 14), (1, 19), (1, 4), (1, 0), (1, 6), (1, 17), (1, 2), (1, 23), (1, 7), (1, 16), (0, 4), (1, 22), (1, 8), (0, 8), (1, 14), (1, 21), (1, 9), (1, 12), (0, 12), (1, 20), (0, 18), (0, 15), (0, 13), (0, 20), (1, 5), (1, 18), (1, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_1_5_3_3 : allLt (2 * (4 * (1 + 5))) (fun e =>
    let pr := getPair (fGraphEdgeList 1 5 3 3) e
    decide (pr.1 < 4 * (1 + 5)) && decide (pr.2 < 4 * (1 + 5)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_1_5_3_3 : HasEdgeIdTwoDecomp (mkFGraph 1 5 3 3 seedValid_1_5_3_3) :=
  checkEdgeId2_sound _ seedCert_1_5_3_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_0_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 14, 18, 16, 12, 13, 17, 19, 7, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 17, 5, 6, 4, 7, 13, 14, 10, 9, 12, 15, 11, 16]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 31, 13, 34, 18, 32, 12, 33, 19, 39, 7, 1, 4]
  v1 := [0, 8, 4, 16, 17, 5, 9, 1, 13, 15, 19, 18, 6, 10, 11, 7, 3, 2, 14, 12]
  v1Inv := [0, 7, 17, 16, 2, 5, 12, 15, 1, 6, 13, 14, 19, 8, 18, 9, 3, 4, 11, 10]
  e1 := [20, 24, 36, 16, 37, 25, 21, 29, 15, 35, 17, 38, 26, 9, 27, 3, 5, 30, 14, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 15), (0, 19), (1, 16), (0, 1), (0, 17), (0, 5), (1, 13), (0, 4), (0, 6), (0, 13), (0, 9), (1, 18), (1, 8), (1, 3), (1, 10), (0, 11), (0, 15), (1, 0), (1, 6), (0, 3), (0, 7), (1, 1), (1, 5), (1, 12), (1, 14), (1, 19), (1, 7), (1, 17), (0, 8), (0, 12), (0, 14), (0, 10), (1, 9), (1, 2), (1, 4), (1, 11), (0, 16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_0_0 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 0 0) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_0_0 : HasEdgeIdTwoDecomp (mkFGraph 2 3 0 0 seedValid_2_3_0_0) :=
  checkEdgeId2_sound _ seedCert_2_3_0_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_0_1 : QuarticCert where
  v0 := [0, 4, 6, 10, 8, 9, 11, 3, 2, 14, 15, 19, 17, 13, 12, 16, 18, 7, 5, 1]
  v0Inv := [0, 19, 8, 7, 1, 18, 2, 17, 4, 5, 3, 6, 14, 13, 9, 10, 15, 12, 16, 11]
  e0 := [0, 6, 26, 10, 8, 11, 23, 5, 30, 13, 35, 19, 33, 12, 32, 18, 38, 7, 1, 4]
  v1 := [0, 8, 4, 17, 16, 5, 9, 1, 13, 15, 3, 7, 11, 10, 2, 6, 19, 18, 14, 12]
  v1Inv := [0, 7, 14, 10, 2, 5, 15, 11, 1, 6, 13, 12, 19, 8, 18, 9, 4, 3, 17, 16]
  e1 := [20, 24, 37, 16, 36, 25, 21, 29, 15, 31, 3, 27, 9, 22, 2, 39, 17, 34, 14, 28]
  owner := [(0, 0), (0, 18), (1, 14), (1, 10), (0, 19), (0, 7), (0, 1), (0, 17), (0, 4), (1, 12), (0, 3), (0, 5), (0, 13), (0, 9), (1, 18), (1, 8), (1, 3), (1, 16), (0, 15), (0, 11), (1, 0), (1, 6), (1, 13), (0, 6), (1, 1), (1, 5), (0, 2), (1, 11), (1, 19), (1, 7), (0, 8), (1, 9), (0, 14), (0, 12), (1, 17), (0, 10), (1, 4), (1, 2), (0, 16), (1, 15)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_0_1 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 0 1) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_0_1 : HasEdgeIdTwoDecomp (mkFGraph 2 3 0 1 seedValid_2_3_0_1) :=
  checkEdgeId2_sound _ seedCert_2_3_0_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_0_2 : QuarticCert where
  v0 := [0, 4, 6, 10, 8, 9, 11, 3, 2, 14, 18, 16, 12, 13, 15, 19, 17, 7, 5, 1]
  v0Inv := [0, 19, 8, 7, 1, 18, 2, 17, 4, 5, 3, 6, 12, 13, 9, 14, 11, 16, 10, 15]
  e0 := [0, 6, 26, 10, 8, 11, 23, 5, 30, 34, 18, 32, 12, 15, 35, 19, 37, 7, 1, 4]
  v1 := [0, 8, 4, 18, 19, 5, 9, 1, 13, 17, 16, 6, 2, 10, 11, 7, 3, 15, 14, 12]
  v1Inv := [0, 7, 12, 16, 2, 5, 11, 15, 1, 6, 13, 14, 19, 8, 18, 17, 10, 9, 3, 4]
  e1 := [20, 24, 38, 17, 39, 25, 21, 29, 33, 16, 36, 2, 22, 9, 27, 3, 31, 13, 14, 28]
  owner := [(0, 0), (0, 18), (1, 11), (1, 15), (0, 19), (0, 7), (0, 1), (0, 17), (0, 4), (1, 13), (0, 3), (0, 5), (0, 12), (1, 17), (1, 18), (0, 13), (1, 9), (1, 3), (0, 10), (0, 15), (1, 0), (1, 6), (1, 12), (0, 6), (1, 1), (1, 5), (0, 2), (1, 14), (1, 19), (1, 7), (0, 8), (1, 16), (0, 11), (1, 8), (0, 9), (0, 14), (1, 10), (0, 16), (1, 2), (1, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_0_2 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 0 2) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_0_2 : HasEdgeIdTwoDecomp (mkFGraph 2 3 0 2 seedValid_2_3_0_2) :=
  checkEdgeId2_sound _ seedCert_2_3_0_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_0_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 19, 17, 16, 7, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 17, 5, 6, 4, 7, 11, 10, 12, 9, 16, 15, 13, 14]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 31, 15, 12, 14, 34, 17, 19, 16, 36, 7, 1, 4]
  v1 := [0, 8, 4, 19, 15, 14, 2, 3, 7, 11, 10, 6, 17, 13, 1, 9, 5, 18, 16, 12]
  v1Inv := [0, 14, 6, 7, 2, 16, 11, 8, 1, 15, 10, 9, 19, 13, 5, 4, 18, 12, 17, 3]
  e1 := [20, 24, 39, 35, 13, 30, 5, 3, 27, 9, 26, 37, 33, 29, 21, 25, 38, 18, 32, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 7), (0, 19), (1, 6), (0, 1), (0, 17), (0, 5), (1, 9), (0, 4), (0, 6), (0, 10), (1, 4), (0, 11), (0, 9), (0, 15), (0, 13), (1, 17), (0, 14), (1, 0), (1, 14), (0, 3), (0, 7), (1, 1), (1, 15), (1, 10), (1, 8), (1, 19), (1, 13), (1, 5), (0, 8), (1, 18), (1, 12), (0, 12), (1, 3), (0, 16), (1, 11), (1, 16), (1, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_0_3 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 0 3) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_0_3 : HasEdgeIdTwoDecomp (mkFGraph 2 3 0 3 seedValid_2_3_0_3) :=
  checkEdgeId2_sound _ seedCert_2_3_0_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_1_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 14, 18, 16, 12, 13, 17, 19, 7, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 17, 5, 6, 4, 7, 13, 14, 10, 9, 12, 15, 11, 16]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 31, 13, 34, 18, 32, 12, 33, 19, 39, 7, 1, 4]
  v1 := [0, 8, 5, 17, 16, 4, 9, 1, 13, 15, 19, 18, 6, 11, 10, 7, 3, 2, 14, 12]
  v1Inv := [0, 7, 17, 16, 5, 2, 12, 15, 1, 6, 14, 13, 19, 8, 18, 9, 4, 3, 11, 10]
  e1 := [20, 24, 37, 16, 36, 25, 21, 29, 15, 35, 17, 38, 27, 9, 26, 3, 5, 30, 14, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 15), (0, 19), (1, 16), (0, 1), (0, 17), (0, 5), (1, 13), (0, 4), (0, 6), (0, 13), (0, 9), (1, 18), (1, 8), (1, 3), (1, 10), (0, 11), (0, 15), (1, 0), (1, 6), (0, 3), (0, 7), (1, 1), (1, 5), (1, 14), (1, 12), (1, 19), (1, 7), (1, 17), (0, 8), (0, 12), (0, 14), (0, 10), (1, 9), (1, 4), (1, 2), (1, 11), (0, 16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_1_0 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 1 0) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_1_0 : HasEdgeIdTwoDecomp (mkFGraph 2 3 1 0 seedValid_2_3_1_0) :=
  checkEdgeId2_sound _ seedCert_2_3_1_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_1_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 7, 18, 19, 15, 14, 12, 13, 17, 16, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 9, 5, 6, 4, 7, 14, 15, 13, 12, 17, 16, 10, 11]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 3, 38, 17, 35, 13, 14, 12, 33, 16, 36, 1, 4]
  v1 := [0, 8, 5, 7, 10, 11, 6, 19, 17, 4, 9, 1, 13, 15, 3, 2, 14, 18, 16, 12]
  v1Inv := [0, 11, 15, 14, 9, 2, 6, 3, 1, 10, 4, 5, 19, 12, 16, 13, 18, 8, 17, 7]
  e1 := [20, 24, 7, 26, 9, 27, 39, 19, 37, 25, 21, 29, 15, 31, 5, 30, 34, 18, 32, 28]
  owner := [(0, 0), (0, 18), (0, 2), (0, 8), (0, 19), (1, 14), (0, 1), (1, 2), (0, 5), (1, 4), (0, 4), (0, 6), (0, 14), (0, 12), (0, 13), (1, 12), (0, 16), (0, 10), (1, 17), (1, 7), (1, 0), (1, 10), (0, 3), (0, 7), (1, 1), (1, 9), (1, 3), (1, 5), (1, 19), (1, 11), (1, 15), (1, 13), (1, 18), (0, 15), (1, 16), (0, 11), (0, 17), (1, 8), (0, 9), (1, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_1_1 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 1 1) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_1_1 : HasEdgeIdTwoDecomp (mkFGraph 2 3 1 1 seedValid_2_3_1_1) :=
  checkEdgeId2_sound _ seedCert_2_3_1_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_1_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 7, 17, 16, 12, 13, 15, 14, 18, 19, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 9, 5, 6, 4, 7, 12, 13, 15, 14, 11, 10, 16, 17]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 3, 37, 16, 32, 12, 15, 13, 34, 17, 39, 1, 4]
  v1 := [0, 8, 5, 7, 10, 11, 6, 16, 18, 4, 9, 1, 13, 17, 19, 15, 3, 2, 14, 12]
  v1Inv := [0, 11, 17, 16, 9, 2, 6, 3, 1, 10, 4, 5, 19, 12, 18, 15, 7, 13, 8, 14]
  e1 := [20, 24, 7, 26, 9, 27, 36, 18, 38, 25, 21, 29, 33, 19, 35, 31, 5, 30, 14, 28]
  owner := [(0, 0), (0, 18), (0, 2), (0, 8), (0, 19), (1, 16), (0, 1), (1, 2), (0, 5), (1, 4), (0, 4), (0, 6), (0, 12), (0, 14), (1, 18), (0, 13), (0, 10), (0, 16), (1, 7), (1, 13), (1, 0), (1, 10), (0, 3), (0, 7), (1, 1), (1, 9), (1, 3), (1, 5), (1, 19), (1, 11), (1, 17), (1, 15), (0, 11), (1, 12), (0, 15), (1, 14), (1, 6), (0, 9), (1, 8), (0, 17)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_1_2 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 1 2) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_1_2 : HasEdgeIdTwoDecomp (mkFGraph 2 3 1 2 seedValid_2_3_1_2) :=
  checkEdgeId2_sound _ seedCert_2_3_1_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_1_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 19, 17, 13, 12, 14, 18, 16, 7, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 17, 5, 6, 4, 7, 13, 12, 14, 9, 16, 11, 15, 10]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 31, 35, 19, 33, 12, 14, 34, 18, 36, 7, 1, 4]
  v1 := [0, 8, 5, 18, 19, 4, 9, 1, 13, 15, 14, 2, 3, 7, 10, 11, 6, 17, 16, 12]
  v1Inv := [0, 7, 11, 12, 5, 2, 16, 13, 1, 6, 14, 15, 19, 8, 10, 9, 18, 17, 3, 4]
  e1 := [20, 24, 38, 17, 39, 25, 21, 29, 15, 13, 30, 5, 3, 26, 9, 27, 37, 16, 32, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 12), (0, 19), (1, 11), (0, 1), (0, 17), (0, 5), (1, 14), (0, 4), (0, 6), (0, 12), (1, 9), (0, 13), (1, 8), (1, 17), (1, 3), (0, 15), (0, 10), (1, 0), (1, 6), (0, 3), (0, 7), (1, 1), (1, 5), (1, 13), (1, 15), (1, 19), (1, 7), (1, 10), (0, 8), (1, 18), (0, 11), (0, 14), (0, 9), (0, 16), (1, 16), (1, 2), (1, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_1_3 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 1 3) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_1_3 : HasEdgeIdTwoDecomp (mkFGraph 2 3 1 3 seedValid_2_3_1_3) :=
  checkEdgeId2_sound _ seedCert_2_3_1_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_2_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 16, 17, 19, 7, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 17, 5, 6, 4, 7, 11, 10, 12, 9, 14, 15, 13, 16]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 31, 15, 12, 14, 34, 18, 16, 19, 39, 7, 1, 4]
  v1 := [0, 8, 6, 18, 19, 15, 14, 2, 3, 7, 9, 1, 13, 17, 5, 11, 10, 4, 16, 12]
  v1Inv := [0, 11, 7, 8, 17, 14, 2, 9, 1, 10, 16, 15, 19, 12, 6, 5, 18, 13, 3, 4]
  e1 := [20, 24, 38, 17, 35, 13, 30, 5, 3, 25, 21, 29, 33, 37, 27, 9, 26, 36, 32, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 8), (0, 19), (1, 7), (0, 1), (0, 17), (0, 5), (1, 15), (0, 4), (0, 6), (0, 10), (1, 5), (0, 11), (0, 9), (0, 14), (1, 3), (0, 13), (0, 15), (1, 0), (1, 10), (0, 3), (0, 7), (1, 1), (1, 9), (1, 16), (1, 14), (1, 19), (1, 11), (1, 6), (0, 8), (1, 18), (1, 12), (0, 12), (1, 4), (1, 17), (1, 13), (1, 2), (0, 16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_2_0 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 2 0) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_2_0 : HasEdgeIdTwoDecomp (mkFGraph 2 3 2 0 seedValid_2_3_2_0) :=
  checkEdgeId2_sound _ seedCert_2_3_2_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_2_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 14, 12, 13, 17, 16, 18, 19, 15, 3, 11, 10, 8, 9, 7, 5, 1]
  v0Inv := [0, 19, 3, 12, 1, 18, 2, 17, 15, 16, 14, 13, 5, 6, 4, 11, 8, 7, 9, 10]
  e0 := [0, 6, 2, 30, 14, 12, 33, 16, 18, 17, 35, 31, 23, 9, 10, 8, 25, 7, 1, 4]
  v1 := [0, 8, 6, 19, 17, 4, 10, 2, 3, 7, 18, 14, 15, 13, 1, 9, 11, 5, 16, 12]
  v1Inv := [0, 14, 7, 8, 5, 17, 2, 9, 1, 15, 6, 16, 19, 13, 11, 12, 18, 4, 10, 3]
  e1 := [20, 24, 39, 19, 37, 26, 22, 5, 3, 38, 34, 13, 15, 29, 21, 11, 27, 36, 32, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 8), (0, 19), (1, 7), (0, 1), (0, 17), (0, 15), (0, 13), (0, 14), (1, 15), (0, 5), (1, 11), (0, 4), (1, 12), (0, 7), (0, 9), (0, 8), (1, 3), (1, 0), (1, 14), (1, 6), (0, 12), (1, 1), (0, 16), (1, 5), (1, 16), (1, 19), (1, 13), (0, 3), (0, 11), (1, 18), (0, 6), (1, 10), (0, 10), (1, 17), (1, 4), (1, 9), (1, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_2_1 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 2 1) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_2_1 : HasEdgeIdTwoDecomp (mkFGraph 2 3 2 1 seedValid_2_3_2_1) :=
  checkEdgeId2_sound _ seedCert_2_3_2_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_2_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 14, 18, 19, 17, 16, 12, 13, 15, 3, 11, 10, 8, 9, 7, 5, 1]
  v0Inv := [0, 19, 3, 12, 1, 18, 2, 17, 15, 16, 14, 13, 9, 10, 4, 11, 8, 7, 5, 6]
  e0 := [0, 6, 2, 30, 34, 17, 19, 16, 32, 12, 15, 31, 23, 9, 10, 8, 25, 7, 1, 4]
  v1 := [0, 8, 6, 16, 18, 4, 10, 2, 3, 7, 17, 13, 1, 9, 11, 5, 19, 15, 14, 12]
  v1Inv := [0, 12, 7, 8, 5, 15, 2, 9, 1, 13, 6, 14, 19, 11, 18, 17, 3, 10, 4, 16]
  e1 := [20, 24, 36, 18, 38, 26, 22, 5, 3, 37, 33, 29, 21, 11, 27, 39, 35, 13, 14, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 8), (0, 19), (1, 7), (0, 1), (0, 17), (0, 15), (0, 13), (0, 14), (1, 13), (0, 9), (1, 17), (1, 18), (0, 10), (0, 7), (0, 5), (1, 3), (0, 6), (1, 0), (1, 12), (1, 6), (0, 12), (1, 1), (0, 16), (1, 5), (1, 14), (1, 19), (1, 11), (0, 3), (0, 11), (0, 8), (1, 10), (0, 4), (1, 16), (1, 2), (1, 9), (1, 4), (1, 15)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_2_2 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 2 2) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_2_2 : HasEdgeIdTwoDecomp (mkFGraph 2 3 2 2 seedValid_2_3_2_2) :=
  checkEdgeId2_sound _ seedCert_2_3_2_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_2_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 19, 17, 16, 7, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 17, 5, 6, 4, 7, 11, 10, 12, 9, 16, 15, 13, 14]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 31, 15, 12, 14, 34, 17, 19, 16, 36, 7, 1, 4]
  v1 := [0, 8, 6, 17, 13, 1, 9, 7, 3, 2, 14, 15, 19, 4, 10, 11, 5, 18, 16, 12]
  v1Inv := [0, 5, 9, 8, 13, 16, 2, 7, 1, 6, 14, 15, 19, 4, 10, 11, 18, 3, 17, 12]
  e1 := [20, 24, 37, 33, 29, 21, 25, 3, 5, 30, 13, 35, 39, 26, 9, 27, 38, 18, 32, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 7), (0, 19), (1, 8), (0, 1), (0, 17), (0, 5), (1, 14), (0, 4), (0, 6), (0, 10), (1, 10), (0, 11), (0, 9), (0, 15), (0, 13), (1, 17), (0, 14), (1, 0), (1, 5), (0, 3), (0, 7), (1, 1), (1, 6), (1, 13), (1, 15), (1, 19), (1, 4), (1, 9), (0, 8), (1, 18), (1, 3), (0, 12), (1, 11), (0, 16), (1, 2), (1, 16), (1, 12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_2_3 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 2 3) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_2_3 : HasEdgeIdTwoDecomp (mkFGraph 2 3 2 3 seedValid_2_3_2_3) :=
  checkEdgeId2_sound _ seedCert_2_3_2_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_3_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 16, 17, 19, 7, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 17, 5, 6, 4, 7, 11, 10, 12, 9, 14, 15, 13, 16]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 31, 15, 12, 14, 34, 18, 16, 19, 39, 7, 1, 4]
  v1 := [0, 8, 7, 3, 2, 14, 15, 19, 18, 6, 9, 1, 13, 17, 5, 10, 11, 4, 16, 12]
  v1Inv := [0, 11, 4, 3, 17, 14, 9, 2, 1, 10, 15, 16, 19, 12, 5, 6, 18, 13, 8, 7]
  e1 := [20, 24, 3, 5, 30, 13, 35, 17, 38, 25, 21, 29, 33, 37, 26, 9, 27, 36, 32, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 2), (0, 19), (1, 3), (0, 1), (0, 17), (0, 5), (1, 15), (0, 4), (0, 6), (0, 10), (1, 5), (0, 11), (0, 9), (0, 14), (1, 7), (0, 13), (0, 15), (1, 0), (1, 10), (0, 3), (0, 7), (1, 1), (1, 9), (1, 14), (1, 16), (1, 19), (1, 11), (1, 4), (0, 8), (1, 18), (1, 12), (0, 12), (1, 6), (1, 17), (1, 13), (1, 8), (0, 16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_3_0 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 3 0) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_3_0 : HasEdgeIdTwoDecomp (mkFGraph 2 3 3 0 seedValid_2_3_3_0) :=
  checkEdgeId2_sound _ seedCert_2_3_3_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_3_1 : QuarticCert where
  v0 := [0, 4, 6, 9, 8, 10, 11, 3, 2, 14, 15, 19, 17, 13, 12, 16, 18, 7, 5, 1]
  v0Inv := [0, 19, 8, 7, 1, 18, 2, 17, 4, 3, 5, 6, 14, 13, 9, 10, 15, 12, 16, 11]
  e0 := [0, 6, 25, 8, 10, 9, 23, 5, 30, 13, 35, 19, 33, 12, 32, 18, 38, 7, 1, 4]
  v1 := [0, 8, 7, 3, 15, 13, 1, 9, 11, 4, 17, 16, 5, 10, 2, 6, 19, 18, 14, 12]
  v1Inv := [0, 6, 14, 3, 9, 12, 15, 2, 1, 7, 13, 8, 19, 5, 18, 4, 11, 10, 17, 16]
  e1 := [20, 24, 3, 31, 15, 29, 21, 11, 27, 37, 16, 36, 26, 22, 2, 39, 17, 34, 14, 28]
  owner := [(0, 0), (0, 18), (1, 14), (1, 2), (0, 19), (0, 7), (0, 1), (0, 17), (0, 3), (0, 5), (0, 4), (1, 7), (0, 13), (0, 9), (1, 18), (1, 4), (1, 10), (1, 16), (0, 15), (0, 11), (1, 0), (1, 6), (1, 13), (0, 6), (1, 1), (0, 2), (1, 12), (1, 8), (1, 19), (1, 5), (0, 8), (1, 3), (0, 14), (0, 12), (1, 17), (0, 10), (1, 11), (1, 9), (0, 16), (1, 15)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_3_1 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 3 1) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_3_1 : HasEdgeIdTwoDecomp (mkFGraph 2 3 3 1 seedValid_2_3_3_1) :=
  checkEdgeId2_sound _ seedCert_2_3_3_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_3_2 : QuarticCert where
  v0 := [0, 4, 6, 9, 8, 10, 11, 3, 2, 14, 12, 13, 15, 19, 18, 16, 17, 7, 5, 1]
  v0Inv := [0, 19, 8, 7, 1, 18, 2, 17, 4, 3, 5, 6, 10, 11, 9, 12, 15, 16, 14, 13]
  e0 := [0, 6, 25, 8, 10, 9, 23, 5, 30, 14, 12, 15, 35, 17, 18, 16, 37, 7, 1, 4]
  v1 := [0, 8, 7, 3, 15, 14, 18, 4, 11, 9, 1, 13, 17, 19, 5, 10, 2, 6, 16, 12]
  v1Inv := [0, 10, 16, 3, 7, 14, 17, 2, 1, 9, 15, 8, 19, 11, 5, 4, 18, 12, 6, 13]
  e1 := [20, 24, 3, 31, 13, 34, 38, 27, 11, 21, 29, 33, 19, 39, 26, 22, 2, 36, 32, 28]
  owner := [(0, 0), (0, 18), (1, 16), (1, 2), (0, 19), (0, 7), (0, 1), (0, 17), (0, 3), (0, 5), (0, 4), (1, 8), (0, 10), (1, 4), (0, 9), (0, 11), (0, 15), (0, 13), (0, 14), (1, 12), (1, 0), (1, 9), (1, 15), (0, 6), (1, 1), (0, 2), (1, 14), (1, 7), (1, 19), (1, 10), (0, 8), (1, 3), (1, 18), (1, 11), (1, 5), (0, 12), (1, 17), (0, 16), (1, 6), (1, 13)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_3_2 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 3 2) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_3_2 : HasEdgeIdTwoDecomp (mkFGraph 2 3 3 2 seedValid_2_3_3_2) :=
  checkEdgeId2_sound _ seedCert_2_3_3_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_3_3_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 14, 12, 13, 17, 19, 18, 16, 7, 5, 1]
  v0Inv := [0, 19, 3, 8, 1, 18, 2, 17, 5, 6, 4, 7, 11, 12, 10, 9, 16, 13, 15, 14]
  e0 := [0, 6, 2, 22, 10, 8, 11, 23, 31, 13, 14, 12, 33, 19, 17, 18, 36, 7, 1, 4]
  v1 := [0, 8, 7, 3, 2, 14, 18, 5, 10, 11, 4, 19, 15, 13, 1, 9, 6, 17, 16, 12]
  v1Inv := [0, 14, 4, 3, 10, 7, 16, 2, 1, 15, 8, 9, 19, 13, 5, 12, 18, 17, 6, 11]
  e1 := [20, 24, 3, 5, 30, 34, 38, 26, 9, 27, 39, 35, 15, 29, 21, 25, 37, 16, 32, 28]
  owner := [(0, 0), (0, 18), (0, 2), (1, 2), (0, 19), (1, 3), (0, 1), (0, 17), (0, 5), (1, 8), (0, 4), (0, 6), (0, 11), (0, 9), (0, 10), (1, 12), (1, 17), (0, 14), (0, 15), (0, 13), (1, 0), (1, 14), (0, 3), (0, 7), (1, 1), (1, 15), (1, 7), (1, 9), (1, 19), (1, 13), (1, 4), (0, 8), (1, 18), (0, 12), (1, 5), (1, 11), (0, 16), (1, 16), (1, 6), (1, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_3_3_3 : allLt (2 * (4 * (2 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 3 3 3) e
    decide (pr.1 < 4 * (2 + 3)) && decide (pr.2 < 4 * (2 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_3_3_3 : HasEdgeIdTwoDecomp (mkFGraph 2 3 3 3 seedValid_2_3_3_3) :=
  checkEdgeId2_sound _ seedCert_2_3_3_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_0_0 : QuarticCert where
  v0 := [0, 4, 6, 10, 8, 9, 11, 3, 2, 14, 12, 13, 15, 19, 18, 22, 20, 16, 17, 21, 23, 7, 5, 1]
  v0Inv := [0, 23, 8, 7, 1, 22, 2, 21, 4, 5, 3, 6, 10, 11, 9, 12, 17, 18, 14, 13, 16, 19, 15, 20]
  e0 := [0, 6, 30, 10, 8, 11, 27, 5, 34, 14, 12, 15, 39, 17, 42, 22, 40, 16, 41, 23, 47, 7, 1, 4]
  v1 := [0, 8, 4, 20, 21, 5, 9, 1, 13, 17, 19, 23, 22, 6, 2, 10, 11, 7, 3, 15, 14, 18, 16, 12]
  v1Inv := [0, 7, 14, 18, 2, 5, 13, 17, 1, 6, 15, 16, 23, 8, 20, 19, 22, 9, 21, 10, 3, 4, 12, 11]
  e1 := [24, 28, 44, 20, 45, 29, 25, 33, 37, 19, 43, 21, 46, 2, 26, 9, 31, 3, 35, 13, 38, 18, 36, 32]
  owner := [(0, 0), (0, 22), (1, 13), (1, 17), (0, 23), (0, 7), (0, 1), (0, 21), (0, 4), (1, 15), (0, 3), (0, 5), (0, 10), (1, 19), (0, 9), (0, 11), (0, 17), (0, 13), (1, 21), (1, 9), (1, 3), (1, 11), (0, 15), (0, 19), (1, 0), (1, 6), (1, 14), (0, 6), (1, 1), (1, 5), (0, 2), (1, 16), (1, 23), (1, 7), (0, 8), (1, 18), (1, 22), (1, 8), (1, 20), (0, 12), (0, 16), (0, 18), (0, 14), (1, 10), (1, 2), (1, 4), (1, 12), (0, 20)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_0_0 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 0 0) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_0_0 : HasEdgeIdTwoDecomp (mkFGraph 2 4 0 0 seedValid_2_4_0_0) :=
  checkEdgeId2_sound _ seedCert_2_4_0_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_0_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 19, 23, 21, 17, 16, 20, 22, 7, 5, 1]
  v0Inv := [0, 23, 3, 8, 1, 22, 2, 21, 5, 6, 4, 7, 11, 10, 12, 9, 18, 17, 13, 14, 19, 16, 20, 15]
  e0 := [0, 6, 2, 26, 10, 8, 11, 27, 35, 15, 12, 14, 38, 17, 43, 23, 41, 16, 40, 22, 46, 7, 1, 4]
  v1 := [0, 8, 4, 21, 20, 5, 9, 1, 13, 17, 19, 15, 14, 2, 3, 7, 11, 10, 6, 23, 22, 18, 16, 12]
  v1Inv := [0, 7, 13, 14, 2, 5, 18, 15, 1, 6, 17, 16, 23, 8, 12, 11, 22, 9, 21, 10, 4, 3, 20, 19]
  e1 := [24, 28, 45, 20, 44, 29, 25, 33, 37, 19, 39, 13, 34, 5, 3, 31, 9, 30, 47, 21, 42, 18, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 14), (0, 23), (1, 13), (0, 1), (0, 21), (0, 5), (1, 16), (0, 4), (0, 6), (0, 10), (1, 11), (0, 11), (0, 9), (0, 17), (0, 13), (1, 21), (1, 9), (1, 3), (1, 19), (0, 19), (0, 15), (1, 0), (1, 6), (0, 3), (0, 7), (1, 1), (1, 5), (1, 17), (1, 15), (1, 23), (1, 7), (1, 12), (0, 8), (1, 22), (1, 8), (0, 12), (1, 10), (0, 18), (0, 16), (1, 20), (0, 14), (1, 4), (1, 2), (0, 20), (1, 18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_0_1 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 0 1) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_0_1 : HasEdgeIdTwoDecomp (mkFGraph 2 4 0 1 seedValid_2_4_0_1) :=
  checkEdgeId2_sound _ seedCert_2_4_0_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_0_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 22, 20, 16, 17, 19, 23, 21, 7, 5, 1]
  v0Inv := [0, 23, 3, 8, 1, 22, 2, 21, 5, 6, 4, 7, 11, 10, 12, 9, 16, 17, 13, 18, 15, 20, 14, 19]
  e0 := [0, 6, 2, 26, 10, 8, 11, 27, 35, 15, 12, 14, 38, 42, 22, 40, 16, 19, 43, 23, 45, 7, 1, 4]
  v1 := [0, 8, 4, 22, 23, 5, 9, 1, 13, 17, 21, 20, 6, 10, 11, 7, 3, 2, 14, 15, 19, 18, 16, 12]
  v1Inv := [0, 7, 17, 16, 2, 5, 12, 15, 1, 6, 13, 14, 23, 8, 18, 19, 22, 9, 21, 20, 11, 10, 3, 4]
  e1 := [24, 28, 46, 21, 47, 29, 25, 33, 37, 41, 20, 44, 30, 9, 31, 3, 5, 34, 13, 39, 17, 18, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 15), (0, 23), (1, 16), (0, 1), (0, 21), (0, 5), (1, 13), (0, 4), (0, 6), (0, 10), (1, 18), (0, 11), (0, 9), (0, 16), (1, 20), (1, 21), (0, 17), (1, 10), (1, 3), (0, 14), (0, 19), (1, 0), (1, 6), (0, 3), (0, 7), (1, 1), (1, 5), (1, 12), (1, 14), (1, 23), (1, 7), (1, 17), (0, 8), (1, 22), (1, 8), (0, 12), (1, 19), (0, 15), (1, 9), (0, 13), (0, 18), (1, 11), (0, 20), (1, 2), (1, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_0_2 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 0 2) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_0_2 : HasEdgeIdTwoDecomp (mkFGraph 2 4 0 2 seedValid_2_4_0_2) :=
  checkEdgeId2_sound _ seedCert_2_4_0_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_0_3 : QuarticCert where
  v0 := [0, 4, 6, 10, 8, 9, 11, 3, 2, 14, 12, 13, 15, 19, 17, 16, 18, 22, 23, 21, 20, 7, 5, 1]
  v0Inv := [0, 23, 8, 7, 1, 22, 2, 21, 4, 5, 3, 6, 10, 11, 9, 12, 15, 14, 16, 13, 20, 19, 17, 18]
  e0 := [0, 6, 30, 10, 8, 11, 27, 5, 34, 14, 12, 15, 39, 19, 16, 18, 42, 21, 23, 20, 44, 7, 1, 4]
  v1 := [0, 8, 4, 23, 19, 18, 14, 15, 3, 7, 11, 10, 2, 6, 21, 17, 13, 1, 9, 5, 22, 20, 16, 12]
  v1Inv := [0, 17, 12, 8, 2, 19, 13, 9, 1, 18, 11, 10, 23, 16, 6, 7, 22, 15, 5, 4, 21, 14, 20, 3]
  e1 := [24, 28, 47, 43, 17, 38, 13, 35, 3, 31, 9, 26, 2, 45, 41, 37, 33, 25, 29, 46, 22, 40, 36, 32]
  owner := [(0, 0), (0, 22), (1, 12), (1, 8), (0, 23), (0, 7), (0, 1), (0, 21), (0, 4), (1, 10), (0, 3), (0, 5), (0, 10), (1, 6), (0, 9), (0, 11), (0, 14), (1, 4), (0, 15), (0, 13), (0, 19), (0, 17), (1, 20), (0, 18), (1, 0), (1, 17), (1, 11), (0, 6), (1, 1), (1, 18), (0, 2), (1, 9), (1, 23), (1, 16), (0, 8), (1, 7), (1, 22), (1, 15), (1, 5), (0, 12), (1, 21), (1, 14), (0, 16), (1, 3), (0, 20), (1, 13), (1, 19), (1, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_0_3 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 0 3) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_0_3 : HasEdgeIdTwoDecomp (mkFGraph 2 4 0 3 seedValid_2_4_0_3) :=
  checkEdgeId2_sound _ seedCert_2_4_0_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_1_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 14, 12, 13, 17, 16, 20, 21, 23, 22, 18, 19, 15, 3, 11, 9, 8, 10, 7, 5, 1]
  v0Inv := [0, 23, 3, 16, 1, 22, 2, 21, 19, 18, 20, 17, 5, 6, 4, 15, 8, 7, 13, 14, 9, 10, 12, 11]
  e0 := [0, 6, 2, 34, 14, 12, 37, 16, 40, 20, 23, 21, 42, 17, 39, 35, 27, 11, 8, 10, 30, 7, 1, 4]
  v1 := [0, 8, 5, 21, 17, 19, 23, 7, 3, 2, 10, 11, 6, 22, 20, 4, 9, 1, 13, 15, 14, 18, 16, 12]
  v1Inv := [0, 17, 9, 8, 15, 2, 12, 7, 1, 16, 10, 11, 23, 18, 20, 19, 22, 4, 21, 5, 14, 3, 13, 6]
  e1 := [24, 28, 45, 41, 19, 43, 47, 3, 5, 26, 9, 31, 46, 22, 44, 29, 25, 33, 15, 13, 38, 18, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 7), (0, 23), (1, 8), (0, 1), (0, 21), (0, 18), (1, 10), (0, 19), (0, 17), (0, 5), (1, 19), (0, 4), (1, 18), (0, 7), (0, 13), (1, 21), (1, 4), (0, 9), (0, 11), (1, 13), (0, 10), (1, 0), (1, 16), (1, 9), (0, 16), (1, 1), (1, 15), (0, 20), (1, 11), (1, 23), (1, 17), (0, 3), (0, 15), (1, 22), (0, 6), (1, 20), (0, 14), (0, 8), (1, 3), (0, 12), (1, 5), (1, 14), (1, 2), (1, 12), (1, 6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_1_0 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 1 0) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_1_0 : HasEdgeIdTwoDecomp (mkFGraph 2 4 1 0 seedValid_2_4_1_0) :=
  checkEdgeId2_sound _ seedCert_2_4_1_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_1_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 19, 23, 21, 17, 16, 20, 22, 7, 5, 1]
  v0Inv := [0, 23, 3, 8, 1, 22, 2, 21, 5, 6, 4, 7, 11, 10, 12, 9, 18, 17, 13, 14, 19, 16, 20, 15]
  e0 := [0, 6, 2, 26, 10, 8, 11, 27, 35, 15, 12, 14, 38, 17, 43, 23, 41, 16, 40, 22, 46, 7, 1, 4]
  v1 := [0, 8, 5, 20, 21, 4, 9, 1, 13, 17, 19, 15, 14, 2, 3, 7, 10, 11, 6, 23, 22, 18, 16, 12]
  v1Inv := [0, 7, 13, 14, 5, 2, 18, 15, 1, 6, 16, 17, 23, 8, 12, 11, 22, 9, 21, 10, 3, 4, 20, 19]
  e1 := [24, 28, 44, 20, 45, 29, 25, 33, 37, 19, 39, 13, 34, 5, 3, 30, 9, 31, 47, 21, 42, 18, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 14), (0, 23), (1, 13), (0, 1), (0, 21), (0, 5), (1, 16), (0, 4), (0, 6), (0, 10), (1, 11), (0, 11), (0, 9), (0, 17), (0, 13), (1, 21), (1, 9), (1, 3), (1, 19), (0, 19), (0, 15), (1, 0), (1, 6), (0, 3), (0, 7), (1, 1), (1, 5), (1, 15), (1, 17), (1, 23), (1, 7), (1, 12), (0, 8), (1, 22), (1, 8), (0, 12), (1, 10), (0, 18), (0, 16), (1, 20), (0, 14), (1, 2), (1, 4), (0, 20), (1, 18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_1_1 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 1 1) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_1_1 : HasEdgeIdTwoDecomp (mkFGraph 2 4 1 1 seedValid_2_4_1_1) :=
  checkEdgeId2_sound _ seedCert_2_4_1_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_1_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 16, 17, 19, 23, 22, 20, 21, 7, 5, 1]
  v0Inv := [0, 23, 3, 8, 1, 22, 2, 21, 5, 6, 4, 7, 11, 10, 12, 9, 14, 15, 13, 16, 19, 20, 18, 17]
  e0 := [0, 6, 2, 26, 10, 8, 11, 27, 35, 15, 12, 14, 38, 18, 16, 19, 43, 21, 22, 20, 45, 7, 1, 4]
  v1 := [0, 8, 5, 23, 21, 17, 13, 1, 9, 4, 22, 18, 19, 15, 14, 2, 3, 7, 10, 11, 6, 20, 16, 12]
  v1Inv := [0, 7, 15, 16, 9, 2, 20, 17, 1, 8, 18, 19, 23, 6, 14, 13, 22, 5, 11, 12, 21, 4, 10, 3]
  e1 := [24, 28, 47, 23, 41, 37, 33, 25, 29, 46, 42, 17, 39, 13, 34, 5, 3, 30, 9, 31, 44, 40, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 16), (0, 23), (1, 15), (0, 1), (0, 21), (0, 5), (1, 18), (0, 4), (0, 6), (0, 10), (1, 13), (0, 11), (0, 9), (0, 14), (1, 11), (0, 13), (0, 15), (0, 19), (0, 17), (0, 18), (1, 3), (1, 0), (1, 7), (0, 3), (0, 7), (1, 1), (1, 8), (1, 17), (1, 19), (1, 23), (1, 6), (1, 14), (0, 8), (1, 22), (1, 5), (0, 12), (1, 12), (1, 21), (1, 4), (1, 10), (0, 16), (1, 20), (0, 20), (1, 9), (1, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_1_2 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 1 2) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_1_2 : HasEdgeIdTwoDecomp (mkFGraph 2 4 1 2 seedValid_2_4_1_2) :=
  checkEdgeId2_sound _ seedCert_2_4_1_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_1_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 14, 12, 13, 17, 16, 18, 22, 20, 21, 23, 19, 15, 3, 11, 9, 8, 10, 7, 5, 1]
  v0Inv := [0, 23, 3, 16, 1, 22, 2, 21, 19, 18, 20, 17, 5, 6, 4, 15, 8, 7, 9, 14, 11, 12, 10, 13]
  e0 := [0, 6, 2, 34, 14, 12, 37, 16, 18, 42, 22, 20, 23, 43, 39, 35, 27, 11, 8, 10, 30, 7, 1, 4]
  v1 := [0, 8, 5, 22, 23, 4, 9, 1, 13, 15, 14, 18, 19, 17, 21, 6, 11, 10, 2, 3, 7, 20, 16, 12]
  v1Inv := [0, 7, 18, 19, 5, 2, 15, 20, 1, 6, 17, 16, 23, 8, 10, 9, 22, 13, 11, 12, 21, 14, 3, 4]
  e1 := [24, 28, 46, 21, 47, 29, 25, 33, 15, 13, 38, 17, 19, 41, 45, 31, 9, 26, 5, 3, 44, 40, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 19), (0, 23), (1, 18), (0, 1), (0, 21), (0, 18), (1, 16), (0, 19), (0, 17), (0, 5), (1, 9), (0, 4), (1, 8), (0, 7), (1, 11), (0, 8), (1, 12), (0, 11), (1, 3), (0, 10), (0, 12), (1, 0), (1, 6), (1, 17), (0, 16), (1, 1), (1, 5), (0, 20), (1, 15), (1, 23), (1, 7), (0, 3), (0, 15), (1, 22), (0, 6), (1, 10), (0, 14), (1, 21), (1, 13), (0, 9), (0, 13), (1, 20), (1, 14), (1, 2), (1, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_1_3 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 1 3) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_1_3 : HasEdgeIdTwoDecomp (mkFGraph 2 4 1 3 seedValid_2_4_1_3) :=
  checkEdgeId2_sound _ seedCert_2_4_1_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_2_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 14, 12, 13, 17, 16, 20, 21, 23, 22, 18, 19, 15, 3, 11, 10, 8, 9, 7, 5, 1]
  v0Inv := [0, 23, 3, 16, 1, 22, 2, 21, 19, 20, 18, 17, 5, 6, 4, 15, 8, 7, 13, 14, 9, 10, 12, 11]
  e0 := [0, 6, 2, 34, 14, 12, 37, 16, 40, 20, 23, 21, 42, 17, 39, 35, 27, 9, 10, 8, 29, 7, 1, 4]
  v1 := [0, 8, 6, 22, 20, 4, 10, 2, 3, 7, 23, 19, 17, 21, 5, 11, 9, 1, 13, 15, 14, 18, 16, 12]
  v1Inv := [0, 17, 7, 8, 5, 14, 2, 9, 1, 16, 6, 15, 23, 18, 20, 19, 22, 12, 21, 11, 4, 13, 3, 10]
  e1 := [24, 28, 46, 22, 44, 30, 26, 5, 3, 47, 43, 19, 41, 45, 31, 11, 25, 33, 15, 13, 38, 18, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 8), (0, 23), (1, 7), (0, 1), (0, 21), (0, 19), (0, 17), (0, 18), (1, 15), (0, 5), (1, 19), (0, 4), (1, 18), (0, 7), (0, 13), (1, 21), (1, 11), (0, 9), (0, 11), (1, 3), (0, 10), (1, 0), (1, 16), (1, 6), (0, 16), (1, 1), (0, 20), (1, 5), (1, 14), (1, 23), (1, 17), (0, 3), (0, 15), (1, 22), (0, 6), (1, 20), (0, 14), (0, 8), (1, 12), (0, 12), (1, 10), (1, 4), (1, 13), (1, 2), (1, 9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_2_0 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 2 0) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_2_0 : HasEdgeIdTwoDecomp (mkFGraph 2 4 2 0 seedValid_2_4_2_0) :=
  checkEdgeId2_sound _ seedCert_2_4_2_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_2_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 16, 17, 19, 23, 21, 20, 22, 7, 5, 1]
  v0Inv := [0, 23, 3, 8, 1, 22, 2, 21, 5, 6, 4, 7, 11, 10, 12, 9, 14, 15, 13, 16, 19, 18, 20, 17]
  e0 := [0, 6, 2, 26, 10, 8, 11, 27, 35, 15, 12, 14, 38, 18, 16, 19, 43, 23, 20, 22, 46, 7, 1, 4]
  v1 := [0, 8, 6, 23, 22, 18, 19, 15, 14, 2, 3, 7, 9, 1, 13, 17, 21, 4, 10, 11, 5, 20, 16, 12]
  v1Inv := [0, 13, 9, 10, 17, 20, 2, 11, 1, 12, 18, 19, 23, 14, 8, 7, 22, 15, 5, 6, 21, 16, 4, 3]
  e1 := [24, 28, 47, 21, 42, 17, 39, 13, 34, 5, 3, 29, 25, 33, 37, 41, 45, 30, 9, 31, 44, 40, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 10), (0, 23), (1, 9), (0, 1), (0, 21), (0, 5), (1, 18), (0, 4), (0, 6), (0, 10), (1, 7), (0, 11), (0, 9), (0, 14), (1, 5), (0, 13), (0, 15), (0, 18), (1, 3), (0, 19), (0, 17), (1, 0), (1, 12), (0, 3), (0, 7), (1, 1), (1, 11), (1, 17), (1, 19), (1, 23), (1, 13), (1, 8), (0, 8), (1, 22), (1, 14), (0, 12), (1, 6), (1, 21), (1, 15), (1, 4), (0, 16), (1, 20), (1, 16), (0, 20), (1, 2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_2_1 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 2 1) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_2_1 : HasEdgeIdTwoDecomp (mkFGraph 2 4 2 1 seedValid_2_4_2_1) :=
  checkEdgeId2_sound _ seedCert_2_4_2_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_2_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 19, 17, 16, 20, 22, 23, 21, 7, 5, 1]
  v0Inv := [0, 23, 3, 8, 1, 22, 2, 21, 5, 6, 4, 7, 11, 10, 12, 9, 16, 15, 13, 14, 17, 20, 18, 19]
  e0 := [0, 6, 2, 26, 10, 8, 11, 27, 35, 15, 12, 14, 38, 17, 19, 16, 40, 22, 21, 23, 45, 7, 1, 4]
  v1 := [0, 8, 6, 20, 21, 17, 13, 1, 9, 7, 3, 2, 14, 15, 19, 23, 5, 11, 10, 4, 22, 18, 16, 12]
  v1Inv := [0, 7, 11, 10, 19, 16, 2, 9, 1, 8, 18, 17, 23, 6, 12, 13, 22, 5, 21, 14, 3, 4, 20, 15]
  e1 := [24, 28, 44, 20, 41, 37, 33, 25, 29, 3, 5, 34, 13, 39, 43, 47, 31, 9, 30, 46, 42, 18, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 9), (0, 23), (1, 10), (0, 1), (0, 21), (0, 5), (1, 17), (0, 4), (0, 6), (0, 10), (1, 12), (0, 11), (0, 9), (0, 15), (0, 13), (1, 21), (0, 14), (1, 3), (0, 18), (0, 17), (0, 19), (1, 0), (1, 7), (0, 3), (0, 7), (1, 1), (1, 8), (1, 18), (1, 16), (1, 23), (1, 6), (1, 11), (0, 8), (1, 22), (1, 5), (0, 12), (1, 13), (0, 16), (1, 4), (1, 20), (1, 14), (1, 2), (0, 20), (1, 19), (1, 15)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_2_2 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 2 2) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_2_2 : HasEdgeIdTwoDecomp (mkFGraph 2 4 2 2 seedValid_2_4_2_2) :=
  checkEdgeId2_sound _ seedCert_2_4_2_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_2_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 14, 12, 13, 17, 16, 18, 22, 20, 21, 23, 19, 15, 3, 11, 10, 8, 9, 7, 5, 1]
  v0Inv := [0, 23, 3, 16, 1, 22, 2, 21, 19, 20, 18, 17, 5, 6, 4, 15, 8, 7, 9, 14, 11, 12, 10, 13]
  e0 := [0, 6, 2, 34, 14, 12, 37, 16, 18, 42, 22, 20, 23, 43, 39, 35, 27, 9, 10, 8, 29, 7, 1, 4]
  v1 := [0, 8, 6, 21, 17, 19, 18, 14, 15, 13, 1, 9, 11, 5, 22, 23, 4, 10, 2, 3, 7, 20, 16, 12]
  v1Inv := [0, 10, 18, 19, 16, 13, 2, 20, 1, 11, 17, 12, 23, 9, 7, 8, 22, 4, 6, 5, 21, 3, 14, 15]
  e1 := [24, 28, 45, 41, 19, 17, 38, 13, 15, 33, 25, 11, 31, 46, 21, 47, 30, 26, 5, 3, 44, 40, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 19), (0, 23), (1, 18), (0, 1), (0, 21), (0, 19), (0, 17), (0, 18), (1, 11), (0, 5), (1, 7), (0, 4), (1, 8), (0, 7), (1, 5), (0, 8), (1, 4), (0, 11), (1, 14), (0, 10), (0, 12), (1, 0), (1, 10), (1, 17), (0, 16), (1, 1), (0, 20), (1, 16), (1, 12), (1, 23), (1, 9), (0, 3), (0, 15), (1, 22), (0, 6), (1, 6), (0, 14), (1, 21), (1, 3), (0, 9), (0, 13), (1, 20), (1, 2), (1, 13), (1, 15)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_2_3 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 2 3) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_2_3 : HasEdgeIdTwoDecomp (mkFGraph 2 4 2 3 seedValid_2_4_2_3) :=
  checkEdgeId2_sound _ seedCert_2_4_2_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_3_0 : QuarticCert where
  v0 := [0, 4, 6, 9, 8, 10, 11, 3, 2, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 23, 7, 5, 1]
  v0Inv := [0, 23, 8, 7, 1, 22, 2, 21, 4, 3, 5, 6, 10, 11, 9, 12, 15, 14, 16, 13, 18, 19, 17, 20]
  e0 := [0, 6, 29, 8, 10, 9, 27, 5, 34, 14, 12, 15, 39, 19, 16, 18, 42, 22, 20, 23, 47, 7, 1, 4]
  v1 := [0, 8, 7, 3, 15, 14, 18, 19, 23, 22, 6, 2, 10, 5, 21, 17, 13, 1, 9, 11, 4, 20, 16, 12]
  v1Inv := [0, 17, 11, 3, 20, 13, 10, 2, 1, 18, 12, 19, 23, 16, 5, 4, 22, 15, 6, 7, 21, 14, 9, 8]
  e1 := [24, 28, 3, 35, 13, 38, 17, 43, 21, 46, 2, 26, 30, 45, 41, 37, 33, 25, 11, 31, 44, 40, 36, 32]
  owner := [(0, 0), (0, 22), (1, 10), (1, 2), (0, 23), (0, 7), (0, 1), (0, 21), (0, 3), (0, 5), (0, 4), (1, 18), (0, 10), (1, 4), (0, 9), (0, 11), (0, 14), (1, 6), (0, 15), (0, 13), (0, 18), (1, 8), (0, 17), (0, 19), (1, 0), (1, 17), (1, 11), (0, 6), (1, 1), (0, 2), (1, 12), (1, 19), (1, 23), (1, 16), (0, 8), (1, 3), (1, 22), (1, 15), (1, 5), (0, 12), (1, 21), (1, 14), (0, 16), (1, 7), (1, 20), (1, 13), (1, 9), (0, 20)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_3_0 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 3 0) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_3_0 : HasEdgeIdTwoDecomp (mkFGraph 2 4 3 0 seedValid_2_4_3_0) :=
  checkEdgeId2_sound _ seedCert_2_4_3_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_3_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 16, 17, 19, 23, 21, 20, 22, 7, 5, 1]
  v0Inv := [0, 23, 3, 8, 1, 22, 2, 21, 5, 6, 4, 7, 11, 10, 12, 9, 14, 15, 13, 16, 19, 18, 20, 17]
  e0 := [0, 6, 2, 26, 10, 8, 11, 27, 35, 15, 12, 14, 38, 18, 16, 19, 43, 23, 20, 22, 46, 7, 1, 4]
  v1 := [0, 8, 7, 3, 2, 14, 15, 19, 18, 22, 23, 6, 9, 1, 13, 17, 21, 4, 11, 10, 5, 20, 16, 12]
  v1Inv := [0, 13, 4, 3, 17, 20, 11, 2, 1, 12, 19, 18, 23, 14, 5, 6, 22, 15, 8, 7, 21, 16, 9, 10]
  e1 := [24, 28, 3, 5, 34, 13, 39, 17, 42, 21, 47, 29, 25, 33, 37, 41, 45, 31, 9, 30, 44, 40, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 2), (0, 23), (1, 3), (0, 1), (0, 21), (0, 5), (1, 18), (0, 4), (0, 6), (0, 10), (1, 5), (0, 11), (0, 9), (0, 14), (1, 7), (0, 13), (0, 15), (0, 18), (1, 9), (0, 19), (0, 17), (1, 0), (1, 12), (0, 3), (0, 7), (1, 1), (1, 11), (1, 19), (1, 17), (1, 23), (1, 13), (1, 4), (0, 8), (1, 22), (1, 14), (0, 12), (1, 6), (1, 21), (1, 15), (1, 8), (0, 16), (1, 20), (1, 16), (0, 20), (1, 10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_3_1 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 3 1) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_3_1 : HasEdgeIdTwoDecomp (mkFGraph 2 4 3 1 seedValid_2_4_3_1) :=
  checkEdgeId2_sound _ seedCert_2_4_3_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_3_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 11, 3, 15, 13, 12, 14, 18, 16, 17, 19, 23, 22, 20, 21, 7, 5, 1]
  v0Inv := [0, 23, 3, 8, 1, 22, 2, 21, 5, 6, 4, 7, 11, 10, 12, 9, 14, 15, 13, 16, 19, 20, 18, 17]
  e0 := [0, 6, 2, 26, 10, 8, 11, 27, 35, 15, 12, 14, 38, 18, 16, 19, 43, 21, 22, 20, 45, 7, 1, 4]
  v1 := [0, 8, 7, 3, 2, 14, 15, 19, 18, 22, 4, 11, 10, 5, 23, 21, 17, 13, 1, 9, 6, 20, 16, 12]
  v1Inv := [0, 18, 4, 3, 10, 13, 20, 2, 1, 19, 12, 11, 23, 17, 5, 6, 22, 16, 8, 7, 21, 15, 9, 14]
  e1 := [24, 28, 3, 5, 34, 13, 39, 17, 42, 46, 31, 9, 30, 47, 23, 41, 37, 33, 25, 29, 44, 40, 36, 32]
  owner := [(0, 0), (0, 22), (0, 2), (1, 2), (0, 23), (1, 3), (0, 1), (0, 21), (0, 5), (1, 11), (0, 4), (0, 6), (0, 10), (1, 5), (0, 11), (0, 9), (0, 14), (1, 7), (0, 13), (0, 15), (0, 19), (0, 17), (0, 18), (1, 14), (1, 0), (1, 18), (0, 3), (0, 7), (1, 1), (1, 19), (1, 12), (1, 10), (1, 23), (1, 17), (1, 4), (0, 8), (1, 22), (1, 16), (0, 12), (1, 6), (1, 21), (1, 15), (1, 8), (0, 16), (1, 20), (0, 20), (1, 9), (1, 13)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_3_2 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 3 2) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_3_2 : HasEdgeIdTwoDecomp (mkFGraph 2 4 3 2 seedValid_2_4_3_2) :=
  checkEdgeId2_sound _ seedCert_2_4_3_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_2_4_3_3 : QuarticCert where
  v0 := [0, 4, 6, 9, 8, 10, 11, 3, 2, 14, 12, 13, 15, 19, 17, 16, 18, 22, 23, 21, 20, 7, 5, 1]
  v0Inv := [0, 23, 8, 7, 1, 22, 2, 21, 4, 3, 5, 6, 10, 11, 9, 12, 15, 14, 16, 13, 20, 19, 17, 18]
  e0 := [0, 6, 29, 8, 10, 9, 27, 5, 34, 14, 12, 15, 39, 19, 16, 18, 42, 21, 23, 20, 44, 7, 1, 4]
  v1 := [0, 8, 7, 3, 15, 14, 18, 19, 23, 4, 11, 9, 1, 13, 17, 21, 6, 2, 10, 5, 22, 20, 16, 12]
  v1Inv := [0, 12, 17, 3, 9, 19, 16, 2, 1, 11, 18, 10, 23, 13, 5, 4, 22, 14, 6, 7, 21, 15, 20, 8]
  e1 := [24, 28, 3, 35, 13, 38, 17, 43, 47, 31, 11, 25, 33, 37, 41, 45, 2, 26, 30, 46, 22, 40, 36, 32]
  owner := [(0, 0), (0, 22), (1, 16), (1, 2), (0, 23), (0, 7), (0, 1), (0, 21), (0, 3), (0, 5), (0, 4), (1, 10), (0, 10), (1, 4), (0, 9), (0, 11), (0, 14), (1, 6), (0, 15), (0, 13), (0, 19), (0, 17), (1, 20), (0, 18), (1, 0), (1, 11), (1, 17), (0, 6), (1, 1), (0, 2), (1, 18), (1, 9), (1, 23), (1, 12), (0, 8), (1, 3), (1, 22), (1, 13), (1, 5), (0, 12), (1, 21), (1, 14), (0, 16), (1, 7), (0, 20), (1, 15), (1, 19), (1, 8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_2_4_3_3 : allLt (2 * (4 * (2 + 4))) (fun e =>
    let pr := getPair (fGraphEdgeList 2 4 3 3) e
    decide (pr.1 < 4 * (2 + 4)) && decide (pr.2 < 4 * (2 + 4)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_2_4_3_3 : HasEdgeIdTwoDecomp (mkFGraph 2 4 3 3 seedValid_2_4_3_3) :=
  checkEdgeId2_sound _ seedCert_2_4_3_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_0_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 14, 15, 7, 23, 21, 20, 22, 18, 16, 17, 19, 3, 11, 9, 8, 12, 13, 5, 1]
  v0Inv := [0, 23, 3, 16, 1, 22, 2, 7, 19, 18, 4, 17, 20, 21, 5, 6, 13, 14, 12, 15, 10, 9, 11, 8]
  e0 := [0, 6, 2, 26, 30, 13, 35, 47, 23, 20, 22, 42, 18, 16, 19, 39, 27, 11, 8, 28, 12, 33, 1, 4]
  v1 := [0, 8, 10, 11, 15, 13, 9, 1, 17, 21, 5, 7, 3, 2, 18, 19, 23, 22, 6, 14, 12, 4, 20, 16]
  v1Inv := [0, 7, 13, 12, 21, 10, 18, 11, 1, 6, 2, 3, 20, 5, 19, 4, 23, 8, 14, 15, 22, 9, 17, 16]
  e1 := [24, 10, 9, 31, 15, 29, 25, 37, 41, 45, 7, 3, 5, 38, 17, 43, 21, 46, 34, 14, 32, 44, 40, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 11), (0, 23), (1, 12), (0, 1), (1, 10), (0, 18), (1, 2), (1, 1), (0, 17), (0, 20), (0, 5), (1, 19), (1, 4), (0, 13), (1, 14), (0, 12), (0, 14), (0, 9), (1, 16), (0, 10), (0, 8), (1, 0), (1, 6), (0, 3), (0, 16), (0, 19), (1, 5), (0, 4), (1, 3), (1, 20), (0, 21), (1, 18), (0, 6), (1, 23), (1, 7), (1, 13), (0, 15), (1, 22), (1, 8), (0, 11), (1, 15), (1, 21), (1, 9), (1, 17), (0, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_0_0 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 0 0) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_0_0 : HasEdgeIdTwoDecomp (mkFGraph 3 3 0 0 seedValid_3_3_0_0) :=
  checkEdgeId2_sound _ seedCert_3_3_0_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_0_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 18, 16, 17, 21, 20, 22, 23, 19, 3, 11, 9, 8, 10, 14, 12, 13, 15, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 15, 14, 16, 13, 18, 19, 17, 20, 5, 6, 4, 11, 8, 7, 9, 10]
  e0 := [0, 6, 2, 38, 18, 16, 41, 20, 22, 21, 43, 39, 27, 11, 8, 10, 30, 14, 12, 15, 35, 7, 1, 4]
  v1 := [0, 8, 12, 4, 21, 23, 6, 14, 15, 11, 10, 2, 3, 7, 22, 18, 19, 17, 1, 9, 13, 5, 20, 16]
  v1Inv := [0, 18, 11, 12, 3, 21, 6, 13, 1, 19, 10, 9, 2, 20, 7, 8, 23, 17, 15, 16, 22, 4, 14, 5]
  e1 := [24, 28, 32, 45, 23, 47, 34, 13, 31, 9, 26, 5, 3, 46, 42, 17, 19, 37, 25, 29, 33, 44, 40, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 12), (0, 23), (1, 11), (0, 1), (0, 21), (0, 14), (1, 9), (0, 15), (0, 13), (0, 18), (1, 7), (0, 17), (0, 19), (0, 5), (1, 15), (0, 4), (1, 16), (0, 7), (0, 9), (0, 8), (1, 4), (1, 0), (1, 18), (1, 10), (0, 12), (1, 1), (1, 19), (0, 16), (1, 8), (1, 2), (1, 20), (1, 6), (0, 20), (1, 23), (1, 17), (0, 3), (0, 11), (1, 22), (0, 6), (1, 14), (0, 10), (1, 21), (1, 3), (1, 13), (1, 5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_0_1 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 0 1) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_0_1 : HasEdgeIdTwoDecomp (mkFGraph 3 3 0 1 seedValid_3_3_0_1) :=
  checkEdgeId2_sound _ seedCert_3_3_0_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_0_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 18, 16, 17, 21, 20, 22, 23, 19, 3, 11, 9, 8, 10, 14, 12, 13, 15, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 15, 14, 16, 13, 18, 19, 17, 20, 5, 6, 4, 11, 8, 7, 9, 10]
  e0 := [0, 6, 2, 38, 18, 16, 41, 20, 22, 21, 43, 39, 27, 11, 8, 10, 30, 14, 12, 15, 35, 7, 1, 4]
  v1 := [0, 8, 12, 4, 22, 18, 19, 17, 1, 9, 13, 5, 23, 21, 7, 3, 2, 10, 11, 15, 14, 6, 20, 16]
  v1Inv := [0, 8, 16, 15, 3, 11, 21, 14, 1, 9, 17, 18, 2, 10, 20, 19, 23, 7, 5, 6, 22, 13, 4, 12]
  e1 := [24, 28, 32, 46, 42, 17, 19, 37, 25, 29, 33, 47, 23, 45, 3, 5, 26, 9, 31, 13, 34, 44, 40, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 14), (0, 23), (1, 15), (0, 1), (0, 21), (0, 14), (1, 17), (0, 15), (0, 13), (0, 18), (1, 19), (0, 17), (0, 19), (0, 5), (1, 5), (0, 4), (1, 6), (0, 7), (0, 9), (0, 8), (1, 12), (1, 0), (1, 8), (1, 16), (0, 12), (1, 1), (1, 9), (0, 16), (1, 18), (1, 2), (1, 10), (1, 20), (0, 20), (1, 23), (1, 7), (0, 3), (0, 11), (1, 22), (0, 6), (1, 4), (0, 10), (1, 21), (1, 13), (1, 3), (1, 11)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_0_2 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 0 2) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_0_2 : HasEdgeIdTwoDecomp (mkFGraph 3 3 0 2 seedValid_3_3_0_2) :=
  checkEdgeId2_sound _ seedCert_3_3_0_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_0_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 15, 11, 3, 19, 23, 22, 18, 16, 17, 21, 20, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 5, 6, 4, 11, 8, 7, 9, 10, 17, 18, 16, 13, 20, 19, 15, 14]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 14, 13, 31, 27, 39, 43, 21, 42, 18, 16, 41, 20, 44, 7, 1, 4]
  v1 := [0, 8, 12, 4, 23, 21, 6, 14, 10, 11, 9, 1, 17, 19, 18, 2, 3, 7, 15, 13, 5, 22, 20, 16]
  v1Inv := [0, 11, 15, 16, 3, 20, 6, 17, 1, 10, 8, 9, 2, 19, 7, 18, 23, 12, 14, 13, 22, 5, 21, 4]
  e1 := [24, 28, 32, 47, 23, 45, 34, 30, 9, 11, 25, 37, 19, 17, 38, 5, 3, 35, 15, 33, 46, 22, 40, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 16), (0, 23), (1, 15), (0, 1), (0, 21), (0, 5), (1, 8), (0, 4), (1, 9), (0, 7), (0, 9), (0, 8), (1, 18), (0, 17), (1, 13), (0, 16), (1, 12), (0, 19), (0, 14), (1, 21), (1, 4), (1, 0), (1, 10), (0, 3), (0, 11), (1, 1), (0, 6), (1, 7), (0, 10), (1, 2), (1, 19), (1, 6), (1, 17), (1, 23), (1, 11), (1, 14), (0, 12), (1, 22), (0, 18), (0, 15), (0, 13), (0, 20), (1, 5), (1, 20), (1, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_0_3 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 0 3) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_0_3 : HasEdgeIdTwoDecomp (mkFGraph 3 3 0 3 seedValid_3_3_0_3) :=
  checkEdgeId2_sound _ seedCert_3_3_0_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_1_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 15, 11, 3, 19, 17, 16, 18, 22, 20, 21, 23, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 5, 6, 4, 11, 8, 7, 9, 10, 15, 14, 16, 13, 18, 19, 17, 20]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 14, 13, 31, 27, 39, 19, 16, 18, 42, 22, 20, 23, 47, 7, 1, 4]
  v1 := [0, 8, 12, 5, 21, 17, 1, 9, 11, 10, 14, 7, 3, 2, 18, 19, 23, 22, 6, 15, 13, 4, 20, 16]
  v1Inv := [0, 6, 13, 12, 21, 3, 18, 11, 1, 7, 9, 8, 2, 20, 10, 19, 23, 5, 14, 15, 22, 4, 17, 16]
  e1 := [24, 28, 32, 45, 41, 37, 25, 11, 9, 30, 34, 3, 5, 38, 17, 43, 21, 46, 35, 15, 33, 44, 40, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 11), (0, 23), (1, 12), (0, 1), (0, 21), (0, 5), (1, 8), (0, 4), (1, 7), (0, 7), (0, 9), (0, 8), (1, 19), (0, 14), (1, 14), (0, 15), (0, 13), (0, 18), (1, 16), (0, 17), (0, 19), (1, 0), (1, 6), (0, 3), (0, 11), (1, 1), (0, 6), (1, 9), (0, 10), (1, 2), (1, 20), (1, 10), (1, 18), (1, 23), (1, 5), (1, 13), (0, 12), (1, 22), (1, 4), (0, 16), (1, 15), (1, 21), (1, 3), (1, 17), (0, 20)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_1_0 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 1 0) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_1_0 : HasEdgeIdTwoDecomp (mkFGraph 3 3 1 0 seedValid_3_3_1_0) :=
  checkEdgeId2_sound _ seedCert_3_3_1_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_1_1 : QuarticCert where
  v0 := [0, 4, 6, 15, 13, 12, 14, 10, 8, 9, 11, 3, 2, 18, 19, 23, 21, 17, 16, 20, 22, 7, 5, 1]
  v0Inv := [0, 23, 12, 11, 1, 22, 2, 21, 8, 9, 7, 10, 5, 4, 6, 3, 18, 17, 13, 14, 19, 16, 20, 15]
  e0 := [0, 6, 35, 15, 12, 14, 30, 10, 8, 11, 27, 5, 38, 17, 43, 23, 41, 16, 40, 22, 46, 7, 1, 4]
  v1 := [0, 8, 12, 5, 20, 21, 4, 13, 9, 1, 17, 19, 3, 7, 14, 15, 11, 10, 2, 6, 23, 22, 18, 16]
  v1Inv := [0, 9, 18, 12, 6, 3, 19, 13, 1, 8, 17, 16, 2, 7, 14, 15, 23, 10, 22, 11, 4, 5, 21, 20]
  e1 := [24, 28, 32, 44, 20, 45, 33, 29, 25, 37, 19, 39, 3, 34, 13, 31, 9, 26, 2, 47, 21, 42, 18, 36]
  owner := [(0, 0), (0, 22), (1, 18), (1, 12), (0, 23), (0, 11), (0, 1), (0, 21), (0, 8), (1, 16), (0, 7), (0, 9), (0, 4), (1, 14), (0, 5), (0, 3), (0, 17), (0, 13), (1, 22), (1, 10), (1, 4), (1, 20), (0, 19), (0, 15), (1, 0), (1, 8), (1, 17), (0, 10), (1, 1), (1, 7), (0, 6), (1, 15), (1, 2), (1, 6), (1, 13), (0, 2), (1, 23), (1, 9), (0, 12), (1, 11), (0, 18), (0, 16), (1, 21), (0, 14), (1, 3), (1, 5), (0, 20), (1, 19)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_1_1 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 1 1) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_1_1 : HasEdgeIdTwoDecomp (mkFGraph 3 3 1 1 seedValid_3_3_1_1) :=
  checkEdgeId2_sound _ seedCert_3_3_1_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_1_2 : QuarticCert where
  v0 := [0, 4, 6, 15, 13, 12, 14, 10, 8, 9, 11, 3, 2, 18, 16, 17, 19, 23, 22, 20, 21, 7, 5, 1]
  v0Inv := [0, 23, 12, 11, 1, 22, 2, 21, 8, 9, 7, 10, 5, 4, 6, 3, 14, 15, 13, 16, 19, 20, 18, 17]
  e0 := [0, 6, 35, 15, 12, 14, 30, 10, 8, 11, 27, 5, 38, 18, 16, 19, 43, 21, 22, 20, 45, 7, 1, 4]
  v1 := [0, 8, 12, 5, 23, 21, 17, 1, 9, 13, 4, 22, 18, 19, 3, 7, 14, 15, 11, 10, 2, 6, 20, 16]
  v1Inv := [0, 7, 20, 14, 10, 3, 21, 15, 1, 8, 19, 18, 2, 9, 16, 17, 23, 6, 12, 13, 22, 5, 11, 4]
  e1 := [24, 28, 32, 47, 23, 41, 37, 25, 29, 33, 46, 42, 17, 39, 3, 34, 13, 31, 9, 26, 2, 44, 40, 36]
  owner := [(0, 0), (0, 22), (1, 20), (1, 14), (0, 23), (0, 11), (0, 1), (0, 21), (0, 8), (1, 18), (0, 7), (0, 9), (0, 4), (1, 16), (0, 5), (0, 3), (0, 14), (1, 12), (0, 13), (0, 15), (0, 19), (0, 17), (0, 18), (1, 4), (1, 0), (1, 7), (1, 19), (0, 10), (1, 1), (1, 8), (0, 6), (1, 17), (1, 2), (1, 9), (1, 15), (0, 2), (1, 23), (1, 6), (0, 12), (1, 13), (1, 22), (1, 5), (1, 11), (0, 16), (1, 21), (0, 20), (1, 10), (1, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_1_2 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 1 2) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_1_2 : HasEdgeIdTwoDecomp (mkFGraph 3 3 1 2 seedValid_3_3_1_2) :=
  checkEdgeId2_sound _ seedCert_3_3_1_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_1_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 15, 11, 3, 19, 18, 16, 17, 21, 23, 22, 20, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 5, 6, 4, 11, 8, 7, 9, 10, 15, 16, 14, 13, 20, 17, 19, 18]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 14, 13, 31, 27, 39, 17, 18, 16, 41, 23, 21, 22, 44, 7, 1, 4]
  v1 := [0, 8, 12, 5, 22, 18, 2, 3, 7, 14, 10, 11, 9, 1, 17, 19, 23, 4, 13, 15, 6, 21, 20, 16]
  v1Inv := [0, 13, 6, 7, 17, 3, 20, 8, 1, 12, 10, 11, 2, 18, 9, 19, 23, 14, 5, 15, 22, 21, 4, 16]
  e1 := [24, 28, 32, 46, 42, 38, 5, 3, 34, 30, 9, 11, 25, 37, 19, 43, 47, 33, 15, 35, 45, 20, 40, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 7), (0, 23), (1, 6), (0, 1), (0, 21), (0, 5), (1, 10), (0, 4), (1, 11), (0, 7), (0, 9), (0, 8), (1, 18), (0, 15), (0, 13), (0, 14), (1, 14), (1, 21), (0, 18), (0, 19), (0, 17), (1, 0), (1, 12), (0, 3), (0, 11), (1, 1), (0, 6), (1, 9), (0, 10), (1, 2), (1, 17), (1, 8), (1, 19), (1, 23), (1, 13), (1, 5), (0, 12), (1, 22), (0, 16), (1, 4), (1, 15), (0, 20), (1, 20), (1, 3), (1, 16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_1_3 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 1 3) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_1_3 : HasEdgeIdTwoDecomp (mkFGraph 3 3 1 3 seedValid_3_3_1_3) :=
  checkEdgeId2_sound _ seedCert_3_3_1_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_2_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 15, 11, 3, 19, 17, 16, 18, 22, 20, 21, 23, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 5, 6, 4, 11, 8, 7, 9, 10, 15, 14, 16, 13, 18, 19, 17, 20]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 14, 13, 31, 27, 39, 19, 16, 18, 42, 22, 20, 23, 47, 7, 1, 4]
  v1 := [0, 8, 12, 6, 22, 23, 19, 18, 2, 3, 7, 13, 15, 5, 21, 17, 1, 9, 11, 10, 14, 4, 20, 16]
  v1Inv := [0, 16, 8, 9, 21, 13, 3, 10, 1, 17, 19, 18, 2, 11, 20, 12, 23, 15, 7, 6, 22, 14, 4, 5]
  e1 := [24, 28, 32, 46, 21, 43, 17, 38, 5, 3, 33, 15, 35, 45, 41, 37, 25, 11, 9, 30, 34, 44, 40, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 9), (0, 23), (1, 8), (0, 1), (0, 21), (0, 5), (1, 18), (0, 4), (1, 17), (0, 7), (0, 9), (0, 8), (1, 11), (0, 14), (1, 6), (0, 15), (0, 13), (0, 18), (1, 4), (0, 17), (0, 19), (1, 0), (1, 16), (0, 3), (0, 11), (1, 1), (0, 6), (1, 19), (0, 10), (1, 2), (1, 10), (1, 20), (1, 12), (1, 23), (1, 15), (1, 7), (0, 12), (1, 22), (1, 14), (0, 16), (1, 5), (1, 21), (1, 13), (1, 3), (0, 20)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_2_0 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 2 0) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_2_0 : HasEdgeIdTwoDecomp (mkFGraph 3 3 2 0 seedValid_3_3_2_0) :=
  checkEdgeId2_sound _ seedCert_3_3_2_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_2_1 : QuarticCert where
  v0 := [0, 4, 6, 12, 13, 15, 14, 10, 8, 9, 11, 3, 2, 18, 16, 17, 19, 23, 21, 20, 22, 7, 5, 1]
  v0Inv := [0, 23, 12, 11, 1, 22, 2, 21, 8, 9, 7, 10, 3, 4, 6, 5, 14, 15, 13, 16, 19, 18, 20, 17]
  e0 := [0, 6, 32, 12, 15, 13, 30, 10, 8, 11, 27, 5, 38, 18, 16, 19, 43, 23, 20, 22, 46, 7, 1, 4]
  v1 := [0, 8, 12, 14, 4, 21, 17, 1, 9, 13, 7, 3, 19, 18, 22, 23, 6, 2, 10, 11, 15, 5, 20, 16]
  v1Inv := [0, 7, 17, 11, 4, 21, 16, 10, 1, 8, 18, 19, 2, 9, 3, 20, 23, 6, 13, 12, 22, 5, 14, 15]
  e1 := [24, 28, 14, 34, 45, 41, 37, 25, 29, 33, 3, 39, 17, 42, 21, 47, 2, 26, 9, 31, 35, 44, 40, 36]
  owner := [(0, 0), (0, 22), (1, 16), (1, 10), (0, 23), (0, 11), (0, 1), (0, 21), (0, 8), (1, 18), (0, 7), (0, 9), (0, 3), (0, 5), (1, 2), (0, 4), (0, 14), (1, 12), (0, 13), (0, 15), (0, 18), (1, 14), (0, 19), (0, 17), (1, 0), (1, 7), (1, 17), (0, 10), (1, 1), (1, 8), (0, 6), (1, 19), (0, 2), (1, 9), (1, 3), (1, 20), (1, 23), (1, 6), (0, 12), (1, 11), (1, 22), (1, 5), (1, 13), (0, 16), (1, 21), (1, 4), (0, 20), (1, 15)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_2_1 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 2 1) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_2_1 : HasEdgeIdTwoDecomp (mkFGraph 3 3 2 1 seedValid_3_3_2_1) :=
  checkEdgeId2_sound _ seedCert_3_3_2_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_2_2 : QuarticCert where
  v0 := [0, 4, 6, 12, 13, 15, 14, 10, 8, 9, 11, 3, 2, 18, 16, 17, 19, 23, 22, 20, 21, 7, 5, 1]
  v0Inv := [0, 23, 12, 11, 1, 22, 2, 21, 8, 9, 7, 10, 3, 4, 6, 5, 14, 15, 13, 16, 19, 20, 18, 17]
  e0 := [0, 6, 32, 12, 15, 13, 30, 10, 8, 11, 27, 5, 38, 18, 16, 19, 43, 21, 22, 20, 45, 7, 1, 4]
  v1 := [0, 8, 12, 14, 4, 22, 18, 19, 3, 7, 13, 9, 1, 17, 21, 23, 5, 15, 11, 10, 2, 6, 20, 16]
  v1Inv := [0, 12, 20, 8, 4, 16, 21, 9, 1, 11, 19, 18, 2, 10, 3, 17, 23, 13, 6, 7, 22, 14, 5, 15]
  e1 := [24, 28, 14, 34, 46, 42, 17, 39, 3, 33, 29, 25, 37, 41, 23, 47, 35, 31, 9, 26, 2, 44, 40, 36]
  owner := [(0, 0), (0, 22), (1, 20), (1, 8), (0, 23), (0, 11), (0, 1), (0, 21), (0, 8), (1, 18), (0, 7), (0, 9), (0, 3), (0, 5), (1, 2), (0, 4), (0, 14), (1, 6), (0, 13), (0, 15), (0, 19), (0, 17), (0, 18), (1, 14), (1, 0), (1, 11), (1, 19), (0, 10), (1, 1), (1, 10), (0, 6), (1, 17), (0, 2), (1, 9), (1, 3), (1, 16), (1, 23), (1, 12), (0, 12), (1, 7), (1, 22), (1, 13), (1, 5), (0, 16), (1, 21), (0, 20), (1, 4), (1, 15)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_2_2 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 2 2) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_2_2 : HasEdgeIdTwoDecomp (mkFGraph 3 3 2 2 seedValid_3_3_2_2) :=
  checkEdgeId2_sound _ seedCert_3_3_2_2 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_2_3 : QuarticCert where
  v0 := [0, 4, 6, 2, 10, 8, 9, 13, 12, 14, 15, 11, 3, 19, 17, 16, 18, 22, 23, 21, 20, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 5, 6, 4, 11, 8, 7, 9, 10, 15, 14, 16, 13, 20, 19, 17, 18]
  e0 := [0, 6, 2, 26, 10, 8, 29, 12, 14, 13, 31, 27, 39, 19, 16, 18, 42, 21, 23, 20, 44, 7, 1, 4]
  v1 := [0, 8, 12, 6, 21, 17, 1, 9, 11, 10, 14, 4, 23, 19, 18, 2, 3, 7, 13, 15, 5, 22, 20, 16]
  v1Inv := [0, 6, 15, 16, 11, 20, 3, 17, 1, 7, 9, 8, 2, 18, 10, 19, 23, 5, 14, 13, 22, 4, 21, 12]
  e1 := [24, 28, 32, 45, 41, 37, 25, 11, 9, 30, 34, 47, 43, 17, 38, 5, 3, 33, 15, 35, 46, 22, 40, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 16), (0, 23), (1, 15), (0, 1), (0, 21), (0, 5), (1, 8), (0, 4), (1, 7), (0, 7), (0, 9), (0, 8), (1, 18), (0, 14), (1, 13), (0, 15), (0, 13), (0, 19), (0, 17), (1, 21), (0, 18), (1, 0), (1, 6), (0, 3), (0, 11), (1, 1), (0, 6), (1, 9), (0, 10), (1, 2), (1, 17), (1, 10), (1, 19), (1, 23), (1, 5), (1, 14), (0, 12), (1, 22), (1, 4), (0, 16), (1, 12), (0, 20), (1, 3), (1, 20), (1, 11)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_2_3 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 2 3) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_2_3 : HasEdgeIdTwoDecomp (mkFGraph 3 3 2 3 seedValid_3_3_2_3) :=
  checkEdgeId2_sound _ seedCert_3_3_2_3 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_3_0 : QuarticCert where
  v0 := [0, 4, 6, 2, 18, 22, 23, 21, 20, 16, 17, 19, 3, 11, 9, 8, 10, 14, 15, 13, 12, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 15, 14, 16, 13, 20, 19, 17, 18, 9, 10, 4, 11, 8, 7, 5, 6]
  e0 := [0, 6, 2, 38, 42, 21, 23, 20, 40, 16, 19, 39, 27, 11, 8, 10, 30, 13, 15, 12, 32, 7, 1, 4]
  v1 := [0, 8, 12, 14, 5, 21, 17, 1, 9, 13, 6, 22, 20, 4, 15, 11, 10, 2, 3, 7, 23, 19, 18, 16]
  v1Inv := [0, 7, 17, 18, 13, 4, 10, 19, 1, 8, 16, 15, 2, 9, 3, 14, 23, 6, 22, 21, 12, 5, 11, 20]
  e1 := [24, 28, 14, 34, 45, 41, 37, 25, 29, 33, 46, 22, 44, 35, 31, 9, 26, 5, 3, 47, 43, 17, 18, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 18), (0, 23), (1, 17), (0, 1), (0, 21), (0, 14), (1, 15), (0, 15), (0, 13), (0, 19), (0, 17), (1, 2), (0, 18), (0, 9), (1, 21), (1, 22), (0, 10), (0, 7), (0, 5), (1, 11), (0, 6), (1, 0), (1, 7), (1, 16), (0, 12), (1, 1), (1, 8), (0, 16), (1, 14), (0, 20), (1, 9), (1, 3), (1, 13), (1, 23), (1, 6), (0, 3), (0, 11), (0, 8), (1, 5), (0, 4), (1, 20), (1, 12), (1, 4), (1, 10), (1, 19)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_3_0 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 3 0) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_3_0 : HasEdgeIdTwoDecomp (mkFGraph 3 3 3 0 seedValid_3_3_3_0) :=
  checkEdgeId2_sound _ seedCert_3_3_3_0 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_3_1 : QuarticCert where
  v0 := [0, 4, 6, 2, 18, 22, 23, 21, 20, 16, 17, 19, 3, 11, 9, 8, 10, 14, 15, 13, 12, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 15, 14, 16, 13, 20, 19, 17, 18, 9, 10, 4, 11, 8, 7, 5, 6]
  e0 := [0, 6, 2, 38, 42, 21, 23, 20, 40, 16, 19, 39, 27, 11, 8, 10, 30, 13, 15, 12, 32, 7, 1, 4]
  v1 := [0, 8, 12, 14, 5, 20, 22, 7, 3, 2, 10, 11, 15, 4, 21, 17, 1, 9, 13, 6, 23, 19, 18, 16]
  v1Inv := [0, 16, 9, 8, 13, 4, 19, 7, 1, 17, 10, 11, 2, 18, 3, 12, 23, 15, 22, 21, 5, 14, 6, 20]
  e1 := [24, 28, 14, 34, 44, 22, 46, 3, 5, 26, 9, 31, 35, 45, 41, 37, 25, 29, 33, 47, 43, 17, 18, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 7), (0, 23), (1, 8), (0, 1), (0, 21), (0, 14), (1, 10), (0, 15), (0, 13), (0, 19), (0, 17), (1, 2), (0, 18), (0, 9), (1, 21), (1, 22), (0, 10), (0, 7), (0, 5), (1, 5), (0, 6), (1, 0), (1, 16), (1, 9), (0, 12), (1, 1), (1, 17), (0, 16), (1, 11), (0, 20), (1, 18), (1, 3), (1, 12), (1, 23), (1, 15), (0, 3), (0, 11), (0, 8), (1, 14), (0, 4), (1, 20), (1, 4), (1, 13), (1, 6), (1, 19)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_3_1 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 3 1) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_3_1 : HasEdgeIdTwoDecomp (mkFGraph 3 3 3 1 seedValid_3_3_3_1) :=
  checkEdgeId2_sound _ seedCert_3_3_3_1 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def seedCert_3_3_3_2 : QuarticCert where
  v0 := [0, 4, 6, 2, 18, 16, 17, 21, 20, 22, 23, 19, 3, 11, 9, 8, 10, 14, 15, 13, 12, 7, 5, 1]
  v0Inv := [0, 23, 3, 12, 1, 22, 2, 21, 15, 14, 16, 13, 20, 19, 17, 18, 5, 6, 4, 11, 8, 7, 9, 10]
  e0 := [0, 6, 2, 38, 18, 16, 41, 20, 22, 21, 43, 39, 27, 11, 8, 10, 30, 13, 15, 12, 32, 7, 1, 4]
  v1 := [0, 8, 12, 14, 5, 23, 21, 7, 3, 2, 10, 11, 15, 4, 22, 18, 19, 17, 1, 9, 13, 6, 20, 16]
  v1Inv := [0, 18, 9, 8, 13, 4, 21, 7, 1, 19, 10, 11, 2, 20, 3, 12, 23, 17, 15, 16, 22, 6, 14, 5]
  e1 := [24, 28, 14, 34, 47, 23, 45, 3, 5, 26, 9, 31, 35, 46, 42, 17, 19, 37, 25, 29, 33, 44, 40, 36]
  owner := [(0, 0), (0, 22), (0, 2), (1, 7), (0, 23), (1, 8), (0, 1), (0, 21), (0, 14), (1, 10), (0, 15), (0, 13), (0, 19), (0, 17), (1, 2), (0, 18), (0, 5), (1, 15), (0, 4), (1, 16), (0, 7), (0, 9), (0, 8), (1, 5), (1, 0), (1, 18), (1, 9), (0, 12), (1, 1), (1, 19), (0, 16), (1, 11), (0, 20), (1, 20), (1, 3), (1, 12), (1, 23), (1, 17), (0, 3), (0, 11), (1, 22), (0, 6), (1, 14), (0, 10), (1, 21), (1, 6), (1, 13), (1, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedValid_3_3_3_2 : allLt (2 * (4 * (3 + 3))) (fun e =>
    let pr := getPair (fGraphEdgeList 3 3 3 2) e
    decide (pr.1 < 4 * (3 + 3)) && decide (pr.2 < 4 * (3 + 3)) && decide (pr.1 ≠ pr.2)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem seedDecomp_3_3_3_2 : HasEdgeIdTwoDecomp (mkFGraph 3 3 3 2 seedValid_3_3_3_2) :=
  checkEdgeId2_sound _ seedCert_3_3_3_2 (by decide)

end AlspachSixReg
