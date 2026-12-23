import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart11

namespace JR13
open Finset

theorem hintedPairChecksrl (x : ℕ) (hl : 70 ≤ x) (hh : x < 105) :
    checkHintedPairs x = true := by
  by_cases cut : x < 87
  ·
    exact hintedPairChecksrll x hl cut
  ·
    exact hintedPairChecksrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlllll : ∀ x : Fin 1, checkHintedPairs (105 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrllllr : ∀ x : Fin 1, checkHintedPairs (106 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrllll (x : ℕ) (hl : 105 ≤ x) (hh : x < 107) :
    checkHintedPairs x = true := by
  by_cases cut : x < 106
  ·
    have hh := hintedPairChecksrrlllll (⟨x - 105, by omega⟩ : Fin 1)
    rwa [show 105 + (x - 105) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrllllr (⟨x - 106, by omega⟩ : Fin 1)
    rwa [show 106 + (x - 106) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlllrl : ∀ x : Fin 1, checkHintedPairs (107 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlllrr : ∀ x : Fin 1, checkHintedPairs (108 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrlllr (x : ℕ) (hl : 107 ≤ x) (hh : x < 109) :
    checkHintedPairs x = true := by
  by_cases cut : x < 108
  ·
    have hh := hintedPairChecksrrlllrl (⟨x - 107, by omega⟩ : Fin 1)
    rwa [show 107 + (x - 107) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrlllrr (⟨x - 108, by omega⟩ : Fin 1)
    rwa [show 108 + (x - 108) = x by omega] at hh

theorem hintedPairChecksrrlll (x : ℕ) (hl : 105 ≤ x) (hh : x < 109) :
    checkHintedPairs x = true := by
  by_cases cut : x < 107
  ·
    exact hintedPairChecksrrllll x hl cut
  ·
    exact hintedPairChecksrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrllrll : ∀ x : Fin 1, checkHintedPairs (109 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrllrlr : ∀ x : Fin 1, checkHintedPairs (110 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrllrl (x : ℕ) (hl : 109 ≤ x) (hh : x < 111) :
    checkHintedPairs x = true := by
  by_cases cut : x < 110
  ·
    have hh := hintedPairChecksrrllrll (⟨x - 109, by omega⟩ : Fin 1)
    rwa [show 109 + (x - 109) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrllrlr (⟨x - 110, by omega⟩ : Fin 1)
    rwa [show 110 + (x - 110) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrllrrl : ∀ x : Fin 1, checkHintedPairs (111 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrllrrr : ∀ x : Fin 1, checkHintedPairs (112 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrllrr (x : ℕ) (hl : 111 ≤ x) (hh : x < 113) :
    checkHintedPairs x = true := by
  by_cases cut : x < 112
  ·
    have hh := hintedPairChecksrrllrrl (⟨x - 111, by omega⟩ : Fin 1)
    rwa [show 111 + (x - 111) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrllrrr (⟨x - 112, by omega⟩ : Fin 1)
    rwa [show 112 + (x - 112) = x by omega] at hh

theorem hintedPairChecksrrllr (x : ℕ) (hl : 109 ≤ x) (hh : x < 113) :
    checkHintedPairs x = true := by
  by_cases cut : x < 111
  ·
    exact hintedPairChecksrrllrl x hl cut
  ·
    exact hintedPairChecksrrllrr x (by omega) hh

theorem hintedPairChecksrrll (x : ℕ) (hl : 105 ≤ x) (hh : x < 113) :
    checkHintedPairs x = true := by
  by_cases cut : x < 109
  ·
    exact hintedPairChecksrrlll x hl cut
  ·
    exact hintedPairChecksrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlrlll : ∀ x : Fin 1, checkHintedPairs (113 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlrllr : ∀ x : Fin 1, checkHintedPairs (114 + x.val) = true := by
  decide +kernel

end JR13
