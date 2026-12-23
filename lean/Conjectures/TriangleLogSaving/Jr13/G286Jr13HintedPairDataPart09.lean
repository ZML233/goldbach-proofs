import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart08

namespace JR13
open Finset

theorem hintedPairChecksrllrll (x : ℕ) (hl : 78 ≤ x) (hh : x < 80) :
    checkHintedPairs x = true := by
  by_cases cut : x < 79
  ·
    have hh := hintedPairChecksrllrlll (⟨x - 78, by omega⟩ : Fin 1)
    rwa [show 78 + (x - 78) = x by omega] at hh
  ·
    have hh := hintedPairChecksrllrllr (⟨x - 79, by omega⟩ : Fin 1)
    rwa [show 79 + (x - 79) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllrlrl : ∀ x : Fin 1, checkHintedPairs (80 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllrlrr : ∀ x : Fin 1, checkHintedPairs (81 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrllrlr (x : ℕ) (hl : 80 ≤ x) (hh : x < 82) :
    checkHintedPairs x = true := by
  by_cases cut : x < 81
  ·
    have hh := hintedPairChecksrllrlrl (⟨x - 80, by omega⟩ : Fin 1)
    rwa [show 80 + (x - 80) = x by omega] at hh
  ·
    have hh := hintedPairChecksrllrlrr (⟨x - 81, by omega⟩ : Fin 1)
    rwa [show 81 + (x - 81) = x by omega] at hh

theorem hintedPairChecksrllrl (x : ℕ) (hl : 78 ≤ x) (hh : x < 82) :
    checkHintedPairs x = true := by
  by_cases cut : x < 80
  ·
    exact hintedPairChecksrllrll x hl cut
  ·
    exact hintedPairChecksrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllrrll : ∀ x : Fin 1, checkHintedPairs (82 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllrrlr : ∀ x : Fin 1, checkHintedPairs (83 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrllrrl (x : ℕ) (hl : 82 ≤ x) (hh : x < 84) :
    checkHintedPairs x = true := by
  by_cases cut : x < 83
  ·
    have hh := hintedPairChecksrllrrll (⟨x - 82, by omega⟩ : Fin 1)
    rwa [show 82 + (x - 82) = x by omega] at hh
  ·
    have hh := hintedPairChecksrllrrlr (⟨x - 83, by omega⟩ : Fin 1)
    rwa [show 83 + (x - 83) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllrrrl : ∀ x : Fin 1, checkHintedPairs (84 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllrrrrl : ∀ x : Fin 1, checkHintedPairs (85 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllrrrrr : ∀ x : Fin 1, checkHintedPairs (86 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrllrrrr (x : ℕ) (hl : 85 ≤ x) (hh : x < 87) :
    checkHintedPairs x = true := by
  by_cases cut : x < 86
  ·
    have hh := hintedPairChecksrllrrrrl (⟨x - 85, by omega⟩ : Fin 1)
    rwa [show 85 + (x - 85) = x by omega] at hh
  ·
    have hh := hintedPairChecksrllrrrrr (⟨x - 86, by omega⟩ : Fin 1)
    rwa [show 86 + (x - 86) = x by omega] at hh

theorem hintedPairChecksrllrrr (x : ℕ) (hl : 84 ≤ x) (hh : x < 87) :
    checkHintedPairs x = true := by
  by_cases cut : x < 85
  ·
    have hh := hintedPairChecksrllrrrl (⟨x - 84, by omega⟩ : Fin 1)
    rwa [show 84 + (x - 84) = x by omega] at hh
  ·
    exact hintedPairChecksrllrrrr x (by omega) hh

theorem hintedPairChecksrllrr (x : ℕ) (hl : 82 ≤ x) (hh : x < 87) :
    checkHintedPairs x = true := by
  by_cases cut : x < 84
  ·
    exact hintedPairChecksrllrrl x hl cut
  ·
    exact hintedPairChecksrllrrr x (by omega) hh

theorem hintedPairChecksrllr (x : ℕ) (hl : 78 ≤ x) (hh : x < 87) :
    checkHintedPairs x = true := by
  by_cases cut : x < 82
  ·
    exact hintedPairChecksrllrl x hl cut
  ·
    exact hintedPairChecksrllrr x (by omega) hh

theorem hintedPairChecksrll (x : ℕ) (hl : 70 ≤ x) (hh : x < 87) :
    checkHintedPairs x = true := by
  by_cases cut : x < 78
  ·
    exact hintedPairChecksrlll x hl cut
  ·
    exact hintedPairChecksrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrllll : ∀ x : Fin 1, checkHintedPairs (87 + x.val) = true := by
  decide +kernel

end JR13
