import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart07

namespace JR13
open Finset

theorem hintedPairChecksl (x : ℕ) (hl : 0 ≤ x) (hh : x < 70) :
    checkHintedPairs x = true := by
  by_cases cut : x < 35
  ·
    exact hintedPairChecksll x hl cut
  ·
    exact hintedPairCheckslr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllllll : ∀ x : Fin 1, checkHintedPairs (70 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlllllr : ∀ x : Fin 1, checkHintedPairs (71 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlllll (x : ℕ) (hl : 70 ≤ x) (hh : x < 72) :
    checkHintedPairs x = true := by
  by_cases cut : x < 71
  ·
    have hh := hintedPairChecksrllllll (⟨x - 70, by omega⟩ : Fin 1)
    rwa [show 70 + (x - 70) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlllllr (⟨x - 71, by omega⟩ : Fin 1)
    rwa [show 71 + (x - 71) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllllrl : ∀ x : Fin 1, checkHintedPairs (72 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllllrr : ∀ x : Fin 1, checkHintedPairs (73 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrllllr (x : ℕ) (hl : 72 ≤ x) (hh : x < 74) :
    checkHintedPairs x = true := by
  by_cases cut : x < 73
  ·
    have hh := hintedPairChecksrllllrl (⟨x - 72, by omega⟩ : Fin 1)
    rwa [show 72 + (x - 72) = x by omega] at hh
  ·
    have hh := hintedPairChecksrllllrr (⟨x - 73, by omega⟩ : Fin 1)
    rwa [show 73 + (x - 73) = x by omega] at hh

theorem hintedPairChecksrllll (x : ℕ) (hl : 70 ≤ x) (hh : x < 74) :
    checkHintedPairs x = true := by
  by_cases cut : x < 72
  ·
    exact hintedPairChecksrlllll x hl cut
  ·
    exact hintedPairChecksrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlllrll : ∀ x : Fin 1, checkHintedPairs (74 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlllrlr : ∀ x : Fin 1, checkHintedPairs (75 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlllrl (x : ℕ) (hl : 74 ≤ x) (hh : x < 76) :
    checkHintedPairs x = true := by
  by_cases cut : x < 75
  ·
    have hh := hintedPairChecksrlllrll (⟨x - 74, by omega⟩ : Fin 1)
    rwa [show 74 + (x - 74) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlllrlr (⟨x - 75, by omega⟩ : Fin 1)
    rwa [show 75 + (x - 75) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlllrrl : ∀ x : Fin 1, checkHintedPairs (76 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlllrrr : ∀ x : Fin 1, checkHintedPairs (77 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlllrr (x : ℕ) (hl : 76 ≤ x) (hh : x < 78) :
    checkHintedPairs x = true := by
  by_cases cut : x < 77
  ·
    have hh := hintedPairChecksrlllrrl (⟨x - 76, by omega⟩ : Fin 1)
    rwa [show 76 + (x - 76) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlllrrr (⟨x - 77, by omega⟩ : Fin 1)
    rwa [show 77 + (x - 77) = x by omega] at hh

theorem hintedPairChecksrlllr (x : ℕ) (hl : 74 ≤ x) (hh : x < 78) :
    checkHintedPairs x = true := by
  by_cases cut : x < 76
  ·
    exact hintedPairChecksrlllrl x hl cut
  ·
    exact hintedPairChecksrlllrr x (by omega) hh

theorem hintedPairChecksrlll (x : ℕ) (hl : 70 ≤ x) (hh : x < 78) :
    checkHintedPairs x = true := by
  by_cases cut : x < 74
  ·
    exact hintedPairChecksrllll x hl cut
  ·
    exact hintedPairChecksrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllrlll : ∀ x : Fin 1, checkHintedPairs (78 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrllrllr : ∀ x : Fin 1, checkHintedPairs (79 + x.val) = true := by
  decide +kernel

end JR13
