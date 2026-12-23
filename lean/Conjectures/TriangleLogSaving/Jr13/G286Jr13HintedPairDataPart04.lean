import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart03

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlllll : ∀ x : Fin 1, checkHintedPairs (35 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrllllr : ∀ x : Fin 1, checkHintedPairs (36 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrllll (x : ℕ) (hl : 35 ≤ x) (hh : x < 37) :
    checkHintedPairs x = true := by
  by_cases cut : x < 36
  ·
    have hh := hintedPairCheckslrlllll (⟨x - 35, by omega⟩ : Fin 1)
    rwa [show 35 + (x - 35) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrllllr (⟨x - 36, by omega⟩ : Fin 1)
    rwa [show 36 + (x - 36) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlllrl : ∀ x : Fin 1, checkHintedPairs (37 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlllrr : ∀ x : Fin 1, checkHintedPairs (38 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrlllr (x : ℕ) (hl : 37 ≤ x) (hh : x < 39) :
    checkHintedPairs x = true := by
  by_cases cut : x < 38
  ·
    have hh := hintedPairCheckslrlllrl (⟨x - 37, by omega⟩ : Fin 1)
    rwa [show 37 + (x - 37) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrlllrr (⟨x - 38, by omega⟩ : Fin 1)
    rwa [show 38 + (x - 38) = x by omega] at hh

theorem hintedPairCheckslrlll (x : ℕ) (hl : 35 ≤ x) (hh : x < 39) :
    checkHintedPairs x = true := by
  by_cases cut : x < 37
  ·
    exact hintedPairCheckslrllll x hl cut
  ·
    exact hintedPairCheckslrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrllrll : ∀ x : Fin 1, checkHintedPairs (39 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrllrlr : ∀ x : Fin 1, checkHintedPairs (40 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrllrl (x : ℕ) (hl : 39 ≤ x) (hh : x < 41) :
    checkHintedPairs x = true := by
  by_cases cut : x < 40
  ·
    have hh := hintedPairCheckslrllrll (⟨x - 39, by omega⟩ : Fin 1)
    rwa [show 39 + (x - 39) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrllrlr (⟨x - 40, by omega⟩ : Fin 1)
    rwa [show 40 + (x - 40) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrllrrl : ∀ x : Fin 1, checkHintedPairs (41 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrllrrr : ∀ x : Fin 1, checkHintedPairs (42 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrllrr (x : ℕ) (hl : 41 ≤ x) (hh : x < 43) :
    checkHintedPairs x = true := by
  by_cases cut : x < 42
  ·
    have hh := hintedPairCheckslrllrrl (⟨x - 41, by omega⟩ : Fin 1)
    rwa [show 41 + (x - 41) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrllrrr (⟨x - 42, by omega⟩ : Fin 1)
    rwa [show 42 + (x - 42) = x by omega] at hh

theorem hintedPairCheckslrllr (x : ℕ) (hl : 39 ≤ x) (hh : x < 43) :
    checkHintedPairs x = true := by
  by_cases cut : x < 41
  ·
    exact hintedPairCheckslrllrl x hl cut
  ·
    exact hintedPairCheckslrllrr x (by omega) hh

theorem hintedPairCheckslrll (x : ℕ) (hl : 35 ≤ x) (hh : x < 43) :
    checkHintedPairs x = true := by
  by_cases cut : x < 39
  ·
    exact hintedPairCheckslrlll x hl cut
  ·
    exact hintedPairCheckslrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlrlll : ∀ x : Fin 1, checkHintedPairs (43 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlrllr : ∀ x : Fin 1, checkHintedPairs (44 + x.val) = true := by
  decide +kernel

end JR13
