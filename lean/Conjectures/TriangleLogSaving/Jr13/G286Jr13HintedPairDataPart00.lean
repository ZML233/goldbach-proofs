import Conjectures.TriangleLogSaving.Jr13.G286Jr13PairWindowDataPart00

namespace JR13
open Finset

open Finset

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllllll : ∀ x : Fin 1, checkHintedPairs (0 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllllllr : ∀ x : Fin 1, checkHintedPairs (1 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksllllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 2) :
    checkHintedPairs x = true := by
  by_cases cut : x < 1
  ·
    have hh := hintedPairCheckslllllll (⟨x - 0, by omega⟩ : Fin 1)
    rwa [show 0 + (x - 0) = x by omega] at hh
  ·
    have hh := hintedPairChecksllllllr (⟨x - 1, by omega⟩ : Fin 1)
    rwa [show 1 + (x - 1) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllllrl : ∀ x : Fin 1, checkHintedPairs (2 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllllrr : ∀ x : Fin 1, checkHintedPairs (3 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslllllr (x : ℕ) (hl : 2 ≤ x) (hh : x < 4) :
    checkHintedPairs x = true := by
  by_cases cut : x < 3
  ·
    have hh := hintedPairCheckslllllrl (⟨x - 2, by omega⟩ : Fin 1)
    rwa [show 2 + (x - 2) = x by omega] at hh
  ·
    have hh := hintedPairCheckslllllrr (⟨x - 3, by omega⟩ : Fin 1)
    rwa [show 3 + (x - 3) = x by omega] at hh

theorem hintedPairCheckslllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 4) :
    checkHintedPairs x = true := by
  by_cases cut : x < 2
  ·
    exact hintedPairChecksllllll x hl cut
  ·
    exact hintedPairCheckslllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllllrll : ∀ x : Fin 1, checkHintedPairs (4 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllllrlr : ∀ x : Fin 1, checkHintedPairs (5 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksllllrl (x : ℕ) (hl : 4 ≤ x) (hh : x < 6) :
    checkHintedPairs x = true := by
  by_cases cut : x < 5
  ·
    have hh := hintedPairChecksllllrll (⟨x - 4, by omega⟩ : Fin 1)
    rwa [show 4 + (x - 4) = x by omega] at hh
  ·
    have hh := hintedPairChecksllllrlr (⟨x - 5, by omega⟩ : Fin 1)
    rwa [show 5 + (x - 5) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllllrrl : ∀ x : Fin 1, checkHintedPairs (6 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllllrrr : ∀ x : Fin 1, checkHintedPairs (7 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksllllrr (x : ℕ) (hl : 6 ≤ x) (hh : x < 8) :
    checkHintedPairs x = true := by
  by_cases cut : x < 7
  ·
    have hh := hintedPairChecksllllrrl (⟨x - 6, by omega⟩ : Fin 1)
    rwa [show 6 + (x - 6) = x by omega] at hh
  ·
    have hh := hintedPairChecksllllrrr (⟨x - 7, by omega⟩ : Fin 1)
    rwa [show 7 + (x - 7) = x by omega] at hh

theorem hintedPairChecksllllr (x : ℕ) (hl : 4 ≤ x) (hh : x < 8) :
    checkHintedPairs x = true := by
  by_cases cut : x < 6
  ·
    exact hintedPairChecksllllrl x hl cut
  ·
    exact hintedPairChecksllllrr x (by omega) hh

theorem hintedPairChecksllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 8) :
    checkHintedPairs x = true := by
  by_cases cut : x < 4
  ·
    exact hintedPairCheckslllll x hl cut
  ·
    exact hintedPairChecksllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllrlll : ∀ x : Fin 1, checkHintedPairs (8 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllrllr : ∀ x : Fin 1, checkHintedPairs (9 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslllrll (x : ℕ) (hl : 8 ≤ x) (hh : x < 10) :
    checkHintedPairs x = true := by
  by_cases cut : x < 9
  ·
    have hh := hintedPairCheckslllrlll (⟨x - 8, by omega⟩ : Fin 1)
    rwa [show 8 + (x - 8) = x by omega] at hh
  ·
    have hh := hintedPairCheckslllrllr (⟨x - 9, by omega⟩ : Fin 1)
    rwa [show 9 + (x - 9) = x by omega] at hh

end JR13
