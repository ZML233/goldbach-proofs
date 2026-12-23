import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart00

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllrlrl : ∀ x : Fin 1, checkHintedPairs (10 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllrlrr : ∀ x : Fin 1, checkHintedPairs (11 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslllrlr (x : ℕ) (hl : 10 ≤ x) (hh : x < 12) :
    checkHintedPairs x = true := by
  by_cases cut : x < 11
  ·
    have hh := hintedPairCheckslllrlrl (⟨x - 10, by omega⟩ : Fin 1)
    rwa [show 10 + (x - 10) = x by omega] at hh
  ·
    have hh := hintedPairCheckslllrlrr (⟨x - 11, by omega⟩ : Fin 1)
    rwa [show 11 + (x - 11) = x by omega] at hh

theorem hintedPairCheckslllrl (x : ℕ) (hl : 8 ≤ x) (hh : x < 12) :
    checkHintedPairs x = true := by
  by_cases cut : x < 10
  ·
    exact hintedPairCheckslllrll x hl cut
  ·
    exact hintedPairCheckslllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllrrll : ∀ x : Fin 1, checkHintedPairs (12 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllrrlr : ∀ x : Fin 1, checkHintedPairs (13 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslllrrl (x : ℕ) (hl : 12 ≤ x) (hh : x < 14) :
    checkHintedPairs x = true := by
  by_cases cut : x < 13
  ·
    have hh := hintedPairCheckslllrrll (⟨x - 12, by omega⟩ : Fin 1)
    rwa [show 12 + (x - 12) = x by omega] at hh
  ·
    have hh := hintedPairCheckslllrrlr (⟨x - 13, by omega⟩ : Fin 1)
    rwa [show 13 + (x - 13) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllrrrl : ∀ x : Fin 1, checkHintedPairs (14 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllrrrrl : ∀ x : Fin 1, checkHintedPairs (15 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslllrrrrr : ∀ x : Fin 1, checkHintedPairs (16 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslllrrrr (x : ℕ) (hl : 15 ≤ x) (hh : x < 17) :
    checkHintedPairs x = true := by
  by_cases cut : x < 16
  ·
    have hh := hintedPairCheckslllrrrrl (⟨x - 15, by omega⟩ : Fin 1)
    rwa [show 15 + (x - 15) = x by omega] at hh
  ·
    have hh := hintedPairCheckslllrrrrr (⟨x - 16, by omega⟩ : Fin 1)
    rwa [show 16 + (x - 16) = x by omega] at hh

theorem hintedPairCheckslllrrr (x : ℕ) (hl : 14 ≤ x) (hh : x < 17) :
    checkHintedPairs x = true := by
  by_cases cut : x < 15
  ·
    have hh := hintedPairCheckslllrrrl (⟨x - 14, by omega⟩ : Fin 1)
    rwa [show 14 + (x - 14) = x by omega] at hh
  ·
    exact hintedPairCheckslllrrrr x (by omega) hh

theorem hintedPairCheckslllrr (x : ℕ) (hl : 12 ≤ x) (hh : x < 17) :
    checkHintedPairs x = true := by
  by_cases cut : x < 14
  ·
    exact hintedPairCheckslllrrl x hl cut
  ·
    exact hintedPairCheckslllrrr x (by omega) hh

theorem hintedPairCheckslllr (x : ℕ) (hl : 8 ≤ x) (hh : x < 17) :
    checkHintedPairs x = true := by
  by_cases cut : x < 12
  ·
    exact hintedPairCheckslllrl x hl cut
  ·
    exact hintedPairCheckslllrr x (by omega) hh

theorem hintedPairCheckslll (x : ℕ) (hl : 0 ≤ x) (hh : x < 17) :
    checkHintedPairs x = true := by
  by_cases cut : x < 8
  ·
    exact hintedPairChecksllll x hl cut
  ·
    exact hintedPairCheckslllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrllll : ∀ x : Fin 1, checkHintedPairs (17 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrlllr : ∀ x : Fin 1, checkHintedPairs (18 + x.val) = true := by
  decide +kernel

end JR13
