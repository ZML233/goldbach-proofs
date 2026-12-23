import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart09

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrlllr : ∀ x : Fin 1, checkHintedPairs (88 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlrlll (x : ℕ) (hl : 87 ≤ x) (hh : x < 89) :
    checkHintedPairs x = true := by
  by_cases cut : x < 88
  ·
    have hh := hintedPairChecksrlrllll (⟨x - 87, by omega⟩ : Fin 1)
    rwa [show 87 + (x - 87) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlrlllr (⟨x - 88, by omega⟩ : Fin 1)
    rwa [show 88 + (x - 88) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrllrl : ∀ x : Fin 1, checkHintedPairs (89 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrllrr : ∀ x : Fin 1, checkHintedPairs (90 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlrllr (x : ℕ) (hl : 89 ≤ x) (hh : x < 91) :
    checkHintedPairs x = true := by
  by_cases cut : x < 90
  ·
    have hh := hintedPairChecksrlrllrl (⟨x - 89, by omega⟩ : Fin 1)
    rwa [show 89 + (x - 89) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlrllrr (⟨x - 90, by omega⟩ : Fin 1)
    rwa [show 90 + (x - 90) = x by omega] at hh

theorem hintedPairChecksrlrll (x : ℕ) (hl : 87 ≤ x) (hh : x < 91) :
    checkHintedPairs x = true := by
  by_cases cut : x < 89
  ·
    exact hintedPairChecksrlrlll x hl cut
  ·
    exact hintedPairChecksrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrlrll : ∀ x : Fin 1, checkHintedPairs (91 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrlrlr : ∀ x : Fin 1, checkHintedPairs (92 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlrlrl (x : ℕ) (hl : 91 ≤ x) (hh : x < 93) :
    checkHintedPairs x = true := by
  by_cases cut : x < 92
  ·
    have hh := hintedPairChecksrlrlrll (⟨x - 91, by omega⟩ : Fin 1)
    rwa [show 91 + (x - 91) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlrlrlr (⟨x - 92, by omega⟩ : Fin 1)
    rwa [show 92 + (x - 92) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrlrrl : ∀ x : Fin 1, checkHintedPairs (93 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrlrrrl : ∀ x : Fin 1, checkHintedPairs (94 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrlrrrr : ∀ x : Fin 1, checkHintedPairs (95 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlrlrrr (x : ℕ) (hl : 94 ≤ x) (hh : x < 96) :
    checkHintedPairs x = true := by
  by_cases cut : x < 95
  ·
    have hh := hintedPairChecksrlrlrrrl (⟨x - 94, by omega⟩ : Fin 1)
    rwa [show 94 + (x - 94) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlrlrrrr (⟨x - 95, by omega⟩ : Fin 1)
    rwa [show 95 + (x - 95) = x by omega] at hh

theorem hintedPairChecksrlrlrr (x : ℕ) (hl : 93 ≤ x) (hh : x < 96) :
    checkHintedPairs x = true := by
  by_cases cut : x < 94
  ·
    have hh := hintedPairChecksrlrlrrl (⟨x - 93, by omega⟩ : Fin 1)
    rwa [show 93 + (x - 93) = x by omega] at hh
  ·
    exact hintedPairChecksrlrlrrr x (by omega) hh

theorem hintedPairChecksrlrlr (x : ℕ) (hl : 91 ≤ x) (hh : x < 96) :
    checkHintedPairs x = true := by
  by_cases cut : x < 93
  ·
    exact hintedPairChecksrlrlrl x hl cut
  ·
    exact hintedPairChecksrlrlrr x (by omega) hh

theorem hintedPairChecksrlrl (x : ℕ) (hl : 87 ≤ x) (hh : x < 96) :
    checkHintedPairs x = true := by
  by_cases cut : x < 91
  ·
    exact hintedPairChecksrlrll x hl cut
  ·
    exact hintedPairChecksrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrrlll : ∀ x : Fin 1, checkHintedPairs (96 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrrllr : ∀ x : Fin 1, checkHintedPairs (97 + x.val) = true := by
  decide +kernel

end JR13
