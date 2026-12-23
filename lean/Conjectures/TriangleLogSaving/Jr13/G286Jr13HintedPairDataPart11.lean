import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart10

namespace JR13
open Finset

theorem hintedPairChecksrlrrll (x : ℕ) (hl : 96 ≤ x) (hh : x < 98) :
    checkHintedPairs x = true := by
  by_cases cut : x < 97
  ·
    have hh := hintedPairChecksrlrrlll (⟨x - 96, by omega⟩ : Fin 1)
    rwa [show 96 + (x - 96) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlrrllr (⟨x - 97, by omega⟩ : Fin 1)
    rwa [show 97 + (x - 97) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrrlrl : ∀ x : Fin 1, checkHintedPairs (98 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrrlrr : ∀ x : Fin 1, checkHintedPairs (99 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlrrlr (x : ℕ) (hl : 98 ≤ x) (hh : x < 100) :
    checkHintedPairs x = true := by
  by_cases cut : x < 99
  ·
    have hh := hintedPairChecksrlrrlrl (⟨x - 98, by omega⟩ : Fin 1)
    rwa [show 98 + (x - 98) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlrrlrr (⟨x - 99, by omega⟩ : Fin 1)
    rwa [show 99 + (x - 99) = x by omega] at hh

theorem hintedPairChecksrlrrl (x : ℕ) (hl : 96 ≤ x) (hh : x < 100) :
    checkHintedPairs x = true := by
  by_cases cut : x < 98
  ·
    exact hintedPairChecksrlrrll x hl cut
  ·
    exact hintedPairChecksrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrrrll : ∀ x : Fin 1, checkHintedPairs (100 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrrrlr : ∀ x : Fin 1, checkHintedPairs (101 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlrrrl (x : ℕ) (hl : 100 ≤ x) (hh : x < 102) :
    checkHintedPairs x = true := by
  by_cases cut : x < 101
  ·
    have hh := hintedPairChecksrlrrrll (⟨x - 100, by omega⟩ : Fin 1)
    rwa [show 100 + (x - 100) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlrrrlr (⟨x - 101, by omega⟩ : Fin 1)
    rwa [show 101 + (x - 101) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrrrrl : ∀ x : Fin 1, checkHintedPairs (102 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrrrrrl : ∀ x : Fin 1, checkHintedPairs (103 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrlrrrrrr : ∀ x : Fin 1, checkHintedPairs (104 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrlrrrrr (x : ℕ) (hl : 103 ≤ x) (hh : x < 105) :
    checkHintedPairs x = true := by
  by_cases cut : x < 104
  ·
    have hh := hintedPairChecksrlrrrrrl (⟨x - 103, by omega⟩ : Fin 1)
    rwa [show 103 + (x - 103) = x by omega] at hh
  ·
    have hh := hintedPairChecksrlrrrrrr (⟨x - 104, by omega⟩ : Fin 1)
    rwa [show 104 + (x - 104) = x by omega] at hh

theorem hintedPairChecksrlrrrr (x : ℕ) (hl : 102 ≤ x) (hh : x < 105) :
    checkHintedPairs x = true := by
  by_cases cut : x < 103
  ·
    have hh := hintedPairChecksrlrrrrl (⟨x - 102, by omega⟩ : Fin 1)
    rwa [show 102 + (x - 102) = x by omega] at hh
  ·
    exact hintedPairChecksrlrrrrr x (by omega) hh

theorem hintedPairChecksrlrrr (x : ℕ) (hl : 100 ≤ x) (hh : x < 105) :
    checkHintedPairs x = true := by
  by_cases cut : x < 102
  ·
    exact hintedPairChecksrlrrrl x hl cut
  ·
    exact hintedPairChecksrlrrrr x (by omega) hh

theorem hintedPairChecksrlrr (x : ℕ) (hl : 96 ≤ x) (hh : x < 105) :
    checkHintedPairs x = true := by
  by_cases cut : x < 100
  ·
    exact hintedPairChecksrlrrl x hl cut
  ·
    exact hintedPairChecksrlrrr x (by omega) hh

theorem hintedPairChecksrlr (x : ℕ) (hl : 87 ≤ x) (hh : x < 105) :
    checkHintedPairs x = true := by
  by_cases cut : x < 96
  ·
    exact hintedPairChecksrlrl x hl cut
  ·
    exact hintedPairChecksrlrr x (by omega) hh

end JR13
