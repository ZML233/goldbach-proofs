import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart02

namespace JR13
open Finset

theorem hintedPairChecksllrrll (x : ℕ) (hl : 26 ≤ x) (hh : x < 28) :
    checkHintedPairs x = true := by
  by_cases cut : x < 27
  ·
    have hh := hintedPairChecksllrrlll (⟨x - 26, by omega⟩ : Fin 1)
    rwa [show 26 + (x - 26) = x by omega] at hh
  ·
    have hh := hintedPairChecksllrrllr (⟨x - 27, by omega⟩ : Fin 1)
    rwa [show 27 + (x - 27) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrrlrl : ∀ x : Fin 1, checkHintedPairs (28 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrrlrr : ∀ x : Fin 1, checkHintedPairs (29 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksllrrlr (x : ℕ) (hl : 28 ≤ x) (hh : x < 30) :
    checkHintedPairs x = true := by
  by_cases cut : x < 29
  ·
    have hh := hintedPairChecksllrrlrl (⟨x - 28, by omega⟩ : Fin 1)
    rwa [show 28 + (x - 28) = x by omega] at hh
  ·
    have hh := hintedPairChecksllrrlrr (⟨x - 29, by omega⟩ : Fin 1)
    rwa [show 29 + (x - 29) = x by omega] at hh

theorem hintedPairChecksllrrl (x : ℕ) (hl : 26 ≤ x) (hh : x < 30) :
    checkHintedPairs x = true := by
  by_cases cut : x < 28
  ·
    exact hintedPairChecksllrrll x hl cut
  ·
    exact hintedPairChecksllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrrrll : ∀ x : Fin 1, checkHintedPairs (30 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrrrlr : ∀ x : Fin 1, checkHintedPairs (31 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksllrrrl (x : ℕ) (hl : 30 ≤ x) (hh : x < 32) :
    checkHintedPairs x = true := by
  by_cases cut : x < 31
  ·
    have hh := hintedPairChecksllrrrll (⟨x - 30, by omega⟩ : Fin 1)
    rwa [show 30 + (x - 30) = x by omega] at hh
  ·
    have hh := hintedPairChecksllrrrlr (⟨x - 31, by omega⟩ : Fin 1)
    rwa [show 31 + (x - 31) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrrrrl : ∀ x : Fin 1, checkHintedPairs (32 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrrrrrl : ∀ x : Fin 1, checkHintedPairs (33 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrrrrrr : ∀ x : Fin 1, checkHintedPairs (34 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksllrrrrr (x : ℕ) (hl : 33 ≤ x) (hh : x < 35) :
    checkHintedPairs x = true := by
  by_cases cut : x < 34
  ·
    have hh := hintedPairChecksllrrrrrl (⟨x - 33, by omega⟩ : Fin 1)
    rwa [show 33 + (x - 33) = x by omega] at hh
  ·
    have hh := hintedPairChecksllrrrrrr (⟨x - 34, by omega⟩ : Fin 1)
    rwa [show 34 + (x - 34) = x by omega] at hh

theorem hintedPairChecksllrrrr (x : ℕ) (hl : 32 ≤ x) (hh : x < 35) :
    checkHintedPairs x = true := by
  by_cases cut : x < 33
  ·
    have hh := hintedPairChecksllrrrrl (⟨x - 32, by omega⟩ : Fin 1)
    rwa [show 32 + (x - 32) = x by omega] at hh
  ·
    exact hintedPairChecksllrrrrr x (by omega) hh

theorem hintedPairChecksllrrr (x : ℕ) (hl : 30 ≤ x) (hh : x < 35) :
    checkHintedPairs x = true := by
  by_cases cut : x < 32
  ·
    exact hintedPairChecksllrrrl x hl cut
  ·
    exact hintedPairChecksllrrrr x (by omega) hh

theorem hintedPairChecksllrr (x : ℕ) (hl : 26 ≤ x) (hh : x < 35) :
    checkHintedPairs x = true := by
  by_cases cut : x < 30
  ·
    exact hintedPairChecksllrrl x hl cut
  ·
    exact hintedPairChecksllrrr x (by omega) hh

theorem hintedPairChecksllr (x : ℕ) (hl : 17 ≤ x) (hh : x < 35) :
    checkHintedPairs x = true := by
  by_cases cut : x < 26
  ·
    exact hintedPairChecksllrl x hl cut
  ·
    exact hintedPairChecksllrr x (by omega) hh

theorem hintedPairChecksll (x : ℕ) (hl : 0 ≤ x) (hh : x < 35) :
    checkHintedPairs x = true := by
  by_cases cut : x < 17
  ·
    exact hintedPairCheckslll x hl cut
  ·
    exact hintedPairChecksllr x (by omega) hh

end JR13
