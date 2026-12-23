import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart01

namespace JR13
open Finset

theorem hintedPairChecksllrlll (x : ℕ) (hl : 17 ≤ x) (hh : x < 19) :
    checkHintedPairs x = true := by
  by_cases cut : x < 18
  ·
    have hh := hintedPairChecksllrllll (⟨x - 17, by omega⟩ : Fin 1)
    rwa [show 17 + (x - 17) = x by omega] at hh
  ·
    have hh := hintedPairChecksllrlllr (⟨x - 18, by omega⟩ : Fin 1)
    rwa [show 18 + (x - 18) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrllrl : ∀ x : Fin 1, checkHintedPairs (19 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using hintedWindowRow19

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrllrr : ∀ x : Fin 1, checkHintedPairs (20 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksllrllr (x : ℕ) (hl : 19 ≤ x) (hh : x < 21) :
    checkHintedPairs x = true := by
  by_cases cut : x < 20
  ·
    have hh := hintedPairChecksllrllrl (⟨x - 19, by omega⟩ : Fin 1)
    rwa [show 19 + (x - 19) = x by omega] at hh
  ·
    have hh := hintedPairChecksllrllrr (⟨x - 20, by omega⟩ : Fin 1)
    rwa [show 20 + (x - 20) = x by omega] at hh

theorem hintedPairChecksllrll (x : ℕ) (hl : 17 ≤ x) (hh : x < 21) :
    checkHintedPairs x = true := by
  by_cases cut : x < 19
  ·
    exact hintedPairChecksllrlll x hl cut
  ·
    exact hintedPairChecksllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrlrll : ∀ x : Fin 1, checkHintedPairs (21 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrlrlr : ∀ x : Fin 1, checkHintedPairs (22 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksllrlrl (x : ℕ) (hl : 21 ≤ x) (hh : x < 23) :
    checkHintedPairs x = true := by
  by_cases cut : x < 22
  ·
    have hh := hintedPairChecksllrlrll (⟨x - 21, by omega⟩ : Fin 1)
    rwa [show 21 + (x - 21) = x by omega] at hh
  ·
    have hh := hintedPairChecksllrlrlr (⟨x - 22, by omega⟩ : Fin 1)
    rwa [show 22 + (x - 22) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrlrrl : ∀ x : Fin 1, checkHintedPairs (23 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrlrrrl : ∀ x : Fin 1, checkHintedPairs (24 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrlrrrr : ∀ x : Fin 1, checkHintedPairs (25 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksllrlrrr (x : ℕ) (hl : 24 ≤ x) (hh : x < 26) :
    checkHintedPairs x = true := by
  by_cases cut : x < 25
  ·
    have hh := hintedPairChecksllrlrrrl (⟨x - 24, by omega⟩ : Fin 1)
    rwa [show 24 + (x - 24) = x by omega] at hh
  ·
    have hh := hintedPairChecksllrlrrrr (⟨x - 25, by omega⟩ : Fin 1)
    rwa [show 25 + (x - 25) = x by omega] at hh

theorem hintedPairChecksllrlrr (x : ℕ) (hl : 23 ≤ x) (hh : x < 26) :
    checkHintedPairs x = true := by
  by_cases cut : x < 24
  ·
    have hh := hintedPairChecksllrlrrl (⟨x - 23, by omega⟩ : Fin 1)
    rwa [show 23 + (x - 23) = x by omega] at hh
  ·
    exact hintedPairChecksllrlrrr x (by omega) hh

theorem hintedPairChecksllrlr (x : ℕ) (hl : 21 ≤ x) (hh : x < 26) :
    checkHintedPairs x = true := by
  by_cases cut : x < 23
  ·
    exact hintedPairChecksllrlrl x hl cut
  ·
    exact hintedPairChecksllrlrr x (by omega) hh

theorem hintedPairChecksllrl (x : ℕ) (hl : 17 ≤ x) (hh : x < 26) :
    checkHintedPairs x = true := by
  by_cases cut : x < 21
  ·
    exact hintedPairChecksllrll x hl cut
  ·
    exact hintedPairChecksllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrrlll : ∀ x : Fin 1, checkHintedPairs (26 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksllrrllr : ∀ x : Fin 1, checkHintedPairs (27 + x.val) = true := by
  decide +kernel

end JR13
