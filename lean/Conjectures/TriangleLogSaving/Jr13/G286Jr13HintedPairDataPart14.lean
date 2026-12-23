import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart13

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrlllr : ∀ x : Fin 1, checkHintedPairs (123 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrrlll (x : ℕ) (hl : 122 ≤ x) (hh : x < 124) :
    checkHintedPairs x = true := by
  by_cases cut : x < 123
  ·
    have hh := hintedPairChecksrrrllll (⟨x - 122, by omega⟩ : Fin 1)
    rwa [show 122 + (x - 122) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrrlllr (⟨x - 123, by omega⟩ : Fin 1)
    rwa [show 123 + (x - 123) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrllrl : ∀ x : Fin 1, checkHintedPairs (124 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrllrr : ∀ x : Fin 1, checkHintedPairs (125 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrrllr (x : ℕ) (hl : 124 ≤ x) (hh : x < 126) :
    checkHintedPairs x = true := by
  by_cases cut : x < 125
  ·
    have hh := hintedPairChecksrrrllrl (⟨x - 124, by omega⟩ : Fin 1)
    rwa [show 124 + (x - 124) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrrllrr (⟨x - 125, by omega⟩ : Fin 1)
    rwa [show 125 + (x - 125) = x by omega] at hh

theorem hintedPairChecksrrrll (x : ℕ) (hl : 122 ≤ x) (hh : x < 126) :
    checkHintedPairs x = true := by
  by_cases cut : x < 124
  ·
    exact hintedPairChecksrrrlll x hl cut
  ·
    exact hintedPairChecksrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrlrll : ∀ x : Fin 1, checkHintedPairs (126 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrlrlr : ∀ x : Fin 1, checkHintedPairs (127 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrrlrl (x : ℕ) (hl : 126 ≤ x) (hh : x < 128) :
    checkHintedPairs x = true := by
  by_cases cut : x < 127
  ·
    have hh := hintedPairChecksrrrlrll (⟨x - 126, by omega⟩ : Fin 1)
    rwa [show 126 + (x - 126) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrrlrlr (⟨x - 127, by omega⟩ : Fin 1)
    rwa [show 127 + (x - 127) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrlrrl : ∀ x : Fin 1, checkHintedPairs (128 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrlrrrl : ∀ x : Fin 1, checkHintedPairs (129 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrlrrrr : ∀ x : Fin 1, checkHintedPairs (130 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrrlrrr (x : ℕ) (hl : 129 ≤ x) (hh : x < 131) :
    checkHintedPairs x = true := by
  by_cases cut : x < 130
  ·
    have hh := hintedPairChecksrrrlrrrl (⟨x - 129, by omega⟩ : Fin 1)
    rwa [show 129 + (x - 129) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrrlrrrr (⟨x - 130, by omega⟩ : Fin 1)
    rwa [show 130 + (x - 130) = x by omega] at hh

theorem hintedPairChecksrrrlrr (x : ℕ) (hl : 128 ≤ x) (hh : x < 131) :
    checkHintedPairs x = true := by
  by_cases cut : x < 129
  ·
    have hh := hintedPairChecksrrrlrrl (⟨x - 128, by omega⟩ : Fin 1)
    rwa [show 128 + (x - 128) = x by omega] at hh
  ·
    exact hintedPairChecksrrrlrrr x (by omega) hh

theorem hintedPairChecksrrrlr (x : ℕ) (hl : 126 ≤ x) (hh : x < 131) :
    checkHintedPairs x = true := by
  by_cases cut : x < 128
  ·
    exact hintedPairChecksrrrlrl x hl cut
  ·
    exact hintedPairChecksrrrlrr x (by omega) hh

theorem hintedPairChecksrrrl (x : ℕ) (hl : 122 ≤ x) (hh : x < 131) :
    checkHintedPairs x = true := by
  by_cases cut : x < 126
  ·
    exact hintedPairChecksrrrll x hl cut
  ·
    exact hintedPairChecksrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrrlll : ∀ x : Fin 1, checkHintedPairs (131 + x.val) = true := by
  decide +kernel

end JR13
