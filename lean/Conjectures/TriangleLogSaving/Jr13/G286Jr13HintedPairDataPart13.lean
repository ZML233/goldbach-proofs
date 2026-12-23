import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart12

namespace JR13
open Finset

theorem hintedPairChecksrrlrll (x : ℕ) (hl : 113 ≤ x) (hh : x < 115) :
    checkHintedPairs x = true := by
  by_cases cut : x < 114
  ·
    have hh := hintedPairChecksrrlrlll (⟨x - 113, by omega⟩ : Fin 1)
    rwa [show 113 + (x - 113) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrlrllr (⟨x - 114, by omega⟩ : Fin 1)
    rwa [show 114 + (x - 114) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlrlrl : ∀ x : Fin 1, checkHintedPairs (115 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlrlrr : ∀ x : Fin 1, checkHintedPairs (116 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrlrlr (x : ℕ) (hl : 115 ≤ x) (hh : x < 117) :
    checkHintedPairs x = true := by
  by_cases cut : x < 116
  ·
    have hh := hintedPairChecksrrlrlrl (⟨x - 115, by omega⟩ : Fin 1)
    rwa [show 115 + (x - 115) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrlrlrr (⟨x - 116, by omega⟩ : Fin 1)
    rwa [show 116 + (x - 116) = x by omega] at hh

theorem hintedPairChecksrrlrl (x : ℕ) (hl : 113 ≤ x) (hh : x < 117) :
    checkHintedPairs x = true := by
  by_cases cut : x < 115
  ·
    exact hintedPairChecksrrlrll x hl cut
  ·
    exact hintedPairChecksrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlrrll : ∀ x : Fin 1, checkHintedPairs (117 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlrrlr : ∀ x : Fin 1, checkHintedPairs (118 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrlrrl (x : ℕ) (hl : 117 ≤ x) (hh : x < 119) :
    checkHintedPairs x = true := by
  by_cases cut : x < 118
  ·
    have hh := hintedPairChecksrrlrrll (⟨x - 117, by omega⟩ : Fin 1)
    rwa [show 117 + (x - 117) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrlrrlr (⟨x - 118, by omega⟩ : Fin 1)
    rwa [show 118 + (x - 118) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlrrrl : ∀ x : Fin 1, checkHintedPairs (119 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlrrrrl : ∀ x : Fin 1, checkHintedPairs (120 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrlrrrrr : ∀ x : Fin 1, checkHintedPairs (121 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrlrrrr (x : ℕ) (hl : 120 ≤ x) (hh : x < 122) :
    checkHintedPairs x = true := by
  by_cases cut : x < 121
  ·
    have hh := hintedPairChecksrrlrrrrl (⟨x - 120, by omega⟩ : Fin 1)
    rwa [show 120 + (x - 120) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrlrrrrr (⟨x - 121, by omega⟩ : Fin 1)
    rwa [show 121 + (x - 121) = x by omega] at hh

theorem hintedPairChecksrrlrrr (x : ℕ) (hl : 119 ≤ x) (hh : x < 122) :
    checkHintedPairs x = true := by
  by_cases cut : x < 120
  ·
    have hh := hintedPairChecksrrlrrrl (⟨x - 119, by omega⟩ : Fin 1)
    rwa [show 119 + (x - 119) = x by omega] at hh
  ·
    exact hintedPairChecksrrlrrrr x (by omega) hh

theorem hintedPairChecksrrlrr (x : ℕ) (hl : 117 ≤ x) (hh : x < 122) :
    checkHintedPairs x = true := by
  by_cases cut : x < 119
  ·
    exact hintedPairChecksrrlrrl x hl cut
  ·
    exact hintedPairChecksrrlrrr x (by omega) hh

theorem hintedPairChecksrrlr (x : ℕ) (hl : 113 ≤ x) (hh : x < 122) :
    checkHintedPairs x = true := by
  by_cases cut : x < 117
  ·
    exact hintedPairChecksrrlrl x hl cut
  ·
    exact hintedPairChecksrrlrr x (by omega) hh

theorem hintedPairChecksrrl (x : ℕ) (hl : 105 ≤ x) (hh : x < 122) :
    checkHintedPairs x = true := by
  by_cases cut : x < 113
  ·
    exact hintedPairChecksrrll x hl cut
  ·
    exact hintedPairChecksrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrllll : ∀ x : Fin 1, checkHintedPairs (122 + x.val) = true := by
  decide +kernel

end JR13
