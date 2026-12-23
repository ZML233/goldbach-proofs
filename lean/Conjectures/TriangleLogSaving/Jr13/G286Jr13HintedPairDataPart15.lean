import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart14

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrrllr : ∀ x : Fin 1, checkHintedPairs (132 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrrrll (x : ℕ) (hl : 131 ≤ x) (hh : x < 133) :
    checkHintedPairs x = true := by
  by_cases cut : x < 132
  ·
    have hh := hintedPairChecksrrrrlll (⟨x - 131, by omega⟩ : Fin 1)
    rwa [show 131 + (x - 131) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrrrllr (⟨x - 132, by omega⟩ : Fin 1)
    rwa [show 132 + (x - 132) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrrlrl : ∀ x : Fin 1, checkHintedPairs (133 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrrlrr : ∀ x : Fin 1, checkHintedPairs (134 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrrrlr (x : ℕ) (hl : 133 ≤ x) (hh : x < 135) :
    checkHintedPairs x = true := by
  by_cases cut : x < 134
  ·
    have hh := hintedPairChecksrrrrlrl (⟨x - 133, by omega⟩ : Fin 1)
    rwa [show 133 + (x - 133) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrrrlrr (⟨x - 134, by omega⟩ : Fin 1)
    rwa [show 134 + (x - 134) = x by omega] at hh

theorem hintedPairChecksrrrrl (x : ℕ) (hl : 131 ≤ x) (hh : x < 135) :
    checkHintedPairs x = true := by
  by_cases cut : x < 133
  ·
    exact hintedPairChecksrrrrll x hl cut
  ·
    exact hintedPairChecksrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrrrll : ∀ x : Fin 1, checkHintedPairs (135 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrrrlr : ∀ x : Fin 1, checkHintedPairs (136 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrrrrl (x : ℕ) (hl : 135 ≤ x) (hh : x < 137) :
    checkHintedPairs x = true := by
  by_cases cut : x < 136
  ·
    have hh := hintedPairChecksrrrrrll (⟨x - 135, by omega⟩ : Fin 1)
    rwa [show 135 + (x - 135) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrrrrlr (⟨x - 136, by omega⟩ : Fin 1)
    rwa [show 136 + (x - 136) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrrrrl : ∀ x : Fin 1, checkHintedPairs (137 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrrrrrl : ∀ x : Fin 1, checkHintedPairs (138 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairChecksrrrrrrrr : ∀ x : Fin 1, checkHintedPairs (139 + x.val) = true := by
  decide +kernel

theorem hintedPairChecksrrrrrrr (x : ℕ) (hl : 138 ≤ x) (hh : x < 140) :
    checkHintedPairs x = true := by
  by_cases cut : x < 139
  ·
    have hh := hintedPairChecksrrrrrrrl (⟨x - 138, by omega⟩ : Fin 1)
    rwa [show 138 + (x - 138) = x by omega] at hh
  ·
    have hh := hintedPairChecksrrrrrrrr (⟨x - 139, by omega⟩ : Fin 1)
    rwa [show 139 + (x - 139) = x by omega] at hh

theorem hintedPairChecksrrrrrr (x : ℕ) (hl : 137 ≤ x) (hh : x < 140) :
    checkHintedPairs x = true := by
  by_cases cut : x < 138
  ·
    have hh := hintedPairChecksrrrrrrl (⟨x - 137, by omega⟩ : Fin 1)
    rwa [show 137 + (x - 137) = x by omega] at hh
  ·
    exact hintedPairChecksrrrrrrr x (by omega) hh

theorem hintedPairChecksrrrrr (x : ℕ) (hl : 135 ≤ x) (hh : x < 140) :
    checkHintedPairs x = true := by
  by_cases cut : x < 137
  ·
    exact hintedPairChecksrrrrrl x hl cut
  ·
    exact hintedPairChecksrrrrrr x (by omega) hh

theorem hintedPairChecksrrrr (x : ℕ) (hl : 131 ≤ x) (hh : x < 140) :
    checkHintedPairs x = true := by
  by_cases cut : x < 135
  ·
    exact hintedPairChecksrrrrl x hl cut
  ·
    exact hintedPairChecksrrrrr x (by omega) hh

theorem hintedPairChecksrrr (x : ℕ) (hl : 122 ≤ x) (hh : x < 140) :
    checkHintedPairs x = true := by
  by_cases cut : x < 131
  ·
    exact hintedPairChecksrrrl x hl cut
  ·
    exact hintedPairChecksrrrr x (by omega) hh

end JR13
