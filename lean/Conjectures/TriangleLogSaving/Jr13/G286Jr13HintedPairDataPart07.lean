import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart06

namespace JR13
open Finset

theorem hintedPairCheckslrrrll (x : ℕ) (hl : 61 ≤ x) (hh : x < 63) :
    checkHintedPairs x = true := by
  by_cases cut : x < 62
  ·
    have hh := hintedPairCheckslrrrlll (⟨x - 61, by omega⟩ : Fin 1)
    rwa [show 61 + (x - 61) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrrrllr (⟨x - 62, by omega⟩ : Fin 1)
    rwa [show 62 + (x - 62) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrrlrl : ∀ x : Fin 1, checkHintedPairs (63 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrrlrr : ∀ x : Fin 1, checkHintedPairs (64 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrrrlr (x : ℕ) (hl : 63 ≤ x) (hh : x < 65) :
    checkHintedPairs x = true := by
  by_cases cut : x < 64
  ·
    have hh := hintedPairCheckslrrrlrl (⟨x - 63, by omega⟩ : Fin 1)
    rwa [show 63 + (x - 63) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrrrlrr (⟨x - 64, by omega⟩ : Fin 1)
    rwa [show 64 + (x - 64) = x by omega] at hh

theorem hintedPairCheckslrrrl (x : ℕ) (hl : 61 ≤ x) (hh : x < 65) :
    checkHintedPairs x = true := by
  by_cases cut : x < 63
  ·
    exact hintedPairCheckslrrrll x hl cut
  ·
    exact hintedPairCheckslrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrrrll : ∀ x : Fin 1, checkHintedPairs (65 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrrrlr : ∀ x : Fin 1, checkHintedPairs (66 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrrrrl (x : ℕ) (hl : 65 ≤ x) (hh : x < 67) :
    checkHintedPairs x = true := by
  by_cases cut : x < 66
  ·
    have hh := hintedPairCheckslrrrrll (⟨x - 65, by omega⟩ : Fin 1)
    rwa [show 65 + (x - 65) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrrrrlr (⟨x - 66, by omega⟩ : Fin 1)
    rwa [show 66 + (x - 66) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrrrrl : ∀ x : Fin 1, checkHintedPairs (67 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrrrrrl : ∀ x : Fin 1, checkHintedPairs (68 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrrrrrr : ∀ x : Fin 1, checkHintedPairs (69 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrrrrrr (x : ℕ) (hl : 68 ≤ x) (hh : x < 70) :
    checkHintedPairs x = true := by
  by_cases cut : x < 69
  ·
    have hh := hintedPairCheckslrrrrrrl (⟨x - 68, by omega⟩ : Fin 1)
    rwa [show 68 + (x - 68) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrrrrrrr (⟨x - 69, by omega⟩ : Fin 1)
    rwa [show 69 + (x - 69) = x by omega] at hh

theorem hintedPairCheckslrrrrr (x : ℕ) (hl : 67 ≤ x) (hh : x < 70) :
    checkHintedPairs x = true := by
  by_cases cut : x < 68
  ·
    have hh := hintedPairCheckslrrrrrl (⟨x - 67, by omega⟩ : Fin 1)
    rwa [show 67 + (x - 67) = x by omega] at hh
  ·
    exact hintedPairCheckslrrrrrr x (by omega) hh

theorem hintedPairCheckslrrrr (x : ℕ) (hl : 65 ≤ x) (hh : x < 70) :
    checkHintedPairs x = true := by
  by_cases cut : x < 67
  ·
    exact hintedPairCheckslrrrrl x hl cut
  ·
    exact hintedPairCheckslrrrrr x (by omega) hh

theorem hintedPairCheckslrrr (x : ℕ) (hl : 61 ≤ x) (hh : x < 70) :
    checkHintedPairs x = true := by
  by_cases cut : x < 65
  ·
    exact hintedPairCheckslrrrl x hl cut
  ·
    exact hintedPairCheckslrrrr x (by omega) hh

theorem hintedPairCheckslrr (x : ℕ) (hl : 52 ≤ x) (hh : x < 70) :
    checkHintedPairs x = true := by
  by_cases cut : x < 61
  ·
    exact hintedPairCheckslrrl x hl cut
  ·
    exact hintedPairCheckslrrr x (by omega) hh

theorem hintedPairCheckslr (x : ℕ) (hl : 35 ≤ x) (hh : x < 70) :
    checkHintedPairs x = true := by
  by_cases cut : x < 52
  ·
    exact hintedPairCheckslrl x hl cut
  ·
    exact hintedPairCheckslrr x (by omega) hh

end JR13
