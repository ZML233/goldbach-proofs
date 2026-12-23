import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart05

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrlllr : ∀ x : Fin 1, checkHintedPairs (53 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrrlll (x : ℕ) (hl : 52 ≤ x) (hh : x < 54) :
    checkHintedPairs x = true := by
  by_cases cut : x < 53
  ·
    have hh := hintedPairCheckslrrllll (⟨x - 52, by omega⟩ : Fin 1)
    rwa [show 52 + (x - 52) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrrlllr (⟨x - 53, by omega⟩ : Fin 1)
    rwa [show 53 + (x - 53) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrllrl : ∀ x : Fin 1, checkHintedPairs (54 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrllrr : ∀ x : Fin 1, checkHintedPairs (55 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrrllr (x : ℕ) (hl : 54 ≤ x) (hh : x < 56) :
    checkHintedPairs x = true := by
  by_cases cut : x < 55
  ·
    have hh := hintedPairCheckslrrllrl (⟨x - 54, by omega⟩ : Fin 1)
    rwa [show 54 + (x - 54) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrrllrr (⟨x - 55, by omega⟩ : Fin 1)
    rwa [show 55 + (x - 55) = x by omega] at hh

theorem hintedPairCheckslrrll (x : ℕ) (hl : 52 ≤ x) (hh : x < 56) :
    checkHintedPairs x = true := by
  by_cases cut : x < 54
  ·
    exact hintedPairCheckslrrlll x hl cut
  ·
    exact hintedPairCheckslrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrlrll : ∀ x : Fin 1, checkHintedPairs (56 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrlrlr : ∀ x : Fin 1, checkHintedPairs (57 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrrlrl (x : ℕ) (hl : 56 ≤ x) (hh : x < 58) :
    checkHintedPairs x = true := by
  by_cases cut : x < 57
  ·
    have hh := hintedPairCheckslrrlrll (⟨x - 56, by omega⟩ : Fin 1)
    rwa [show 56 + (x - 56) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrrlrlr (⟨x - 57, by omega⟩ : Fin 1)
    rwa [show 57 + (x - 57) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrlrrl : ∀ x : Fin 1, checkHintedPairs (58 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrlrrrl : ∀ x : Fin 1, checkHintedPairs (59 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrlrrrr : ∀ x : Fin 1, checkHintedPairs (60 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrrlrrr (x : ℕ) (hl : 59 ≤ x) (hh : x < 61) :
    checkHintedPairs x = true := by
  by_cases cut : x < 60
  ·
    have hh := hintedPairCheckslrrlrrrl (⟨x - 59, by omega⟩ : Fin 1)
    rwa [show 59 + (x - 59) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrrlrrrr (⟨x - 60, by omega⟩ : Fin 1)
    rwa [show 60 + (x - 60) = x by omega] at hh

theorem hintedPairCheckslrrlrr (x : ℕ) (hl : 58 ≤ x) (hh : x < 61) :
    checkHintedPairs x = true := by
  by_cases cut : x < 59
  ·
    have hh := hintedPairCheckslrrlrrl (⟨x - 58, by omega⟩ : Fin 1)
    rwa [show 58 + (x - 58) = x by omega] at hh
  ·
    exact hintedPairCheckslrrlrrr x (by omega) hh

theorem hintedPairCheckslrrlr (x : ℕ) (hl : 56 ≤ x) (hh : x < 61) :
    checkHintedPairs x = true := by
  by_cases cut : x < 58
  ·
    exact hintedPairCheckslrrlrl x hl cut
  ·
    exact hintedPairCheckslrrlrr x (by omega) hh

theorem hintedPairCheckslrrl (x : ℕ) (hl : 52 ≤ x) (hh : x < 61) :
    checkHintedPairs x = true := by
  by_cases cut : x < 56
  ·
    exact hintedPairCheckslrrll x hl cut
  ·
    exact hintedPairCheckslrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrrlll : ∀ x : Fin 1, checkHintedPairs (61 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrrllr : ∀ x : Fin 1, checkHintedPairs (62 + x.val) = true := by
  decide +kernel

end JR13
