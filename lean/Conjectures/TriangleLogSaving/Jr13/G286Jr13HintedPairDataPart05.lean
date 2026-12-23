import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart04

namespace JR13
open Finset

theorem hintedPairCheckslrlrll (x : ℕ) (hl : 43 ≤ x) (hh : x < 45) :
    checkHintedPairs x = true := by
  by_cases cut : x < 44
  ·
    have hh := hintedPairCheckslrlrlll (⟨x - 43, by omega⟩ : Fin 1)
    rwa [show 43 + (x - 43) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrlrllr (⟨x - 44, by omega⟩ : Fin 1)
    rwa [show 44 + (x - 44) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlrlrl : ∀ x : Fin 1, checkHintedPairs (45 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlrlrr : ∀ x : Fin 1, checkHintedPairs (46 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrlrlr (x : ℕ) (hl : 45 ≤ x) (hh : x < 47) :
    checkHintedPairs x = true := by
  by_cases cut : x < 46
  ·
    have hh := hintedPairCheckslrlrlrl (⟨x - 45, by omega⟩ : Fin 1)
    rwa [show 45 + (x - 45) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrlrlrr (⟨x - 46, by omega⟩ : Fin 1)
    rwa [show 46 + (x - 46) = x by omega] at hh

theorem hintedPairCheckslrlrl (x : ℕ) (hl : 43 ≤ x) (hh : x < 47) :
    checkHintedPairs x = true := by
  by_cases cut : x < 45
  ·
    exact hintedPairCheckslrlrll x hl cut
  ·
    exact hintedPairCheckslrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlrrll : ∀ x : Fin 1, checkHintedPairs (47 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using hintedWindowRow47

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlrrlr : ∀ x : Fin 1, checkHintedPairs (48 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrlrrl (x : ℕ) (hl : 47 ≤ x) (hh : x < 49) :
    checkHintedPairs x = true := by
  by_cases cut : x < 48
  ·
    have hh := hintedPairCheckslrlrrll (⟨x - 47, by omega⟩ : Fin 1)
    rwa [show 47 + (x - 47) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrlrrlr (⟨x - 48, by omega⟩ : Fin 1)
    rwa [show 48 + (x - 48) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlrrrl : ∀ x : Fin 1, checkHintedPairs (49 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlrrrrl : ∀ x : Fin 1, checkHintedPairs (50 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrlrrrrr : ∀ x : Fin 1, checkHintedPairs (51 + x.val) = true := by
  decide +kernel

theorem hintedPairCheckslrlrrrr (x : ℕ) (hl : 50 ≤ x) (hh : x < 52) :
    checkHintedPairs x = true := by
  by_cases cut : x < 51
  ·
    have hh := hintedPairCheckslrlrrrrl (⟨x - 50, by omega⟩ : Fin 1)
    rwa [show 50 + (x - 50) = x by omega] at hh
  ·
    have hh := hintedPairCheckslrlrrrrr (⟨x - 51, by omega⟩ : Fin 1)
    rwa [show 51 + (x - 51) = x by omega] at hh

theorem hintedPairCheckslrlrrr (x : ℕ) (hl : 49 ≤ x) (hh : x < 52) :
    checkHintedPairs x = true := by
  by_cases cut : x < 50
  ·
    have hh := hintedPairCheckslrlrrrl (⟨x - 49, by omega⟩ : Fin 1)
    rwa [show 49 + (x - 49) = x by omega] at hh
  ·
    exact hintedPairCheckslrlrrrr x (by omega) hh

theorem hintedPairCheckslrlrr (x : ℕ) (hl : 47 ≤ x) (hh : x < 52) :
    checkHintedPairs x = true := by
  by_cases cut : x < 49
  ·
    exact hintedPairCheckslrlrrl x hl cut
  ·
    exact hintedPairCheckslrlrrr x (by omega) hh

theorem hintedPairCheckslrlr (x : ℕ) (hl : 43 ≤ x) (hh : x < 52) :
    checkHintedPairs x = true := by
  by_cases cut : x < 47
  ·
    exact hintedPairCheckslrlrl x hl cut
  ·
    exact hintedPairCheckslrlrr x (by omega) hh

theorem hintedPairCheckslrl (x : ℕ) (hl : 35 ≤ x) (hh : x < 52) :
    checkHintedPairs x = true := by
  by_cases cut : x < 43
  ·
    exact hintedPairCheckslrll x hl cut
  ·
    exact hintedPairCheckslrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem hintedPairCheckslrrllll : ∀ x : Fin 1, checkHintedPairs (52 + x.val) = true := by
  decide +kernel

end JR13
