import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart16

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem gapChecksllrrrl : ∀ x : Fin 2, safeGap (30 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksllrrrr : ∀ x : Fin 3, safeGap (32 + x.val) = true := by
  decide +kernel

theorem gapChecksllrrr (x : ℕ) (hl : 30 ≤ x) (hh : x < 35) :
    safeGap x = true := by
  by_cases cut : x < 32
  ·
    have hh := gapChecksllrrrl (⟨x - 30, by omega⟩ : Fin 2)
    rwa [show 30 + (x - 30) = x by omega] at hh
  ·
    have hh := gapChecksllrrrr (⟨x - 32, by omega⟩ : Fin 3)
    rwa [show 32 + (x - 32) = x by omega] at hh

theorem gapChecksllrr (x : ℕ) (hl : 26 ≤ x) (hh : x < 35) :
    safeGap x = true := by
  by_cases cut : x < 30
  ·
    have hh := gapChecksllrrl (⟨x - 26, by omega⟩ : Fin 4)
    rwa [show 26 + (x - 26) = x by omega] at hh
  ·
    exact gapChecksllrrr x (by omega) hh

theorem gapChecksllr (x : ℕ) (hl : 17 ≤ x) (hh : x < 35) :
    safeGap x = true := by
  by_cases cut : x < 26
  ·
    exact gapChecksllrl x hl cut
  ·
    exact gapChecksllrr x (by omega) hh

theorem gapChecksll (x : ℕ) (hl : 0 ≤ x) (hh : x < 35) :
    safeGap x = true := by
  by_cases cut : x < 17
  ·
    exact gapCheckslll x hl cut
  ·
    exact gapChecksllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapCheckslrlll : ∀ x : Fin 4, safeGap (35 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapCheckslrllr : ∀ x : Fin 4, safeGap (39 + x.val) = true := by
  decide +kernel

theorem gapCheckslrll (x : ℕ) (hl : 35 ≤ x) (hh : x < 43) :
    safeGap x = true := by
  by_cases cut : x < 39
  ·
    have hh := gapCheckslrlll (⟨x - 35, by omega⟩ : Fin 4)
    rwa [show 35 + (x - 35) = x by omega] at hh
  ·
    have hh := gapCheckslrllr (⟨x - 39, by omega⟩ : Fin 4)
    rwa [show 39 + (x - 39) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem gapCheckslrlrl : ∀ x : Fin 4, safeGap (43 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapCheckslrlrrl : ∀ x : Fin 2, safeGap (47 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapCheckslrlrrr : ∀ x : Fin 3, safeGap (49 + x.val) = true := by
  decide +kernel

theorem gapCheckslrlrr (x : ℕ) (hl : 47 ≤ x) (hh : x < 52) :
    safeGap x = true := by
  by_cases cut : x < 49
  ·
    have hh := gapCheckslrlrrl (⟨x - 47, by omega⟩ : Fin 2)
    rwa [show 47 + (x - 47) = x by omega] at hh
  ·
    have hh := gapCheckslrlrrr (⟨x - 49, by omega⟩ : Fin 3)
    rwa [show 49 + (x - 49) = x by omega] at hh

theorem gapCheckslrlr (x : ℕ) (hl : 43 ≤ x) (hh : x < 52) :
    safeGap x = true := by
  by_cases cut : x < 47
  ·
    have hh := gapCheckslrlrl (⟨x - 43, by omega⟩ : Fin 4)
    rwa [show 43 + (x - 43) = x by omega] at hh
  ·
    exact gapCheckslrlrr x (by omega) hh

theorem gapCheckslrl (x : ℕ) (hl : 35 ≤ x) (hh : x < 52) :
    safeGap x = true := by
  by_cases cut : x < 43
  ·
    exact gapCheckslrll x hl cut
  ·
    exact gapCheckslrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapCheckslrrll : ∀ x : Fin 4, safeGap (52 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapCheckslrrlrl : ∀ x : Fin 2, safeGap (56 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapCheckslrrlrr : ∀ x : Fin 3, safeGap (58 + x.val) = true := by
  decide +kernel

theorem gapCheckslrrlr (x : ℕ) (hl : 56 ≤ x) (hh : x < 61) :
    safeGap x = true := by
  by_cases cut : x < 58
  ·
    have hh := gapCheckslrrlrl (⟨x - 56, by omega⟩ : Fin 2)
    rwa [show 56 + (x - 56) = x by omega] at hh
  ·
    have hh := gapCheckslrrlrr (⟨x - 58, by omega⟩ : Fin 3)
    rwa [show 58 + (x - 58) = x by omega] at hh

end JR13
