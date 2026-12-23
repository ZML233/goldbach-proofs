import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart17

namespace JR13
open Finset

theorem gapCheckslrrl (x : ℕ) (hl : 52 ≤ x) (hh : x < 61) :
    safeGap x = true := by
  by_cases cut : x < 56
  ·
    have hh := gapCheckslrrll (⟨x - 52, by omega⟩ : Fin 4)
    rwa [show 52 + (x - 52) = x by omega] at hh
  ·
    exact gapCheckslrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapCheckslrrrl : ∀ x : Fin 4, safeGap (61 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapCheckslrrrrl : ∀ x : Fin 2, safeGap (65 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapCheckslrrrrr : ∀ x : Fin 3, safeGap (67 + x.val) = true := by
  decide +kernel

theorem gapCheckslrrrr (x : ℕ) (hl : 65 ≤ x) (hh : x < 70) :
    safeGap x = true := by
  by_cases cut : x < 67
  ·
    have hh := gapCheckslrrrrl (⟨x - 65, by omega⟩ : Fin 2)
    rwa [show 65 + (x - 65) = x by omega] at hh
  ·
    have hh := gapCheckslrrrrr (⟨x - 67, by omega⟩ : Fin 3)
    rwa [show 67 + (x - 67) = x by omega] at hh

theorem gapCheckslrrr (x : ℕ) (hl : 61 ≤ x) (hh : x < 70) :
    safeGap x = true := by
  by_cases cut : x < 65
  ·
    have hh := gapCheckslrrrl (⟨x - 61, by omega⟩ : Fin 4)
    rwa [show 61 + (x - 61) = x by omega] at hh
  ·
    exact gapCheckslrrrr x (by omega) hh

theorem gapCheckslrr (x : ℕ) (hl : 52 ≤ x) (hh : x < 70) :
    safeGap x = true := by
  by_cases cut : x < 61
  ·
    exact gapCheckslrrl x hl cut
  ·
    exact gapCheckslrrr x (by omega) hh

theorem gapCheckslr (x : ℕ) (hl : 35 ≤ x) (hh : x < 70) :
    safeGap x = true := by
  by_cases cut : x < 52
  ·
    exact gapCheckslrl x hl cut
  ·
    exact gapCheckslrr x (by omega) hh

theorem gapChecksl (x : ℕ) (hl : 0 ≤ x) (hh : x < 70) :
    safeGap x = true := by
  by_cases cut : x < 35
  ·
    exact gapChecksll x hl cut
  ·
    exact gapCheckslr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapChecksrllll : ∀ x : Fin 4, safeGap (70 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrlllr : ∀ x : Fin 4, safeGap (74 + x.val) = true := by
  decide +kernel

theorem gapChecksrlll (x : ℕ) (hl : 70 ≤ x) (hh : x < 78) :
    safeGap x = true := by
  by_cases cut : x < 74
  ·
    have hh := gapChecksrllll (⟨x - 70, by omega⟩ : Fin 4)
    rwa [show 70 + (x - 70) = x by omega] at hh
  ·
    have hh := gapChecksrlllr (⟨x - 74, by omega⟩ : Fin 4)
    rwa [show 74 + (x - 74) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem gapChecksrllrl : ∀ x : Fin 4, safeGap (78 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrllrrl : ∀ x : Fin 2, safeGap (82 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrllrrr : ∀ x : Fin 3, safeGap (84 + x.val) = true := by
  decide +kernel

theorem gapChecksrllrr (x : ℕ) (hl : 82 ≤ x) (hh : x < 87) :
    safeGap x = true := by
  by_cases cut : x < 84
  ·
    have hh := gapChecksrllrrl (⟨x - 82, by omega⟩ : Fin 2)
    rwa [show 82 + (x - 82) = x by omega] at hh
  ·
    have hh := gapChecksrllrrr (⟨x - 84, by omega⟩ : Fin 3)
    rwa [show 84 + (x - 84) = x by omega] at hh

theorem gapChecksrllr (x : ℕ) (hl : 78 ≤ x) (hh : x < 87) :
    safeGap x = true := by
  by_cases cut : x < 82
  ·
    have hh := gapChecksrllrl (⟨x - 78, by omega⟩ : Fin 4)
    rwa [show 78 + (x - 78) = x by omega] at hh
  ·
    exact gapChecksrllrr x (by omega) hh

theorem gapChecksrll (x : ℕ) (hl : 70 ≤ x) (hh : x < 87) :
    safeGap x = true := by
  by_cases cut : x < 78
  ·
    exact gapChecksrlll x hl cut
  ·
    exact gapChecksrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapChecksrlrll : ∀ x : Fin 4, safeGap (87 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrlrlrl : ∀ x : Fin 2, safeGap (91 + x.val) = true := by
  decide +kernel

end JR13
