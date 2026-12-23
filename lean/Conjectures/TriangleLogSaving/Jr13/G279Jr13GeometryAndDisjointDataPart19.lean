import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart18

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem gapChecksrlrlrr : ∀ x : Fin 3, safeGap (93 + x.val) = true := by
  decide +kernel

theorem gapChecksrlrlr (x : ℕ) (hl : 91 ≤ x) (hh : x < 96) :
    safeGap x = true := by
  by_cases cut : x < 93
  ·
    have hh := gapChecksrlrlrl (⟨x - 91, by omega⟩ : Fin 2)
    rwa [show 91 + (x - 91) = x by omega] at hh
  ·
    have hh := gapChecksrlrlrr (⟨x - 93, by omega⟩ : Fin 3)
    rwa [show 93 + (x - 93) = x by omega] at hh

theorem gapChecksrlrl (x : ℕ) (hl : 87 ≤ x) (hh : x < 96) :
    safeGap x = true := by
  by_cases cut : x < 91
  ·
    have hh := gapChecksrlrll (⟨x - 87, by omega⟩ : Fin 4)
    rwa [show 87 + (x - 87) = x by omega] at hh
  ·
    exact gapChecksrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapChecksrlrrl : ∀ x : Fin 4, safeGap (96 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrlrrrl : ∀ x : Fin 2, safeGap (100 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrlrrrr : ∀ x : Fin 3, safeGap (102 + x.val) = true := by
  decide +kernel

theorem gapChecksrlrrr (x : ℕ) (hl : 100 ≤ x) (hh : x < 105) :
    safeGap x = true := by
  by_cases cut : x < 102
  ·
    have hh := gapChecksrlrrrl (⟨x - 100, by omega⟩ : Fin 2)
    rwa [show 100 + (x - 100) = x by omega] at hh
  ·
    have hh := gapChecksrlrrrr (⟨x - 102, by omega⟩ : Fin 3)
    rwa [show 102 + (x - 102) = x by omega] at hh

theorem gapChecksrlrr (x : ℕ) (hl : 96 ≤ x) (hh : x < 105) :
    safeGap x = true := by
  by_cases cut : x < 100
  ·
    have hh := gapChecksrlrrl (⟨x - 96, by omega⟩ : Fin 4)
    rwa [show 96 + (x - 96) = x by omega] at hh
  ·
    exact gapChecksrlrrr x (by omega) hh

theorem gapChecksrlr (x : ℕ) (hl : 87 ≤ x) (hh : x < 105) :
    safeGap x = true := by
  by_cases cut : x < 96
  ·
    exact gapChecksrlrl x hl cut
  ·
    exact gapChecksrlrr x (by omega) hh

theorem gapChecksrl (x : ℕ) (hl : 70 ≤ x) (hh : x < 105) :
    safeGap x = true := by
  by_cases cut : x < 87
  ·
    exact gapChecksrll x hl cut
  ·
    exact gapChecksrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapChecksrrlll : ∀ x : Fin 4, safeGap (105 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrrllr : ∀ x : Fin 4, safeGap (109 + x.val) = true := by
  decide +kernel

theorem gapChecksrrll (x : ℕ) (hl : 105 ≤ x) (hh : x < 113) :
    safeGap x = true := by
  by_cases cut : x < 109
  ·
    have hh := gapChecksrrlll (⟨x - 105, by omega⟩ : Fin 4)
    rwa [show 105 + (x - 105) = x by omega] at hh
  ·
    have hh := gapChecksrrllr (⟨x - 109, by omega⟩ : Fin 4)
    rwa [show 109 + (x - 109) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem gapChecksrrlrl : ∀ x : Fin 4, safeGap (113 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrrlrrl : ∀ x : Fin 2, safeGap (117 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrrlrrr : ∀ x : Fin 3, safeGap (119 + x.val) = true := by
  decide +kernel

theorem gapChecksrrlrr (x : ℕ) (hl : 117 ≤ x) (hh : x < 122) :
    safeGap x = true := by
  by_cases cut : x < 119
  ·
    have hh := gapChecksrrlrrl (⟨x - 117, by omega⟩ : Fin 2)
    rwa [show 117 + (x - 117) = x by omega] at hh
  ·
    have hh := gapChecksrrlrrr (⟨x - 119, by omega⟩ : Fin 3)
    rwa [show 119 + (x - 119) = x by omega] at hh

theorem gapChecksrrlr (x : ℕ) (hl : 113 ≤ x) (hh : x < 122) :
    safeGap x = true := by
  by_cases cut : x < 117
  ·
    have hh := gapChecksrrlrl (⟨x - 113, by omega⟩ : Fin 4)
    rwa [show 113 + (x - 113) = x by omega] at hh
  ·
    exact gapChecksrrlrr x (by omega) hh

theorem gapChecksrrl (x : ℕ) (hl : 105 ≤ x) (hh : x < 122) :
    safeGap x = true := by
  by_cases cut : x < 113
  ·
    exact gapChecksrrll x hl cut
  ·
    exact gapChecksrrlr x (by omega) hh

end JR13
