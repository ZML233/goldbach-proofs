import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyResiduesPart00

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllllll : ∀ x : Fin 8, legacyResiduesMatch (0 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllllllr : ∀ x : Fin 9, legacyResiduesMatch (8 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 17) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 8
  ·
    have hh := legacyResidueCheckslllllll (⟨x - 0, by omega⟩ : Fin 8)
    rwa [show 0 + (x - 0) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllllllr (⟨x - 8, by omega⟩ : Fin 9)
    rwa [show 8 + (x - 8) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllllrl : ∀ x : Fin 9, legacyResiduesMatch (17 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllllrr : ∀ x : Fin 9, legacyResiduesMatch (26 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslllllr (x : ℕ) (hl : 17 ≤ x) (hh : x < 35) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 26
  ·
    have hh := legacyResidueCheckslllllrl (⟨x - 17, by omega⟩ : Fin 9)
    rwa [show 17 + (x - 17) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslllllrr (⟨x - 26, by omega⟩ : Fin 9)
    rwa [show 26 + (x - 26) = x by omega] at hh

theorem legacyResidueCheckslllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 35) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 17
  ·
    exact legacyResidueChecksllllll x hl cut
  ·
    exact legacyResidueCheckslllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllllrll : ∀ x : Fin 8, legacyResiduesMatch (35 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllllrlr : ∀ x : Fin 9, legacyResiduesMatch (43 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllllrl (x : ℕ) (hl : 35 ≤ x) (hh : x < 52) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 43
  ·
    have hh := legacyResidueChecksllllrll (⟨x - 35, by omega⟩ : Fin 8)
    rwa [show 35 + (x - 35) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllllrlr (⟨x - 43, by omega⟩ : Fin 9)
    rwa [show 43 + (x - 43) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllllrrl : ∀ x : Fin 9, legacyResiduesMatch (52 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllllrrr : ∀ x : Fin 9, legacyResiduesMatch (61 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllllrr (x : ℕ) (hl : 52 ≤ x) (hh : x < 70) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 61
  ·
    have hh := legacyResidueChecksllllrrl (⟨x - 52, by omega⟩ : Fin 9)
    rwa [show 52 + (x - 52) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllllrrr (⟨x - 61, by omega⟩ : Fin 9)
    rwa [show 61 + (x - 61) = x by omega] at hh

theorem legacyResidueChecksllllr (x : ℕ) (hl : 35 ≤ x) (hh : x < 70) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 52
  ·
    exact legacyResidueChecksllllrl x hl cut
  ·
    exact legacyResidueChecksllllrr x (by omega) hh

theorem legacyResidueChecksllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 70) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 35
  ·
    exact legacyResidueCheckslllll x hl cut
  ·
    exact legacyResidueChecksllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllrlll : ∀ x : Fin 8, legacyResiduesMatch (70 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllrllr : ∀ x : Fin 9, legacyResiduesMatch (78 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslllrll (x : ℕ) (hl : 70 ≤ x) (hh : x < 87) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 78
  ·
    have hh := legacyResidueCheckslllrlll (⟨x - 70, by omega⟩ : Fin 8)
    rwa [show 70 + (x - 70) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslllrllr (⟨x - 78, by omega⟩ : Fin 9)
    rwa [show 78 + (x - 78) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllrlrl : ∀ x : Fin 9, legacyResiduesMatch (87 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllrlrr : ∀ x : Fin 9, legacyResiduesMatch (96 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslllrlr (x : ℕ) (hl : 87 ≤ x) (hh : x < 105) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 96
  ·
    have hh := legacyResidueCheckslllrlrl (⟨x - 87, by omega⟩ : Fin 9)
    rwa [show 87 + (x - 87) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslllrlrr (⟨x - 96, by omega⟩ : Fin 9)
    rwa [show 96 + (x - 96) = x by omega] at hh

theorem legacyResidueCheckslllrl (x : ℕ) (hl : 70 ≤ x) (hh : x < 105) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 87
  ·
    exact legacyResidueCheckslllrll x hl cut
  ·
    exact legacyResidueCheckslllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllrrll : ∀ x : Fin 8, legacyResiduesMatch (105 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllrrlr : ∀ x : Fin 9, legacyResiduesMatch (113 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslllrrl (x : ℕ) (hl : 105 ≤ x) (hh : x < 122) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 113
  ·
    have hh := legacyResidueCheckslllrrll (⟨x - 105, by omega⟩ : Fin 8)
    rwa [show 105 + (x - 105) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslllrrlr (⟨x - 113, by omega⟩ : Fin 9)
    rwa [show 113 + (x - 113) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllrrrl : ∀ x : Fin 9, legacyResiduesMatch (122 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslllrrrr : ∀ x : Fin 9, legacyResiduesMatch (131 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslllrrr (x : ℕ) (hl : 122 ≤ x) (hh : x < 140) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 131
  ·
    have hh := legacyResidueCheckslllrrrl (⟨x - 122, by omega⟩ : Fin 9)
    rwa [show 122 + (x - 122) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslllrrrr (⟨x - 131, by omega⟩ : Fin 9)
    rwa [show 131 + (x - 131) = x by omega] at hh

theorem legacyResidueCheckslllrr (x : ℕ) (hl : 105 ≤ x) (hh : x < 140) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 122
  ·
    exact legacyResidueCheckslllrrl x hl cut
  ·
    exact legacyResidueCheckslllrrr x (by omega) hh

theorem legacyResidueCheckslllr (x : ℕ) (hl : 70 ≤ x) (hh : x < 140) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 105
  ·
    exact legacyResidueCheckslllrl x hl cut
  ·
    exact legacyResidueCheckslllrr x (by omega) hh

theorem legacyResidueCheckslll (x : ℕ) (hl : 0 ≤ x) (hh : x < 140) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 70
  ·
    exact legacyResidueChecksllll x hl cut
  ·
    exact legacyResidueCheckslllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrllll : ∀ x : Fin 8, legacyResiduesMatch (140 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrlllr : ∀ x : Fin 9, legacyResiduesMatch (148 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllrlll (x : ℕ) (hl : 140 ≤ x) (hh : x < 157) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 148
  ·
    have hh := legacyResidueChecksllrllll (⟨x - 140, by omega⟩ : Fin 8)
    rwa [show 140 + (x - 140) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllrlllr (⟨x - 148, by omega⟩ : Fin 9)
    rwa [show 148 + (x - 148) = x by omega] at hh

end JR13
