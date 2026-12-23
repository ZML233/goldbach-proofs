import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyResiduesPart01

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrllrl : ∀ x : Fin 9, legacyResiduesMatch (157 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrllrr : ∀ x : Fin 9, legacyResiduesMatch (166 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllrllr (x : ℕ) (hl : 157 ≤ x) (hh : x < 175) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 166
  ·
    have hh := legacyResidueChecksllrllrl (⟨x - 157, by omega⟩ : Fin 9)
    rwa [show 157 + (x - 157) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllrllrr (⟨x - 166, by omega⟩ : Fin 9)
    rwa [show 166 + (x - 166) = x by omega] at hh

theorem legacyResidueChecksllrll (x : ℕ) (hl : 140 ≤ x) (hh : x < 175) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 157
  ·
    exact legacyResidueChecksllrlll x hl cut
  ·
    exact legacyResidueChecksllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrlrll : ∀ x : Fin 8, legacyResiduesMatch (175 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrlrlr : ∀ x : Fin 9, legacyResiduesMatch (183 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllrlrl (x : ℕ) (hl : 175 ≤ x) (hh : x < 192) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 183
  ·
    have hh := legacyResidueChecksllrlrll (⟨x - 175, by omega⟩ : Fin 8)
    rwa [show 175 + (x - 175) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllrlrlr (⟨x - 183, by omega⟩ : Fin 9)
    rwa [show 183 + (x - 183) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrlrrl : ∀ x : Fin 9, legacyResiduesMatch (192 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrlrrr : ∀ x : Fin 9, legacyResiduesMatch (201 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllrlrr (x : ℕ) (hl : 192 ≤ x) (hh : x < 210) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 201
  ·
    have hh := legacyResidueChecksllrlrrl (⟨x - 192, by omega⟩ : Fin 9)
    rwa [show 192 + (x - 192) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllrlrrr (⟨x - 201, by omega⟩ : Fin 9)
    rwa [show 201 + (x - 201) = x by omega] at hh

theorem legacyResidueChecksllrlr (x : ℕ) (hl : 175 ≤ x) (hh : x < 210) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 192
  ·
    exact legacyResidueChecksllrlrl x hl cut
  ·
    exact legacyResidueChecksllrlrr x (by omega) hh

theorem legacyResidueChecksllrl (x : ℕ) (hl : 140 ≤ x) (hh : x < 210) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 175
  ·
    exact legacyResidueChecksllrll x hl cut
  ·
    exact legacyResidueChecksllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrrlll : ∀ x : Fin 8, legacyResiduesMatch (210 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrrllr : ∀ x : Fin 9, legacyResiduesMatch (218 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllrrll (x : ℕ) (hl : 210 ≤ x) (hh : x < 227) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 218
  ·
    have hh := legacyResidueChecksllrrlll (⟨x - 210, by omega⟩ : Fin 8)
    rwa [show 210 + (x - 210) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllrrllr (⟨x - 218, by omega⟩ : Fin 9)
    rwa [show 218 + (x - 218) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrrlrl : ∀ x : Fin 9, legacyResiduesMatch (227 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrrlrr : ∀ x : Fin 9, legacyResiduesMatch (236 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllrrlr (x : ℕ) (hl : 227 ≤ x) (hh : x < 245) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 236
  ·
    have hh := legacyResidueChecksllrrlrl (⟨x - 227, by omega⟩ : Fin 9)
    rwa [show 227 + (x - 227) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllrrlrr (⟨x - 236, by omega⟩ : Fin 9)
    rwa [show 236 + (x - 236) = x by omega] at hh

theorem legacyResidueChecksllrrl (x : ℕ) (hl : 210 ≤ x) (hh : x < 245) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 227
  ·
    exact legacyResidueChecksllrrll x hl cut
  ·
    exact legacyResidueChecksllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrrrll : ∀ x : Fin 9, legacyResiduesMatch (245 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrrrlr : ∀ x : Fin 9, legacyResiduesMatch (254 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllrrrl (x : ℕ) (hl : 245 ≤ x) (hh : x < 263) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 254
  ·
    have hh := legacyResidueChecksllrrrll (⟨x - 245, by omega⟩ : Fin 9)
    rwa [show 245 + (x - 245) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllrrrlr (⟨x - 254, by omega⟩ : Fin 9)
    rwa [show 254 + (x - 254) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrrrrl : ∀ x : Fin 9, legacyResiduesMatch (263 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksllrrrrr : ∀ x : Fin 9, legacyResiduesMatch (272 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksllrrrr (x : ℕ) (hl : 263 ≤ x) (hh : x < 281) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 272
  ·
    have hh := legacyResidueChecksllrrrrl (⟨x - 263, by omega⟩ : Fin 9)
    rwa [show 263 + (x - 263) = x by omega] at hh
  ·
    have hh := legacyResidueChecksllrrrrr (⟨x - 272, by omega⟩ : Fin 9)
    rwa [show 272 + (x - 272) = x by omega] at hh

theorem legacyResidueChecksllrrr (x : ℕ) (hl : 245 ≤ x) (hh : x < 281) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 263
  ·
    exact legacyResidueChecksllrrrl x hl cut
  ·
    exact legacyResidueChecksllrrrr x (by omega) hh

theorem legacyResidueChecksllrr (x : ℕ) (hl : 210 ≤ x) (hh : x < 281) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 245
  ·
    exact legacyResidueChecksllrrl x hl cut
  ·
    exact legacyResidueChecksllrrr x (by omega) hh

theorem legacyResidueChecksllr (x : ℕ) (hl : 140 ≤ x) (hh : x < 281) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 210
  ·
    exact legacyResidueChecksllrl x hl cut
  ·
    exact legacyResidueChecksllrr x (by omega) hh

theorem legacyResidueChecksll (x : ℕ) (hl : 0 ≤ x) (hh : x < 281) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 140
  ·
    exact legacyResidueCheckslll x hl cut
  ·
    exact legacyResidueChecksllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlllll : ∀ x : Fin 8, legacyResiduesMatch (281 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrllllr : ∀ x : Fin 9, legacyResiduesMatch (289 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrllll (x : ℕ) (hl : 281 ≤ x) (hh : x < 298) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 289
  ·
    have hh := legacyResidueCheckslrlllll (⟨x - 281, by omega⟩ : Fin 8)
    rwa [show 281 + (x - 281) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrllllr (⟨x - 289, by omega⟩ : Fin 9)
    rwa [show 289 + (x - 289) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlllrl : ∀ x : Fin 9, legacyResiduesMatch (298 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlllrr : ∀ x : Fin 9, legacyResiduesMatch (307 + x.val) = true := by
  decide +kernel

end JR13
