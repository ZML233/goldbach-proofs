import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyResiduesPart02

namespace JR13
open Finset

theorem legacyResidueCheckslrlllr (x : ℕ) (hl : 298 ≤ x) (hh : x < 316) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 307
  ·
    have hh := legacyResidueCheckslrlllrl (⟨x - 298, by omega⟩ : Fin 9)
    rwa [show 298 + (x - 298) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrlllrr (⟨x - 307, by omega⟩ : Fin 9)
    rwa [show 307 + (x - 307) = x by omega] at hh

theorem legacyResidueCheckslrlll (x : ℕ) (hl : 281 ≤ x) (hh : x < 316) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 298
  ·
    exact legacyResidueCheckslrllll x hl cut
  ·
    exact legacyResidueCheckslrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrllrll : ∀ x : Fin 8, legacyResiduesMatch (316 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrllrlr : ∀ x : Fin 9, legacyResiduesMatch (324 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrllrl (x : ℕ) (hl : 316 ≤ x) (hh : x < 333) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 324
  ·
    have hh := legacyResidueCheckslrllrll (⟨x - 316, by omega⟩ : Fin 8)
    rwa [show 316 + (x - 316) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrllrlr (⟨x - 324, by omega⟩ : Fin 9)
    rwa [show 324 + (x - 324) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrllrrl : ∀ x : Fin 9, legacyResiduesMatch (333 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrllrrr : ∀ x : Fin 9, legacyResiduesMatch (342 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrllrr (x : ℕ) (hl : 333 ≤ x) (hh : x < 351) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 342
  ·
    have hh := legacyResidueCheckslrllrrl (⟨x - 333, by omega⟩ : Fin 9)
    rwa [show 333 + (x - 333) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrllrrr (⟨x - 342, by omega⟩ : Fin 9)
    rwa [show 342 + (x - 342) = x by omega] at hh

theorem legacyResidueCheckslrllr (x : ℕ) (hl : 316 ≤ x) (hh : x < 351) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 333
  ·
    exact legacyResidueCheckslrllrl x hl cut
  ·
    exact legacyResidueCheckslrllrr x (by omega) hh

theorem legacyResidueCheckslrll (x : ℕ) (hl : 281 ≤ x) (hh : x < 351) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 316
  ·
    exact legacyResidueCheckslrlll x hl cut
  ·
    exact legacyResidueCheckslrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlrlll : ∀ x : Fin 8, legacyResiduesMatch (351 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlrllr : ∀ x : Fin 9, legacyResiduesMatch (359 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrlrll (x : ℕ) (hl : 351 ≤ x) (hh : x < 368) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 359
  ·
    have hh := legacyResidueCheckslrlrlll (⟨x - 351, by omega⟩ : Fin 8)
    rwa [show 351 + (x - 351) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrlrllr (⟨x - 359, by omega⟩ : Fin 9)
    rwa [show 359 + (x - 359) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlrlrl : ∀ x : Fin 9, legacyResiduesMatch (368 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlrlrr : ∀ x : Fin 9, legacyResiduesMatch (377 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrlrlr (x : ℕ) (hl : 368 ≤ x) (hh : x < 386) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 377
  ·
    have hh := legacyResidueCheckslrlrlrl (⟨x - 368, by omega⟩ : Fin 9)
    rwa [show 368 + (x - 368) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrlrlrr (⟨x - 377, by omega⟩ : Fin 9)
    rwa [show 377 + (x - 377) = x by omega] at hh

theorem legacyResidueCheckslrlrl (x : ℕ) (hl : 351 ≤ x) (hh : x < 386) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 368
  ·
    exact legacyResidueCheckslrlrll x hl cut
  ·
    exact legacyResidueCheckslrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlrrll : ∀ x : Fin 8, legacyResiduesMatch (386 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlrrlr : ∀ x : Fin 9, legacyResiduesMatch (394 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrlrrl (x : ℕ) (hl : 386 ≤ x) (hh : x < 403) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 394
  ·
    have hh := legacyResidueCheckslrlrrll (⟨x - 386, by omega⟩ : Fin 8)
    rwa [show 386 + (x - 386) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrlrrlr (⟨x - 394, by omega⟩ : Fin 9)
    rwa [show 394 + (x - 394) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlrrrl : ∀ x : Fin 9, legacyResiduesMatch (403 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrlrrrr : ∀ x : Fin 9, legacyResiduesMatch (412 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrlrrr (x : ℕ) (hl : 403 ≤ x) (hh : x < 421) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 412
  ·
    have hh := legacyResidueCheckslrlrrrl (⟨x - 403, by omega⟩ : Fin 9)
    rwa [show 403 + (x - 403) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrlrrrr (⟨x - 412, by omega⟩ : Fin 9)
    rwa [show 412 + (x - 412) = x by omega] at hh

theorem legacyResidueCheckslrlrr (x : ℕ) (hl : 386 ≤ x) (hh : x < 421) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 403
  ·
    exact legacyResidueCheckslrlrrl x hl cut
  ·
    exact legacyResidueCheckslrlrrr x (by omega) hh

theorem legacyResidueCheckslrlr (x : ℕ) (hl : 351 ≤ x) (hh : x < 421) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 386
  ·
    exact legacyResidueCheckslrlrl x hl cut
  ·
    exact legacyResidueCheckslrlrr x (by omega) hh

theorem legacyResidueCheckslrl (x : ℕ) (hl : 281 ≤ x) (hh : x < 421) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 351
  ·
    exact legacyResidueCheckslrll x hl cut
  ·
    exact legacyResidueCheckslrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrllll : ∀ x : Fin 8, legacyResiduesMatch (421 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrlllr : ∀ x : Fin 9, legacyResiduesMatch (429 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrrlll (x : ℕ) (hl : 421 ≤ x) (hh : x < 438) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 429
  ·
    have hh := legacyResidueCheckslrrllll (⟨x - 421, by omega⟩ : Fin 8)
    rwa [show 421 + (x - 421) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrrlllr (⟨x - 429, by omega⟩ : Fin 9)
    rwa [show 429 + (x - 429) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrllrl : ∀ x : Fin 9, legacyResiduesMatch (438 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrllrr : ∀ x : Fin 9, legacyResiduesMatch (447 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrrllr (x : ℕ) (hl : 438 ≤ x) (hh : x < 456) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 447
  ·
    have hh := legacyResidueCheckslrrllrl (⟨x - 438, by omega⟩ : Fin 9)
    rwa [show 438 + (x - 438) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrrllrr (⟨x - 447, by omega⟩ : Fin 9)
    rwa [show 447 + (x - 447) = x by omega] at hh

theorem legacyResidueCheckslrrll (x : ℕ) (hl : 421 ≤ x) (hh : x < 456) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 438
  ·
    exact legacyResidueCheckslrrlll x hl cut
  ·
    exact legacyResidueCheckslrrllr x (by omega) hh

end JR13
