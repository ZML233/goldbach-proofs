import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyResiduesPart03

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrlrll : ∀ x : Fin 8, legacyResiduesMatch (456 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrlrlr : ∀ x : Fin 9, legacyResiduesMatch (464 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrrlrl (x : ℕ) (hl : 456 ≤ x) (hh : x < 473) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 464
  ·
    have hh := legacyResidueCheckslrrlrll (⟨x - 456, by omega⟩ : Fin 8)
    rwa [show 456 + (x - 456) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrrlrlr (⟨x - 464, by omega⟩ : Fin 9)
    rwa [show 464 + (x - 464) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrlrrl : ∀ x : Fin 9, legacyResiduesMatch (473 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrlrrr : ∀ x : Fin 9, legacyResiduesMatch (482 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrrlrr (x : ℕ) (hl : 473 ≤ x) (hh : x < 491) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 482
  ·
    have hh := legacyResidueCheckslrrlrrl (⟨x - 473, by omega⟩ : Fin 9)
    rwa [show 473 + (x - 473) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrrlrrr (⟨x - 482, by omega⟩ : Fin 9)
    rwa [show 482 + (x - 482) = x by omega] at hh

theorem legacyResidueCheckslrrlr (x : ℕ) (hl : 456 ≤ x) (hh : x < 491) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 473
  ·
    exact legacyResidueCheckslrrlrl x hl cut
  ·
    exact legacyResidueCheckslrrlrr x (by omega) hh

theorem legacyResidueCheckslrrl (x : ℕ) (hl : 421 ≤ x) (hh : x < 491) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 456
  ·
    exact legacyResidueCheckslrrll x hl cut
  ·
    exact legacyResidueCheckslrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrrlll : ∀ x : Fin 8, legacyResiduesMatch (491 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrrllr : ∀ x : Fin 9, legacyResiduesMatch (499 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrrrll (x : ℕ) (hl : 491 ≤ x) (hh : x < 508) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 499
  ·
    have hh := legacyResidueCheckslrrrlll (⟨x - 491, by omega⟩ : Fin 8)
    rwa [show 491 + (x - 491) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrrrllr (⟨x - 499, by omega⟩ : Fin 9)
    rwa [show 499 + (x - 499) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrrlrl : ∀ x : Fin 9, legacyResiduesMatch (508 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrrlrr : ∀ x : Fin 9, legacyResiduesMatch (517 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrrrlr (x : ℕ) (hl : 508 ≤ x) (hh : x < 526) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 517
  ·
    have hh := legacyResidueCheckslrrrlrl (⟨x - 508, by omega⟩ : Fin 9)
    rwa [show 508 + (x - 508) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrrrlrr (⟨x - 517, by omega⟩ : Fin 9)
    rwa [show 517 + (x - 517) = x by omega] at hh

theorem legacyResidueCheckslrrrl (x : ℕ) (hl : 491 ≤ x) (hh : x < 526) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 508
  ·
    exact legacyResidueCheckslrrrll x hl cut
  ·
    exact legacyResidueCheckslrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrrrll : ∀ x : Fin 9, legacyResiduesMatch (526 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrrrlr : ∀ x : Fin 9, legacyResiduesMatch (535 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrrrrl (x : ℕ) (hl : 526 ≤ x) (hh : x < 544) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 535
  ·
    have hh := legacyResidueCheckslrrrrll (⟨x - 526, by omega⟩ : Fin 9)
    rwa [show 526 + (x - 526) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrrrrlr (⟨x - 535, by omega⟩ : Fin 9)
    rwa [show 535 + (x - 535) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrrrrl : ∀ x : Fin 9, legacyResiduesMatch (544 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueCheckslrrrrrr : ∀ x : Fin 9, legacyResiduesMatch (553 + x.val) = true := by
  decide +kernel

theorem legacyResidueCheckslrrrrr (x : ℕ) (hl : 544 ≤ x) (hh : x < 562) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 553
  ·
    have hh := legacyResidueCheckslrrrrrl (⟨x - 544, by omega⟩ : Fin 9)
    rwa [show 544 + (x - 544) = x by omega] at hh
  ·
    have hh := legacyResidueCheckslrrrrrr (⟨x - 553, by omega⟩ : Fin 9)
    rwa [show 553 + (x - 553) = x by omega] at hh

theorem legacyResidueCheckslrrrr (x : ℕ) (hl : 526 ≤ x) (hh : x < 562) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 544
  ·
    exact legacyResidueCheckslrrrrl x hl cut
  ·
    exact legacyResidueCheckslrrrrr x (by omega) hh

theorem legacyResidueCheckslrrr (x : ℕ) (hl : 491 ≤ x) (hh : x < 562) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 526
  ·
    exact legacyResidueCheckslrrrl x hl cut
  ·
    exact legacyResidueCheckslrrrr x (by omega) hh

theorem legacyResidueCheckslrr (x : ℕ) (hl : 421 ≤ x) (hh : x < 562) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 491
  ·
    exact legacyResidueCheckslrrl x hl cut
  ·
    exact legacyResidueCheckslrrr x (by omega) hh

theorem legacyResidueCheckslr (x : ℕ) (hl : 281 ≤ x) (hh : x < 562) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 421
  ·
    exact legacyResidueCheckslrl x hl cut
  ·
    exact legacyResidueCheckslrr x (by omega) hh

theorem legacyResidueChecksl (x : ℕ) (hl : 0 ≤ x) (hh : x < 562) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 281
  ·
    exact legacyResidueChecksll x hl cut
  ·
    exact legacyResidueCheckslr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllllll : ∀ x : Fin 8, legacyResiduesMatch (562 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlllllr : ∀ x : Fin 9, legacyResiduesMatch (570 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlllll (x : ℕ) (hl : 562 ≤ x) (hh : x < 579) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 570
  ·
    have hh := legacyResidueChecksrllllll (⟨x - 562, by omega⟩ : Fin 8)
    rwa [show 562 + (x - 562) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlllllr (⟨x - 570, by omega⟩ : Fin 9)
    rwa [show 570 + (x - 570) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllllrl : ∀ x : Fin 9, legacyResiduesMatch (579 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllllrr : ∀ x : Fin 9, legacyResiduesMatch (588 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrllllr (x : ℕ) (hl : 579 ≤ x) (hh : x < 597) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 588
  ·
    have hh := legacyResidueChecksrllllrl (⟨x - 579, by omega⟩ : Fin 9)
    rwa [show 579 + (x - 579) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrllllrr (⟨x - 588, by omega⟩ : Fin 9)
    rwa [show 588 + (x - 588) = x by omega] at hh

theorem legacyResidueChecksrllll (x : ℕ) (hl : 562 ≤ x) (hh : x < 597) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 579
  ·
    exact legacyResidueChecksrlllll x hl cut
  ·
    exact legacyResidueChecksrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlllrll : ∀ x : Fin 8, legacyResiduesMatch (597 + x.val) = true := by
  decide +kernel

end JR13
