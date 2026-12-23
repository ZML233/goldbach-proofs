import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyResiduesPart04

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlllrlr : ∀ x : Fin 9, legacyResiduesMatch (605 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlllrl (x : ℕ) (hl : 597 ≤ x) (hh : x < 614) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 605
  ·
    have hh := legacyResidueChecksrlllrll (⟨x - 597, by omega⟩ : Fin 8)
    rwa [show 597 + (x - 597) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlllrlr (⟨x - 605, by omega⟩ : Fin 9)
    rwa [show 605 + (x - 605) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlllrrl : ∀ x : Fin 9, legacyResiduesMatch (614 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlllrrr : ∀ x : Fin 9, legacyResiduesMatch (623 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlllrr (x : ℕ) (hl : 614 ≤ x) (hh : x < 632) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 623
  ·
    have hh := legacyResidueChecksrlllrrl (⟨x - 614, by omega⟩ : Fin 9)
    rwa [show 614 + (x - 614) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlllrrr (⟨x - 623, by omega⟩ : Fin 9)
    rwa [show 623 + (x - 623) = x by omega] at hh

theorem legacyResidueChecksrlllr (x : ℕ) (hl : 597 ≤ x) (hh : x < 632) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 614
  ·
    exact legacyResidueChecksrlllrl x hl cut
  ·
    exact legacyResidueChecksrlllrr x (by omega) hh

theorem legacyResidueChecksrlll (x : ℕ) (hl : 562 ≤ x) (hh : x < 632) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 597
  ·
    exact legacyResidueChecksrllll x hl cut
  ·
    exact legacyResidueChecksrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllrlll : ∀ x : Fin 8, legacyResiduesMatch (632 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllrllr : ∀ x : Fin 9, legacyResiduesMatch (640 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrllrll (x : ℕ) (hl : 632 ≤ x) (hh : x < 649) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 640
  ·
    have hh := legacyResidueChecksrllrlll (⟨x - 632, by omega⟩ : Fin 8)
    rwa [show 632 + (x - 632) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrllrllr (⟨x - 640, by omega⟩ : Fin 9)
    rwa [show 640 + (x - 640) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllrlrl : ∀ x : Fin 9, legacyResiduesMatch (649 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllrlrr : ∀ x : Fin 9, legacyResiduesMatch (658 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrllrlr (x : ℕ) (hl : 649 ≤ x) (hh : x < 667) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 658
  ·
    have hh := legacyResidueChecksrllrlrl (⟨x - 649, by omega⟩ : Fin 9)
    rwa [show 649 + (x - 649) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrllrlrr (⟨x - 658, by omega⟩ : Fin 9)
    rwa [show 658 + (x - 658) = x by omega] at hh

theorem legacyResidueChecksrllrl (x : ℕ) (hl : 632 ≤ x) (hh : x < 667) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 649
  ·
    exact legacyResidueChecksrllrll x hl cut
  ·
    exact legacyResidueChecksrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllrrll : ∀ x : Fin 8, legacyResiduesMatch (667 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllrrlr : ∀ x : Fin 9, legacyResiduesMatch (675 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrllrrl (x : ℕ) (hl : 667 ≤ x) (hh : x < 684) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 675
  ·
    have hh := legacyResidueChecksrllrrll (⟨x - 667, by omega⟩ : Fin 8)
    rwa [show 667 + (x - 667) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrllrrlr (⟨x - 675, by omega⟩ : Fin 9)
    rwa [show 675 + (x - 675) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllrrrl : ∀ x : Fin 9, legacyResiduesMatch (684 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrllrrrr : ∀ x : Fin 9, legacyResiduesMatch (693 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrllrrr (x : ℕ) (hl : 684 ≤ x) (hh : x < 702) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 693
  ·
    have hh := legacyResidueChecksrllrrrl (⟨x - 684, by omega⟩ : Fin 9)
    rwa [show 684 + (x - 684) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrllrrrr (⟨x - 693, by omega⟩ : Fin 9)
    rwa [show 693 + (x - 693) = x by omega] at hh

theorem legacyResidueChecksrllrr (x : ℕ) (hl : 667 ≤ x) (hh : x < 702) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 684
  ·
    exact legacyResidueChecksrllrrl x hl cut
  ·
    exact legacyResidueChecksrllrrr x (by omega) hh

theorem legacyResidueChecksrllr (x : ℕ) (hl : 632 ≤ x) (hh : x < 702) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 667
  ·
    exact legacyResidueChecksrllrl x hl cut
  ·
    exact legacyResidueChecksrllrr x (by omega) hh

theorem legacyResidueChecksrll (x : ℕ) (hl : 562 ≤ x) (hh : x < 702) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 632
  ·
    exact legacyResidueChecksrlll x hl cut
  ·
    exact legacyResidueChecksrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrllll : ∀ x : Fin 8, legacyResiduesMatch (702 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrlllr : ∀ x : Fin 9, legacyResiduesMatch (710 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlrlll (x : ℕ) (hl : 702 ≤ x) (hh : x < 719) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 710
  ·
    have hh := legacyResidueChecksrlrllll (⟨x - 702, by omega⟩ : Fin 8)
    rwa [show 702 + (x - 702) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlrlllr (⟨x - 710, by omega⟩ : Fin 9)
    rwa [show 710 + (x - 710) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrllrl : ∀ x : Fin 9, legacyResiduesMatch (719 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrllrr : ∀ x : Fin 9, legacyResiduesMatch (728 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlrllr (x : ℕ) (hl : 719 ≤ x) (hh : x < 737) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 728
  ·
    have hh := legacyResidueChecksrlrllrl (⟨x - 719, by omega⟩ : Fin 9)
    rwa [show 719 + (x - 719) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlrllrr (⟨x - 728, by omega⟩ : Fin 9)
    rwa [show 728 + (x - 728) = x by omega] at hh

theorem legacyResidueChecksrlrll (x : ℕ) (hl : 702 ≤ x) (hh : x < 737) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 719
  ·
    exact legacyResidueChecksrlrlll x hl cut
  ·
    exact legacyResidueChecksrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrlrll : ∀ x : Fin 8, legacyResiduesMatch (737 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrlrlr : ∀ x : Fin 9, legacyResiduesMatch (745 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlrlrl (x : ℕ) (hl : 737 ≤ x) (hh : x < 754) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 745
  ·
    have hh := legacyResidueChecksrlrlrll (⟨x - 737, by omega⟩ : Fin 8)
    rwa [show 737 + (x - 737) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlrlrlr (⟨x - 745, by omega⟩ : Fin 9)
    rwa [show 745 + (x - 745) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrlrrl : ∀ x : Fin 9, legacyResiduesMatch (754 + x.val) = true := by
  decide +kernel

end JR13
