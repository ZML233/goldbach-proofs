import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyResiduesPart05

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrlrrr : ∀ x : Fin 9, legacyResiduesMatch (763 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlrlrr (x : ℕ) (hl : 754 ≤ x) (hh : x < 772) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 763
  ·
    have hh := legacyResidueChecksrlrlrrl (⟨x - 754, by omega⟩ : Fin 9)
    rwa [show 754 + (x - 754) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlrlrrr (⟨x - 763, by omega⟩ : Fin 9)
    rwa [show 763 + (x - 763) = x by omega] at hh

theorem legacyResidueChecksrlrlr (x : ℕ) (hl : 737 ≤ x) (hh : x < 772) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 754
  ·
    exact legacyResidueChecksrlrlrl x hl cut
  ·
    exact legacyResidueChecksrlrlrr x (by omega) hh

theorem legacyResidueChecksrlrl (x : ℕ) (hl : 702 ≤ x) (hh : x < 772) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 737
  ·
    exact legacyResidueChecksrlrll x hl cut
  ·
    exact legacyResidueChecksrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrrlll : ∀ x : Fin 8, legacyResiduesMatch (772 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrrllr : ∀ x : Fin 9, legacyResiduesMatch (780 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlrrll (x : ℕ) (hl : 772 ≤ x) (hh : x < 789) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 780
  ·
    have hh := legacyResidueChecksrlrrlll (⟨x - 772, by omega⟩ : Fin 8)
    rwa [show 772 + (x - 772) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlrrllr (⟨x - 780, by omega⟩ : Fin 9)
    rwa [show 780 + (x - 780) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrrlrl : ∀ x : Fin 9, legacyResiduesMatch (789 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrrlrr : ∀ x : Fin 9, legacyResiduesMatch (798 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlrrlr (x : ℕ) (hl : 789 ≤ x) (hh : x < 807) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 798
  ·
    have hh := legacyResidueChecksrlrrlrl (⟨x - 789, by omega⟩ : Fin 9)
    rwa [show 789 + (x - 789) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlrrlrr (⟨x - 798, by omega⟩ : Fin 9)
    rwa [show 798 + (x - 798) = x by omega] at hh

theorem legacyResidueChecksrlrrl (x : ℕ) (hl : 772 ≤ x) (hh : x < 807) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 789
  ·
    exact legacyResidueChecksrlrrll x hl cut
  ·
    exact legacyResidueChecksrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrrrll : ∀ x : Fin 9, legacyResiduesMatch (807 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrrrlr : ∀ x : Fin 9, legacyResiduesMatch (816 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlrrrl (x : ℕ) (hl : 807 ≤ x) (hh : x < 825) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 816
  ·
    have hh := legacyResidueChecksrlrrrll (⟨x - 807, by omega⟩ : Fin 9)
    rwa [show 807 + (x - 807) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlrrrlr (⟨x - 816, by omega⟩ : Fin 9)
    rwa [show 816 + (x - 816) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrrrrl : ∀ x : Fin 9, legacyResiduesMatch (825 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrlrrrrr : ∀ x : Fin 9, legacyResiduesMatch (834 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrlrrrr (x : ℕ) (hl : 825 ≤ x) (hh : x < 843) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 834
  ·
    have hh := legacyResidueChecksrlrrrrl (⟨x - 825, by omega⟩ : Fin 9)
    rwa [show 825 + (x - 825) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrlrrrrr (⟨x - 834, by omega⟩ : Fin 9)
    rwa [show 834 + (x - 834) = x by omega] at hh

theorem legacyResidueChecksrlrrr (x : ℕ) (hl : 807 ≤ x) (hh : x < 843) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 825
  ·
    exact legacyResidueChecksrlrrrl x hl cut
  ·
    exact legacyResidueChecksrlrrrr x (by omega) hh

theorem legacyResidueChecksrlrr (x : ℕ) (hl : 772 ≤ x) (hh : x < 843) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 807
  ·
    exact legacyResidueChecksrlrrl x hl cut
  ·
    exact legacyResidueChecksrlrrr x (by omega) hh

theorem legacyResidueChecksrlr (x : ℕ) (hl : 702 ≤ x) (hh : x < 843) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 772
  ·
    exact legacyResidueChecksrlrl x hl cut
  ·
    exact legacyResidueChecksrlrr x (by omega) hh

theorem legacyResidueChecksrl (x : ℕ) (hl : 562 ≤ x) (hh : x < 843) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 702
  ·
    exact legacyResidueChecksrll x hl cut
  ·
    exact legacyResidueChecksrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlllll : ∀ x : Fin 8, legacyResiduesMatch (843 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrllllr : ∀ x : Fin 9, legacyResiduesMatch (851 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrllll (x : ℕ) (hl : 843 ≤ x) (hh : x < 860) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 851
  ·
    have hh := legacyResidueChecksrrlllll (⟨x - 843, by omega⟩ : Fin 8)
    rwa [show 843 + (x - 843) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrllllr (⟨x - 851, by omega⟩ : Fin 9)
    rwa [show 851 + (x - 851) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlllrl : ∀ x : Fin 9, legacyResiduesMatch (860 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlllrr : ∀ x : Fin 9, legacyResiduesMatch (869 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrlllr (x : ℕ) (hl : 860 ≤ x) (hh : x < 878) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 869
  ·
    have hh := legacyResidueChecksrrlllrl (⟨x - 860, by omega⟩ : Fin 9)
    rwa [show 860 + (x - 860) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrlllrr (⟨x - 869, by omega⟩ : Fin 9)
    rwa [show 869 + (x - 869) = x by omega] at hh

theorem legacyResidueChecksrrlll (x : ℕ) (hl : 843 ≤ x) (hh : x < 878) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 860
  ·
    exact legacyResidueChecksrrllll x hl cut
  ·
    exact legacyResidueChecksrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrllrll : ∀ x : Fin 8, legacyResiduesMatch (878 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrllrlr : ∀ x : Fin 9, legacyResiduesMatch (886 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrllrl (x : ℕ) (hl : 878 ≤ x) (hh : x < 895) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 886
  ·
    have hh := legacyResidueChecksrrllrll (⟨x - 878, by omega⟩ : Fin 8)
    rwa [show 878 + (x - 878) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrllrlr (⟨x - 886, by omega⟩ : Fin 9)
    rwa [show 886 + (x - 886) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrllrrl : ∀ x : Fin 9, legacyResiduesMatch (895 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrllrrr : ∀ x : Fin 9, legacyResiduesMatch (904 + x.val) = true := by
  decide +kernel

end JR13
