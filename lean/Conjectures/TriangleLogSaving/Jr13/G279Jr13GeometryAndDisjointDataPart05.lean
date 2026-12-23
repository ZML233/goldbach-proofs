import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart04

namespace JR13
open Finset

theorem geometryChecksrlrlrl (x : ℕ) (hl : 740 ≤ x) (hh : x < 757) :
    checkGeometry x = true := by
  by_cases cut : x < 748
  ·
    have hh := geometryChecksrlrlrll (⟨x - 740, by omega⟩ : Fin 8)
    rwa [show 740 + (x - 740) = x by omega] at hh
  ·
    exact geometryChecksrlrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrlrrll : ∀ x : Fin 4, checkGeometry (757 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrlrrlr : ∀ x : Fin 5, checkGeometry (761 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrlrrl (x : ℕ) (hl : 757 ≤ x) (hh : x < 766) :
    checkGeometry x = true := by
  by_cases cut : x < 761
  ·
    have hh := geometryChecksrlrlrrll (⟨x - 757, by omega⟩ : Fin 4)
    rwa [show 757 + (x - 757) = x by omega] at hh
  ·
    have hh := geometryChecksrlrlrrlr (⟨x - 761, by omega⟩ : Fin 5)
    rwa [show 761 + (x - 761) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrlrrrl : ∀ x : Fin 4, checkGeometry (766 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrlrrrr : ∀ x : Fin 5, checkGeometry (770 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrlrrr (x : ℕ) (hl : 766 ≤ x) (hh : x < 775) :
    checkGeometry x = true := by
  by_cases cut : x < 770
  ·
    have hh := geometryChecksrlrlrrrl (⟨x - 766, by omega⟩ : Fin 4)
    rwa [show 766 + (x - 766) = x by omega] at hh
  ·
    have hh := geometryChecksrlrlrrrr (⟨x - 770, by omega⟩ : Fin 5)
    rwa [show 770 + (x - 770) = x by omega] at hh

theorem geometryChecksrlrlrr (x : ℕ) (hl : 757 ≤ x) (hh : x < 775) :
    checkGeometry x = true := by
  by_cases cut : x < 766
  ·
    exact geometryChecksrlrlrrl x hl cut
  ·
    exact geometryChecksrlrlrrr x (by omega) hh

theorem geometryChecksrlrlr (x : ℕ) (hl : 740 ≤ x) (hh : x < 775) :
    checkGeometry x = true := by
  by_cases cut : x < 757
  ·
    exact geometryChecksrlrlrl x hl cut
  ·
    exact geometryChecksrlrlrr x (by omega) hh

theorem geometryChecksrlrl (x : ℕ) (hl : 705 ≤ x) (hh : x < 775) :
    checkGeometry x = true := by
  by_cases cut : x < 740
  ·
    exact geometryChecksrlrll x hl cut
  ·
    exact geometryChecksrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrlll : ∀ x : Fin 8, checkGeometry (775 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrllrl : ∀ x : Fin 4, checkGeometry (783 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrllrr : ∀ x : Fin 5, checkGeometry (787 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrrllr (x : ℕ) (hl : 783 ≤ x) (hh : x < 792) :
    checkGeometry x = true := by
  by_cases cut : x < 787
  ·
    have hh := geometryChecksrlrrllrl (⟨x - 783, by omega⟩ : Fin 4)
    rwa [show 783 + (x - 783) = x by omega] at hh
  ·
    have hh := geometryChecksrlrrllrr (⟨x - 787, by omega⟩ : Fin 5)
    rwa [show 787 + (x - 787) = x by omega] at hh

theorem geometryChecksrlrrll (x : ℕ) (hl : 775 ≤ x) (hh : x < 792) :
    checkGeometry x = true := by
  by_cases cut : x < 783
  ·
    have hh := geometryChecksrlrrlll (⟨x - 775, by omega⟩ : Fin 8)
    rwa [show 775 + (x - 775) = x by omega] at hh
  ·
    exact geometryChecksrlrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrlrll : ∀ x : Fin 4, checkGeometry (792 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrlrlr : ∀ x : Fin 5, checkGeometry (796 + x.val) = true := by
  decide +kernel

end JR13
