import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart03

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrllll : ∀ x : Fin 8, checkGeometry (705 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrlllrl : ∀ x : Fin 4, checkGeometry (713 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrlllrr : ∀ x : Fin 5, checkGeometry (717 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrlllr (x : ℕ) (hl : 713 ≤ x) (hh : x < 722) :
    checkGeometry x = true := by
  by_cases cut : x < 717
  ·
    have hh := geometryChecksrlrlllrl (⟨x - 713, by omega⟩ : Fin 4)
    rwa [show 713 + (x - 713) = x by omega] at hh
  ·
    have hh := geometryChecksrlrlllrr (⟨x - 717, by omega⟩ : Fin 5)
    rwa [show 717 + (x - 717) = x by omega] at hh

theorem geometryChecksrlrlll (x : ℕ) (hl : 705 ≤ x) (hh : x < 722) :
    checkGeometry x = true := by
  by_cases cut : x < 713
  ·
    have hh := geometryChecksrlrllll (⟨x - 705, by omega⟩ : Fin 8)
    rwa [show 705 + (x - 705) = x by omega] at hh
  ·
    exact geometryChecksrlrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrllrll : ∀ x : Fin 4, checkGeometry (722 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrllrlr : ∀ x : Fin 5, checkGeometry (726 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrllrl (x : ℕ) (hl : 722 ≤ x) (hh : x < 731) :
    checkGeometry x = true := by
  by_cases cut : x < 726
  ·
    have hh := geometryChecksrlrllrll (⟨x - 722, by omega⟩ : Fin 4)
    rwa [show 722 + (x - 722) = x by omega] at hh
  ·
    have hh := geometryChecksrlrllrlr (⟨x - 726, by omega⟩ : Fin 5)
    rwa [show 726 + (x - 726) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrllrrl : ∀ x : Fin 4, checkGeometry (731 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrllrrr : ∀ x : Fin 5, checkGeometry (735 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrllrr (x : ℕ) (hl : 731 ≤ x) (hh : x < 740) :
    checkGeometry x = true := by
  by_cases cut : x < 735
  ·
    have hh := geometryChecksrlrllrrl (⟨x - 731, by omega⟩ : Fin 4)
    rwa [show 731 + (x - 731) = x by omega] at hh
  ·
    have hh := geometryChecksrlrllrrr (⟨x - 735, by omega⟩ : Fin 5)
    rwa [show 735 + (x - 735) = x by omega] at hh

theorem geometryChecksrlrllr (x : ℕ) (hl : 722 ≤ x) (hh : x < 740) :
    checkGeometry x = true := by
  by_cases cut : x < 731
  ·
    exact geometryChecksrlrllrl x hl cut
  ·
    exact geometryChecksrlrllrr x (by omega) hh

theorem geometryChecksrlrll (x : ℕ) (hl : 705 ≤ x) (hh : x < 740) :
    checkGeometry x = true := by
  by_cases cut : x < 722
  ·
    exact geometryChecksrlrlll x hl cut
  ·
    exact geometryChecksrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrlrll : ∀ x : Fin 8, checkGeometry (740 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrlrlrl : ∀ x : Fin 4, checkGeometry (748 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrlrlrr : ∀ x : Fin 5, checkGeometry (752 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrlrlr (x : ℕ) (hl : 748 ≤ x) (hh : x < 757) :
    checkGeometry x = true := by
  by_cases cut : x < 752
  ·
    have hh := geometryChecksrlrlrlrl (⟨x - 748, by omega⟩ : Fin 4)
    rwa [show 748 + (x - 748) = x by omega] at hh
  ·
    have hh := geometryChecksrlrlrlrr (⟨x - 752, by omega⟩ : Fin 5)
    rwa [show 752 + (x - 752) = x by omega] at hh

end JR13
