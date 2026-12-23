import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart05

namespace JR13
open Finset

theorem geometryChecksrlrrlrl (x : ℕ) (hl : 792 ≤ x) (hh : x < 801) :
    checkGeometry x = true := by
  by_cases cut : x < 796
  ·
    have hh := geometryChecksrlrrlrll (⟨x - 792, by omega⟩ : Fin 4)
    rwa [show 792 + (x - 792) = x by omega] at hh
  ·
    have hh := geometryChecksrlrrlrlr (⟨x - 796, by omega⟩ : Fin 5)
    rwa [show 796 + (x - 796) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrlrrl : ∀ x : Fin 4, checkGeometry (801 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrlrrr : ∀ x : Fin 5, checkGeometry (805 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrrlrr (x : ℕ) (hl : 801 ≤ x) (hh : x < 810) :
    checkGeometry x = true := by
  by_cases cut : x < 805
  ·
    have hh := geometryChecksrlrrlrrl (⟨x - 801, by omega⟩ : Fin 4)
    rwa [show 801 + (x - 801) = x by omega] at hh
  ·
    have hh := geometryChecksrlrrlrrr (⟨x - 805, by omega⟩ : Fin 5)
    rwa [show 805 + (x - 805) = x by omega] at hh

theorem geometryChecksrlrrlr (x : ℕ) (hl : 792 ≤ x) (hh : x < 810) :
    checkGeometry x = true := by
  by_cases cut : x < 801
  ·
    exact geometryChecksrlrrlrl x hl cut
  ·
    exact geometryChecksrlrrlrr x (by omega) hh

theorem geometryChecksrlrrl (x : ℕ) (hl : 775 ≤ x) (hh : x < 810) :
    checkGeometry x = true := by
  by_cases cut : x < 792
  ·
    exact geometryChecksrlrrll x hl cut
  ·
    exact geometryChecksrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrrlll : ∀ x : Fin 4, checkGeometry (810 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrrllr : ∀ x : Fin 5, checkGeometry (814 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrrrll (x : ℕ) (hl : 810 ≤ x) (hh : x < 819) :
    checkGeometry x = true := by
  by_cases cut : x < 814
  ·
    have hh := geometryChecksrlrrrlll (⟨x - 810, by omega⟩ : Fin 4)
    rwa [show 810 + (x - 810) = x by omega] at hh
  ·
    have hh := geometryChecksrlrrrllr (⟨x - 814, by omega⟩ : Fin 5)
    rwa [show 814 + (x - 814) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrrlrl : ∀ x : Fin 4, checkGeometry (819 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrrlrr : ∀ x : Fin 5, checkGeometry (823 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrrrlr (x : ℕ) (hl : 819 ≤ x) (hh : x < 828) :
    checkGeometry x = true := by
  by_cases cut : x < 823
  ·
    have hh := geometryChecksrlrrrlrl (⟨x - 819, by omega⟩ : Fin 4)
    rwa [show 819 + (x - 819) = x by omega] at hh
  ·
    have hh := geometryChecksrlrrrlrr (⟨x - 823, by omega⟩ : Fin 5)
    rwa [show 823 + (x - 823) = x by omega] at hh

theorem geometryChecksrlrrrl (x : ℕ) (hl : 810 ≤ x) (hh : x < 828) :
    checkGeometry x = true := by
  by_cases cut : x < 819
  ·
    exact geometryChecksrlrrrll x hl cut
  ·
    exact geometryChecksrlrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrrrll : ∀ x : Fin 4, checkGeometry (828 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrrrlr : ∀ x : Fin 5, checkGeometry (832 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlrrrrl (x : ℕ) (hl : 828 ≤ x) (hh : x < 837) :
    checkGeometry x = true := by
  by_cases cut : x < 832
  ·
    have hh := geometryChecksrlrrrrll (⟨x - 828, by omega⟩ : Fin 4)
    rwa [show 828 + (x - 828) = x by omega] at hh
  ·
    have hh := geometryChecksrlrrrrlr (⟨x - 832, by omega⟩ : Fin 5)
    rwa [show 832 + (x - 832) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrrrrl : ∀ x : Fin 4, checkGeometry (837 + x.val) = true := by
  decide +kernel

end JR13
