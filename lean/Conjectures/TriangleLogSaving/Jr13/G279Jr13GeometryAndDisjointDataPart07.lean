import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart06

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlrrrrrr : ∀ x : Fin 5, checkGeometry (841 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (841 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrlrrrrr (x : ℕ) (hl : 837 ≤ x) (hh : x < 846) :
    checkGeometry x = true := by
  by_cases cut : x < 841
  ·
    have hh := geometryChecksrlrrrrrl (⟨x - 837, by omega⟩ : Fin 4)
    rwa [show 837 + (x - 837) = x by omega] at hh
  ·
    have hh := geometryChecksrlrrrrrr (⟨x - 841, by omega⟩ : Fin 5)
    rwa [show 841 + (x - 841) = x by omega] at hh

theorem geometryChecksrlrrrr (x : ℕ) (hl : 828 ≤ x) (hh : x < 846) :
    checkGeometry x = true := by
  by_cases cut : x < 837
  ·
    exact geometryChecksrlrrrrl x hl cut
  ·
    exact geometryChecksrlrrrrr x (by omega) hh

theorem geometryChecksrlrrr (x : ℕ) (hl : 810 ≤ x) (hh : x < 846) :
    checkGeometry x = true := by
  by_cases cut : x < 828
  ·
    exact geometryChecksrlrrrl x hl cut
  ·
    exact geometryChecksrlrrrr x (by omega) hh

theorem geometryChecksrlrr (x : ℕ) (hl : 775 ≤ x) (hh : x < 846) :
    checkGeometry x = true := by
  by_cases cut : x < 810
  ·
    exact geometryChecksrlrrl x hl cut
  ·
    exact geometryChecksrlrrr x (by omega) hh

theorem geometryChecksrlr (x : ℕ) (hl : 705 ≤ x) (hh : x < 846) :
    checkGeometry x = true := by
  by_cases cut : x < 775
  ·
    exact geometryChecksrlrl x hl cut
  ·
    exact geometryChecksrlrr x (by omega) hh

theorem geometryChecksrl (x : ℕ) (hl : 564 ≤ x) (hh : x < 846) :
    checkGeometry x = true := by
  by_cases cut : x < 705
  ·
    exact geometryChecksrll x hl cut
  ·
    exact geometryChecksrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlllll : ∀ x : Fin 8, checkGeometry (846 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 8, checkGeometryBits (846 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrllllrl : ∀ x : Fin 4, checkGeometry (854 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (854 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrllllrr : ∀ x : Fin 5, checkGeometry (858 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (858 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrllllr (x : ℕ) (hl : 854 ≤ x) (hh : x < 863) :
    checkGeometry x = true := by
  by_cases cut : x < 858
  ·
    have hh := geometryChecksrrllllrl (⟨x - 854, by omega⟩ : Fin 4)
    rwa [show 854 + (x - 854) = x by omega] at hh
  ·
    have hh := geometryChecksrrllllrr (⟨x - 858, by omega⟩ : Fin 5)
    rwa [show 858 + (x - 858) = x by omega] at hh

theorem geometryChecksrrllll (x : ℕ) (hl : 846 ≤ x) (hh : x < 863) :
    checkGeometry x = true := by
  by_cases cut : x < 854
  ·
    have hh := geometryChecksrrlllll (⟨x - 846, by omega⟩ : Fin 8)
    rwa [show 846 + (x - 846) = x by omega] at hh
  ·
    exact geometryChecksrrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlllrll : ∀ x : Fin 4, checkGeometry (863 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (863 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlllrlr : ∀ x : Fin 5, checkGeometry (867 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (867 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

end JR13
