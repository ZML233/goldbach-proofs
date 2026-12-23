import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart12

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlrlrr : ∀ x : Fin 5, checkGeometry (1035 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1035 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrlrlr (x : ℕ) (hl : 1031 ≤ x) (hh : x < 1040) :
    checkGeometry x = true := by
  by_cases cut : x < 1035
  ·
    have hh := geometryChecksrrrlrlrl (⟨x - 1031, by omega⟩ : Fin 4)
    rwa [show 1031 + (x - 1031) = x by omega] at hh
  ·
    have hh := geometryChecksrrrlrlrr (⟨x - 1035, by omega⟩ : Fin 5)
    rwa [show 1035 + (x - 1035) = x by omega] at hh

theorem geometryChecksrrrlrl (x : ℕ) (hl : 1022 ≤ x) (hh : x < 1040) :
    checkGeometry x = true := by
  by_cases cut : x < 1031
  ·
    exact geometryChecksrrrlrll x hl cut
  ·
    exact geometryChecksrrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlrrll : ∀ x : Fin 4, checkGeometry (1040 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1040 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlrrlr : ∀ x : Fin 5, checkGeometry (1044 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1044 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrlrrl (x : ℕ) (hl : 1040 ≤ x) (hh : x < 1049) :
    checkGeometry x = true := by
  by_cases cut : x < 1044
  ·
    have hh := geometryChecksrrrlrrll (⟨x - 1040, by omega⟩ : Fin 4)
    rwa [show 1040 + (x - 1040) = x by omega] at hh
  ·
    have hh := geometryChecksrrrlrrlr (⟨x - 1044, by omega⟩ : Fin 5)
    rwa [show 1044 + (x - 1044) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlrrrl : ∀ x : Fin 4, checkGeometry (1049 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1049 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlrrrr : ∀ x : Fin 5, checkGeometry (1053 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1053 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrlrrr (x : ℕ) (hl : 1049 ≤ x) (hh : x < 1058) :
    checkGeometry x = true := by
  by_cases cut : x < 1053
  ·
    have hh := geometryChecksrrrlrrrl (⟨x - 1049, by omega⟩ : Fin 4)
    rwa [show 1049 + (x - 1049) = x by omega] at hh
  ·
    have hh := geometryChecksrrrlrrrr (⟨x - 1053, by omega⟩ : Fin 5)
    rwa [show 1053 + (x - 1053) = x by omega] at hh

theorem geometryChecksrrrlrr (x : ℕ) (hl : 1040 ≤ x) (hh : x < 1058) :
    checkGeometry x = true := by
  by_cases cut : x < 1049
  ·
    exact geometryChecksrrrlrrl x hl cut
  ·
    exact geometryChecksrrrlrrr x (by omega) hh

theorem geometryChecksrrrlr (x : ℕ) (hl : 1022 ≤ x) (hh : x < 1058) :
    checkGeometry x = true := by
  by_cases cut : x < 1040
  ·
    exact geometryChecksrrrlrl x hl cut
  ·
    exact geometryChecksrrrlrr x (by omega) hh

theorem geometryChecksrrrl (x : ℕ) (hl : 987 ≤ x) (hh : x < 1058) :
    checkGeometry x = true := by
  by_cases cut : x < 1022
  ·
    exact geometryChecksrrrll x hl cut
  ·
    exact geometryChecksrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrlll : ∀ x : Fin 8, checkGeometry (1058 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 8, checkGeometryBits (1058 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrllrl : ∀ x : Fin 4, checkGeometry (1066 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1066 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

end JR13
