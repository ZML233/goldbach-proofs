import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart11

namespace JR13
open Finset

theorem geometryChecksrrrlll (x : ℕ) (hl : 987 ≤ x) (hh : x < 1004) :
    checkGeometry x = true := by
  by_cases cut : x < 995
  ·
    have hh := geometryChecksrrrllll (⟨x - 987, by omega⟩ : Fin 8)
    rwa [show 987 + (x - 987) = x by omega] at hh
  ·
    exact geometryChecksrrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrllrll : ∀ x : Fin 4, checkGeometry (1004 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1004 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrllrlr : ∀ x : Fin 5, checkGeometry (1008 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1008 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrllrl (x : ℕ) (hl : 1004 ≤ x) (hh : x < 1013) :
    checkGeometry x = true := by
  by_cases cut : x < 1008
  ·
    have hh := geometryChecksrrrllrll (⟨x - 1004, by omega⟩ : Fin 4)
    rwa [show 1004 + (x - 1004) = x by omega] at hh
  ·
    have hh := geometryChecksrrrllrlr (⟨x - 1008, by omega⟩ : Fin 5)
    rwa [show 1008 + (x - 1008) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrllrrl : ∀ x : Fin 4, checkGeometry (1013 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1013 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrllrrr : ∀ x : Fin 5, checkGeometry (1017 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1017 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrllrr (x : ℕ) (hl : 1013 ≤ x) (hh : x < 1022) :
    checkGeometry x = true := by
  by_cases cut : x < 1017
  ·
    have hh := geometryChecksrrrllrrl (⟨x - 1013, by omega⟩ : Fin 4)
    rwa [show 1013 + (x - 1013) = x by omega] at hh
  ·
    have hh := geometryChecksrrrllrrr (⟨x - 1017, by omega⟩ : Fin 5)
    rwa [show 1017 + (x - 1017) = x by omega] at hh

theorem geometryChecksrrrllr (x : ℕ) (hl : 1004 ≤ x) (hh : x < 1022) :
    checkGeometry x = true := by
  by_cases cut : x < 1013
  ·
    exact geometryChecksrrrllrl x hl cut
  ·
    exact geometryChecksrrrllrr x (by omega) hh

theorem geometryChecksrrrll (x : ℕ) (hl : 987 ≤ x) (hh : x < 1022) :
    checkGeometry x = true := by
  by_cases cut : x < 1004
  ·
    exact geometryChecksrrrlll x hl cut
  ·
    exact geometryChecksrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlrlll : ∀ x : Fin 4, checkGeometry (1022 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1022 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlrllr : ∀ x : Fin 5, checkGeometry (1026 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1026 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrlrll (x : ℕ) (hl : 1022 ≤ x) (hh : x < 1031) :
    checkGeometry x = true := by
  by_cases cut : x < 1026
  ·
    have hh := geometryChecksrrrlrlll (⟨x - 1022, by omega⟩ : Fin 4)
    rwa [show 1022 + (x - 1022) = x by omega] at hh
  ·
    have hh := geometryChecksrrrlrllr (⟨x - 1026, by omega⟩ : Fin 5)
    rwa [show 1026 + (x - 1026) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlrlrl : ∀ x : Fin 4, checkGeometry (1031 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1031 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

end JR13
