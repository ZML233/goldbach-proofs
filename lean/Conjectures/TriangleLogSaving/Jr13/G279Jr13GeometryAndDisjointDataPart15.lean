import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart14

namespace JR13
open Finset

theorem geometryChecksrrrrrll (x : ℕ) (hl : 1093 ≤ x) (hh : x < 1102) :
    checkGeometry x = true := by
  by_cases cut : x < 1097
  ·
    have hh := geometryChecksrrrrrlll (⟨x - 1093, by omega⟩ : Fin 4)
    rwa [show 1093 + (x - 1093) = x by omega] at hh
  ·
    have hh := geometryChecksrrrrrllr (⟨x - 1097, by omega⟩ : Fin 5)
    rwa [show 1097 + (x - 1097) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrrlrl : ∀ x : Fin 4, checkGeometry (1102 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1102 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrrlrr : ∀ x : Fin 5, checkGeometry (1106 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1106 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrrrlr (x : ℕ) (hl : 1102 ≤ x) (hh : x < 1111) :
    checkGeometry x = true := by
  by_cases cut : x < 1106
  ·
    have hh := geometryChecksrrrrrlrl (⟨x - 1102, by omega⟩ : Fin 4)
    rwa [show 1102 + (x - 1102) = x by omega] at hh
  ·
    have hh := geometryChecksrrrrrlrr (⟨x - 1106, by omega⟩ : Fin 5)
    rwa [show 1106 + (x - 1106) = x by omega] at hh

theorem geometryChecksrrrrrl (x : ℕ) (hl : 1093 ≤ x) (hh : x < 1111) :
    checkGeometry x = true := by
  by_cases cut : x < 1102
  ·
    exact geometryChecksrrrrrll x hl cut
  ·
    exact geometryChecksrrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrrrll : ∀ x : Fin 4, checkGeometry (1111 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1111 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrrrlr : ∀ x : Fin 5, checkGeometry (1115 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1115 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrrrrl (x : ℕ) (hl : 1111 ≤ x) (hh : x < 1120) :
    checkGeometry x = true := by
  by_cases cut : x < 1115
  ·
    have hh := geometryChecksrrrrrrll (⟨x - 1111, by omega⟩ : Fin 4)
    rwa [show 1111 + (x - 1111) = x by omega] at hh
  ·
    have hh := geometryChecksrrrrrrlr (⟨x - 1115, by omega⟩ : Fin 5)
    rwa [show 1115 + (x - 1115) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrrrrl : ∀ x : Fin 4, checkGeometry (1120 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1120 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrrrrr : ∀ x : Fin 5, checkGeometry (1124 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1124 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrrrrr (x : ℕ) (hl : 1120 ≤ x) (hh : x < 1129) :
    checkGeometry x = true := by
  by_cases cut : x < 1124
  ·
    have hh := geometryChecksrrrrrrrl (⟨x - 1120, by omega⟩ : Fin 4)
    rwa [show 1120 + (x - 1120) = x by omega] at hh
  ·
    have hh := geometryChecksrrrrrrrr (⟨x - 1124, by omega⟩ : Fin 5)
    rwa [show 1124 + (x - 1124) = x by omega] at hh

theorem geometryChecksrrrrrr (x : ℕ) (hl : 1111 ≤ x) (hh : x < 1129) :
    checkGeometry x = true := by
  by_cases cut : x < 1120
  ·
    exact geometryChecksrrrrrrl x hl cut
  ·
    exact geometryChecksrrrrrrr x (by omega) hh

theorem geometryChecksrrrrr (x : ℕ) (hl : 1093 ≤ x) (hh : x < 1129) :
    checkGeometry x = true := by
  by_cases cut : x < 1111
  ·
    exact geometryChecksrrrrrl x hl cut
  ·
    exact geometryChecksrrrrrr x (by omega) hh

end JR13
