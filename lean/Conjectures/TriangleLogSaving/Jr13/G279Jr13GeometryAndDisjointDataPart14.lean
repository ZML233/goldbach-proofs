import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart13

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrllrr : ∀ x : Fin 5, checkGeometry (1070 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1070 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrrllr (x : ℕ) (hl : 1066 ≤ x) (hh : x < 1075) :
    checkGeometry x = true := by
  by_cases cut : x < 1070
  ·
    have hh := geometryChecksrrrrllrl (⟨x - 1066, by omega⟩ : Fin 4)
    rwa [show 1066 + (x - 1066) = x by omega] at hh
  ·
    have hh := geometryChecksrrrrllrr (⟨x - 1070, by omega⟩ : Fin 5)
    rwa [show 1070 + (x - 1070) = x by omega] at hh

theorem geometryChecksrrrrll (x : ℕ) (hl : 1058 ≤ x) (hh : x < 1075) :
    checkGeometry x = true := by
  by_cases cut : x < 1066
  ·
    have hh := geometryChecksrrrrlll (⟨x - 1058, by omega⟩ : Fin 8)
    rwa [show 1058 + (x - 1058) = x by omega] at hh
  ·
    exact geometryChecksrrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrlrll : ∀ x : Fin 4, checkGeometry (1075 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1075 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrlrlr : ∀ x : Fin 5, checkGeometry (1079 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1079 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrrlrl (x : ℕ) (hl : 1075 ≤ x) (hh : x < 1084) :
    checkGeometry x = true := by
  by_cases cut : x < 1079
  ·
    have hh := geometryChecksrrrrlrll (⟨x - 1075, by omega⟩ : Fin 4)
    rwa [show 1075 + (x - 1075) = x by omega] at hh
  ·
    have hh := geometryChecksrrrrlrlr (⟨x - 1079, by omega⟩ : Fin 5)
    rwa [show 1079 + (x - 1079) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrlrrl : ∀ x : Fin 4, checkGeometry (1084 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1084 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrlrrr : ∀ x : Fin 5, checkGeometry (1088 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1088 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrrlrr (x : ℕ) (hl : 1084 ≤ x) (hh : x < 1093) :
    checkGeometry x = true := by
  by_cases cut : x < 1088
  ·
    have hh := geometryChecksrrrrlrrl (⟨x - 1084, by omega⟩ : Fin 4)
    rwa [show 1084 + (x - 1084) = x by omega] at hh
  ·
    have hh := geometryChecksrrrrlrrr (⟨x - 1088, by omega⟩ : Fin 5)
    rwa [show 1088 + (x - 1088) = x by omega] at hh

theorem geometryChecksrrrrlr (x : ℕ) (hl : 1075 ≤ x) (hh : x < 1093) :
    checkGeometry x = true := by
  by_cases cut : x < 1084
  ·
    exact geometryChecksrrrrlrl x hl cut
  ·
    exact geometryChecksrrrrlrr x (by omega) hh

theorem geometryChecksrrrrl (x : ℕ) (hl : 1058 ≤ x) (hh : x < 1093) :
    checkGeometry x = true := by
  by_cases cut : x < 1075
  ·
    exact geometryChecksrrrrll x hl cut
  ·
    exact geometryChecksrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrrlll : ∀ x : Fin 4, checkGeometry (1093 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (1093 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrrrllr : ∀ x : Fin 5, checkGeometry (1097 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (1097 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

end JR13
