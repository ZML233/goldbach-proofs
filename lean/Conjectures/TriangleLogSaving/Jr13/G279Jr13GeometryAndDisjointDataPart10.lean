import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart09

namespace JR13
open Finset

theorem geometryChecksrrlrlrl (x : ℕ) (hl : 933 ≤ x) (hh : x < 942) :
    checkGeometry x = true := by
  by_cases cut : x < 937
  ·
    have hh := geometryChecksrrlrlrll (⟨x - 933, by omega⟩ : Fin 4)
    rwa [show 933 + (x - 933) = x by omega] at hh
  ·
    have hh := geometryChecksrrlrlrlr (⟨x - 937, by omega⟩ : Fin 5)
    rwa [show 937 + (x - 937) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrlrrl : ∀ x : Fin 4, checkGeometry (942 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (942 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrlrrr : ∀ x : Fin 5, checkGeometry (946 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (946 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrlrlrr (x : ℕ) (hl : 942 ≤ x) (hh : x < 951) :
    checkGeometry x = true := by
  by_cases cut : x < 946
  ·
    have hh := geometryChecksrrlrlrrl (⟨x - 942, by omega⟩ : Fin 4)
    rwa [show 942 + (x - 942) = x by omega] at hh
  ·
    have hh := geometryChecksrrlrlrrr (⟨x - 946, by omega⟩ : Fin 5)
    rwa [show 946 + (x - 946) = x by omega] at hh

theorem geometryChecksrrlrlr (x : ℕ) (hl : 933 ≤ x) (hh : x < 951) :
    checkGeometry x = true := by
  by_cases cut : x < 942
  ·
    exact geometryChecksrrlrlrl x hl cut
  ·
    exact geometryChecksrrlrlrr x (by omega) hh

theorem geometryChecksrrlrl (x : ℕ) (hl : 916 ≤ x) (hh : x < 951) :
    checkGeometry x = true := by
  by_cases cut : x < 933
  ·
    exact geometryChecksrrlrll x hl cut
  ·
    exact geometryChecksrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrrlll : ∀ x : Fin 4, checkGeometry (951 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (951 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrrllr : ∀ x : Fin 5, checkGeometry (955 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (955 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrlrrll (x : ℕ) (hl : 951 ≤ x) (hh : x < 960) :
    checkGeometry x = true := by
  by_cases cut : x < 955
  ·
    have hh := geometryChecksrrlrrlll (⟨x - 951, by omega⟩ : Fin 4)
    rwa [show 951 + (x - 951) = x by omega] at hh
  ·
    have hh := geometryChecksrrlrrllr (⟨x - 955, by omega⟩ : Fin 5)
    rwa [show 955 + (x - 955) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrrlrl : ∀ x : Fin 4, checkGeometry (960 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (960 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrrlrr : ∀ x : Fin 5, checkGeometry (964 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (964 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrlrrlr (x : ℕ) (hl : 960 ≤ x) (hh : x < 969) :
    checkGeometry x = true := by
  by_cases cut : x < 964
  ·
    have hh := geometryChecksrrlrrlrl (⟨x - 960, by omega⟩ : Fin 4)
    rwa [show 960 + (x - 960) = x by omega] at hh
  ·
    have hh := geometryChecksrrlrrlrr (⟨x - 964, by omega⟩ : Fin 5)
    rwa [show 964 + (x - 964) = x by omega] at hh

theorem geometryChecksrrlrrl (x : ℕ) (hl : 951 ≤ x) (hh : x < 969) :
    checkGeometry x = true := by
  by_cases cut : x < 960
  ·
    exact geometryChecksrrlrrll x hl cut
  ·
    exact geometryChecksrrlrrlr x (by omega) hh

end JR13
