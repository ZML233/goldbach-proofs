import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart07

namespace JR13
open Finset

theorem geometryChecksrrlllrl (x : ℕ) (hl : 863 ≤ x) (hh : x < 872) :
    checkGeometry x = true := by
  by_cases cut : x < 867
  ·
    have hh := geometryChecksrrlllrll (⟨x - 863, by omega⟩ : Fin 4)
    rwa [show 863 + (x - 863) = x by omega] at hh
  ·
    have hh := geometryChecksrrlllrlr (⟨x - 867, by omega⟩ : Fin 5)
    rwa [show 867 + (x - 867) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlllrrl : ∀ x : Fin 4, checkGeometry (872 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (872 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlllrrr : ∀ x : Fin 5, checkGeometry (876 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (876 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrlllrr (x : ℕ) (hl : 872 ≤ x) (hh : x < 881) :
    checkGeometry x = true := by
  by_cases cut : x < 876
  ·
    have hh := geometryChecksrrlllrrl (⟨x - 872, by omega⟩ : Fin 4)
    rwa [show 872 + (x - 872) = x by omega] at hh
  ·
    have hh := geometryChecksrrlllrrr (⟨x - 876, by omega⟩ : Fin 5)
    rwa [show 876 + (x - 876) = x by omega] at hh

theorem geometryChecksrrlllr (x : ℕ) (hl : 863 ≤ x) (hh : x < 881) :
    checkGeometry x = true := by
  by_cases cut : x < 872
  ·
    exact geometryChecksrrlllrl x hl cut
  ·
    exact geometryChecksrrlllrr x (by omega) hh

theorem geometryChecksrrlll (x : ℕ) (hl : 846 ≤ x) (hh : x < 881) :
    checkGeometry x = true := by
  by_cases cut : x < 863
  ·
    exact geometryChecksrrllll x hl cut
  ·
    exact geometryChecksrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrllrll : ∀ x : Fin 8, checkGeometry (881 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 8, checkGeometryBits (881 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrllrlrl : ∀ x : Fin 4, checkGeometry (889 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (889 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrllrlrr : ∀ x : Fin 5, checkGeometry (893 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (893 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrllrlr (x : ℕ) (hl : 889 ≤ x) (hh : x < 898) :
    checkGeometry x = true := by
  by_cases cut : x < 893
  ·
    have hh := geometryChecksrrllrlrl (⟨x - 889, by omega⟩ : Fin 4)
    rwa [show 889 + (x - 889) = x by omega] at hh
  ·
    have hh := geometryChecksrrllrlrr (⟨x - 893, by omega⟩ : Fin 5)
    rwa [show 893 + (x - 893) = x by omega] at hh

theorem geometryChecksrrllrl (x : ℕ) (hl : 881 ≤ x) (hh : x < 898) :
    checkGeometry x = true := by
  by_cases cut : x < 889
  ·
    have hh := geometryChecksrrllrll (⟨x - 881, by omega⟩ : Fin 8)
    rwa [show 881 + (x - 881) = x by omega] at hh
  ·
    exact geometryChecksrrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrllrrll : ∀ x : Fin 4, checkGeometry (898 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (898 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrllrrlr : ∀ x : Fin 5, checkGeometry (902 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (902 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

end JR13
