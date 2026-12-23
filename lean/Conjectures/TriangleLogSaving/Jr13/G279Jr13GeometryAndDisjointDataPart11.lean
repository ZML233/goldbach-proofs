import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart10

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrrrll : ∀ x : Fin 4, checkGeometry (969 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (969 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrrrlr : ∀ x : Fin 5, checkGeometry (973 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (973 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrlrrrl (x : ℕ) (hl : 969 ≤ x) (hh : x < 978) :
    checkGeometry x = true := by
  by_cases cut : x < 973
  ·
    have hh := geometryChecksrrlrrrll (⟨x - 969, by omega⟩ : Fin 4)
    rwa [show 969 + (x - 969) = x by omega] at hh
  ·
    have hh := geometryChecksrrlrrrlr (⟨x - 973, by omega⟩ : Fin 5)
    rwa [show 973 + (x - 973) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrrrrl : ∀ x : Fin 4, checkGeometry (978 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (978 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrrrrr : ∀ x : Fin 5, checkGeometry (982 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (982 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrlrrrr (x : ℕ) (hl : 978 ≤ x) (hh : x < 987) :
    checkGeometry x = true := by
  by_cases cut : x < 982
  ·
    have hh := geometryChecksrrlrrrrl (⟨x - 978, by omega⟩ : Fin 4)
    rwa [show 978 + (x - 978) = x by omega] at hh
  ·
    have hh := geometryChecksrrlrrrrr (⟨x - 982, by omega⟩ : Fin 5)
    rwa [show 982 + (x - 982) = x by omega] at hh

theorem geometryChecksrrlrrr (x : ℕ) (hl : 969 ≤ x) (hh : x < 987) :
    checkGeometry x = true := by
  by_cases cut : x < 978
  ·
    exact geometryChecksrrlrrrl x hl cut
  ·
    exact geometryChecksrrlrrrr x (by omega) hh

theorem geometryChecksrrlrr (x : ℕ) (hl : 951 ≤ x) (hh : x < 987) :
    checkGeometry x = true := by
  by_cases cut : x < 969
  ·
    exact geometryChecksrrlrrl x hl cut
  ·
    exact geometryChecksrrlrrr x (by omega) hh

theorem geometryChecksrrlr (x : ℕ) (hl : 916 ≤ x) (hh : x < 987) :
    checkGeometry x = true := by
  by_cases cut : x < 951
  ·
    exact geometryChecksrrlrl x hl cut
  ·
    exact geometryChecksrrlrr x (by omega) hh

theorem geometryChecksrrl (x : ℕ) (hl : 846 ≤ x) (hh : x < 987) :
    checkGeometry x = true := by
  by_cases cut : x < 916
  ·
    exact geometryChecksrrll x hl cut
  ·
    exact geometryChecksrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrllll : ∀ x : Fin 8, checkGeometry (987 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 8, checkGeometryBits (987 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlllrl : ∀ x : Fin 4, checkGeometry (995 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (995 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrrlllrr : ∀ x : Fin 5, checkGeometry (999 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (999 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrrlllr (x : ℕ) (hl : 995 ≤ x) (hh : x < 1004) :
    checkGeometry x = true := by
  by_cases cut : x < 999
  ·
    have hh := geometryChecksrrrlllrl (⟨x - 995, by omega⟩ : Fin 4)
    rwa [show 995 + (x - 995) = x by omega] at hh
  ·
    have hh := geometryChecksrrrlllrr (⟨x - 999, by omega⟩ : Fin 5)
    rwa [show 999 + (x - 999) = x by omega] at hh

end JR13
