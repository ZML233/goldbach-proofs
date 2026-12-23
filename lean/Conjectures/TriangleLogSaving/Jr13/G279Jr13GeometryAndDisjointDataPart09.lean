import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart08

namespace JR13
open Finset

theorem geometryChecksrrllrrl (x : ℕ) (hl : 898 ≤ x) (hh : x < 907) :
    checkGeometry x = true := by
  by_cases cut : x < 902
  ·
    have hh := geometryChecksrrllrrll (⟨x - 898, by omega⟩ : Fin 4)
    rwa [show 898 + (x - 898) = x by omega] at hh
  ·
    have hh := geometryChecksrrllrrlr (⟨x - 902, by omega⟩ : Fin 5)
    rwa [show 902 + (x - 902) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrllrrrl : ∀ x : Fin 4, checkGeometry (907 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (907 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrllrrrr : ∀ x : Fin 5, checkGeometry (911 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (911 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrllrrr (x : ℕ) (hl : 907 ≤ x) (hh : x < 916) :
    checkGeometry x = true := by
  by_cases cut : x < 911
  ·
    have hh := geometryChecksrrllrrrl (⟨x - 907, by omega⟩ : Fin 4)
    rwa [show 907 + (x - 907) = x by omega] at hh
  ·
    have hh := geometryChecksrrllrrrr (⟨x - 911, by omega⟩ : Fin 5)
    rwa [show 911 + (x - 911) = x by omega] at hh

theorem geometryChecksrrllrr (x : ℕ) (hl : 898 ≤ x) (hh : x < 916) :
    checkGeometry x = true := by
  by_cases cut : x < 907
  ·
    exact geometryChecksrrllrrl x hl cut
  ·
    exact geometryChecksrrllrrr x (by omega) hh

theorem geometryChecksrrllr (x : ℕ) (hl : 881 ≤ x) (hh : x < 916) :
    checkGeometry x = true := by
  by_cases cut : x < 898
  ·
    exact geometryChecksrrllrl x hl cut
  ·
    exact geometryChecksrrllrr x (by omega) hh

theorem geometryChecksrrll (x : ℕ) (hl : 846 ≤ x) (hh : x < 916) :
    checkGeometry x = true := by
  by_cases cut : x < 881
  ·
    exact geometryChecksrrlll x hl cut
  ·
    exact geometryChecksrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrlll : ∀ x : Fin 8, checkGeometry (916 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 8, checkGeometryBits (916 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrllrl : ∀ x : Fin 4, checkGeometry (924 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (924 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrllrr : ∀ x : Fin 5, checkGeometry (928 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (928 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

theorem geometryChecksrrlrllr (x : ℕ) (hl : 924 ≤ x) (hh : x < 933) :
    checkGeometry x = true := by
  by_cases cut : x < 928
  ·
    have hh := geometryChecksrrlrllrl (⟨x - 924, by omega⟩ : Fin 4)
    rwa [show 924 + (x - 924) = x by omega] at hh
  ·
    have hh := geometryChecksrrlrllrr (⟨x - 928, by omega⟩ : Fin 5)
    rwa [show 928 + (x - 928) = x by omega] at hh

theorem geometryChecksrrlrll (x : ℕ) (hl : 916 ≤ x) (hh : x < 933) :
    checkGeometry x = true := by
  by_cases cut : x < 924
  ·
    have hh := geometryChecksrrlrlll (⟨x - 916, by omega⟩ : Fin 8)
    rwa [show 916 + (x - 916) = x by omega] at hh
  ·
    exact geometryChecksrrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrlrll : ∀ x : Fin 4, checkGeometry (933 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 4, checkGeometryBits (933 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

set_option maxHeartbeats 30000000 in
theorem geometryChecksrrlrlrlr : ∀ x : Fin 5, checkGeometry (937 + x.val) = true := by
  intro x
  have h : ∀ y : Fin 5, checkGeometryBits (937 + y.val) = true := by
    decide +kernel
  exact checkGeometry_of_bits (h x)

end JR13
