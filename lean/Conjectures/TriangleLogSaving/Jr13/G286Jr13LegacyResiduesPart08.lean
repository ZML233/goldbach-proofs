import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyResiduesPart07

namespace JR13
open Finset

theorem legacyResidueChecksrrrl (x : ℕ) (hl : 983 ≤ x) (hh : x < 1053) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1018
  ·
    exact legacyResidueChecksrrrll x hl cut
  ·
    exact legacyResidueChecksrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrrlll : ∀ x : Fin 8, legacyResiduesMatch (1053 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrrllr : ∀ x : Fin 9, legacyResiduesMatch (1061 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrrrll (x : ℕ) (hl : 1053 ≤ x) (hh : x < 1070) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1061
  ·
    have hh := legacyResidueChecksrrrrlll (⟨x - 1053, by omega⟩ : Fin 8)
    rwa [show 1053 + (x - 1053) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrrrllr (⟨x - 1061, by omega⟩ : Fin 9)
    rwa [show 1061 + (x - 1061) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrrlrl : ∀ x : Fin 9, legacyResiduesMatch (1070 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrrlrr : ∀ x : Fin 9, legacyResiduesMatch (1079 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrrrlr (x : ℕ) (hl : 1070 ≤ x) (hh : x < 1088) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1079
  ·
    have hh := legacyResidueChecksrrrrlrl (⟨x - 1070, by omega⟩ : Fin 9)
    rwa [show 1070 + (x - 1070) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrrrlrr (⟨x - 1079, by omega⟩ : Fin 9)
    rwa [show 1079 + (x - 1079) = x by omega] at hh

theorem legacyResidueChecksrrrrl (x : ℕ) (hl : 1053 ≤ x) (hh : x < 1088) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1070
  ·
    exact legacyResidueChecksrrrrll x hl cut
  ·
    exact legacyResidueChecksrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrrrll : ∀ x : Fin 9, legacyResiduesMatch (1088 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrrrlr : ∀ x : Fin 9, legacyResiduesMatch (1097 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrrrrl (x : ℕ) (hl : 1088 ≤ x) (hh : x < 1106) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1097
  ·
    have hh := legacyResidueChecksrrrrrll (⟨x - 1088, by omega⟩ : Fin 9)
    rwa [show 1088 + (x - 1088) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrrrrlr (⟨x - 1097, by omega⟩ : Fin 9)
    rwa [show 1097 + (x - 1097) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrrrrl : ∀ x : Fin 9, legacyResiduesMatch (1106 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrrrrr : ∀ x : Fin 9, legacyResiduesMatch (1115 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrrrrr (x : ℕ) (hl : 1106 ≤ x) (hh : x < 1124) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1115
  ·
    have hh := legacyResidueChecksrrrrrrl (⟨x - 1106, by omega⟩ : Fin 9)
    rwa [show 1106 + (x - 1106) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrrrrrr (⟨x - 1115, by omega⟩ : Fin 9)
    rwa [show 1115 + (x - 1115) = x by omega] at hh

theorem legacyResidueChecksrrrrr (x : ℕ) (hl : 1088 ≤ x) (hh : x < 1124) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1106
  ·
    exact legacyResidueChecksrrrrrl x hl cut
  ·
    exact legacyResidueChecksrrrrrr x (by omega) hh

theorem legacyResidueChecksrrrr (x : ℕ) (hl : 1053 ≤ x) (hh : x < 1124) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1088
  ·
    exact legacyResidueChecksrrrrl x hl cut
  ·
    exact legacyResidueChecksrrrrr x (by omega) hh

theorem legacyResidueChecksrrr (x : ℕ) (hl : 983 ≤ x) (hh : x < 1124) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1053
  ·
    exact legacyResidueChecksrrrl x hl cut
  ·
    exact legacyResidueChecksrrrr x (by omega) hh

theorem legacyResidueChecksrr (x : ℕ) (hl : 843 ≤ x) (hh : x < 1124) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 983
  ·
    exact legacyResidueChecksrrl x hl cut
  ·
    exact legacyResidueChecksrrr x (by omega) hh

theorem legacyResidueChecksr (x : ℕ) (hl : 562 ≤ x) (hh : x < 1124) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 843
  ·
    exact legacyResidueChecksrl x hl cut
  ·
    exact legacyResidueChecksrr x (by omega) hh

theorem legacyResidueChecks (x : ℕ) (hl : 0 ≤ x) (hh : x < 1124) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 562
  ·
    exact legacyResidueChecksl x hl cut
  ·
    exact legacyResidueChecksr x (by omega) hh

theorem storedLegacyResidue_spec {r : ℕ} (hr : r < 1124) (j : Fin 4) :
    storedLegacyResidue r j = coefficient r j % TLS09.modulus :=
  of_decide_eq_true (legacyResidueChecks r (Nat.zero_le _) hr) j

end JR13
