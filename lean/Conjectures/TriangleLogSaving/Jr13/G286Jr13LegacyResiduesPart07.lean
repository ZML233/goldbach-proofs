import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyResiduesPart06

namespace JR13
open Finset

theorem legacyResidueChecksrrllrr (x : ℕ) (hl : 895 ≤ x) (hh : x < 913) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 904
  ·
    have hh := legacyResidueChecksrrllrrl (⟨x - 895, by omega⟩ : Fin 9)
    rwa [show 895 + (x - 895) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrllrrr (⟨x - 904, by omega⟩ : Fin 9)
    rwa [show 904 + (x - 904) = x by omega] at hh

theorem legacyResidueChecksrrllr (x : ℕ) (hl : 878 ≤ x) (hh : x < 913) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 895
  ·
    exact legacyResidueChecksrrllrl x hl cut
  ·
    exact legacyResidueChecksrrllrr x (by omega) hh

theorem legacyResidueChecksrrll (x : ℕ) (hl : 843 ≤ x) (hh : x < 913) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 878
  ·
    exact legacyResidueChecksrrlll x hl cut
  ·
    exact legacyResidueChecksrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlrlll : ∀ x : Fin 8, legacyResiduesMatch (913 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlrllr : ∀ x : Fin 9, legacyResiduesMatch (921 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrlrll (x : ℕ) (hl : 913 ≤ x) (hh : x < 930) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 921
  ·
    have hh := legacyResidueChecksrrlrlll (⟨x - 913, by omega⟩ : Fin 8)
    rwa [show 913 + (x - 913) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrlrllr (⟨x - 921, by omega⟩ : Fin 9)
    rwa [show 921 + (x - 921) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlrlrl : ∀ x : Fin 9, legacyResiduesMatch (930 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlrlrr : ∀ x : Fin 9, legacyResiduesMatch (939 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrlrlr (x : ℕ) (hl : 930 ≤ x) (hh : x < 948) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 939
  ·
    have hh := legacyResidueChecksrrlrlrl (⟨x - 930, by omega⟩ : Fin 9)
    rwa [show 930 + (x - 930) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrlrlrr (⟨x - 939, by omega⟩ : Fin 9)
    rwa [show 939 + (x - 939) = x by omega] at hh

theorem legacyResidueChecksrrlrl (x : ℕ) (hl : 913 ≤ x) (hh : x < 948) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 930
  ·
    exact legacyResidueChecksrrlrll x hl cut
  ·
    exact legacyResidueChecksrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlrrll : ∀ x : Fin 8, legacyResiduesMatch (948 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlrrlr : ∀ x : Fin 9, legacyResiduesMatch (956 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrlrrl (x : ℕ) (hl : 948 ≤ x) (hh : x < 965) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 956
  ·
    have hh := legacyResidueChecksrrlrrll (⟨x - 948, by omega⟩ : Fin 8)
    rwa [show 948 + (x - 948) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrlrrlr (⟨x - 956, by omega⟩ : Fin 9)
    rwa [show 956 + (x - 956) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlrrrl : ∀ x : Fin 9, legacyResiduesMatch (965 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrlrrrr : ∀ x : Fin 9, legacyResiduesMatch (974 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrlrrr (x : ℕ) (hl : 965 ≤ x) (hh : x < 983) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 974
  ·
    have hh := legacyResidueChecksrrlrrrl (⟨x - 965, by omega⟩ : Fin 9)
    rwa [show 965 + (x - 965) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrlrrrr (⟨x - 974, by omega⟩ : Fin 9)
    rwa [show 974 + (x - 974) = x by omega] at hh

theorem legacyResidueChecksrrlrr (x : ℕ) (hl : 948 ≤ x) (hh : x < 983) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 965
  ·
    exact legacyResidueChecksrrlrrl x hl cut
  ·
    exact legacyResidueChecksrrlrrr x (by omega) hh

theorem legacyResidueChecksrrlr (x : ℕ) (hl : 913 ≤ x) (hh : x < 983) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 948
  ·
    exact legacyResidueChecksrrlrl x hl cut
  ·
    exact legacyResidueChecksrrlrr x (by omega) hh

theorem legacyResidueChecksrrl (x : ℕ) (hl : 843 ≤ x) (hh : x < 983) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 913
  ·
    exact legacyResidueChecksrrll x hl cut
  ·
    exact legacyResidueChecksrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrllll : ∀ x : Fin 8, legacyResiduesMatch (983 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrlllr : ∀ x : Fin 9, legacyResiduesMatch (991 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrrlll (x : ℕ) (hl : 983 ≤ x) (hh : x < 1000) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 991
  ·
    have hh := legacyResidueChecksrrrllll (⟨x - 983, by omega⟩ : Fin 8)
    rwa [show 983 + (x - 983) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrrlllr (⟨x - 991, by omega⟩ : Fin 9)
    rwa [show 991 + (x - 991) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrllrl : ∀ x : Fin 9, legacyResiduesMatch (1000 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrllrr : ∀ x : Fin 9, legacyResiduesMatch (1009 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrrllr (x : ℕ) (hl : 1000 ≤ x) (hh : x < 1018) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1009
  ·
    have hh := legacyResidueChecksrrrllrl (⟨x - 1000, by omega⟩ : Fin 9)
    rwa [show 1000 + (x - 1000) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrrllrr (⟨x - 1009, by omega⟩ : Fin 9)
    rwa [show 1009 + (x - 1009) = x by omega] at hh

theorem legacyResidueChecksrrrll (x : ℕ) (hl : 983 ≤ x) (hh : x < 1018) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1000
  ·
    exact legacyResidueChecksrrrlll x hl cut
  ·
    exact legacyResidueChecksrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrlrll : ∀ x : Fin 8, legacyResiduesMatch (1018 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrlrlr : ∀ x : Fin 9, legacyResiduesMatch (1026 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrrlrl (x : ℕ) (hl : 1018 ≤ x) (hh : x < 1035) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1026
  ·
    have hh := legacyResidueChecksrrrlrll (⟨x - 1018, by omega⟩ : Fin 8)
    rwa [show 1018 + (x - 1018) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrrlrlr (⟨x - 1026, by omega⟩ : Fin 9)
    rwa [show 1026 + (x - 1026) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrlrrl : ∀ x : Fin 9, legacyResiduesMatch (1035 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem legacyResidueChecksrrrlrrr : ∀ x : Fin 9, legacyResiduesMatch (1044 + x.val) = true := by
  decide +kernel

theorem legacyResidueChecksrrrlrr (x : ℕ) (hl : 1035 ≤ x) (hh : x < 1053) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1044
  ·
    have hh := legacyResidueChecksrrrlrrl (⟨x - 1035, by omega⟩ : Fin 9)
    rwa [show 1035 + (x - 1035) = x by omega] at hh
  ·
    have hh := legacyResidueChecksrrrlrrr (⟨x - 1044, by omega⟩ : Fin 9)
    rwa [show 1044 + (x - 1044) = x by omega] at hh

theorem legacyResidueChecksrrrlr (x : ℕ) (hl : 1018 ≤ x) (hh : x < 1053) :
    legacyResiduesMatch x = true := by
  by_cases cut : x < 1035
  ·
    exact legacyResidueChecksrrrlrl x hl cut
  ·
    exact legacyResidueChecksrrrlrr x (by omega) hh

end JR13
