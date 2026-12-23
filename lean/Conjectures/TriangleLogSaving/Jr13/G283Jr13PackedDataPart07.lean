import Conjectures.TriangleLogSaving.Jr13.G283Jr13PackedDataPart06

namespace JR13
open Finset

theorem packedRootChecksrrlrrllrrr (x : ℕ) (hl : 962 ≤ x) (hh : x < 964) :
    fullRoot x = true := by
  by_cases cut : x < 963
  ·
    have hh := packedRootChecksrrlrrllrrrl (⟨x - 962, by omega⟩ : Fin 1)
    rwa [show 962 + (x - 962) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrllrrrr (⟨x - 963, by omega⟩ : Fin 1)
    rwa [show 963 + (x - 963) = x by omega] at hh

theorem packedRootChecksrrlrrllrr (x : ℕ) (hl : 961 ≤ x) (hh : x < 964) :
    fullRoot x = true := by
  by_cases cut : x < 962
  ·
    have hh := packedRootChecksrrlrrllrrl (⟨x - 961, by omega⟩ : Fin 1)
    rwa [show 961 + (x - 961) = x by omega] at hh
  ·
    exact packedRootChecksrrlrrllrrr x (by omega) hh

theorem packedRootChecksrrlrrllr (x : ℕ) (hl : 959 ≤ x) (hh : x < 964) :
    fullRoot x = true := by
  by_cases cut : x < 961
  ·
    exact packedRootChecksrrlrrllrl x hl cut
  ·
    exact packedRootChecksrrlrrllrr x (by omega) hh

theorem packedRootChecksrrlrrll (x : ℕ) (hl : 955 ≤ x) (hh : x < 964) :
    fullRoot x = true := by
  by_cases cut : x < 959
  ·
    exact packedRootChecksrrlrrlll x hl cut
  ·
    exact packedRootChecksrrlrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlrlll : ∀ x : Fin 1, fullRoot (964 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlrllr : ∀ x : Fin 1, fullRoot (965 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrlrll (x : ℕ) (hl : 964 ≤ x) (hh : x < 966) :
    fullRoot x = true := by
  by_cases cut : x < 965
  ·
    have hh := packedRootChecksrrlrrlrlll (⟨x - 964, by omega⟩ : Fin 1)
    rwa [show 964 + (x - 964) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrlrllr (⟨x - 965, by omega⟩ : Fin 1)
    rwa [show 965 + (x - 965) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlrlrl : ∀ x : Fin 1, fullRoot (966 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlrlrr : ∀ x : Fin 1, fullRoot (967 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrlrlr (x : ℕ) (hl : 966 ≤ x) (hh : x < 968) :
    fullRoot x = true := by
  by_cases cut : x < 967
  ·
    have hh := packedRootChecksrrlrrlrlrl (⟨x - 966, by omega⟩ : Fin 1)
    rwa [show 966 + (x - 966) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrlrlrr (⟨x - 967, by omega⟩ : Fin 1)
    rwa [show 967 + (x - 967) = x by omega] at hh

theorem packedRootChecksrrlrrlrl (x : ℕ) (hl : 964 ≤ x) (hh : x < 968) :
    fullRoot x = true := by
  by_cases cut : x < 966
  ·
    exact packedRootChecksrrlrrlrll x hl cut
  ·
    exact packedRootChecksrrlrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlrrll : ∀ x : Fin 1, fullRoot (968 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlrrlr : ∀ x : Fin 1, fullRoot (969 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrlrrl (x : ℕ) (hl : 968 ≤ x) (hh : x < 970) :
    fullRoot x = true := by
  by_cases cut : x < 969
  ·
    have hh := packedRootChecksrrlrrlrrll (⟨x - 968, by omega⟩ : Fin 1)
    rwa [show 968 + (x - 968) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrlrrlr (⟨x - 969, by omega⟩ : Fin 1)
    rwa [show 969 + (x - 969) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlrrrl : ∀ x : Fin 1, fullRoot (970 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlrrrrl : ∀ x : Fin 1, fullRoot (971 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlrrrrr : ∀ x : Fin 1, fullRoot (972 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrlrrrr (x : ℕ) (hl : 971 ≤ x) (hh : x < 973) :
    fullRoot x = true := by
  by_cases cut : x < 972
  ·
    have hh := packedRootChecksrrlrrlrrrrl (⟨x - 971, by omega⟩ : Fin 1)
    rwa [show 971 + (x - 971) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrlrrrrr (⟨x - 972, by omega⟩ : Fin 1)
    rwa [show 972 + (x - 972) = x by omega] at hh

theorem packedRootChecksrrlrrlrrr (x : ℕ) (hl : 970 ≤ x) (hh : x < 973) :
    fullRoot x = true := by
  by_cases cut : x < 971
  ·
    have hh := packedRootChecksrrlrrlrrrl (⟨x - 970, by omega⟩ : Fin 1)
    rwa [show 970 + (x - 970) = x by omega] at hh
  ·
    exact packedRootChecksrrlrrlrrrr x (by omega) hh

theorem packedRootChecksrrlrrlrr (x : ℕ) (hl : 968 ≤ x) (hh : x < 973) :
    fullRoot x = true := by
  by_cases cut : x < 970
  ·
    exact packedRootChecksrrlrrlrrl x hl cut
  ·
    exact packedRootChecksrrlrrlrrr x (by omega) hh

theorem packedRootChecksrrlrrlr (x : ℕ) (hl : 964 ≤ x) (hh : x < 973) :
    fullRoot x = true := by
  by_cases cut : x < 968
  ·
    exact packedRootChecksrrlrrlrl x hl cut
  ·
    exact packedRootChecksrrlrrlrr x (by omega) hh

theorem packedRootChecksrrlrrl (x : ℕ) (hl : 955 ≤ x) (hh : x < 973) :
    fullRoot x = true := by
  by_cases cut : x < 964
  ·
    exact packedRootChecksrrlrrll x hl cut
  ·
    exact packedRootChecksrrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrllll : ∀ x : Fin 1, fullRoot (973 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrlllr : ∀ x : Fin 1, fullRoot (974 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrrlll (x : ℕ) (hl : 973 ≤ x) (hh : x < 975) :
    fullRoot x = true := by
  by_cases cut : x < 974
  ·
    have hh := packedRootChecksrrlrrrllll (⟨x - 973, by omega⟩ : Fin 1)
    rwa [show 973 + (x - 973) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrrlllr (⟨x - 974, by omega⟩ : Fin 1)
    rwa [show 974 + (x - 974) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrllrl : ∀ x : Fin 1, fullRoot (975 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrllrr : ∀ x : Fin 1, fullRoot (976 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrrllr (x : ℕ) (hl : 975 ≤ x) (hh : x < 977) :
    fullRoot x = true := by
  by_cases cut : x < 976
  ·
    have hh := packedRootChecksrrlrrrllrl (⟨x - 975, by omega⟩ : Fin 1)
    rwa [show 975 + (x - 975) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrrllrr (⟨x - 976, by omega⟩ : Fin 1)
    rwa [show 976 + (x - 976) = x by omega] at hh

theorem packedRootChecksrrlrrrll (x : ℕ) (hl : 973 ≤ x) (hh : x < 977) :
    fullRoot x = true := by
  by_cases cut : x < 975
  ·
    exact packedRootChecksrrlrrrlll x hl cut
  ·
    exact packedRootChecksrrlrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrlrll : ∀ x : Fin 1, fullRoot (977 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrlrlr : ∀ x : Fin 1, fullRoot (978 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrrlrl (x : ℕ) (hl : 977 ≤ x) (hh : x < 979) :
    fullRoot x = true := by
  by_cases cut : x < 978
  ·
    have hh := packedRootChecksrrlrrrlrll (⟨x - 977, by omega⟩ : Fin 1)
    rwa [show 977 + (x - 977) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrrlrlr (⟨x - 978, by omega⟩ : Fin 1)
    rwa [show 978 + (x - 978) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrlrrl : ∀ x : Fin 1, fullRoot (979 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrlrrrl : ∀ x : Fin 1, fullRoot (980 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrlrrrr : ∀ x : Fin 1, fullRoot (981 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrrlrrr (x : ℕ) (hl : 980 ≤ x) (hh : x < 982) :
    fullRoot x = true := by
  by_cases cut : x < 981
  ·
    have hh := packedRootChecksrrlrrrlrrrl (⟨x - 980, by omega⟩ : Fin 1)
    rwa [show 980 + (x - 980) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrrlrrrr (⟨x - 981, by omega⟩ : Fin 1)
    rwa [show 981 + (x - 981) = x by omega] at hh

theorem packedRootChecksrrlrrrlrr (x : ℕ) (hl : 979 ≤ x) (hh : x < 982) :
    fullRoot x = true := by
  by_cases cut : x < 980
  ·
    have hh := packedRootChecksrrlrrrlrrl (⟨x - 979, by omega⟩ : Fin 1)
    rwa [show 979 + (x - 979) = x by omega] at hh
  ·
    exact packedRootChecksrrlrrrlrrr x (by omega) hh

theorem packedRootChecksrrlrrrlr (x : ℕ) (hl : 977 ≤ x) (hh : x < 982) :
    fullRoot x = true := by
  by_cases cut : x < 979
  ·
    exact packedRootChecksrrlrrrlrl x hl cut
  ·
    exact packedRootChecksrrlrrrlrr x (by omega) hh

theorem packedRootChecksrrlrrrl (x : ℕ) (hl : 973 ≤ x) (hh : x < 982) :
    fullRoot x = true := by
  by_cases cut : x < 977
  ·
    exact packedRootChecksrrlrrrll x hl cut
  ·
    exact packedRootChecksrrlrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrrlll : ∀ x : Fin 1, fullRoot (982 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrrllr : ∀ x : Fin 1, fullRoot (983 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrrrll (x : ℕ) (hl : 982 ≤ x) (hh : x < 984) :
    fullRoot x = true := by
  by_cases cut : x < 983
  ·
    have hh := packedRootChecksrrlrrrrlll (⟨x - 982, by omega⟩ : Fin 1)
    rwa [show 982 + (x - 982) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrrrllr (⟨x - 983, by omega⟩ : Fin 1)
    rwa [show 983 + (x - 983) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrrlrl : ∀ x : Fin 1, fullRoot (984 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrrlrr : ∀ x : Fin 1, fullRoot (985 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrrrlr (x : ℕ) (hl : 984 ≤ x) (hh : x < 986) :
    fullRoot x = true := by
  by_cases cut : x < 985
  ·
    have hh := packedRootChecksrrlrrrrlrl (⟨x - 984, by omega⟩ : Fin 1)
    rwa [show 984 + (x - 984) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrrrlrr (⟨x - 985, by omega⟩ : Fin 1)
    rwa [show 985 + (x - 985) = x by omega] at hh

theorem packedRootChecksrrlrrrrl (x : ℕ) (hl : 982 ≤ x) (hh : x < 986) :
    fullRoot x = true := by
  by_cases cut : x < 984
  ·
    exact packedRootChecksrrlrrrrll x hl cut
  ·
    exact packedRootChecksrrlrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrrrll : ∀ x : Fin 1, fullRoot (986 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrrrlr : ∀ x : Fin 1, fullRoot (987 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrrrrl (x : ℕ) (hl : 986 ≤ x) (hh : x < 988) :
    fullRoot x = true := by
  by_cases cut : x < 987
  ·
    have hh := packedRootChecksrrlrrrrrll (⟨x - 986, by omega⟩ : Fin 1)
    rwa [show 986 + (x - 986) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrrrrlr (⟨x - 987, by omega⟩ : Fin 1)
    rwa [show 987 + (x - 987) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrrrrl : ∀ x : Fin 1, fullRoot (988 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrrrrrl : ∀ x : Fin 1, fullRoot (989 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrrrrrrr : ∀ x : Fin 1, fullRoot (990 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrrrrrr (x : ℕ) (hl : 989 ≤ x) (hh : x < 991) :
    fullRoot x = true := by
  by_cases cut : x < 990
  ·
    have hh := packedRootChecksrrlrrrrrrrl (⟨x - 989, by omega⟩ : Fin 1)
    rwa [show 989 + (x - 989) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrrrrrrr (⟨x - 990, by omega⟩ : Fin 1)
    rwa [show 990 + (x - 990) = x by omega] at hh

theorem packedRootChecksrrlrrrrrr (x : ℕ) (hl : 988 ≤ x) (hh : x < 991) :
    fullRoot x = true := by
  by_cases cut : x < 989
  ·
    have hh := packedRootChecksrrlrrrrrrl (⟨x - 988, by omega⟩ : Fin 1)
    rwa [show 988 + (x - 988) = x by omega] at hh
  ·
    exact packedRootChecksrrlrrrrrrr x (by omega) hh

theorem packedRootChecksrrlrrrrr (x : ℕ) (hl : 986 ≤ x) (hh : x < 991) :
    fullRoot x = true := by
  by_cases cut : x < 988
  ·
    exact packedRootChecksrrlrrrrrl x hl cut
  ·
    exact packedRootChecksrrlrrrrrr x (by omega) hh

theorem packedRootChecksrrlrrrr (x : ℕ) (hl : 982 ≤ x) (hh : x < 991) :
    fullRoot x = true := by
  by_cases cut : x < 986
  ·
    exact packedRootChecksrrlrrrrl x hl cut
  ·
    exact packedRootChecksrrlrrrrr x (by omega) hh

theorem packedRootChecksrrlrrr (x : ℕ) (hl : 973 ≤ x) (hh : x < 991) :
    fullRoot x = true := by
  by_cases cut : x < 982
  ·
    exact packedRootChecksrrlrrrl x hl cut
  ·
    exact packedRootChecksrrlrrrr x (by omega) hh

theorem packedRootChecksrrlrr (x : ℕ) (hl : 955 ≤ x) (hh : x < 991) :
    fullRoot x = true := by
  by_cases cut : x < 973
  ·
    exact packedRootChecksrrlrrl x hl cut
  ·
    exact packedRootChecksrrlrrr x (by omega) hh

theorem packedRootChecksrrlr (x : ℕ) (hl : 920 ≤ x) (hh : x < 991) :
    fullRoot x = true := by
  by_cases cut : x < 955
  ·
    exact packedRootChecksrrlrl x hl cut
  ·
    exact packedRootChecksrrlrr x (by omega) hh

theorem packedRootChecksrrl (x : ℕ) (hl : 849 ≤ x) (hh : x < 991) :
    fullRoot x = true := by
  by_cases cut : x < 920
  ·
    exact packedRootChecksrrll x hl cut
  ·
    exact packedRootChecksrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllllll : ∀ x : Fin 1, fullRoot (991 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllllllr : ∀ x : Fin 1, fullRoot (992 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllllll (x : ℕ) (hl : 991 ≤ x) (hh : x < 993) :
    fullRoot x = true := by
  by_cases cut : x < 992
  ·
    have hh := packedRootChecksrrrlllllll (⟨x - 991, by omega⟩ : Fin 1)
    rwa [show 991 + (x - 991) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllllllr (⟨x - 992, by omega⟩ : Fin 1)
    rwa [show 992 + (x - 992) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllllrl : ∀ x : Fin 1, fullRoot (993 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllllrr : ∀ x : Fin 1, fullRoot (994 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlllllr (x : ℕ) (hl : 993 ≤ x) (hh : x < 995) :
    fullRoot x = true := by
  by_cases cut : x < 994
  ·
    have hh := packedRootChecksrrrlllllrl (⟨x - 993, by omega⟩ : Fin 1)
    rwa [show 993 + (x - 993) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlllllrr (⟨x - 994, by omega⟩ : Fin 1)
    rwa [show 994 + (x - 994) = x by omega] at hh

theorem packedRootChecksrrrlllll (x : ℕ) (hl : 991 ≤ x) (hh : x < 995) :
    fullRoot x = true := by
  by_cases cut : x < 993
  ·
    exact packedRootChecksrrrllllll x hl cut
  ·
    exact packedRootChecksrrrlllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllllrll : ∀ x : Fin 1, fullRoot (995 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllllrlr : ∀ x : Fin 1, fullRoot (996 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllllrl (x : ℕ) (hl : 995 ≤ x) (hh : x < 997) :
    fullRoot x = true := by
  by_cases cut : x < 996
  ·
    have hh := packedRootChecksrrrllllrll (⟨x - 995, by omega⟩ : Fin 1)
    rwa [show 995 + (x - 995) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllllrlr (⟨x - 996, by omega⟩ : Fin 1)
    rwa [show 996 + (x - 996) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllllrrl : ∀ x : Fin 1, fullRoot (997 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllllrrr : ∀ x : Fin 1, fullRoot (998 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllllrr (x : ℕ) (hl : 997 ≤ x) (hh : x < 999) :
    fullRoot x = true := by
  by_cases cut : x < 998
  ·
    have hh := packedRootChecksrrrllllrrl (⟨x - 997, by omega⟩ : Fin 1)
    rwa [show 997 + (x - 997) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllllrrr (⟨x - 998, by omega⟩ : Fin 1)
    rwa [show 998 + (x - 998) = x by omega] at hh

theorem packedRootChecksrrrllllr (x : ℕ) (hl : 995 ≤ x) (hh : x < 999) :
    fullRoot x = true := by
  by_cases cut : x < 997
  ·
    exact packedRootChecksrrrllllrl x hl cut
  ·
    exact packedRootChecksrrrllllrr x (by omega) hh

theorem packedRootChecksrrrllll (x : ℕ) (hl : 991 ≤ x) (hh : x < 999) :
    fullRoot x = true := by
  by_cases cut : x < 995
  ·
    exact packedRootChecksrrrlllll x hl cut
  ·
    exact packedRootChecksrrrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllrlll : ∀ x : Fin 1, fullRoot (999 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllrllr : ∀ x : Fin 1, fullRoot (1000 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlllrll (x : ℕ) (hl : 999 ≤ x) (hh : x < 1001) :
    fullRoot x = true := by
  by_cases cut : x < 1000
  ·
    have hh := packedRootChecksrrrlllrlll (⟨x - 999, by omega⟩ : Fin 1)
    rwa [show 999 + (x - 999) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlllrllr (⟨x - 1000, by omega⟩ : Fin 1)
    rwa [show 1000 + (x - 1000) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllrlrl : ∀ x : Fin 1, fullRoot (1001 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllrlrr : ∀ x : Fin 1, fullRoot (1002 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlllrlr (x : ℕ) (hl : 1001 ≤ x) (hh : x < 1003) :
    fullRoot x = true := by
  by_cases cut : x < 1002
  ·
    have hh := packedRootChecksrrrlllrlrl (⟨x - 1001, by omega⟩ : Fin 1)
    rwa [show 1001 + (x - 1001) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlllrlrr (⟨x - 1002, by omega⟩ : Fin 1)
    rwa [show 1002 + (x - 1002) = x by omega] at hh

theorem packedRootChecksrrrlllrl (x : ℕ) (hl : 999 ≤ x) (hh : x < 1003) :
    fullRoot x = true := by
  by_cases cut : x < 1001
  ·
    exact packedRootChecksrrrlllrll x hl cut
  ·
    exact packedRootChecksrrrlllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllrrll : ∀ x : Fin 1, fullRoot (1003 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllrrlr : ∀ x : Fin 1, fullRoot (1004 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlllrrl (x : ℕ) (hl : 1003 ≤ x) (hh : x < 1005) :
    fullRoot x = true := by
  by_cases cut : x < 1004
  ·
    have hh := packedRootChecksrrrlllrrll (⟨x - 1003, by omega⟩ : Fin 1)
    rwa [show 1003 + (x - 1003) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlllrrlr (⟨x - 1004, by omega⟩ : Fin 1)
    rwa [show 1004 + (x - 1004) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllrrrl : ∀ x : Fin 1, fullRoot (1005 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllrrrrl : ∀ x : Fin 1, fullRoot (1006 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlllrrrrr : ∀ x : Fin 1, fullRoot (1007 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlllrrrr (x : ℕ) (hl : 1006 ≤ x) (hh : x < 1008) :
    fullRoot x = true := by
  by_cases cut : x < 1007
  ·
    have hh := packedRootChecksrrrlllrrrrl (⟨x - 1006, by omega⟩ : Fin 1)
    rwa [show 1006 + (x - 1006) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlllrrrrr (⟨x - 1007, by omega⟩ : Fin 1)
    rwa [show 1007 + (x - 1007) = x by omega] at hh

theorem packedRootChecksrrrlllrrr (x : ℕ) (hl : 1005 ≤ x) (hh : x < 1008) :
    fullRoot x = true := by
  by_cases cut : x < 1006
  ·
    have hh := packedRootChecksrrrlllrrrl (⟨x - 1005, by omega⟩ : Fin 1)
    rwa [show 1005 + (x - 1005) = x by omega] at hh
  ·
    exact packedRootChecksrrrlllrrrr x (by omega) hh

theorem packedRootChecksrrrlllrr (x : ℕ) (hl : 1003 ≤ x) (hh : x < 1008) :
    fullRoot x = true := by
  by_cases cut : x < 1005
  ·
    exact packedRootChecksrrrlllrrl x hl cut
  ·
    exact packedRootChecksrrrlllrrr x (by omega) hh

theorem packedRootChecksrrrlllr (x : ℕ) (hl : 999 ≤ x) (hh : x < 1008) :
    fullRoot x = true := by
  by_cases cut : x < 1003
  ·
    exact packedRootChecksrrrlllrl x hl cut
  ·
    exact packedRootChecksrrrlllrr x (by omega) hh

theorem packedRootChecksrrrlll (x : ℕ) (hl : 991 ≤ x) (hh : x < 1008) :
    fullRoot x = true := by
  by_cases cut : x < 999
  ·
    exact packedRootChecksrrrllll x hl cut
  ·
    exact packedRootChecksrrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrllll : ∀ x : Fin 1, fullRoot (1008 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrlllr : ∀ x : Fin 1, fullRoot (1009 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllrlll (x : ℕ) (hl : 1008 ≤ x) (hh : x < 1010) :
    fullRoot x = true := by
  by_cases cut : x < 1009
  ·
    have hh := packedRootChecksrrrllrllll (⟨x - 1008, by omega⟩ : Fin 1)
    rwa [show 1008 + (x - 1008) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllrlllr (⟨x - 1009, by omega⟩ : Fin 1)
    rwa [show 1009 + (x - 1009) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrllrl : ∀ x : Fin 1, fullRoot (1010 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrllrr : ∀ x : Fin 1, fullRoot (1011 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllrllr (x : ℕ) (hl : 1010 ≤ x) (hh : x < 1012) :
    fullRoot x = true := by
  by_cases cut : x < 1011
  ·
    have hh := packedRootChecksrrrllrllrl (⟨x - 1010, by omega⟩ : Fin 1)
    rwa [show 1010 + (x - 1010) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllrllrr (⟨x - 1011, by omega⟩ : Fin 1)
    rwa [show 1011 + (x - 1011) = x by omega] at hh

theorem packedRootChecksrrrllrll (x : ℕ) (hl : 1008 ≤ x) (hh : x < 1012) :
    fullRoot x = true := by
  by_cases cut : x < 1010
  ·
    exact packedRootChecksrrrllrlll x hl cut
  ·
    exact packedRootChecksrrrllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrlrll : ∀ x : Fin 1, fullRoot (1012 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrlrlr : ∀ x : Fin 1, fullRoot (1013 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllrlrl (x : ℕ) (hl : 1012 ≤ x) (hh : x < 1014) :
    fullRoot x = true := by
  by_cases cut : x < 1013
  ·
    have hh := packedRootChecksrrrllrlrll (⟨x - 1012, by omega⟩ : Fin 1)
    rwa [show 1012 + (x - 1012) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllrlrlr (⟨x - 1013, by omega⟩ : Fin 1)
    rwa [show 1013 + (x - 1013) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrlrrl : ∀ x : Fin 1, fullRoot (1014 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrlrrrl : ∀ x : Fin 1, fullRoot (1015 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrlrrrr : ∀ x : Fin 1, fullRoot (1016 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllrlrrr (x : ℕ) (hl : 1015 ≤ x) (hh : x < 1017) :
    fullRoot x = true := by
  by_cases cut : x < 1016
  ·
    have hh := packedRootChecksrrrllrlrrrl (⟨x - 1015, by omega⟩ : Fin 1)
    rwa [show 1015 + (x - 1015) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllrlrrrr (⟨x - 1016, by omega⟩ : Fin 1)
    rwa [show 1016 + (x - 1016) = x by omega] at hh

theorem packedRootChecksrrrllrlrr (x : ℕ) (hl : 1014 ≤ x) (hh : x < 1017) :
    fullRoot x = true := by
  by_cases cut : x < 1015
  ·
    have hh := packedRootChecksrrrllrlrrl (⟨x - 1014, by omega⟩ : Fin 1)
    rwa [show 1014 + (x - 1014) = x by omega] at hh
  ·
    exact packedRootChecksrrrllrlrrr x (by omega) hh

theorem packedRootChecksrrrllrlr (x : ℕ) (hl : 1012 ≤ x) (hh : x < 1017) :
    fullRoot x = true := by
  by_cases cut : x < 1014
  ·
    exact packedRootChecksrrrllrlrl x hl cut
  ·
    exact packedRootChecksrrrllrlrr x (by omega) hh

theorem packedRootChecksrrrllrl (x : ℕ) (hl : 1008 ≤ x) (hh : x < 1017) :
    fullRoot x = true := by
  by_cases cut : x < 1012
  ·
    exact packedRootChecksrrrllrll x hl cut
  ·
    exact packedRootChecksrrrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrrlll : ∀ x : Fin 1, fullRoot (1017 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrrllr : ∀ x : Fin 1, fullRoot (1018 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllrrll (x : ℕ) (hl : 1017 ≤ x) (hh : x < 1019) :
    fullRoot x = true := by
  by_cases cut : x < 1018
  ·
    have hh := packedRootChecksrrrllrrlll (⟨x - 1017, by omega⟩ : Fin 1)
    rwa [show 1017 + (x - 1017) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllrrllr (⟨x - 1018, by omega⟩ : Fin 1)
    rwa [show 1018 + (x - 1018) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrrlrl : ∀ x : Fin 1, fullRoot (1019 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrrlrr : ∀ x : Fin 1, fullRoot (1020 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllrrlr (x : ℕ) (hl : 1019 ≤ x) (hh : x < 1021) :
    fullRoot x = true := by
  by_cases cut : x < 1020
  ·
    have hh := packedRootChecksrrrllrrlrl (⟨x - 1019, by omega⟩ : Fin 1)
    rwa [show 1019 + (x - 1019) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllrrlrr (⟨x - 1020, by omega⟩ : Fin 1)
    rwa [show 1020 + (x - 1020) = x by omega] at hh

theorem packedRootChecksrrrllrrl (x : ℕ) (hl : 1017 ≤ x) (hh : x < 1021) :
    fullRoot x = true := by
  by_cases cut : x < 1019
  ·
    exact packedRootChecksrrrllrrll x hl cut
  ·
    exact packedRootChecksrrrllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrrrll : ∀ x : Fin 1, fullRoot (1021 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrrrlr : ∀ x : Fin 1, fullRoot (1022 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllrrrl (x : ℕ) (hl : 1021 ≤ x) (hh : x < 1023) :
    fullRoot x = true := by
  by_cases cut : x < 1022
  ·
    have hh := packedRootChecksrrrllrrrll (⟨x - 1021, by omega⟩ : Fin 1)
    rwa [show 1021 + (x - 1021) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllrrrlr (⟨x - 1022, by omega⟩ : Fin 1)
    rwa [show 1022 + (x - 1022) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrrrrl : ∀ x : Fin 1, fullRoot (1023 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrrrrrl : ∀ x : Fin 1, fullRoot (1024 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrllrrrrrr : ∀ x : Fin 1, fullRoot (1025 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrllrrrrr (x : ℕ) (hl : 1024 ≤ x) (hh : x < 1026) :
    fullRoot x = true := by
  by_cases cut : x < 1025
  ·
    have hh := packedRootChecksrrrllrrrrrl (⟨x - 1024, by omega⟩ : Fin 1)
    rwa [show 1024 + (x - 1024) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrllrrrrrr (⟨x - 1025, by omega⟩ : Fin 1)
    rwa [show 1025 + (x - 1025) = x by omega] at hh

theorem packedRootChecksrrrllrrrr (x : ℕ) (hl : 1023 ≤ x) (hh : x < 1026) :
    fullRoot x = true := by
  by_cases cut : x < 1024
  ·
    have hh := packedRootChecksrrrllrrrrl (⟨x - 1023, by omega⟩ : Fin 1)
    rwa [show 1023 + (x - 1023) = x by omega] at hh
  ·
    exact packedRootChecksrrrllrrrrr x (by omega) hh

theorem packedRootChecksrrrllrrr (x : ℕ) (hl : 1021 ≤ x) (hh : x < 1026) :
    fullRoot x = true := by
  by_cases cut : x < 1023
  ·
    exact packedRootChecksrrrllrrrl x hl cut
  ·
    exact packedRootChecksrrrllrrrr x (by omega) hh

theorem packedRootChecksrrrllrr (x : ℕ) (hl : 1017 ≤ x) (hh : x < 1026) :
    fullRoot x = true := by
  by_cases cut : x < 1021
  ·
    exact packedRootChecksrrrllrrl x hl cut
  ·
    exact packedRootChecksrrrllrrr x (by omega) hh

theorem packedRootChecksrrrllr (x : ℕ) (hl : 1008 ≤ x) (hh : x < 1026) :
    fullRoot x = true := by
  by_cases cut : x < 1017
  ·
    exact packedRootChecksrrrllrl x hl cut
  ·
    exact packedRootChecksrrrllrr x (by omega) hh

theorem packedRootChecksrrrll (x : ℕ) (hl : 991 ≤ x) (hh : x < 1026) :
    fullRoot x = true := by
  by_cases cut : x < 1008
  ·
    exact packedRootChecksrrrlll x hl cut
  ·
    exact packedRootChecksrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlllll : ∀ x : Fin 1, fullRoot (1026 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrllllr : ∀ x : Fin 1, fullRoot (1027 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrllll (x : ℕ) (hl : 1026 ≤ x) (hh : x < 1028) :
    fullRoot x = true := by
  by_cases cut : x < 1027
  ·
    have hh := packedRootChecksrrrlrlllll (⟨x - 1026, by omega⟩ : Fin 1)
    rwa [show 1026 + (x - 1026) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrllllr (⟨x - 1027, by omega⟩ : Fin 1)
    rwa [show 1027 + (x - 1027) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlllrl : ∀ x : Fin 1, fullRoot (1028 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlllrr : ∀ x : Fin 1, fullRoot (1029 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrlllr (x : ℕ) (hl : 1028 ≤ x) (hh : x < 1030) :
    fullRoot x = true := by
  by_cases cut : x < 1029
  ·
    have hh := packedRootChecksrrrlrlllrl (⟨x - 1028, by omega⟩ : Fin 1)
    rwa [show 1028 + (x - 1028) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrlllrr (⟨x - 1029, by omega⟩ : Fin 1)
    rwa [show 1029 + (x - 1029) = x by omega] at hh

theorem packedRootChecksrrrlrlll (x : ℕ) (hl : 1026 ≤ x) (hh : x < 1030) :
    fullRoot x = true := by
  by_cases cut : x < 1028
  ·
    exact packedRootChecksrrrlrllll x hl cut
  ·
    exact packedRootChecksrrrlrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrllrll : ∀ x : Fin 1, fullRoot (1030 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrllrlr : ∀ x : Fin 1, fullRoot (1031 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrllrl (x : ℕ) (hl : 1030 ≤ x) (hh : x < 1032) :
    fullRoot x = true := by
  by_cases cut : x < 1031
  ·
    have hh := packedRootChecksrrrlrllrll (⟨x - 1030, by omega⟩ : Fin 1)
    rwa [show 1030 + (x - 1030) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrllrlr (⟨x - 1031, by omega⟩ : Fin 1)
    rwa [show 1031 + (x - 1031) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrllrrl : ∀ x : Fin 1, fullRoot (1032 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrllrrrl : ∀ x : Fin 1, fullRoot (1033 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrllrrrr : ∀ x : Fin 1, fullRoot (1034 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrllrrr (x : ℕ) (hl : 1033 ≤ x) (hh : x < 1035) :
    fullRoot x = true := by
  by_cases cut : x < 1034
  ·
    have hh := packedRootChecksrrrlrllrrrl (⟨x - 1033, by omega⟩ : Fin 1)
    rwa [show 1033 + (x - 1033) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrllrrrr (⟨x - 1034, by omega⟩ : Fin 1)
    rwa [show 1034 + (x - 1034) = x by omega] at hh

theorem packedRootChecksrrrlrllrr (x : ℕ) (hl : 1032 ≤ x) (hh : x < 1035) :
    fullRoot x = true := by
  by_cases cut : x < 1033
  ·
    have hh := packedRootChecksrrrlrllrrl (⟨x - 1032, by omega⟩ : Fin 1)
    rwa [show 1032 + (x - 1032) = x by omega] at hh
  ·
    exact packedRootChecksrrrlrllrrr x (by omega) hh

theorem packedRootChecksrrrlrllr (x : ℕ) (hl : 1030 ≤ x) (hh : x < 1035) :
    fullRoot x = true := by
  by_cases cut : x < 1032
  ·
    exact packedRootChecksrrrlrllrl x hl cut
  ·
    exact packedRootChecksrrrlrllrr x (by omega) hh

theorem packedRootChecksrrrlrll (x : ℕ) (hl : 1026 ≤ x) (hh : x < 1035) :
    fullRoot x = true := by
  by_cases cut : x < 1030
  ·
    exact packedRootChecksrrrlrlll x hl cut
  ·
    exact packedRootChecksrrrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlrlll : ∀ x : Fin 1, fullRoot (1035 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlrllr : ∀ x : Fin 1, fullRoot (1036 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrlrll (x : ℕ) (hl : 1035 ≤ x) (hh : x < 1037) :
    fullRoot x = true := by
  by_cases cut : x < 1036
  ·
    have hh := packedRootChecksrrrlrlrlll (⟨x - 1035, by omega⟩ : Fin 1)
    rwa [show 1035 + (x - 1035) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrlrllr (⟨x - 1036, by omega⟩ : Fin 1)
    rwa [show 1036 + (x - 1036) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlrlrl : ∀ x : Fin 1, fullRoot (1037 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlrlrr : ∀ x : Fin 1, fullRoot (1038 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrlrlr (x : ℕ) (hl : 1037 ≤ x) (hh : x < 1039) :
    fullRoot x = true := by
  by_cases cut : x < 1038
  ·
    have hh := packedRootChecksrrrlrlrlrl (⟨x - 1037, by omega⟩ : Fin 1)
    rwa [show 1037 + (x - 1037) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrlrlrr (⟨x - 1038, by omega⟩ : Fin 1)
    rwa [show 1038 + (x - 1038) = x by omega] at hh

theorem packedRootChecksrrrlrlrl (x : ℕ) (hl : 1035 ≤ x) (hh : x < 1039) :
    fullRoot x = true := by
  by_cases cut : x < 1037
  ·
    exact packedRootChecksrrrlrlrll x hl cut
  ·
    exact packedRootChecksrrrlrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlrrll : ∀ x : Fin 1, fullRoot (1039 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlrrlr : ∀ x : Fin 1, fullRoot (1040 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrlrrl (x : ℕ) (hl : 1039 ≤ x) (hh : x < 1041) :
    fullRoot x = true := by
  by_cases cut : x < 1040
  ·
    have hh := packedRootChecksrrrlrlrrll (⟨x - 1039, by omega⟩ : Fin 1)
    rwa [show 1039 + (x - 1039) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrlrrlr (⟨x - 1040, by omega⟩ : Fin 1)
    rwa [show 1040 + (x - 1040) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlrrrl : ∀ x : Fin 1, fullRoot (1041 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlrrrrl : ∀ x : Fin 1, fullRoot (1042 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrlrrrrr : ∀ x : Fin 1, fullRoot (1043 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrlrrrr (x : ℕ) (hl : 1042 ≤ x) (hh : x < 1044) :
    fullRoot x = true := by
  by_cases cut : x < 1043
  ·
    have hh := packedRootChecksrrrlrlrrrrl (⟨x - 1042, by omega⟩ : Fin 1)
    rwa [show 1042 + (x - 1042) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrlrrrrr (⟨x - 1043, by omega⟩ : Fin 1)
    rwa [show 1043 + (x - 1043) = x by omega] at hh

theorem packedRootChecksrrrlrlrrr (x : ℕ) (hl : 1041 ≤ x) (hh : x < 1044) :
    fullRoot x = true := by
  by_cases cut : x < 1042
  ·
    have hh := packedRootChecksrrrlrlrrrl (⟨x - 1041, by omega⟩ : Fin 1)
    rwa [show 1041 + (x - 1041) = x by omega] at hh
  ·
    exact packedRootChecksrrrlrlrrrr x (by omega) hh

theorem packedRootChecksrrrlrlrr (x : ℕ) (hl : 1039 ≤ x) (hh : x < 1044) :
    fullRoot x = true := by
  by_cases cut : x < 1041
  ·
    exact packedRootChecksrrrlrlrrl x hl cut
  ·
    exact packedRootChecksrrrlrlrrr x (by omega) hh

theorem packedRootChecksrrrlrlr (x : ℕ) (hl : 1035 ≤ x) (hh : x < 1044) :
    fullRoot x = true := by
  by_cases cut : x < 1039
  ·
    exact packedRootChecksrrrlrlrl x hl cut
  ·
    exact packedRootChecksrrrlrlrr x (by omega) hh

theorem packedRootChecksrrrlrl (x : ℕ) (hl : 1026 ≤ x) (hh : x < 1044) :
    fullRoot x = true := by
  by_cases cut : x < 1035
  ·
    exact packedRootChecksrrrlrll x hl cut
  ·
    exact packedRootChecksrrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrllll : ∀ x : Fin 1, fullRoot (1044 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrlllr : ∀ x : Fin 1, fullRoot (1045 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrrlll (x : ℕ) (hl : 1044 ≤ x) (hh : x < 1046) :
    fullRoot x = true := by
  by_cases cut : x < 1045
  ·
    have hh := packedRootChecksrrrlrrllll (⟨x - 1044, by omega⟩ : Fin 1)
    rwa [show 1044 + (x - 1044) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrrlllr (⟨x - 1045, by omega⟩ : Fin 1)
    rwa [show 1045 + (x - 1045) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrllrl : ∀ x : Fin 1, fullRoot (1046 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrllrr : ∀ x : Fin 1, fullRoot (1047 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrrllr (x : ℕ) (hl : 1046 ≤ x) (hh : x < 1048) :
    fullRoot x = true := by
  by_cases cut : x < 1047
  ·
    have hh := packedRootChecksrrrlrrllrl (⟨x - 1046, by omega⟩ : Fin 1)
    rwa [show 1046 + (x - 1046) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrrllrr (⟨x - 1047, by omega⟩ : Fin 1)
    rwa [show 1047 + (x - 1047) = x by omega] at hh

theorem packedRootChecksrrrlrrll (x : ℕ) (hl : 1044 ≤ x) (hh : x < 1048) :
    fullRoot x = true := by
  by_cases cut : x < 1046
  ·
    exact packedRootChecksrrrlrrlll x hl cut
  ·
    exact packedRootChecksrrrlrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrlrll : ∀ x : Fin 1, fullRoot (1048 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrlrlr : ∀ x : Fin 1, fullRoot (1049 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrrlrl (x : ℕ) (hl : 1048 ≤ x) (hh : x < 1050) :
    fullRoot x = true := by
  by_cases cut : x < 1049
  ·
    have hh := packedRootChecksrrrlrrlrll (⟨x - 1048, by omega⟩ : Fin 1)
    rwa [show 1048 + (x - 1048) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrrlrlr (⟨x - 1049, by omega⟩ : Fin 1)
    rwa [show 1049 + (x - 1049) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrlrrl : ∀ x : Fin 1, fullRoot (1050 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrlrrrl : ∀ x : Fin 1, fullRoot (1051 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrlrrrr : ∀ x : Fin 1, fullRoot (1052 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot1052

theorem packedRootChecksrrrlrrlrrr (x : ℕ) (hl : 1051 ≤ x) (hh : x < 1053) :
    fullRoot x = true := by
  by_cases cut : x < 1052
  ·
    have hh := packedRootChecksrrrlrrlrrrl (⟨x - 1051, by omega⟩ : Fin 1)
    rwa [show 1051 + (x - 1051) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrrlrrrr (⟨x - 1052, by omega⟩ : Fin 1)
    rwa [show 1052 + (x - 1052) = x by omega] at hh

theorem packedRootChecksrrrlrrlrr (x : ℕ) (hl : 1050 ≤ x) (hh : x < 1053) :
    fullRoot x = true := by
  by_cases cut : x < 1051
  ·
    have hh := packedRootChecksrrrlrrlrrl (⟨x - 1050, by omega⟩ : Fin 1)
    rwa [show 1050 + (x - 1050) = x by omega] at hh
  ·
    exact packedRootChecksrrrlrrlrrr x (by omega) hh

theorem packedRootChecksrrrlrrlr (x : ℕ) (hl : 1048 ≤ x) (hh : x < 1053) :
    fullRoot x = true := by
  by_cases cut : x < 1050
  ·
    exact packedRootChecksrrrlrrlrl x hl cut
  ·
    exact packedRootChecksrrrlrrlrr x (by omega) hh

theorem packedRootChecksrrrlrrl (x : ℕ) (hl : 1044 ≤ x) (hh : x < 1053) :
    fullRoot x = true := by
  by_cases cut : x < 1048
  ·
    exact packedRootChecksrrrlrrll x hl cut
  ·
    exact packedRootChecksrrrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrrlll : ∀ x : Fin 1, fullRoot (1053 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrrllr : ∀ x : Fin 1, fullRoot (1054 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrrrll (x : ℕ) (hl : 1053 ≤ x) (hh : x < 1055) :
    fullRoot x = true := by
  by_cases cut : x < 1054
  ·
    have hh := packedRootChecksrrrlrrrlll (⟨x - 1053, by omega⟩ : Fin 1)
    rwa [show 1053 + (x - 1053) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrrrllr (⟨x - 1054, by omega⟩ : Fin 1)
    rwa [show 1054 + (x - 1054) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrrlrl : ∀ x : Fin 1, fullRoot (1055 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrrlrr : ∀ x : Fin 1, fullRoot (1056 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrrrlr (x : ℕ) (hl : 1055 ≤ x) (hh : x < 1057) :
    fullRoot x = true := by
  by_cases cut : x < 1056
  ·
    have hh := packedRootChecksrrrlrrrlrl (⟨x - 1055, by omega⟩ : Fin 1)
    rwa [show 1055 + (x - 1055) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrrrlrr (⟨x - 1056, by omega⟩ : Fin 1)
    rwa [show 1056 + (x - 1056) = x by omega] at hh

theorem packedRootChecksrrrlrrrl (x : ℕ) (hl : 1053 ≤ x) (hh : x < 1057) :
    fullRoot x = true := by
  by_cases cut : x < 1055
  ·
    exact packedRootChecksrrrlrrrll x hl cut
  ·
    exact packedRootChecksrrrlrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrrrll : ∀ x : Fin 1, fullRoot (1057 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrrrlr : ∀ x : Fin 1, fullRoot (1058 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrrrrl (x : ℕ) (hl : 1057 ≤ x) (hh : x < 1059) :
    fullRoot x = true := by
  by_cases cut : x < 1058
  ·
    have hh := packedRootChecksrrrlrrrrll (⟨x - 1057, by omega⟩ : Fin 1)
    rwa [show 1057 + (x - 1057) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrrrrlr (⟨x - 1058, by omega⟩ : Fin 1)
    rwa [show 1058 + (x - 1058) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrrrrl : ∀ x : Fin 1, fullRoot (1059 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrrrrrl : ∀ x : Fin 1, fullRoot (1060 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrlrrrrrrr : ∀ x : Fin 1, fullRoot (1061 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrlrrrrrr (x : ℕ) (hl : 1060 ≤ x) (hh : x < 1062) :
    fullRoot x = true := by
  by_cases cut : x < 1061
  ·
    have hh := packedRootChecksrrrlrrrrrrl (⟨x - 1060, by omega⟩ : Fin 1)
    rwa [show 1060 + (x - 1060) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrlrrrrrrr (⟨x - 1061, by omega⟩ : Fin 1)
    rwa [show 1061 + (x - 1061) = x by omega] at hh

theorem packedRootChecksrrrlrrrrr (x : ℕ) (hl : 1059 ≤ x) (hh : x < 1062) :
    fullRoot x = true := by
  by_cases cut : x < 1060
  ·
    have hh := packedRootChecksrrrlrrrrrl (⟨x - 1059, by omega⟩ : Fin 1)
    rwa [show 1059 + (x - 1059) = x by omega] at hh
  ·
    exact packedRootChecksrrrlrrrrrr x (by omega) hh

theorem packedRootChecksrrrlrrrr (x : ℕ) (hl : 1057 ≤ x) (hh : x < 1062) :
    fullRoot x = true := by
  by_cases cut : x < 1059
  ·
    exact packedRootChecksrrrlrrrrl x hl cut
  ·
    exact packedRootChecksrrrlrrrrr x (by omega) hh

theorem packedRootChecksrrrlrrr (x : ℕ) (hl : 1053 ≤ x) (hh : x < 1062) :
    fullRoot x = true := by
  by_cases cut : x < 1057
  ·
    exact packedRootChecksrrrlrrrl x hl cut
  ·
    exact packedRootChecksrrrlrrrr x (by omega) hh

theorem packedRootChecksrrrlrr (x : ℕ) (hl : 1044 ≤ x) (hh : x < 1062) :
    fullRoot x = true := by
  by_cases cut : x < 1053
  ·
    exact packedRootChecksrrrlrrl x hl cut
  ·
    exact packedRootChecksrrrlrrr x (by omega) hh

theorem packedRootChecksrrrlr (x : ℕ) (hl : 1026 ≤ x) (hh : x < 1062) :
    fullRoot x = true := by
  by_cases cut : x < 1044
  ·
    exact packedRootChecksrrrlrl x hl cut
  ·
    exact packedRootChecksrrrlrr x (by omega) hh

theorem packedRootChecksrrrl (x : ℕ) (hl : 991 ≤ x) (hh : x < 1062) :
    fullRoot x = true := by
  by_cases cut : x < 1026
  ·
    exact packedRootChecksrrrll x hl cut
  ·
    exact packedRootChecksrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllllll : ∀ x : Fin 1, fullRoot (1062 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlllllr : ∀ x : Fin 1, fullRoot (1063 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlllll (x : ℕ) (hl : 1062 ≤ x) (hh : x < 1064) :
    fullRoot x = true := by
  by_cases cut : x < 1063
  ·
    have hh := packedRootChecksrrrrllllll (⟨x - 1062, by omega⟩ : Fin 1)
    rwa [show 1062 + (x - 1062) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlllllr (⟨x - 1063, by omega⟩ : Fin 1)
    rwa [show 1063 + (x - 1063) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllllrl : ∀ x : Fin 1, fullRoot (1064 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllllrr : ∀ x : Fin 1, fullRoot (1065 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrllllr (x : ℕ) (hl : 1064 ≤ x) (hh : x < 1066) :
    fullRoot x = true := by
  by_cases cut : x < 1065
  ·
    have hh := packedRootChecksrrrrllllrl (⟨x - 1064, by omega⟩ : Fin 1)
    rwa [show 1064 + (x - 1064) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrllllrr (⟨x - 1065, by omega⟩ : Fin 1)
    rwa [show 1065 + (x - 1065) = x by omega] at hh

theorem packedRootChecksrrrrllll (x : ℕ) (hl : 1062 ≤ x) (hh : x < 1066) :
    fullRoot x = true := by
  by_cases cut : x < 1064
  ·
    exact packedRootChecksrrrrlllll x hl cut
  ·
    exact packedRootChecksrrrrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlllrll : ∀ x : Fin 1, fullRoot (1066 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlllrlr : ∀ x : Fin 1, fullRoot (1067 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlllrl (x : ℕ) (hl : 1066 ≤ x) (hh : x < 1068) :
    fullRoot x = true := by
  by_cases cut : x < 1067
  ·
    have hh := packedRootChecksrrrrlllrll (⟨x - 1066, by omega⟩ : Fin 1)
    rwa [show 1066 + (x - 1066) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlllrlr (⟨x - 1067, by omega⟩ : Fin 1)
    rwa [show 1067 + (x - 1067) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlllrrl : ∀ x : Fin 1, fullRoot (1068 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlllrrr : ∀ x : Fin 1, fullRoot (1069 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlllrr (x : ℕ) (hl : 1068 ≤ x) (hh : x < 1070) :
    fullRoot x = true := by
  by_cases cut : x < 1069
  ·
    have hh := packedRootChecksrrrrlllrrl (⟨x - 1068, by omega⟩ : Fin 1)
    rwa [show 1068 + (x - 1068) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlllrrr (⟨x - 1069, by omega⟩ : Fin 1)
    rwa [show 1069 + (x - 1069) = x by omega] at hh

theorem packedRootChecksrrrrlllr (x : ℕ) (hl : 1066 ≤ x) (hh : x < 1070) :
    fullRoot x = true := by
  by_cases cut : x < 1068
  ·
    exact packedRootChecksrrrrlllrl x hl cut
  ·
    exact packedRootChecksrrrrlllrr x (by omega) hh

theorem packedRootChecksrrrrlll (x : ℕ) (hl : 1062 ≤ x) (hh : x < 1070) :
    fullRoot x = true := by
  by_cases cut : x < 1066
  ·
    exact packedRootChecksrrrrllll x hl cut
  ·
    exact packedRootChecksrrrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllrlll : ∀ x : Fin 1, fullRoot (1070 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllrllr : ∀ x : Fin 1, fullRoot (1071 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrllrll (x : ℕ) (hl : 1070 ≤ x) (hh : x < 1072) :
    fullRoot x = true := by
  by_cases cut : x < 1071
  ·
    have hh := packedRootChecksrrrrllrlll (⟨x - 1070, by omega⟩ : Fin 1)
    rwa [show 1070 + (x - 1070) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrllrllr (⟨x - 1071, by omega⟩ : Fin 1)
    rwa [show 1071 + (x - 1071) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllrlrl : ∀ x : Fin 1, fullRoot (1072 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllrlrr : ∀ x : Fin 1, fullRoot (1073 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrllrlr (x : ℕ) (hl : 1072 ≤ x) (hh : x < 1074) :
    fullRoot x = true := by
  by_cases cut : x < 1073
  ·
    have hh := packedRootChecksrrrrllrlrl (⟨x - 1072, by omega⟩ : Fin 1)
    rwa [show 1072 + (x - 1072) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrllrlrr (⟨x - 1073, by omega⟩ : Fin 1)
    rwa [show 1073 + (x - 1073) = x by omega] at hh

theorem packedRootChecksrrrrllrl (x : ℕ) (hl : 1070 ≤ x) (hh : x < 1074) :
    fullRoot x = true := by
  by_cases cut : x < 1072
  ·
    exact packedRootChecksrrrrllrll x hl cut
  ·
    exact packedRootChecksrrrrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllrrll : ∀ x : Fin 1, fullRoot (1074 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllrrlr : ∀ x : Fin 1, fullRoot (1075 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrllrrl (x : ℕ) (hl : 1074 ≤ x) (hh : x < 1076) :
    fullRoot x = true := by
  by_cases cut : x < 1075
  ·
    have hh := packedRootChecksrrrrllrrll (⟨x - 1074, by omega⟩ : Fin 1)
    rwa [show 1074 + (x - 1074) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrllrrlr (⟨x - 1075, by omega⟩ : Fin 1)
    rwa [show 1075 + (x - 1075) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllrrrl : ∀ x : Fin 1, fullRoot (1076 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllrrrrl : ∀ x : Fin 1, fullRoot (1077 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrllrrrrr : ∀ x : Fin 1, fullRoot (1078 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrllrrrr (x : ℕ) (hl : 1077 ≤ x) (hh : x < 1079) :
    fullRoot x = true := by
  by_cases cut : x < 1078
  ·
    have hh := packedRootChecksrrrrllrrrrl (⟨x - 1077, by omega⟩ : Fin 1)
    rwa [show 1077 + (x - 1077) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrllrrrrr (⟨x - 1078, by omega⟩ : Fin 1)
    rwa [show 1078 + (x - 1078) = x by omega] at hh

theorem packedRootChecksrrrrllrrr (x : ℕ) (hl : 1076 ≤ x) (hh : x < 1079) :
    fullRoot x = true := by
  by_cases cut : x < 1077
  ·
    have hh := packedRootChecksrrrrllrrrl (⟨x - 1076, by omega⟩ : Fin 1)
    rwa [show 1076 + (x - 1076) = x by omega] at hh
  ·
    exact packedRootChecksrrrrllrrrr x (by omega) hh

theorem packedRootChecksrrrrllrr (x : ℕ) (hl : 1074 ≤ x) (hh : x < 1079) :
    fullRoot x = true := by
  by_cases cut : x < 1076
  ·
    exact packedRootChecksrrrrllrrl x hl cut
  ·
    exact packedRootChecksrrrrllrrr x (by omega) hh

theorem packedRootChecksrrrrllr (x : ℕ) (hl : 1070 ≤ x) (hh : x < 1079) :
    fullRoot x = true := by
  by_cases cut : x < 1074
  ·
    exact packedRootChecksrrrrllrl x hl cut
  ·
    exact packedRootChecksrrrrllrr x (by omega) hh

theorem packedRootChecksrrrrll (x : ℕ) (hl : 1062 ≤ x) (hh : x < 1079) :
    fullRoot x = true := by
  by_cases cut : x < 1070
  ·
    exact packedRootChecksrrrrlll x hl cut
  ·
    exact packedRootChecksrrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrllll : ∀ x : Fin 1, fullRoot (1079 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrlllr : ∀ x : Fin 1, fullRoot (1080 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlrlll (x : ℕ) (hl : 1079 ≤ x) (hh : x < 1081) :
    fullRoot x = true := by
  by_cases cut : x < 1080
  ·
    have hh := packedRootChecksrrrrlrllll (⟨x - 1079, by omega⟩ : Fin 1)
    rwa [show 1079 + (x - 1079) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlrlllr (⟨x - 1080, by omega⟩ : Fin 1)
    rwa [show 1080 + (x - 1080) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrllrl : ∀ x : Fin 1, fullRoot (1081 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrllrr : ∀ x : Fin 1, fullRoot (1082 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlrllr (x : ℕ) (hl : 1081 ≤ x) (hh : x < 1083) :
    fullRoot x = true := by
  by_cases cut : x < 1082
  ·
    have hh := packedRootChecksrrrrlrllrl (⟨x - 1081, by omega⟩ : Fin 1)
    rwa [show 1081 + (x - 1081) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlrllrr (⟨x - 1082, by omega⟩ : Fin 1)
    rwa [show 1082 + (x - 1082) = x by omega] at hh

theorem packedRootChecksrrrrlrll (x : ℕ) (hl : 1079 ≤ x) (hh : x < 1083) :
    fullRoot x = true := by
  by_cases cut : x < 1081
  ·
    exact packedRootChecksrrrrlrlll x hl cut
  ·
    exact packedRootChecksrrrrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrlrll : ∀ x : Fin 1, fullRoot (1083 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrlrlr : ∀ x : Fin 1, fullRoot (1084 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlrlrl (x : ℕ) (hl : 1083 ≤ x) (hh : x < 1085) :
    fullRoot x = true := by
  by_cases cut : x < 1084
  ·
    have hh := packedRootChecksrrrrlrlrll (⟨x - 1083, by omega⟩ : Fin 1)
    rwa [show 1083 + (x - 1083) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlrlrlr (⟨x - 1084, by omega⟩ : Fin 1)
    rwa [show 1084 + (x - 1084) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrlrrl : ∀ x : Fin 1, fullRoot (1085 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrlrrrl : ∀ x : Fin 1, fullRoot (1086 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrlrrrr : ∀ x : Fin 1, fullRoot (1087 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlrlrrr (x : ℕ) (hl : 1086 ≤ x) (hh : x < 1088) :
    fullRoot x = true := by
  by_cases cut : x < 1087
  ·
    have hh := packedRootChecksrrrrlrlrrrl (⟨x - 1086, by omega⟩ : Fin 1)
    rwa [show 1086 + (x - 1086) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlrlrrrr (⟨x - 1087, by omega⟩ : Fin 1)
    rwa [show 1087 + (x - 1087) = x by omega] at hh

theorem packedRootChecksrrrrlrlrr (x : ℕ) (hl : 1085 ≤ x) (hh : x < 1088) :
    fullRoot x = true := by
  by_cases cut : x < 1086
  ·
    have hh := packedRootChecksrrrrlrlrrl (⟨x - 1085, by omega⟩ : Fin 1)
    rwa [show 1085 + (x - 1085) = x by omega] at hh
  ·
    exact packedRootChecksrrrrlrlrrr x (by omega) hh

theorem packedRootChecksrrrrlrlr (x : ℕ) (hl : 1083 ≤ x) (hh : x < 1088) :
    fullRoot x = true := by
  by_cases cut : x < 1085
  ·
    exact packedRootChecksrrrrlrlrl x hl cut
  ·
    exact packedRootChecksrrrrlrlrr x (by omega) hh

theorem packedRootChecksrrrrlrl (x : ℕ) (hl : 1079 ≤ x) (hh : x < 1088) :
    fullRoot x = true := by
  by_cases cut : x < 1083
  ·
    exact packedRootChecksrrrrlrll x hl cut
  ·
    exact packedRootChecksrrrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrrlll : ∀ x : Fin 1, fullRoot (1088 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrrllr : ∀ x : Fin 1, fullRoot (1089 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlrrll (x : ℕ) (hl : 1088 ≤ x) (hh : x < 1090) :
    fullRoot x = true := by
  by_cases cut : x < 1089
  ·
    have hh := packedRootChecksrrrrlrrlll (⟨x - 1088, by omega⟩ : Fin 1)
    rwa [show 1088 + (x - 1088) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlrrllr (⟨x - 1089, by omega⟩ : Fin 1)
    rwa [show 1089 + (x - 1089) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrrlrl : ∀ x : Fin 1, fullRoot (1090 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrrlrr : ∀ x : Fin 1, fullRoot (1091 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlrrlr (x : ℕ) (hl : 1090 ≤ x) (hh : x < 1092) :
    fullRoot x = true := by
  by_cases cut : x < 1091
  ·
    have hh := packedRootChecksrrrrlrrlrl (⟨x - 1090, by omega⟩ : Fin 1)
    rwa [show 1090 + (x - 1090) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlrrlrr (⟨x - 1091, by omega⟩ : Fin 1)
    rwa [show 1091 + (x - 1091) = x by omega] at hh

theorem packedRootChecksrrrrlrrl (x : ℕ) (hl : 1088 ≤ x) (hh : x < 1092) :
    fullRoot x = true := by
  by_cases cut : x < 1090
  ·
    exact packedRootChecksrrrrlrrll x hl cut
  ·
    exact packedRootChecksrrrrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrrrll : ∀ x : Fin 1, fullRoot (1092 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrrrlr : ∀ x : Fin 1, fullRoot (1093 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlrrrl (x : ℕ) (hl : 1092 ≤ x) (hh : x < 1094) :
    fullRoot x = true := by
  by_cases cut : x < 1093
  ·
    have hh := packedRootChecksrrrrlrrrll (⟨x - 1092, by omega⟩ : Fin 1)
    rwa [show 1092 + (x - 1092) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlrrrlr (⟨x - 1093, by omega⟩ : Fin 1)
    rwa [show 1093 + (x - 1093) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrrrrl : ∀ x : Fin 1, fullRoot (1094 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrrrrrl : ∀ x : Fin 1, fullRoot (1095 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrlrrrrrr : ∀ x : Fin 1, fullRoot (1096 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrlrrrrr (x : ℕ) (hl : 1095 ≤ x) (hh : x < 1097) :
    fullRoot x = true := by
  by_cases cut : x < 1096
  ·
    have hh := packedRootChecksrrrrlrrrrrl (⟨x - 1095, by omega⟩ : Fin 1)
    rwa [show 1095 + (x - 1095) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrlrrrrrr (⟨x - 1096, by omega⟩ : Fin 1)
    rwa [show 1096 + (x - 1096) = x by omega] at hh

theorem packedRootChecksrrrrlrrrr (x : ℕ) (hl : 1094 ≤ x) (hh : x < 1097) :
    fullRoot x = true := by
  by_cases cut : x < 1095
  ·
    have hh := packedRootChecksrrrrlrrrrl (⟨x - 1094, by omega⟩ : Fin 1)
    rwa [show 1094 + (x - 1094) = x by omega] at hh
  ·
    exact packedRootChecksrrrrlrrrrr x (by omega) hh

theorem packedRootChecksrrrrlrrr (x : ℕ) (hl : 1092 ≤ x) (hh : x < 1097) :
    fullRoot x = true := by
  by_cases cut : x < 1094
  ·
    exact packedRootChecksrrrrlrrrl x hl cut
  ·
    exact packedRootChecksrrrrlrrrr x (by omega) hh

theorem packedRootChecksrrrrlrr (x : ℕ) (hl : 1088 ≤ x) (hh : x < 1097) :
    fullRoot x = true := by
  by_cases cut : x < 1092
  ·
    exact packedRootChecksrrrrlrrl x hl cut
  ·
    exact packedRootChecksrrrrlrrr x (by omega) hh

theorem packedRootChecksrrrrlr (x : ℕ) (hl : 1079 ≤ x) (hh : x < 1097) :
    fullRoot x = true := by
  by_cases cut : x < 1088
  ·
    exact packedRootChecksrrrrlrl x hl cut
  ·
    exact packedRootChecksrrrrlrr x (by omega) hh

theorem packedRootChecksrrrrl (x : ℕ) (hl : 1062 ≤ x) (hh : x < 1097) :
    fullRoot x = true := by
  by_cases cut : x < 1079
  ·
    exact packedRootChecksrrrrll x hl cut
  ·
    exact packedRootChecksrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlllll : ∀ x : Fin 1, fullRoot (1097 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrllllr : ∀ x : Fin 1, fullRoot (1098 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrllll (x : ℕ) (hl : 1097 ≤ x) (hh : x < 1099) :
    fullRoot x = true := by
  by_cases cut : x < 1098
  ·
    have hh := packedRootChecksrrrrrlllll (⟨x - 1097, by omega⟩ : Fin 1)
    rwa [show 1097 + (x - 1097) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrllllr (⟨x - 1098, by omega⟩ : Fin 1)
    rwa [show 1098 + (x - 1098) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlllrl : ∀ x : Fin 1, fullRoot (1099 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlllrr : ∀ x : Fin 1, fullRoot (1100 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrlllr (x : ℕ) (hl : 1099 ≤ x) (hh : x < 1101) :
    fullRoot x = true := by
  by_cases cut : x < 1100
  ·
    have hh := packedRootChecksrrrrrlllrl (⟨x - 1099, by omega⟩ : Fin 1)
    rwa [show 1099 + (x - 1099) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrlllrr (⟨x - 1100, by omega⟩ : Fin 1)
    rwa [show 1100 + (x - 1100) = x by omega] at hh

theorem packedRootChecksrrrrrlll (x : ℕ) (hl : 1097 ≤ x) (hh : x < 1101) :
    fullRoot x = true := by
  by_cases cut : x < 1099
  ·
    exact packedRootChecksrrrrrllll x hl cut
  ·
    exact packedRootChecksrrrrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrllrll : ∀ x : Fin 1, fullRoot (1101 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrllrlr : ∀ x : Fin 1, fullRoot (1102 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrllrl (x : ℕ) (hl : 1101 ≤ x) (hh : x < 1103) :
    fullRoot x = true := by
  by_cases cut : x < 1102
  ·
    have hh := packedRootChecksrrrrrllrll (⟨x - 1101, by omega⟩ : Fin 1)
    rwa [show 1101 + (x - 1101) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrllrlr (⟨x - 1102, by omega⟩ : Fin 1)
    rwa [show 1102 + (x - 1102) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrllrrl : ∀ x : Fin 1, fullRoot (1103 + x.val) = true := by
  decide +kernel

end JR13
