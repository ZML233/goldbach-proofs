import Conjectures.TriangleLogSaving.Jr13.G283Jr13PackedDataPart07

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrllrrrl : ∀ x : Fin 1, fullRoot (1104 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrllrrrr : ∀ x : Fin 1, fullRoot (1105 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrllrrr (x : ℕ) (hl : 1104 ≤ x) (hh : x < 1106) :
    fullRoot x = true := by
  by_cases cut : x < 1105
  ·
    have hh := packedRootChecksrrrrrllrrrl (⟨x - 1104, by omega⟩ : Fin 1)
    rwa [show 1104 + (x - 1104) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrllrrrr (⟨x - 1105, by omega⟩ : Fin 1)
    rwa [show 1105 + (x - 1105) = x by omega] at hh

theorem packedRootChecksrrrrrllrr (x : ℕ) (hl : 1103 ≤ x) (hh : x < 1106) :
    fullRoot x = true := by
  by_cases cut : x < 1104
  ·
    have hh := packedRootChecksrrrrrllrrl (⟨x - 1103, by omega⟩ : Fin 1)
    rwa [show 1103 + (x - 1103) = x by omega] at hh
  ·
    exact packedRootChecksrrrrrllrrr x (by omega) hh

theorem packedRootChecksrrrrrllr (x : ℕ) (hl : 1101 ≤ x) (hh : x < 1106) :
    fullRoot x = true := by
  by_cases cut : x < 1103
  ·
    exact packedRootChecksrrrrrllrl x hl cut
  ·
    exact packedRootChecksrrrrrllrr x (by omega) hh

theorem packedRootChecksrrrrrll (x : ℕ) (hl : 1097 ≤ x) (hh : x < 1106) :
    fullRoot x = true := by
  by_cases cut : x < 1101
  ·
    exact packedRootChecksrrrrrlll x hl cut
  ·
    exact packedRootChecksrrrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlrlll : ∀ x : Fin 1, fullRoot (1106 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlrllr : ∀ x : Fin 1, fullRoot (1107 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrlrll (x : ℕ) (hl : 1106 ≤ x) (hh : x < 1108) :
    fullRoot x = true := by
  by_cases cut : x < 1107
  ·
    have hh := packedRootChecksrrrrrlrlll (⟨x - 1106, by omega⟩ : Fin 1)
    rwa [show 1106 + (x - 1106) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrlrllr (⟨x - 1107, by omega⟩ : Fin 1)
    rwa [show 1107 + (x - 1107) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlrlrl : ∀ x : Fin 1, fullRoot (1108 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlrlrr : ∀ x : Fin 1, fullRoot (1109 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrlrlr (x : ℕ) (hl : 1108 ≤ x) (hh : x < 1110) :
    fullRoot x = true := by
  by_cases cut : x < 1109
  ·
    have hh := packedRootChecksrrrrrlrlrl (⟨x - 1108, by omega⟩ : Fin 1)
    rwa [show 1108 + (x - 1108) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrlrlrr (⟨x - 1109, by omega⟩ : Fin 1)
    rwa [show 1109 + (x - 1109) = x by omega] at hh

theorem packedRootChecksrrrrrlrl (x : ℕ) (hl : 1106 ≤ x) (hh : x < 1110) :
    fullRoot x = true := by
  by_cases cut : x < 1108
  ·
    exact packedRootChecksrrrrrlrll x hl cut
  ·
    exact packedRootChecksrrrrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlrrll : ∀ x : Fin 1, fullRoot (1110 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlrrlr : ∀ x : Fin 1, fullRoot (1111 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrlrrl (x : ℕ) (hl : 1110 ≤ x) (hh : x < 1112) :
    fullRoot x = true := by
  by_cases cut : x < 1111
  ·
    have hh := packedRootChecksrrrrrlrrll (⟨x - 1110, by omega⟩ : Fin 1)
    rwa [show 1110 + (x - 1110) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrlrrlr (⟨x - 1111, by omega⟩ : Fin 1)
    rwa [show 1111 + (x - 1111) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlrrrl : ∀ x : Fin 1, fullRoot (1112 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlrrrrl : ∀ x : Fin 1, fullRoot (1113 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrlrrrrr : ∀ x : Fin 1, fullRoot (1114 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrlrrrr (x : ℕ) (hl : 1113 ≤ x) (hh : x < 1115) :
    fullRoot x = true := by
  by_cases cut : x < 1114
  ·
    have hh := packedRootChecksrrrrrlrrrrl (⟨x - 1113, by omega⟩ : Fin 1)
    rwa [show 1113 + (x - 1113) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrlrrrrr (⟨x - 1114, by omega⟩ : Fin 1)
    rwa [show 1114 + (x - 1114) = x by omega] at hh

theorem packedRootChecksrrrrrlrrr (x : ℕ) (hl : 1112 ≤ x) (hh : x < 1115) :
    fullRoot x = true := by
  by_cases cut : x < 1113
  ·
    have hh := packedRootChecksrrrrrlrrrl (⟨x - 1112, by omega⟩ : Fin 1)
    rwa [show 1112 + (x - 1112) = x by omega] at hh
  ·
    exact packedRootChecksrrrrrlrrrr x (by omega) hh

theorem packedRootChecksrrrrrlrr (x : ℕ) (hl : 1110 ≤ x) (hh : x < 1115) :
    fullRoot x = true := by
  by_cases cut : x < 1112
  ·
    exact packedRootChecksrrrrrlrrl x hl cut
  ·
    exact packedRootChecksrrrrrlrrr x (by omega) hh

theorem packedRootChecksrrrrrlr (x : ℕ) (hl : 1106 ≤ x) (hh : x < 1115) :
    fullRoot x = true := by
  by_cases cut : x < 1110
  ·
    exact packedRootChecksrrrrrlrl x hl cut
  ·
    exact packedRootChecksrrrrrlrr x (by omega) hh

theorem packedRootChecksrrrrrl (x : ℕ) (hl : 1097 ≤ x) (hh : x < 1115) :
    fullRoot x = true := by
  by_cases cut : x < 1106
  ·
    exact packedRootChecksrrrrrll x hl cut
  ·
    exact packedRootChecksrrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrllll : ∀ x : Fin 1, fullRoot (1115 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrlllr : ∀ x : Fin 1, fullRoot (1116 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrrlll (x : ℕ) (hl : 1115 ≤ x) (hh : x < 1117) :
    fullRoot x = true := by
  by_cases cut : x < 1116
  ·
    have hh := packedRootChecksrrrrrrllll (⟨x - 1115, by omega⟩ : Fin 1)
    rwa [show 1115 + (x - 1115) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrrlllr (⟨x - 1116, by omega⟩ : Fin 1)
    rwa [show 1116 + (x - 1116) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrllrl : ∀ x : Fin 1, fullRoot (1117 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrllrr : ∀ x : Fin 1, fullRoot (1118 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrrllr (x : ℕ) (hl : 1117 ≤ x) (hh : x < 1119) :
    fullRoot x = true := by
  by_cases cut : x < 1118
  ·
    have hh := packedRootChecksrrrrrrllrl (⟨x - 1117, by omega⟩ : Fin 1)
    rwa [show 1117 + (x - 1117) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrrllrr (⟨x - 1118, by omega⟩ : Fin 1)
    rwa [show 1118 + (x - 1118) = x by omega] at hh

theorem packedRootChecksrrrrrrll (x : ℕ) (hl : 1115 ≤ x) (hh : x < 1119) :
    fullRoot x = true := by
  by_cases cut : x < 1117
  ·
    exact packedRootChecksrrrrrrlll x hl cut
  ·
    exact packedRootChecksrrrrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrlrll : ∀ x : Fin 1, fullRoot (1119 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrlrlr : ∀ x : Fin 1, fullRoot (1120 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrrlrl (x : ℕ) (hl : 1119 ≤ x) (hh : x < 1121) :
    fullRoot x = true := by
  by_cases cut : x < 1120
  ·
    have hh := packedRootChecksrrrrrrlrll (⟨x - 1119, by omega⟩ : Fin 1)
    rwa [show 1119 + (x - 1119) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrrlrlr (⟨x - 1120, by omega⟩ : Fin 1)
    rwa [show 1120 + (x - 1120) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrlrrl : ∀ x : Fin 1, fullRoot (1121 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrlrrrl : ∀ x : Fin 1, fullRoot (1122 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrlrrrr : ∀ x : Fin 1, fullRoot (1123 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrrlrrr (x : ℕ) (hl : 1122 ≤ x) (hh : x < 1124) :
    fullRoot x = true := by
  by_cases cut : x < 1123
  ·
    have hh := packedRootChecksrrrrrrlrrrl (⟨x - 1122, by omega⟩ : Fin 1)
    rwa [show 1122 + (x - 1122) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrrlrrrr (⟨x - 1123, by omega⟩ : Fin 1)
    rwa [show 1123 + (x - 1123) = x by omega] at hh

theorem packedRootChecksrrrrrrlrr (x : ℕ) (hl : 1121 ≤ x) (hh : x < 1124) :
    fullRoot x = true := by
  by_cases cut : x < 1122
  ·
    have hh := packedRootChecksrrrrrrlrrl (⟨x - 1121, by omega⟩ : Fin 1)
    rwa [show 1121 + (x - 1121) = x by omega] at hh
  ·
    exact packedRootChecksrrrrrrlrrr x (by omega) hh

theorem packedRootChecksrrrrrrlr (x : ℕ) (hl : 1119 ≤ x) (hh : x < 1124) :
    fullRoot x = true := by
  by_cases cut : x < 1121
  ·
    exact packedRootChecksrrrrrrlrl x hl cut
  ·
    exact packedRootChecksrrrrrrlrr x (by omega) hh

theorem packedRootChecksrrrrrrl (x : ℕ) (hl : 1115 ≤ x) (hh : x < 1124) :
    fullRoot x = true := by
  by_cases cut : x < 1119
  ·
    exact packedRootChecksrrrrrrll x hl cut
  ·
    exact packedRootChecksrrrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrrlll : ∀ x : Fin 1, fullRoot (1124 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrrllr : ∀ x : Fin 1, fullRoot (1125 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot1125

theorem packedRootChecksrrrrrrrll (x : ℕ) (hl : 1124 ≤ x) (hh : x < 1126) :
    fullRoot x = true := by
  by_cases cut : x < 1125
  ·
    have hh := packedRootChecksrrrrrrrlll (⟨x - 1124, by omega⟩ : Fin 1)
    rwa [show 1124 + (x - 1124) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrrrllr (⟨x - 1125, by omega⟩ : Fin 1)
    rwa [show 1125 + (x - 1125) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrrlrl : ∀ x : Fin 1, fullRoot (1126 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot1126

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrrlrr : ∀ x : Fin 1, fullRoot (1127 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrrrlr (x : ℕ) (hl : 1126 ≤ x) (hh : x < 1128) :
    fullRoot x = true := by
  by_cases cut : x < 1127
  ·
    have hh := packedRootChecksrrrrrrrlrl (⟨x - 1126, by omega⟩ : Fin 1)
    rwa [show 1126 + (x - 1126) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrrrlrr (⟨x - 1127, by omega⟩ : Fin 1)
    rwa [show 1127 + (x - 1127) = x by omega] at hh

theorem packedRootChecksrrrrrrrl (x : ℕ) (hl : 1124 ≤ x) (hh : x < 1128) :
    fullRoot x = true := by
  by_cases cut : x < 1126
  ·
    exact packedRootChecksrrrrrrrll x hl cut
  ·
    exact packedRootChecksrrrrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrrrll : ∀ x : Fin 1, fullRoot (1128 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot1128

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrrrlr : ∀ x : Fin 1, fullRoot (1129 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using packetRoot1129

theorem packedRootChecksrrrrrrrrl (x : ℕ) (hl : 1128 ≤ x) (hh : x < 1130) :
    fullRoot x = true := by
  by_cases cut : x < 1129
  ·
    have hh := packedRootChecksrrrrrrrrll (⟨x - 1128, by omega⟩ : Fin 1)
    rwa [show 1128 + (x - 1128) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrrrrlr (⟨x - 1129, by omega⟩ : Fin 1)
    rwa [show 1129 + (x - 1129) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrrrrl : ∀ x : Fin 1, fullRoot (1130 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrrrrrl : ∀ x : Fin 1, fullRoot (1131 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrrrrrrrrrr : ∀ x : Fin 1, fullRoot (1132 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrrrrrrrrr (x : ℕ) (hl : 1131 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 1132
  ·
    have hh := packedRootChecksrrrrrrrrrrl (⟨x - 1131, by omega⟩ : Fin 1)
    rwa [show 1131 + (x - 1131) = x by omega] at hh
  ·
    have hh := packedRootChecksrrrrrrrrrrr (⟨x - 1132, by omega⟩ : Fin 1)
    rwa [show 1132 + (x - 1132) = x by omega] at hh

theorem packedRootChecksrrrrrrrrr (x : ℕ) (hl : 1130 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 1131
  ·
    have hh := packedRootChecksrrrrrrrrrl (⟨x - 1130, by omega⟩ : Fin 1)
    rwa [show 1130 + (x - 1130) = x by omega] at hh
  ·
    exact packedRootChecksrrrrrrrrrr x (by omega) hh

theorem packedRootChecksrrrrrrrr (x : ℕ) (hl : 1128 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 1130
  ·
    exact packedRootChecksrrrrrrrrl x hl cut
  ·
    exact packedRootChecksrrrrrrrrr x (by omega) hh

theorem packedRootChecksrrrrrrr (x : ℕ) (hl : 1124 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 1128
  ·
    exact packedRootChecksrrrrrrrl x hl cut
  ·
    exact packedRootChecksrrrrrrrr x (by omega) hh

theorem packedRootChecksrrrrrr (x : ℕ) (hl : 1115 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 1124
  ·
    exact packedRootChecksrrrrrrl x hl cut
  ·
    exact packedRootChecksrrrrrrr x (by omega) hh

theorem packedRootChecksrrrrr (x : ℕ) (hl : 1097 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 1115
  ·
    exact packedRootChecksrrrrrl x hl cut
  ·
    exact packedRootChecksrrrrrr x (by omega) hh

theorem packedRootChecksrrrr (x : ℕ) (hl : 1062 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 1097
  ·
    exact packedRootChecksrrrrl x hl cut
  ·
    exact packedRootChecksrrrrr x (by omega) hh

theorem packedRootChecksrrr (x : ℕ) (hl : 991 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 1062
  ·
    exact packedRootChecksrrrl x hl cut
  ·
    exact packedRootChecksrrrr x (by omega) hh

theorem packedRootChecksrr (x : ℕ) (hl : 849 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 991
  ·
    exact packedRootChecksrrl x hl cut
  ·
    exact packedRootChecksrrr x (by omega) hh

theorem packedRootChecksr (x : ℕ) (hl : 566 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 849
  ·
    exact packedRootChecksrl x hl cut
  ·
    exact packedRootChecksrr x (by omega) hh

theorem packedRootChecks (x : ℕ) (hl : 0 ≤ x) (hh : x < 1133) :
    fullRoot x = true := by
  by_cases cut : x < 566
  ·
    exact packedRootChecksl x hl cut
  ·
    exact packedRootChecksr x (by omega) hh

def packetsFromCertifiedRoots (oldRoots : LegacyRootChecks)
    (adj : ∀ x : Fin 1129, columnAdjOK x.val = true) : PacketCertificates :=
  packets_of_finite oldRoots adj fun a r =>
    ⟨0,1133,Nat.zero_le r.val,r.isLt,packedRootChecks a.val (Nat.zero_le a.val) a.isLt⟩

end JR13
