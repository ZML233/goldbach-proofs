import Conjectures.TriangleLogSaving.Jr13.G283Jr13PackedDataPart00

namespace JR13
open Finset

theorem packedRootCheckslllrrrll (x : ℕ) (hl : 123 ≤ x) (hh : x < 127) :
    fullRoot x = true := by
  by_cases cut : x < 125
  ·
    exact packedRootCheckslllrrrlll x hl cut
  ·
    exact packedRootCheckslllrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrlrll : ∀ x : Fin 1, fullRoot (127 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrlrlr : ∀ x : Fin 1, fullRoot (128 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrrlrl (x : ℕ) (hl : 127 ≤ x) (hh : x < 129) :
    fullRoot x = true := by
  by_cases cut : x < 128
  ·
    have hh := packedRootCheckslllrrrlrll (⟨x - 127, by omega⟩ : Fin 1)
    rwa [show 127 + (x - 127) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrrlrlr (⟨x - 128, by omega⟩ : Fin 1)
    rwa [show 128 + (x - 128) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrlrrl : ∀ x : Fin 1, fullRoot (129 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrlrrrl : ∀ x : Fin 1, fullRoot (130 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrlrrrr : ∀ x : Fin 1, fullRoot (131 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrrlrrr (x : ℕ) (hl : 130 ≤ x) (hh : x < 132) :
    fullRoot x = true := by
  by_cases cut : x < 131
  ·
    have hh := packedRootCheckslllrrrlrrrl (⟨x - 130, by omega⟩ : Fin 1)
    rwa [show 130 + (x - 130) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrrlrrrr (⟨x - 131, by omega⟩ : Fin 1)
    rwa [show 131 + (x - 131) = x by omega] at hh

theorem packedRootCheckslllrrrlrr (x : ℕ) (hl : 129 ≤ x) (hh : x < 132) :
    fullRoot x = true := by
  by_cases cut : x < 130
  ·
    have hh := packedRootCheckslllrrrlrrl (⟨x - 129, by omega⟩ : Fin 1)
    rwa [show 129 + (x - 129) = x by omega] at hh
  ·
    exact packedRootCheckslllrrrlrrr x (by omega) hh

theorem packedRootCheckslllrrrlr (x : ℕ) (hl : 127 ≤ x) (hh : x < 132) :
    fullRoot x = true := by
  by_cases cut : x < 129
  ·
    exact packedRootCheckslllrrrlrl x hl cut
  ·
    exact packedRootCheckslllrrrlrr x (by omega) hh

theorem packedRootCheckslllrrrl (x : ℕ) (hl : 123 ≤ x) (hh : x < 132) :
    fullRoot x = true := by
  by_cases cut : x < 127
  ·
    exact packedRootCheckslllrrrll x hl cut
  ·
    exact packedRootCheckslllrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrrlll : ∀ x : Fin 1, fullRoot (132 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrrllr : ∀ x : Fin 1, fullRoot (133 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrrrll (x : ℕ) (hl : 132 ≤ x) (hh : x < 134) :
    fullRoot x = true := by
  by_cases cut : x < 133
  ·
    have hh := packedRootCheckslllrrrrlll (⟨x - 132, by omega⟩ : Fin 1)
    rwa [show 132 + (x - 132) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrrrllr (⟨x - 133, by omega⟩ : Fin 1)
    rwa [show 133 + (x - 133) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrrlrl : ∀ x : Fin 1, fullRoot (134 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrrlrr : ∀ x : Fin 1, fullRoot (135 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrrrlr (x : ℕ) (hl : 134 ≤ x) (hh : x < 136) :
    fullRoot x = true := by
  by_cases cut : x < 135
  ·
    have hh := packedRootCheckslllrrrrlrl (⟨x - 134, by omega⟩ : Fin 1)
    rwa [show 134 + (x - 134) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrrrlrr (⟨x - 135, by omega⟩ : Fin 1)
    rwa [show 135 + (x - 135) = x by omega] at hh

theorem packedRootCheckslllrrrrl (x : ℕ) (hl : 132 ≤ x) (hh : x < 136) :
    fullRoot x = true := by
  by_cases cut : x < 134
  ·
    exact packedRootCheckslllrrrrll x hl cut
  ·
    exact packedRootCheckslllrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrrrll : ∀ x : Fin 1, fullRoot (136 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrrrlr : ∀ x : Fin 1, fullRoot (137 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrrrrl (x : ℕ) (hl : 136 ≤ x) (hh : x < 138) :
    fullRoot x = true := by
  by_cases cut : x < 137
  ·
    have hh := packedRootCheckslllrrrrrll (⟨x - 136, by omega⟩ : Fin 1)
    rwa [show 136 + (x - 136) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrrrrlr (⟨x - 137, by omega⟩ : Fin 1)
    rwa [show 137 + (x - 137) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrrrrl : ∀ x : Fin 1, fullRoot (138 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrrrrrl : ∀ x : Fin 1, fullRoot (139 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslllrrrrrrrr : ∀ x : Fin 1, fullRoot (140 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslllrrrrrrr (x : ℕ) (hl : 139 ≤ x) (hh : x < 141) :
    fullRoot x = true := by
  by_cases cut : x < 140
  ·
    have hh := packedRootCheckslllrrrrrrrl (⟨x - 139, by omega⟩ : Fin 1)
    rwa [show 139 + (x - 139) = x by omega] at hh
  ·
    have hh := packedRootCheckslllrrrrrrrr (⟨x - 140, by omega⟩ : Fin 1)
    rwa [show 140 + (x - 140) = x by omega] at hh

theorem packedRootCheckslllrrrrrr (x : ℕ) (hl : 138 ≤ x) (hh : x < 141) :
    fullRoot x = true := by
  by_cases cut : x < 139
  ·
    have hh := packedRootCheckslllrrrrrrl (⟨x - 138, by omega⟩ : Fin 1)
    rwa [show 138 + (x - 138) = x by omega] at hh
  ·
    exact packedRootCheckslllrrrrrrr x (by omega) hh

theorem packedRootCheckslllrrrrr (x : ℕ) (hl : 136 ≤ x) (hh : x < 141) :
    fullRoot x = true := by
  by_cases cut : x < 138
  ·
    exact packedRootCheckslllrrrrrl x hl cut
  ·
    exact packedRootCheckslllrrrrrr x (by omega) hh

theorem packedRootCheckslllrrrr (x : ℕ) (hl : 132 ≤ x) (hh : x < 141) :
    fullRoot x = true := by
  by_cases cut : x < 136
  ·
    exact packedRootCheckslllrrrrl x hl cut
  ·
    exact packedRootCheckslllrrrrr x (by omega) hh

theorem packedRootCheckslllrrr (x : ℕ) (hl : 123 ≤ x) (hh : x < 141) :
    fullRoot x = true := by
  by_cases cut : x < 132
  ·
    exact packedRootCheckslllrrrl x hl cut
  ·
    exact packedRootCheckslllrrrr x (by omega) hh

theorem packedRootCheckslllrr (x : ℕ) (hl : 105 ≤ x) (hh : x < 141) :
    fullRoot x = true := by
  by_cases cut : x < 123
  ·
    exact packedRootCheckslllrrl x hl cut
  ·
    exact packedRootCheckslllrrr x (by omega) hh

theorem packedRootCheckslllr (x : ℕ) (hl : 70 ≤ x) (hh : x < 141) :
    fullRoot x = true := by
  by_cases cut : x < 105
  ·
    exact packedRootCheckslllrl x hl cut
  ·
    exact packedRootCheckslllrr x (by omega) hh

theorem packedRootCheckslll (x : ℕ) (hl : 0 ≤ x) (hh : x < 141) :
    fullRoot x = true := by
  by_cases cut : x < 70
  ·
    exact packedRootChecksllll x hl cut
  ·
    exact packedRootCheckslllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllllll : ∀ x : Fin 1, fullRoot (141 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllllllr : ∀ x : Fin 1, fullRoot (142 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllllll (x : ℕ) (hl : 141 ≤ x) (hh : x < 143) :
    fullRoot x = true := by
  by_cases cut : x < 142
  ·
    have hh := packedRootChecksllrlllllll (⟨x - 141, by omega⟩ : Fin 1)
    rwa [show 141 + (x - 141) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllllllr (⟨x - 142, by omega⟩ : Fin 1)
    rwa [show 142 + (x - 142) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllllrl : ∀ x : Fin 1, fullRoot (143 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllllrr : ∀ x : Fin 1, fullRoot (144 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlllllr (x : ℕ) (hl : 143 ≤ x) (hh : x < 145) :
    fullRoot x = true := by
  by_cases cut : x < 144
  ·
    have hh := packedRootChecksllrlllllrl (⟨x - 143, by omega⟩ : Fin 1)
    rwa [show 143 + (x - 143) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlllllrr (⟨x - 144, by omega⟩ : Fin 1)
    rwa [show 144 + (x - 144) = x by omega] at hh

theorem packedRootChecksllrlllll (x : ℕ) (hl : 141 ≤ x) (hh : x < 145) :
    fullRoot x = true := by
  by_cases cut : x < 143
  ·
    exact packedRootChecksllrllllll x hl cut
  ·
    exact packedRootChecksllrlllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllllrll : ∀ x : Fin 1, fullRoot (145 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllllrlr : ∀ x : Fin 1, fullRoot (146 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllllrl (x : ℕ) (hl : 145 ≤ x) (hh : x < 147) :
    fullRoot x = true := by
  by_cases cut : x < 146
  ·
    have hh := packedRootChecksllrllllrll (⟨x - 145, by omega⟩ : Fin 1)
    rwa [show 145 + (x - 145) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllllrlr (⟨x - 146, by omega⟩ : Fin 1)
    rwa [show 146 + (x - 146) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllllrrl : ∀ x : Fin 1, fullRoot (147 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllllrrr : ∀ x : Fin 1, fullRoot (148 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllllrr (x : ℕ) (hl : 147 ≤ x) (hh : x < 149) :
    fullRoot x = true := by
  by_cases cut : x < 148
  ·
    have hh := packedRootChecksllrllllrrl (⟨x - 147, by omega⟩ : Fin 1)
    rwa [show 147 + (x - 147) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllllrrr (⟨x - 148, by omega⟩ : Fin 1)
    rwa [show 148 + (x - 148) = x by omega] at hh

theorem packedRootChecksllrllllr (x : ℕ) (hl : 145 ≤ x) (hh : x < 149) :
    fullRoot x = true := by
  by_cases cut : x < 147
  ·
    exact packedRootChecksllrllllrl x hl cut
  ·
    exact packedRootChecksllrllllrr x (by omega) hh

theorem packedRootChecksllrllll (x : ℕ) (hl : 141 ≤ x) (hh : x < 149) :
    fullRoot x = true := by
  by_cases cut : x < 145
  ·
    exact packedRootChecksllrlllll x hl cut
  ·
    exact packedRootChecksllrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllrlll : ∀ x : Fin 1, fullRoot (149 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllrllr : ∀ x : Fin 1, fullRoot (150 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlllrll (x : ℕ) (hl : 149 ≤ x) (hh : x < 151) :
    fullRoot x = true := by
  by_cases cut : x < 150
  ·
    have hh := packedRootChecksllrlllrlll (⟨x - 149, by omega⟩ : Fin 1)
    rwa [show 149 + (x - 149) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlllrllr (⟨x - 150, by omega⟩ : Fin 1)
    rwa [show 150 + (x - 150) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllrlrl : ∀ x : Fin 1, fullRoot (151 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllrlrr : ∀ x : Fin 1, fullRoot (152 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlllrlr (x : ℕ) (hl : 151 ≤ x) (hh : x < 153) :
    fullRoot x = true := by
  by_cases cut : x < 152
  ·
    have hh := packedRootChecksllrlllrlrl (⟨x - 151, by omega⟩ : Fin 1)
    rwa [show 151 + (x - 151) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlllrlrr (⟨x - 152, by omega⟩ : Fin 1)
    rwa [show 152 + (x - 152) = x by omega] at hh

theorem packedRootChecksllrlllrl (x : ℕ) (hl : 149 ≤ x) (hh : x < 153) :
    fullRoot x = true := by
  by_cases cut : x < 151
  ·
    exact packedRootChecksllrlllrll x hl cut
  ·
    exact packedRootChecksllrlllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllrrll : ∀ x : Fin 1, fullRoot (153 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllrrlr : ∀ x : Fin 1, fullRoot (154 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlllrrl (x : ℕ) (hl : 153 ≤ x) (hh : x < 155) :
    fullRoot x = true := by
  by_cases cut : x < 154
  ·
    have hh := packedRootChecksllrlllrrll (⟨x - 153, by omega⟩ : Fin 1)
    rwa [show 153 + (x - 153) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlllrrlr (⟨x - 154, by omega⟩ : Fin 1)
    rwa [show 154 + (x - 154) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllrrrl : ∀ x : Fin 1, fullRoot (155 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllrrrrl : ∀ x : Fin 1, fullRoot (156 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlllrrrrr : ∀ x : Fin 1, fullRoot (157 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlllrrrr (x : ℕ) (hl : 156 ≤ x) (hh : x < 158) :
    fullRoot x = true := by
  by_cases cut : x < 157
  ·
    have hh := packedRootChecksllrlllrrrrl (⟨x - 156, by omega⟩ : Fin 1)
    rwa [show 156 + (x - 156) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlllrrrrr (⟨x - 157, by omega⟩ : Fin 1)
    rwa [show 157 + (x - 157) = x by omega] at hh

theorem packedRootChecksllrlllrrr (x : ℕ) (hl : 155 ≤ x) (hh : x < 158) :
    fullRoot x = true := by
  by_cases cut : x < 156
  ·
    have hh := packedRootChecksllrlllrrrl (⟨x - 155, by omega⟩ : Fin 1)
    rwa [show 155 + (x - 155) = x by omega] at hh
  ·
    exact packedRootChecksllrlllrrrr x (by omega) hh

theorem packedRootChecksllrlllrr (x : ℕ) (hl : 153 ≤ x) (hh : x < 158) :
    fullRoot x = true := by
  by_cases cut : x < 155
  ·
    exact packedRootChecksllrlllrrl x hl cut
  ·
    exact packedRootChecksllrlllrrr x (by omega) hh

theorem packedRootChecksllrlllr (x : ℕ) (hl : 149 ≤ x) (hh : x < 158) :
    fullRoot x = true := by
  by_cases cut : x < 153
  ·
    exact packedRootChecksllrlllrl x hl cut
  ·
    exact packedRootChecksllrlllrr x (by omega) hh

theorem packedRootChecksllrlll (x : ℕ) (hl : 141 ≤ x) (hh : x < 158) :
    fullRoot x = true := by
  by_cases cut : x < 149
  ·
    exact packedRootChecksllrllll x hl cut
  ·
    exact packedRootChecksllrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrllll : ∀ x : Fin 1, fullRoot (158 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrlllr : ∀ x : Fin 1, fullRoot (159 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllrlll (x : ℕ) (hl : 158 ≤ x) (hh : x < 160) :
    fullRoot x = true := by
  by_cases cut : x < 159
  ·
    have hh := packedRootChecksllrllrllll (⟨x - 158, by omega⟩ : Fin 1)
    rwa [show 158 + (x - 158) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllrlllr (⟨x - 159, by omega⟩ : Fin 1)
    rwa [show 159 + (x - 159) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrllrl : ∀ x : Fin 1, fullRoot (160 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrllrr : ∀ x : Fin 1, fullRoot (161 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllrllr (x : ℕ) (hl : 160 ≤ x) (hh : x < 162) :
    fullRoot x = true := by
  by_cases cut : x < 161
  ·
    have hh := packedRootChecksllrllrllrl (⟨x - 160, by omega⟩ : Fin 1)
    rwa [show 160 + (x - 160) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllrllrr (⟨x - 161, by omega⟩ : Fin 1)
    rwa [show 161 + (x - 161) = x by omega] at hh

theorem packedRootChecksllrllrll (x : ℕ) (hl : 158 ≤ x) (hh : x < 162) :
    fullRoot x = true := by
  by_cases cut : x < 160
  ·
    exact packedRootChecksllrllrlll x hl cut
  ·
    exact packedRootChecksllrllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrlrll : ∀ x : Fin 1, fullRoot (162 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrlrlr : ∀ x : Fin 1, fullRoot (163 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllrlrl (x : ℕ) (hl : 162 ≤ x) (hh : x < 164) :
    fullRoot x = true := by
  by_cases cut : x < 163
  ·
    have hh := packedRootChecksllrllrlrll (⟨x - 162, by omega⟩ : Fin 1)
    rwa [show 162 + (x - 162) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllrlrlr (⟨x - 163, by omega⟩ : Fin 1)
    rwa [show 163 + (x - 163) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrlrrl : ∀ x : Fin 1, fullRoot (164 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrlrrrl : ∀ x : Fin 1, fullRoot (165 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrlrrrr : ∀ x : Fin 1, fullRoot (166 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllrlrrr (x : ℕ) (hl : 165 ≤ x) (hh : x < 167) :
    fullRoot x = true := by
  by_cases cut : x < 166
  ·
    have hh := packedRootChecksllrllrlrrrl (⟨x - 165, by omega⟩ : Fin 1)
    rwa [show 165 + (x - 165) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllrlrrrr (⟨x - 166, by omega⟩ : Fin 1)
    rwa [show 166 + (x - 166) = x by omega] at hh

theorem packedRootChecksllrllrlrr (x : ℕ) (hl : 164 ≤ x) (hh : x < 167) :
    fullRoot x = true := by
  by_cases cut : x < 165
  ·
    have hh := packedRootChecksllrllrlrrl (⟨x - 164, by omega⟩ : Fin 1)
    rwa [show 164 + (x - 164) = x by omega] at hh
  ·
    exact packedRootChecksllrllrlrrr x (by omega) hh

theorem packedRootChecksllrllrlr (x : ℕ) (hl : 162 ≤ x) (hh : x < 167) :
    fullRoot x = true := by
  by_cases cut : x < 164
  ·
    exact packedRootChecksllrllrlrl x hl cut
  ·
    exact packedRootChecksllrllrlrr x (by omega) hh

theorem packedRootChecksllrllrl (x : ℕ) (hl : 158 ≤ x) (hh : x < 167) :
    fullRoot x = true := by
  by_cases cut : x < 162
  ·
    exact packedRootChecksllrllrll x hl cut
  ·
    exact packedRootChecksllrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrrlll : ∀ x : Fin 1, fullRoot (167 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrrllr : ∀ x : Fin 1, fullRoot (168 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllrrll (x : ℕ) (hl : 167 ≤ x) (hh : x < 169) :
    fullRoot x = true := by
  by_cases cut : x < 168
  ·
    have hh := packedRootChecksllrllrrlll (⟨x - 167, by omega⟩ : Fin 1)
    rwa [show 167 + (x - 167) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllrrllr (⟨x - 168, by omega⟩ : Fin 1)
    rwa [show 168 + (x - 168) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrrlrl : ∀ x : Fin 1, fullRoot (169 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrrlrr : ∀ x : Fin 1, fullRoot (170 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllrrlr (x : ℕ) (hl : 169 ≤ x) (hh : x < 171) :
    fullRoot x = true := by
  by_cases cut : x < 170
  ·
    have hh := packedRootChecksllrllrrlrl (⟨x - 169, by omega⟩ : Fin 1)
    rwa [show 169 + (x - 169) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllrrlrr (⟨x - 170, by omega⟩ : Fin 1)
    rwa [show 170 + (x - 170) = x by omega] at hh

theorem packedRootChecksllrllrrl (x : ℕ) (hl : 167 ≤ x) (hh : x < 171) :
    fullRoot x = true := by
  by_cases cut : x < 169
  ·
    exact packedRootChecksllrllrrll x hl cut
  ·
    exact packedRootChecksllrllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrrrll : ∀ x : Fin 1, fullRoot (171 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrrrlr : ∀ x : Fin 1, fullRoot (172 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllrrrl (x : ℕ) (hl : 171 ≤ x) (hh : x < 173) :
    fullRoot x = true := by
  by_cases cut : x < 172
  ·
    have hh := packedRootChecksllrllrrrll (⟨x - 171, by omega⟩ : Fin 1)
    rwa [show 171 + (x - 171) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllrrrlr (⟨x - 172, by omega⟩ : Fin 1)
    rwa [show 172 + (x - 172) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrrrrl : ∀ x : Fin 1, fullRoot (173 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrrrrrl : ∀ x : Fin 1, fullRoot (174 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrllrrrrrr : ∀ x : Fin 1, fullRoot (175 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrllrrrrr (x : ℕ) (hl : 174 ≤ x) (hh : x < 176) :
    fullRoot x = true := by
  by_cases cut : x < 175
  ·
    have hh := packedRootChecksllrllrrrrrl (⟨x - 174, by omega⟩ : Fin 1)
    rwa [show 174 + (x - 174) = x by omega] at hh
  ·
    have hh := packedRootChecksllrllrrrrrr (⟨x - 175, by omega⟩ : Fin 1)
    rwa [show 175 + (x - 175) = x by omega] at hh

theorem packedRootChecksllrllrrrr (x : ℕ) (hl : 173 ≤ x) (hh : x < 176) :
    fullRoot x = true := by
  by_cases cut : x < 174
  ·
    have hh := packedRootChecksllrllrrrrl (⟨x - 173, by omega⟩ : Fin 1)
    rwa [show 173 + (x - 173) = x by omega] at hh
  ·
    exact packedRootChecksllrllrrrrr x (by omega) hh

theorem packedRootChecksllrllrrr (x : ℕ) (hl : 171 ≤ x) (hh : x < 176) :
    fullRoot x = true := by
  by_cases cut : x < 173
  ·
    exact packedRootChecksllrllrrrl x hl cut
  ·
    exact packedRootChecksllrllrrrr x (by omega) hh

theorem packedRootChecksllrllrr (x : ℕ) (hl : 167 ≤ x) (hh : x < 176) :
    fullRoot x = true := by
  by_cases cut : x < 171
  ·
    exact packedRootChecksllrllrrl x hl cut
  ·
    exact packedRootChecksllrllrrr x (by omega) hh

theorem packedRootChecksllrllr (x : ℕ) (hl : 158 ≤ x) (hh : x < 176) :
    fullRoot x = true := by
  by_cases cut : x < 167
  ·
    exact packedRootChecksllrllrl x hl cut
  ·
    exact packedRootChecksllrllrr x (by omega) hh

theorem packedRootChecksllrll (x : ℕ) (hl : 141 ≤ x) (hh : x < 176) :
    fullRoot x = true := by
  by_cases cut : x < 158
  ·
    exact packedRootChecksllrlll x hl cut
  ·
    exact packedRootChecksllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlllll : ∀ x : Fin 1, fullRoot (176 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrllllr : ∀ x : Fin 1, fullRoot (177 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrllll (x : ℕ) (hl : 176 ≤ x) (hh : x < 178) :
    fullRoot x = true := by
  by_cases cut : x < 177
  ·
    have hh := packedRootChecksllrlrlllll (⟨x - 176, by omega⟩ : Fin 1)
    rwa [show 176 + (x - 176) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrllllr (⟨x - 177, by omega⟩ : Fin 1)
    rwa [show 177 + (x - 177) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlllrl : ∀ x : Fin 1, fullRoot (178 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlllrr : ∀ x : Fin 1, fullRoot (179 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrlllr (x : ℕ) (hl : 178 ≤ x) (hh : x < 180) :
    fullRoot x = true := by
  by_cases cut : x < 179
  ·
    have hh := packedRootChecksllrlrlllrl (⟨x - 178, by omega⟩ : Fin 1)
    rwa [show 178 + (x - 178) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrlllrr (⟨x - 179, by omega⟩ : Fin 1)
    rwa [show 179 + (x - 179) = x by omega] at hh

theorem packedRootChecksllrlrlll (x : ℕ) (hl : 176 ≤ x) (hh : x < 180) :
    fullRoot x = true := by
  by_cases cut : x < 178
  ·
    exact packedRootChecksllrlrllll x hl cut
  ·
    exact packedRootChecksllrlrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrllrll : ∀ x : Fin 1, fullRoot (180 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrllrlr : ∀ x : Fin 1, fullRoot (181 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrllrl (x : ℕ) (hl : 180 ≤ x) (hh : x < 182) :
    fullRoot x = true := by
  by_cases cut : x < 181
  ·
    have hh := packedRootChecksllrlrllrll (⟨x - 180, by omega⟩ : Fin 1)
    rwa [show 180 + (x - 180) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrllrlr (⟨x - 181, by omega⟩ : Fin 1)
    rwa [show 181 + (x - 181) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrllrrl : ∀ x : Fin 1, fullRoot (182 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrllrrrl : ∀ x : Fin 1, fullRoot (183 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrllrrrr : ∀ x : Fin 1, fullRoot (184 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrllrrr (x : ℕ) (hl : 183 ≤ x) (hh : x < 185) :
    fullRoot x = true := by
  by_cases cut : x < 184
  ·
    have hh := packedRootChecksllrlrllrrrl (⟨x - 183, by omega⟩ : Fin 1)
    rwa [show 183 + (x - 183) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrllrrrr (⟨x - 184, by omega⟩ : Fin 1)
    rwa [show 184 + (x - 184) = x by omega] at hh

theorem packedRootChecksllrlrllrr (x : ℕ) (hl : 182 ≤ x) (hh : x < 185) :
    fullRoot x = true := by
  by_cases cut : x < 183
  ·
    have hh := packedRootChecksllrlrllrrl (⟨x - 182, by omega⟩ : Fin 1)
    rwa [show 182 + (x - 182) = x by omega] at hh
  ·
    exact packedRootChecksllrlrllrrr x (by omega) hh

theorem packedRootChecksllrlrllr (x : ℕ) (hl : 180 ≤ x) (hh : x < 185) :
    fullRoot x = true := by
  by_cases cut : x < 182
  ·
    exact packedRootChecksllrlrllrl x hl cut
  ·
    exact packedRootChecksllrlrllrr x (by omega) hh

theorem packedRootChecksllrlrll (x : ℕ) (hl : 176 ≤ x) (hh : x < 185) :
    fullRoot x = true := by
  by_cases cut : x < 180
  ·
    exact packedRootChecksllrlrlll x hl cut
  ·
    exact packedRootChecksllrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlrlll : ∀ x : Fin 1, fullRoot (185 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlrllr : ∀ x : Fin 1, fullRoot (186 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrlrll (x : ℕ) (hl : 185 ≤ x) (hh : x < 187) :
    fullRoot x = true := by
  by_cases cut : x < 186
  ·
    have hh := packedRootChecksllrlrlrlll (⟨x - 185, by omega⟩ : Fin 1)
    rwa [show 185 + (x - 185) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrlrllr (⟨x - 186, by omega⟩ : Fin 1)
    rwa [show 186 + (x - 186) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlrlrl : ∀ x : Fin 1, fullRoot (187 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlrlrr : ∀ x : Fin 1, fullRoot (188 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrlrlr (x : ℕ) (hl : 187 ≤ x) (hh : x < 189) :
    fullRoot x = true := by
  by_cases cut : x < 188
  ·
    have hh := packedRootChecksllrlrlrlrl (⟨x - 187, by omega⟩ : Fin 1)
    rwa [show 187 + (x - 187) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrlrlrr (⟨x - 188, by omega⟩ : Fin 1)
    rwa [show 188 + (x - 188) = x by omega] at hh

theorem packedRootChecksllrlrlrl (x : ℕ) (hl : 185 ≤ x) (hh : x < 189) :
    fullRoot x = true := by
  by_cases cut : x < 187
  ·
    exact packedRootChecksllrlrlrll x hl cut
  ·
    exact packedRootChecksllrlrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlrrll : ∀ x : Fin 1, fullRoot (189 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlrrlr : ∀ x : Fin 1, fullRoot (190 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrlrrl (x : ℕ) (hl : 189 ≤ x) (hh : x < 191) :
    fullRoot x = true := by
  by_cases cut : x < 190
  ·
    have hh := packedRootChecksllrlrlrrll (⟨x - 189, by omega⟩ : Fin 1)
    rwa [show 189 + (x - 189) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrlrrlr (⟨x - 190, by omega⟩ : Fin 1)
    rwa [show 190 + (x - 190) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlrrrl : ∀ x : Fin 1, fullRoot (191 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlrrrrl : ∀ x : Fin 1, fullRoot (192 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrlrrrrr : ∀ x : Fin 1, fullRoot (193 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrlrrrr (x : ℕ) (hl : 192 ≤ x) (hh : x < 194) :
    fullRoot x = true := by
  by_cases cut : x < 193
  ·
    have hh := packedRootChecksllrlrlrrrrl (⟨x - 192, by omega⟩ : Fin 1)
    rwa [show 192 + (x - 192) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrlrrrrr (⟨x - 193, by omega⟩ : Fin 1)
    rwa [show 193 + (x - 193) = x by omega] at hh

theorem packedRootChecksllrlrlrrr (x : ℕ) (hl : 191 ≤ x) (hh : x < 194) :
    fullRoot x = true := by
  by_cases cut : x < 192
  ·
    have hh := packedRootChecksllrlrlrrrl (⟨x - 191, by omega⟩ : Fin 1)
    rwa [show 191 + (x - 191) = x by omega] at hh
  ·
    exact packedRootChecksllrlrlrrrr x (by omega) hh

theorem packedRootChecksllrlrlrr (x : ℕ) (hl : 189 ≤ x) (hh : x < 194) :
    fullRoot x = true := by
  by_cases cut : x < 191
  ·
    exact packedRootChecksllrlrlrrl x hl cut
  ·
    exact packedRootChecksllrlrlrrr x (by omega) hh

theorem packedRootChecksllrlrlr (x : ℕ) (hl : 185 ≤ x) (hh : x < 194) :
    fullRoot x = true := by
  by_cases cut : x < 189
  ·
    exact packedRootChecksllrlrlrl x hl cut
  ·
    exact packedRootChecksllrlrlrr x (by omega) hh

theorem packedRootChecksllrlrl (x : ℕ) (hl : 176 ≤ x) (hh : x < 194) :
    fullRoot x = true := by
  by_cases cut : x < 185
  ·
    exact packedRootChecksllrlrll x hl cut
  ·
    exact packedRootChecksllrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrllll : ∀ x : Fin 1, fullRoot (194 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrlllr : ∀ x : Fin 1, fullRoot (195 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrrlll (x : ℕ) (hl : 194 ≤ x) (hh : x < 196) :
    fullRoot x = true := by
  by_cases cut : x < 195
  ·
    have hh := packedRootChecksllrlrrllll (⟨x - 194, by omega⟩ : Fin 1)
    rwa [show 194 + (x - 194) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrrlllr (⟨x - 195, by omega⟩ : Fin 1)
    rwa [show 195 + (x - 195) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrllrl : ∀ x : Fin 1, fullRoot (196 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrllrr : ∀ x : Fin 1, fullRoot (197 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrrllr (x : ℕ) (hl : 196 ≤ x) (hh : x < 198) :
    fullRoot x = true := by
  by_cases cut : x < 197
  ·
    have hh := packedRootChecksllrlrrllrl (⟨x - 196, by omega⟩ : Fin 1)
    rwa [show 196 + (x - 196) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrrllrr (⟨x - 197, by omega⟩ : Fin 1)
    rwa [show 197 + (x - 197) = x by omega] at hh

theorem packedRootChecksllrlrrll (x : ℕ) (hl : 194 ≤ x) (hh : x < 198) :
    fullRoot x = true := by
  by_cases cut : x < 196
  ·
    exact packedRootChecksllrlrrlll x hl cut
  ·
    exact packedRootChecksllrlrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrlrll : ∀ x : Fin 1, fullRoot (198 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrlrlr : ∀ x : Fin 1, fullRoot (199 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrrlrl (x : ℕ) (hl : 198 ≤ x) (hh : x < 200) :
    fullRoot x = true := by
  by_cases cut : x < 199
  ·
    have hh := packedRootChecksllrlrrlrll (⟨x - 198, by omega⟩ : Fin 1)
    rwa [show 198 + (x - 198) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrrlrlr (⟨x - 199, by omega⟩ : Fin 1)
    rwa [show 199 + (x - 199) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrlrrl : ∀ x : Fin 1, fullRoot (200 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrlrrrl : ∀ x : Fin 1, fullRoot (201 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrlrrrr : ∀ x : Fin 1, fullRoot (202 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrrlrrr (x : ℕ) (hl : 201 ≤ x) (hh : x < 203) :
    fullRoot x = true := by
  by_cases cut : x < 202
  ·
    have hh := packedRootChecksllrlrrlrrrl (⟨x - 201, by omega⟩ : Fin 1)
    rwa [show 201 + (x - 201) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrrlrrrr (⟨x - 202, by omega⟩ : Fin 1)
    rwa [show 202 + (x - 202) = x by omega] at hh

theorem packedRootChecksllrlrrlrr (x : ℕ) (hl : 200 ≤ x) (hh : x < 203) :
    fullRoot x = true := by
  by_cases cut : x < 201
  ·
    have hh := packedRootChecksllrlrrlrrl (⟨x - 200, by omega⟩ : Fin 1)
    rwa [show 200 + (x - 200) = x by omega] at hh
  ·
    exact packedRootChecksllrlrrlrrr x (by omega) hh

theorem packedRootChecksllrlrrlr (x : ℕ) (hl : 198 ≤ x) (hh : x < 203) :
    fullRoot x = true := by
  by_cases cut : x < 200
  ·
    exact packedRootChecksllrlrrlrl x hl cut
  ·
    exact packedRootChecksllrlrrlrr x (by omega) hh

theorem packedRootChecksllrlrrl (x : ℕ) (hl : 194 ≤ x) (hh : x < 203) :
    fullRoot x = true := by
  by_cases cut : x < 198
  ·
    exact packedRootChecksllrlrrll x hl cut
  ·
    exact packedRootChecksllrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrrlll : ∀ x : Fin 1, fullRoot (203 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrrllr : ∀ x : Fin 1, fullRoot (204 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrrrll (x : ℕ) (hl : 203 ≤ x) (hh : x < 205) :
    fullRoot x = true := by
  by_cases cut : x < 204
  ·
    have hh := packedRootChecksllrlrrrlll (⟨x - 203, by omega⟩ : Fin 1)
    rwa [show 203 + (x - 203) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrrrllr (⟨x - 204, by omega⟩ : Fin 1)
    rwa [show 204 + (x - 204) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrrlrl : ∀ x : Fin 1, fullRoot (205 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrrlrr : ∀ x : Fin 1, fullRoot (206 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrrrlr (x : ℕ) (hl : 205 ≤ x) (hh : x < 207) :
    fullRoot x = true := by
  by_cases cut : x < 206
  ·
    have hh := packedRootChecksllrlrrrlrl (⟨x - 205, by omega⟩ : Fin 1)
    rwa [show 205 + (x - 205) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrrrlrr (⟨x - 206, by omega⟩ : Fin 1)
    rwa [show 206 + (x - 206) = x by omega] at hh

theorem packedRootChecksllrlrrrl (x : ℕ) (hl : 203 ≤ x) (hh : x < 207) :
    fullRoot x = true := by
  by_cases cut : x < 205
  ·
    exact packedRootChecksllrlrrrll x hl cut
  ·
    exact packedRootChecksllrlrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrrrll : ∀ x : Fin 1, fullRoot (207 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrrrlr : ∀ x : Fin 1, fullRoot (208 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrrrrl (x : ℕ) (hl : 207 ≤ x) (hh : x < 209) :
    fullRoot x = true := by
  by_cases cut : x < 208
  ·
    have hh := packedRootChecksllrlrrrrll (⟨x - 207, by omega⟩ : Fin 1)
    rwa [show 207 + (x - 207) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrrrrlr (⟨x - 208, by omega⟩ : Fin 1)
    rwa [show 208 + (x - 208) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrrrrl : ∀ x : Fin 1, fullRoot (209 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrrrrrl : ∀ x : Fin 1, fullRoot (210 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrlrrrrrrr : ∀ x : Fin 1, fullRoot (211 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrlrrrrrr (x : ℕ) (hl : 210 ≤ x) (hh : x < 212) :
    fullRoot x = true := by
  by_cases cut : x < 211
  ·
    have hh := packedRootChecksllrlrrrrrrl (⟨x - 210, by omega⟩ : Fin 1)
    rwa [show 210 + (x - 210) = x by omega] at hh
  ·
    have hh := packedRootChecksllrlrrrrrrr (⟨x - 211, by omega⟩ : Fin 1)
    rwa [show 211 + (x - 211) = x by omega] at hh

theorem packedRootChecksllrlrrrrr (x : ℕ) (hl : 209 ≤ x) (hh : x < 212) :
    fullRoot x = true := by
  by_cases cut : x < 210
  ·
    have hh := packedRootChecksllrlrrrrrl (⟨x - 209, by omega⟩ : Fin 1)
    rwa [show 209 + (x - 209) = x by omega] at hh
  ·
    exact packedRootChecksllrlrrrrrr x (by omega) hh

theorem packedRootChecksllrlrrrr (x : ℕ) (hl : 207 ≤ x) (hh : x < 212) :
    fullRoot x = true := by
  by_cases cut : x < 209
  ·
    exact packedRootChecksllrlrrrrl x hl cut
  ·
    exact packedRootChecksllrlrrrrr x (by omega) hh

theorem packedRootChecksllrlrrr (x : ℕ) (hl : 203 ≤ x) (hh : x < 212) :
    fullRoot x = true := by
  by_cases cut : x < 207
  ·
    exact packedRootChecksllrlrrrl x hl cut
  ·
    exact packedRootChecksllrlrrrr x (by omega) hh

theorem packedRootChecksllrlrr (x : ℕ) (hl : 194 ≤ x) (hh : x < 212) :
    fullRoot x = true := by
  by_cases cut : x < 203
  ·
    exact packedRootChecksllrlrrl x hl cut
  ·
    exact packedRootChecksllrlrrr x (by omega) hh

theorem packedRootChecksllrlr (x : ℕ) (hl : 176 ≤ x) (hh : x < 212) :
    fullRoot x = true := by
  by_cases cut : x < 194
  ·
    exact packedRootChecksllrlrl x hl cut
  ·
    exact packedRootChecksllrlrr x (by omega) hh

theorem packedRootChecksllrl (x : ℕ) (hl : 141 ≤ x) (hh : x < 212) :
    fullRoot x = true := by
  by_cases cut : x < 176
  ·
    exact packedRootChecksllrll x hl cut
  ·
    exact packedRootChecksllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllllll : ∀ x : Fin 1, fullRoot (212 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlllllr : ∀ x : Fin 1, fullRoot (213 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlllll (x : ℕ) (hl : 212 ≤ x) (hh : x < 214) :
    fullRoot x = true := by
  by_cases cut : x < 213
  ·
    have hh := packedRootChecksllrrllllll (⟨x - 212, by omega⟩ : Fin 1)
    rwa [show 212 + (x - 212) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlllllr (⟨x - 213, by omega⟩ : Fin 1)
    rwa [show 213 + (x - 213) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllllrl : ∀ x : Fin 1, fullRoot (214 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllllrr : ∀ x : Fin 1, fullRoot (215 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrllllr (x : ℕ) (hl : 214 ≤ x) (hh : x < 216) :
    fullRoot x = true := by
  by_cases cut : x < 215
  ·
    have hh := packedRootChecksllrrllllrl (⟨x - 214, by omega⟩ : Fin 1)
    rwa [show 214 + (x - 214) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrllllrr (⟨x - 215, by omega⟩ : Fin 1)
    rwa [show 215 + (x - 215) = x by omega] at hh

theorem packedRootChecksllrrllll (x : ℕ) (hl : 212 ≤ x) (hh : x < 216) :
    fullRoot x = true := by
  by_cases cut : x < 214
  ·
    exact packedRootChecksllrrlllll x hl cut
  ·
    exact packedRootChecksllrrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlllrll : ∀ x : Fin 1, fullRoot (216 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlllrlr : ∀ x : Fin 1, fullRoot (217 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlllrl (x : ℕ) (hl : 216 ≤ x) (hh : x < 218) :
    fullRoot x = true := by
  by_cases cut : x < 217
  ·
    have hh := packedRootChecksllrrlllrll (⟨x - 216, by omega⟩ : Fin 1)
    rwa [show 216 + (x - 216) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlllrlr (⟨x - 217, by omega⟩ : Fin 1)
    rwa [show 217 + (x - 217) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlllrrl : ∀ x : Fin 1, fullRoot (218 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlllrrr : ∀ x : Fin 1, fullRoot (219 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlllrr (x : ℕ) (hl : 218 ≤ x) (hh : x < 220) :
    fullRoot x = true := by
  by_cases cut : x < 219
  ·
    have hh := packedRootChecksllrrlllrrl (⟨x - 218, by omega⟩ : Fin 1)
    rwa [show 218 + (x - 218) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlllrrr (⟨x - 219, by omega⟩ : Fin 1)
    rwa [show 219 + (x - 219) = x by omega] at hh

theorem packedRootChecksllrrlllr (x : ℕ) (hl : 216 ≤ x) (hh : x < 220) :
    fullRoot x = true := by
  by_cases cut : x < 218
  ·
    exact packedRootChecksllrrlllrl x hl cut
  ·
    exact packedRootChecksllrrlllrr x (by omega) hh

theorem packedRootChecksllrrlll (x : ℕ) (hl : 212 ≤ x) (hh : x < 220) :
    fullRoot x = true := by
  by_cases cut : x < 216
  ·
    exact packedRootChecksllrrllll x hl cut
  ·
    exact packedRootChecksllrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllrlll : ∀ x : Fin 1, fullRoot (220 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllrllr : ∀ x : Fin 1, fullRoot (221 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrllrll (x : ℕ) (hl : 220 ≤ x) (hh : x < 222) :
    fullRoot x = true := by
  by_cases cut : x < 221
  ·
    have hh := packedRootChecksllrrllrlll (⟨x - 220, by omega⟩ : Fin 1)
    rwa [show 220 + (x - 220) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrllrllr (⟨x - 221, by omega⟩ : Fin 1)
    rwa [show 221 + (x - 221) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllrlrl : ∀ x : Fin 1, fullRoot (222 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllrlrr : ∀ x : Fin 1, fullRoot (223 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrllrlr (x : ℕ) (hl : 222 ≤ x) (hh : x < 224) :
    fullRoot x = true := by
  by_cases cut : x < 223
  ·
    have hh := packedRootChecksllrrllrlrl (⟨x - 222, by omega⟩ : Fin 1)
    rwa [show 222 + (x - 222) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrllrlrr (⟨x - 223, by omega⟩ : Fin 1)
    rwa [show 223 + (x - 223) = x by omega] at hh

theorem packedRootChecksllrrllrl (x : ℕ) (hl : 220 ≤ x) (hh : x < 224) :
    fullRoot x = true := by
  by_cases cut : x < 222
  ·
    exact packedRootChecksllrrllrll x hl cut
  ·
    exact packedRootChecksllrrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllrrll : ∀ x : Fin 1, fullRoot (224 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllrrlr : ∀ x : Fin 1, fullRoot (225 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrllrrl (x : ℕ) (hl : 224 ≤ x) (hh : x < 226) :
    fullRoot x = true := by
  by_cases cut : x < 225
  ·
    have hh := packedRootChecksllrrllrrll (⟨x - 224, by omega⟩ : Fin 1)
    rwa [show 224 + (x - 224) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrllrrlr (⟨x - 225, by omega⟩ : Fin 1)
    rwa [show 225 + (x - 225) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllrrrl : ∀ x : Fin 1, fullRoot (226 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllrrrrl : ∀ x : Fin 1, fullRoot (227 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrllrrrrr : ∀ x : Fin 1, fullRoot (228 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrllrrrr (x : ℕ) (hl : 227 ≤ x) (hh : x < 229) :
    fullRoot x = true := by
  by_cases cut : x < 228
  ·
    have hh := packedRootChecksllrrllrrrrl (⟨x - 227, by omega⟩ : Fin 1)
    rwa [show 227 + (x - 227) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrllrrrrr (⟨x - 228, by omega⟩ : Fin 1)
    rwa [show 228 + (x - 228) = x by omega] at hh

theorem packedRootChecksllrrllrrr (x : ℕ) (hl : 226 ≤ x) (hh : x < 229) :
    fullRoot x = true := by
  by_cases cut : x < 227
  ·
    have hh := packedRootChecksllrrllrrrl (⟨x - 226, by omega⟩ : Fin 1)
    rwa [show 226 + (x - 226) = x by omega] at hh
  ·
    exact packedRootChecksllrrllrrrr x (by omega) hh

theorem packedRootChecksllrrllrr (x : ℕ) (hl : 224 ≤ x) (hh : x < 229) :
    fullRoot x = true := by
  by_cases cut : x < 226
  ·
    exact packedRootChecksllrrllrrl x hl cut
  ·
    exact packedRootChecksllrrllrrr x (by omega) hh

theorem packedRootChecksllrrllr (x : ℕ) (hl : 220 ≤ x) (hh : x < 229) :
    fullRoot x = true := by
  by_cases cut : x < 224
  ·
    exact packedRootChecksllrrllrl x hl cut
  ·
    exact packedRootChecksllrrllrr x (by omega) hh

theorem packedRootChecksllrrll (x : ℕ) (hl : 212 ≤ x) (hh : x < 229) :
    fullRoot x = true := by
  by_cases cut : x < 220
  ·
    exact packedRootChecksllrrlll x hl cut
  ·
    exact packedRootChecksllrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrllll : ∀ x : Fin 1, fullRoot (229 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrlllr : ∀ x : Fin 1, fullRoot (230 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlrlll (x : ℕ) (hl : 229 ≤ x) (hh : x < 231) :
    fullRoot x = true := by
  by_cases cut : x < 230
  ·
    have hh := packedRootChecksllrrlrllll (⟨x - 229, by omega⟩ : Fin 1)
    rwa [show 229 + (x - 229) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlrlllr (⟨x - 230, by omega⟩ : Fin 1)
    rwa [show 230 + (x - 230) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrllrl : ∀ x : Fin 1, fullRoot (231 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrllrr : ∀ x : Fin 1, fullRoot (232 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlrllr (x : ℕ) (hl : 231 ≤ x) (hh : x < 233) :
    fullRoot x = true := by
  by_cases cut : x < 232
  ·
    have hh := packedRootChecksllrrlrllrl (⟨x - 231, by omega⟩ : Fin 1)
    rwa [show 231 + (x - 231) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlrllrr (⟨x - 232, by omega⟩ : Fin 1)
    rwa [show 232 + (x - 232) = x by omega] at hh

theorem packedRootChecksllrrlrll (x : ℕ) (hl : 229 ≤ x) (hh : x < 233) :
    fullRoot x = true := by
  by_cases cut : x < 231
  ·
    exact packedRootChecksllrrlrlll x hl cut
  ·
    exact packedRootChecksllrrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrlrll : ∀ x : Fin 1, fullRoot (233 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrlrlr : ∀ x : Fin 1, fullRoot (234 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlrlrl (x : ℕ) (hl : 233 ≤ x) (hh : x < 235) :
    fullRoot x = true := by
  by_cases cut : x < 234
  ·
    have hh := packedRootChecksllrrlrlrll (⟨x - 233, by omega⟩ : Fin 1)
    rwa [show 233 + (x - 233) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlrlrlr (⟨x - 234, by omega⟩ : Fin 1)
    rwa [show 234 + (x - 234) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrlrrl : ∀ x : Fin 1, fullRoot (235 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrlrrrl : ∀ x : Fin 1, fullRoot (236 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrlrrrr : ∀ x : Fin 1, fullRoot (237 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlrlrrr (x : ℕ) (hl : 236 ≤ x) (hh : x < 238) :
    fullRoot x = true := by
  by_cases cut : x < 237
  ·
    have hh := packedRootChecksllrrlrlrrrl (⟨x - 236, by omega⟩ : Fin 1)
    rwa [show 236 + (x - 236) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlrlrrrr (⟨x - 237, by omega⟩ : Fin 1)
    rwa [show 237 + (x - 237) = x by omega] at hh

theorem packedRootChecksllrrlrlrr (x : ℕ) (hl : 235 ≤ x) (hh : x < 238) :
    fullRoot x = true := by
  by_cases cut : x < 236
  ·
    have hh := packedRootChecksllrrlrlrrl (⟨x - 235, by omega⟩ : Fin 1)
    rwa [show 235 + (x - 235) = x by omega] at hh
  ·
    exact packedRootChecksllrrlrlrrr x (by omega) hh

theorem packedRootChecksllrrlrlr (x : ℕ) (hl : 233 ≤ x) (hh : x < 238) :
    fullRoot x = true := by
  by_cases cut : x < 235
  ·
    exact packedRootChecksllrrlrlrl x hl cut
  ·
    exact packedRootChecksllrrlrlrr x (by omega) hh

theorem packedRootChecksllrrlrl (x : ℕ) (hl : 229 ≤ x) (hh : x < 238) :
    fullRoot x = true := by
  by_cases cut : x < 233
  ·
    exact packedRootChecksllrrlrll x hl cut
  ·
    exact packedRootChecksllrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrrlll : ∀ x : Fin 1, fullRoot (238 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrrllr : ∀ x : Fin 1, fullRoot (239 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlrrll (x : ℕ) (hl : 238 ≤ x) (hh : x < 240) :
    fullRoot x = true := by
  by_cases cut : x < 239
  ·
    have hh := packedRootChecksllrrlrrlll (⟨x - 238, by omega⟩ : Fin 1)
    rwa [show 238 + (x - 238) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlrrllr (⟨x - 239, by omega⟩ : Fin 1)
    rwa [show 239 + (x - 239) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrrlrl : ∀ x : Fin 1, fullRoot (240 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrrlrr : ∀ x : Fin 1, fullRoot (241 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlrrlr (x : ℕ) (hl : 240 ≤ x) (hh : x < 242) :
    fullRoot x = true := by
  by_cases cut : x < 241
  ·
    have hh := packedRootChecksllrrlrrlrl (⟨x - 240, by omega⟩ : Fin 1)
    rwa [show 240 + (x - 240) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlrrlrr (⟨x - 241, by omega⟩ : Fin 1)
    rwa [show 241 + (x - 241) = x by omega] at hh

theorem packedRootChecksllrrlrrl (x : ℕ) (hl : 238 ≤ x) (hh : x < 242) :
    fullRoot x = true := by
  by_cases cut : x < 240
  ·
    exact packedRootChecksllrrlrrll x hl cut
  ·
    exact packedRootChecksllrrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrrrll : ∀ x : Fin 1, fullRoot (242 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrrrlr : ∀ x : Fin 1, fullRoot (243 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlrrrl (x : ℕ) (hl : 242 ≤ x) (hh : x < 244) :
    fullRoot x = true := by
  by_cases cut : x < 243
  ·
    have hh := packedRootChecksllrrlrrrll (⟨x - 242, by omega⟩ : Fin 1)
    rwa [show 242 + (x - 242) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlrrrlr (⟨x - 243, by omega⟩ : Fin 1)
    rwa [show 243 + (x - 243) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrrrrl : ∀ x : Fin 1, fullRoot (244 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrrrrrl : ∀ x : Fin 1, fullRoot (245 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrlrrrrrr : ∀ x : Fin 1, fullRoot (246 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrlrrrrr (x : ℕ) (hl : 245 ≤ x) (hh : x < 247) :
    fullRoot x = true := by
  by_cases cut : x < 246
  ·
    have hh := packedRootChecksllrrlrrrrrl (⟨x - 245, by omega⟩ : Fin 1)
    rwa [show 245 + (x - 245) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrlrrrrrr (⟨x - 246, by omega⟩ : Fin 1)
    rwa [show 246 + (x - 246) = x by omega] at hh

theorem packedRootChecksllrrlrrrr (x : ℕ) (hl : 244 ≤ x) (hh : x < 247) :
    fullRoot x = true := by
  by_cases cut : x < 245
  ·
    have hh := packedRootChecksllrrlrrrrl (⟨x - 244, by omega⟩ : Fin 1)
    rwa [show 244 + (x - 244) = x by omega] at hh
  ·
    exact packedRootChecksllrrlrrrrr x (by omega) hh

theorem packedRootChecksllrrlrrr (x : ℕ) (hl : 242 ≤ x) (hh : x < 247) :
    fullRoot x = true := by
  by_cases cut : x < 244
  ·
    exact packedRootChecksllrrlrrrl x hl cut
  ·
    exact packedRootChecksllrrlrrrr x (by omega) hh

theorem packedRootChecksllrrlrr (x : ℕ) (hl : 238 ≤ x) (hh : x < 247) :
    fullRoot x = true := by
  by_cases cut : x < 242
  ·
    exact packedRootChecksllrrlrrl x hl cut
  ·
    exact packedRootChecksllrrlrrr x (by omega) hh

theorem packedRootChecksllrrlr (x : ℕ) (hl : 229 ≤ x) (hh : x < 247) :
    fullRoot x = true := by
  by_cases cut : x < 238
  ·
    exact packedRootChecksllrrlrl x hl cut
  ·
    exact packedRootChecksllrrlrr x (by omega) hh

theorem packedRootChecksllrrl (x : ℕ) (hl : 212 ≤ x) (hh : x < 247) :
    fullRoot x = true := by
  by_cases cut : x < 229
  ·
    exact packedRootChecksllrrll x hl cut
  ·
    exact packedRootChecksllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlllll : ∀ x : Fin 1, fullRoot (247 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrllllr : ∀ x : Fin 1, fullRoot (248 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrllll (x : ℕ) (hl : 247 ≤ x) (hh : x < 249) :
    fullRoot x = true := by
  by_cases cut : x < 248
  ·
    have hh := packedRootChecksllrrrlllll (⟨x - 247, by omega⟩ : Fin 1)
    rwa [show 247 + (x - 247) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrllllr (⟨x - 248, by omega⟩ : Fin 1)
    rwa [show 248 + (x - 248) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlllrl : ∀ x : Fin 1, fullRoot (249 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlllrr : ∀ x : Fin 1, fullRoot (250 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrlllr (x : ℕ) (hl : 249 ≤ x) (hh : x < 251) :
    fullRoot x = true := by
  by_cases cut : x < 250
  ·
    have hh := packedRootChecksllrrrlllrl (⟨x - 249, by omega⟩ : Fin 1)
    rwa [show 249 + (x - 249) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrlllrr (⟨x - 250, by omega⟩ : Fin 1)
    rwa [show 250 + (x - 250) = x by omega] at hh

theorem packedRootChecksllrrrlll (x : ℕ) (hl : 247 ≤ x) (hh : x < 251) :
    fullRoot x = true := by
  by_cases cut : x < 249
  ·
    exact packedRootChecksllrrrllll x hl cut
  ·
    exact packedRootChecksllrrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrllrll : ∀ x : Fin 1, fullRoot (251 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrllrlr : ∀ x : Fin 1, fullRoot (252 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrllrl (x : ℕ) (hl : 251 ≤ x) (hh : x < 253) :
    fullRoot x = true := by
  by_cases cut : x < 252
  ·
    have hh := packedRootChecksllrrrllrll (⟨x - 251, by omega⟩ : Fin 1)
    rwa [show 251 + (x - 251) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrllrlr (⟨x - 252, by omega⟩ : Fin 1)
    rwa [show 252 + (x - 252) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrllrrl : ∀ x : Fin 1, fullRoot (253 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrllrrrl : ∀ x : Fin 1, fullRoot (254 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrllrrrr : ∀ x : Fin 1, fullRoot (255 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrllrrr (x : ℕ) (hl : 254 ≤ x) (hh : x < 256) :
    fullRoot x = true := by
  by_cases cut : x < 255
  ·
    have hh := packedRootChecksllrrrllrrrl (⟨x - 254, by omega⟩ : Fin 1)
    rwa [show 254 + (x - 254) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrllrrrr (⟨x - 255, by omega⟩ : Fin 1)
    rwa [show 255 + (x - 255) = x by omega] at hh

theorem packedRootChecksllrrrllrr (x : ℕ) (hl : 253 ≤ x) (hh : x < 256) :
    fullRoot x = true := by
  by_cases cut : x < 254
  ·
    have hh := packedRootChecksllrrrllrrl (⟨x - 253, by omega⟩ : Fin 1)
    rwa [show 253 + (x - 253) = x by omega] at hh
  ·
    exact packedRootChecksllrrrllrrr x (by omega) hh

theorem packedRootChecksllrrrllr (x : ℕ) (hl : 251 ≤ x) (hh : x < 256) :
    fullRoot x = true := by
  by_cases cut : x < 253
  ·
    exact packedRootChecksllrrrllrl x hl cut
  ·
    exact packedRootChecksllrrrllrr x (by omega) hh

theorem packedRootChecksllrrrll (x : ℕ) (hl : 247 ≤ x) (hh : x < 256) :
    fullRoot x = true := by
  by_cases cut : x < 251
  ·
    exact packedRootChecksllrrrlll x hl cut
  ·
    exact packedRootChecksllrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlrlll : ∀ x : Fin 1, fullRoot (256 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlrllr : ∀ x : Fin 1, fullRoot (257 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrlrll (x : ℕ) (hl : 256 ≤ x) (hh : x < 258) :
    fullRoot x = true := by
  by_cases cut : x < 257
  ·
    have hh := packedRootChecksllrrrlrlll (⟨x - 256, by omega⟩ : Fin 1)
    rwa [show 256 + (x - 256) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrlrllr (⟨x - 257, by omega⟩ : Fin 1)
    rwa [show 257 + (x - 257) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlrlrl : ∀ x : Fin 1, fullRoot (258 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlrlrr : ∀ x : Fin 1, fullRoot (259 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrlrlr (x : ℕ) (hl : 258 ≤ x) (hh : x < 260) :
    fullRoot x = true := by
  by_cases cut : x < 259
  ·
    have hh := packedRootChecksllrrrlrlrl (⟨x - 258, by omega⟩ : Fin 1)
    rwa [show 258 + (x - 258) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrlrlrr (⟨x - 259, by omega⟩ : Fin 1)
    rwa [show 259 + (x - 259) = x by omega] at hh

theorem packedRootChecksllrrrlrl (x : ℕ) (hl : 256 ≤ x) (hh : x < 260) :
    fullRoot x = true := by
  by_cases cut : x < 258
  ·
    exact packedRootChecksllrrrlrll x hl cut
  ·
    exact packedRootChecksllrrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlrrll : ∀ x : Fin 1, fullRoot (260 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlrrlr : ∀ x : Fin 1, fullRoot (261 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrlrrl (x : ℕ) (hl : 260 ≤ x) (hh : x < 262) :
    fullRoot x = true := by
  by_cases cut : x < 261
  ·
    have hh := packedRootChecksllrrrlrrll (⟨x - 260, by omega⟩ : Fin 1)
    rwa [show 260 + (x - 260) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrlrrlr (⟨x - 261, by omega⟩ : Fin 1)
    rwa [show 261 + (x - 261) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlrrrl : ∀ x : Fin 1, fullRoot (262 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlrrrrl : ∀ x : Fin 1, fullRoot (263 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrlrrrrr : ∀ x : Fin 1, fullRoot (264 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrlrrrr (x : ℕ) (hl : 263 ≤ x) (hh : x < 265) :
    fullRoot x = true := by
  by_cases cut : x < 264
  ·
    have hh := packedRootChecksllrrrlrrrrl (⟨x - 263, by omega⟩ : Fin 1)
    rwa [show 263 + (x - 263) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrlrrrrr (⟨x - 264, by omega⟩ : Fin 1)
    rwa [show 264 + (x - 264) = x by omega] at hh

theorem packedRootChecksllrrrlrrr (x : ℕ) (hl : 262 ≤ x) (hh : x < 265) :
    fullRoot x = true := by
  by_cases cut : x < 263
  ·
    have hh := packedRootChecksllrrrlrrrl (⟨x - 262, by omega⟩ : Fin 1)
    rwa [show 262 + (x - 262) = x by omega] at hh
  ·
    exact packedRootChecksllrrrlrrrr x (by omega) hh

theorem packedRootChecksllrrrlrr (x : ℕ) (hl : 260 ≤ x) (hh : x < 265) :
    fullRoot x = true := by
  by_cases cut : x < 262
  ·
    exact packedRootChecksllrrrlrrl x hl cut
  ·
    exact packedRootChecksllrrrlrrr x (by omega) hh

theorem packedRootChecksllrrrlr (x : ℕ) (hl : 256 ≤ x) (hh : x < 265) :
    fullRoot x = true := by
  by_cases cut : x < 260
  ·
    exact packedRootChecksllrrrlrl x hl cut
  ·
    exact packedRootChecksllrrrlrr x (by omega) hh

theorem packedRootChecksllrrrl (x : ℕ) (hl : 247 ≤ x) (hh : x < 265) :
    fullRoot x = true := by
  by_cases cut : x < 256
  ·
    exact packedRootChecksllrrrll x hl cut
  ·
    exact packedRootChecksllrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrllll : ∀ x : Fin 1, fullRoot (265 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrlllr : ∀ x : Fin 1, fullRoot (266 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrrlll (x : ℕ) (hl : 265 ≤ x) (hh : x < 267) :
    fullRoot x = true := by
  by_cases cut : x < 266
  ·
    have hh := packedRootChecksllrrrrllll (⟨x - 265, by omega⟩ : Fin 1)
    rwa [show 265 + (x - 265) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrrlllr (⟨x - 266, by omega⟩ : Fin 1)
    rwa [show 266 + (x - 266) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrllrl : ∀ x : Fin 1, fullRoot (267 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrllrr : ∀ x : Fin 1, fullRoot (268 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrrllr (x : ℕ) (hl : 267 ≤ x) (hh : x < 269) :
    fullRoot x = true := by
  by_cases cut : x < 268
  ·
    have hh := packedRootChecksllrrrrllrl (⟨x - 267, by omega⟩ : Fin 1)
    rwa [show 267 + (x - 267) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrrllrr (⟨x - 268, by omega⟩ : Fin 1)
    rwa [show 268 + (x - 268) = x by omega] at hh

theorem packedRootChecksllrrrrll (x : ℕ) (hl : 265 ≤ x) (hh : x < 269) :
    fullRoot x = true := by
  by_cases cut : x < 267
  ·
    exact packedRootChecksllrrrrlll x hl cut
  ·
    exact packedRootChecksllrrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrlrll : ∀ x : Fin 1, fullRoot (269 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrlrlr : ∀ x : Fin 1, fullRoot (270 + x.val) = true := by
  decide +kernel

end JR13
