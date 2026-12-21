import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AnCard
import Mathlib.Tactic.IntervalCases

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Checked rational parameters for each of the remaining lengths.
-/
namespace Neighbours.Sieve

lemma card120 : covered 120 := ⟨45,195,0,6520,by decide +kernel⟩
lemma card121 : covered 121 := ⟨45,185,0,6575,by decide +kernel⟩
lemma card122 : covered 122 := ⟨46,238,0,6631,by decide +kernel⟩
lemma card123 : covered 123 := ⟨46,228,0,6686,by decide +kernel⟩
lemma card124 : covered 124 := ⟨46,218,0,6742,by decide +kernel⟩
lemma card125 : covered 125 := ⟨46,208,0,6798,by decide +kernel⟩
lemma card126 : covered 126 := ⟨46,198,0,6854,by decide +kernel⟩
lemma card127 : covered 127 := ⟨46,188,0,6965,by decide +kernel⟩
lemma card128 : covered 128 := ⟨46,178,0,7021,by decide +kernel⟩
lemma card129 : covered 129 := ⟨47,233,0,7078,by decide +kernel⟩
lemma card130 : covered 130 := ⟨47,223,0,7134,by decide +kernel⟩
lemma card131 : covered 131 := ⟨47,213,0,7246,by decide +kernel⟩
lemma card132 : covered 132 := ⟨47,203,0,7303,by decide +kernel⟩
lemma card133 : covered 133 := ⟨47,193,0,7359,by decide +kernel⟩
lemma card134 : covered 134 := ⟨47,183,0,7416,by decide +kernel⟩
lemma card135 : covered 135 := ⟨48,239,0,7472,by decide +kernel⟩
lemma card136 : covered 136 := ⟨48,229,0,7529,by decide +kernel⟩

lemma cards120_137 (m : ℕ) (hl : 120 ≤ m) (hu : m < 137) : covered m := by
  interval_cases m
  · exact card120
  · exact card121
  · exact card122
  · exact card123
  · exact card124
  · exact card125
  · exact card126
  · exact card127
  · exact card128
  · exact card129
  · exact card130
  · exact card131
  · exact card132
  · exact card133
  · exact card134
  · exact card135
  · exact card136

lemma card137 : covered 137 := ⟨48,219,0,7642,by decide +kernel⟩
lemma card138 : covered 138 := ⟨48,209,0,7699,by decide +kernel⟩
lemma card139 : covered 139 := ⟨48,199,0,7813,by decide +kernel⟩
lemma card140 : covered 140 := ⟨49,256,0,7870,by decide +kernel⟩
lemma card141 : covered 141 := ⟨49,246,0,7927,by decide +kernel⟩
lemma card142 : covered 142 := ⟨49,236,0,7985,by decide +kernel⟩
lemma card143 : covered 143 := ⟨49,226,0,8042,by decide +kernel⟩
lemma card144 : covered 144 := ⟨50,284,0,8099,by decide +kernel⟩
lemma card145 : covered 145 := ⟨50,274,0,8157,by decide +kernel⟩
lemma card146 : covered 146 := ⟨50,264,0,8214,by decide +kernel⟩
lemma card147 : covered 147 := ⟨50,255,0,8272,by decide +kernel⟩
lemma card148 : covered 148 := ⟨50,245,0,8329,by decide +kernel⟩
lemma card149 : covered 149 := ⟨50,235,0,8445,by decide +kernel⟩
lemma card150 : covered 150 := ⟨51,294,0,8503,by decide +kernel⟩
lemma card151 : covered 151 := ⟨51,284,0,8619,by decide +kernel⟩
lemma card152 : covered 152 := ⟨51,274,0,8677,by decide +kernel⟩
lemma card153 : covered 153 := ⟨51,265,0,8735,by decide +kernel⟩

lemma cards137_154 (m : ℕ) (hl : 137 ≤ m) (hu : m < 154) : covered m := by
  interval_cases m
  · exact card137
  · exact card138
  · exact card139
  · exact card140
  · exact card141
  · exact card142
  · exact card143
  · exact card144
  · exact card145
  · exact card146
  · exact card147
  · exact card148
  · exact card149
  · exact card150
  · exact card151
  · exact card152
  · exact card153

lemma card154 : covered 154 := ⟨51,255,0,8793,by decide +kernel⟩
lemma card155 : covered 155 := ⟨52,315,0,8851,by decide +kernel⟩
lemma card156 : covered 156 := ⟨51,235,0,8909,by decide +kernel⟩
lemma card157 : covered 157 := ⟨52,296,0,9026,by decide +kernel⟩
lemma card158 : covered 158 := ⟨52,286,0,9084,by decide +kernel⟩
lemma card159 : covered 159 := ⟨52,276,0,9143,by decide +kernel⟩
lemma card160 : covered 160 := ⟨52,266,0,9202,by decide +kernel⟩
lemma card161 : covered 161 := ⟨52,256,0,9260,by decide +kernel⟩
lemma card162 : covered 162 := ⟨53,318,0,9319,by decide +kernel⟩
lemma card163 : covered 163 := ⟨53,308,0,9436,by decide +kernel⟩
lemma card164 : covered 164 := ⟨53,299,0,9495,by decide +kernel⟩
lemma card165 : covered 165 := ⟨53,289,0,9554,by decide +kernel⟩
lemma card166 : covered 166 := ⟨53,279,0,9613,by decide +kernel⟩
lemma card167 : covered 167 := ⟨54,342,0,9731,by decide +kernel⟩
lemma card168 : covered 168 := ⟨54,332,0,9791,by decide +kernel⟩
lemma card169 : covered 169 := ⟨54,322,0,9850,by decide +kernel⟩
lemma card170 : covered 170 := ⟨54,313,0,9909,by decide +kernel⟩

lemma cards154_171 (m : ℕ) (hl : 154 ≤ m) (hu : m < 171) : covered m := by
  interval_cases m
  · exact card154
  · exact card155
  · exact card156
  · exact card157
  · exact card158
  · exact card159
  · exact card160
  · exact card161
  · exact card162
  · exact card163
  · exact card164
  · exact card165
  · exact card166
  · exact card167
  · exact card168
  · exact card169
  · exact card170

lemma cards120_171 (m : ℕ) (hl : 120 ≤ m) (hu : m < 171) : covered m := by
  by_cases h120 : m < 137
  · exact cards120_137 m (by omega) h120
  by_cases h137 : m < 154
  · exact cards137_154 m (by omega) h137
  exact cards154_171 m (by omega) hu

end Neighbours.Sieve
