import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AnCard
import Mathlib.Tactic.IntervalCases

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Checked rational parameters for each of the remaining lengths.
-/
namespace Neighbours.Sieve

lemma card171 : covered 171 := ⟨54,303,0,9968,by decide +kernel⟩
lemma card172 : covered 172 := ⟨54,293,0,10028,by decide +kernel⟩
lemma card173 : covered 173 := ⟨55,357,0,10147,by decide +kernel⟩
lemma card174 : covered 174 := ⟨55,347,0,10206,by decide +kernel⟩
lemma card175 : covered 175 := ⟨55,338,0,10266,by decide +kernel⟩
lemma card176 : covered 176 := ⟨55,328,0,10326,by decide +kernel⟩
lemma card177 : covered 177 := ⟨55,318,0,10385,by decide +kernel⟩
lemma card178 : covered 178 := ⟨55,309,0,10445,by decide +kernel⟩
lemma card179 : covered 179 := ⟨56,374,0,10565,by decide +kernel⟩
lemma card180 : covered 180 := ⟨56,364,0,10625,by decide +kernel⟩
lemma card181 : covered 181 := ⟨56,355,0,10745,by decide +kernel⟩
lemma card182 : covered 182 := ⟨56,345,0,10805,by decide +kernel⟩
lemma card183 : covered 183 := ⟨56,335,0,10865,by decide +kernel⟩
lemma card184 : covered 184 := ⟨56,326,0,10925,by decide +kernel⟩
lemma card185 : covered 185 := ⟨57,392,0,10985,by decide +kernel⟩
lemma card186 : covered 186 := ⟨57,382,0,11046,by decide +kernel⟩
lemma card187 : covered 187 := ⟨57,373,0,11106,by decide +kernel⟩

lemma cards171_188 (m : ℕ) (hl : 171 ≤ m) (hu : m < 188) : covered m := by
  interval_cases m
  · exact card171
  · exact card172
  · exact card173
  · exact card174
  · exact card175
  · exact card176
  · exact card177
  · exact card178
  · exact card179
  · exact card180
  · exact card181
  · exact card182
  · exact card183
  · exact card184
  · exact card185
  · exact card186
  · exact card187

lemma card188 : covered 188 := ⟨57,363,0,11167,by decide +kernel⟩
lemma card189 : covered 189 := ⟨57,353,0,11227,by decide +kernel⟩
lemma card190 : covered 190 := ⟨57,344,0,11288,by decide +kernel⟩
lemma card191 : covered 191 := ⟨57,334,0,11409,by decide +kernel⟩
lemma card192 : covered 192 := ⟨58,402,0,11469,by decide +kernel⟩
lemma card193 : covered 193 := ⟨58,392,0,11591,by decide +kernel⟩
lemma card194 : covered 194 := ⟨58,383,0,11652,by decide +kernel⟩
lemma card195 : covered 195 := ⟨58,373,0,11713,by decide +kernel⟩
lemma card196 : covered 196 := ⟨58,363,0,11774,by decide +kernel⟩
lemma card197 : covered 197 := ⟨58,354,0,11895,by decide +kernel⟩
lemma card198 : covered 198 := ⟨58,344,0,11957,by decide +kernel⟩
lemma card199 : covered 199 := ⟨59,413,0,12079,by decide +kernel⟩
lemma card200 : covered 200 := ⟨59,403,0,12140,by decide +kernel⟩
lemma card201 : covered 201 := ⟨59,394,0,12201,by decide +kernel⟩
lemma card202 : covered 202 := ⟨59,384,0,12262,by decide +kernel⟩
lemma card203 : covered 203 := ⟨60,454,0,12324,by decide +kernel⟩
lemma card204 : covered 204 := ⟨59,365,0,12385,by decide +kernel⟩

lemma cards188_205 (m : ℕ) (hl : 188 ≤ m) (hu : m < 205) : covered m := by
  interval_cases m
  · exact card188
  · exact card189
  · exact card190
  · exact card191
  · exact card192
  · exact card193
  · exact card194
  · exact card195
  · exact card196
  · exact card197
  · exact card198
  · exact card199
  · exact card200
  · exact card201
  · exact card202
  · exact card203
  · exact card204

lemma card205 : covered 205 := ⟨60,435,0,12446,by decide +kernel⟩
lemma card206 : covered 206 := ⟨60,425,0,12508,by decide +kernel⟩
lemma card207 : covered 207 := ⟨60,416,0,12570,by decide +kernel⟩
lemma card208 : covered 208 := ⟨60,406,0,12631,by decide +kernel⟩
lemma card209 : covered 209 := ⟨60,397,0,12693,by decide +kernel⟩
lemma card210 : covered 210 := ⟨60,387,0,12754,by decide +kernel⟩
lemma card211 : covered 211 := ⟨61,458,0,12878,by decide +kernel⟩
lemma card212 : covered 212 := ⟨61,449,0,12940,by decide +kernel⟩
lemma card213 : covered 213 := ⟨61,439,0,13002,by decide +kernel⟩
lemma card214 : covered 214 := ⟨61,430,0,13064,by decide +kernel⟩
lemma card215 : covered 215 := ⟨61,420,0,13126,by decide +kernel⟩
lemma card216 : covered 216 := ⟨61,410,0,13188,by decide +kernel⟩
lemma card217 : covered 217 := ⟨62,483,0,13250,by decide +kernel⟩
lemma card218 : covered 218 := ⟨62,473,0,13312,by decide +kernel⟩
lemma card219 : covered 219 := ⟨62,464,0,13374,by decide +kernel⟩
lemma card220 : covered 220 := ⟨62,454,0,13436,by decide +kernel⟩
lemma card221 : covered 221 := ⟨62,445,0,13499,by decide +kernel⟩

lemma cards205_222 (m : ℕ) (hl : 205 ≤ m) (hu : m < 222) : covered m := by
  interval_cases m
  · exact card205
  · exact card206
  · exact card207
  · exact card208
  · exact card209
  · exact card210
  · exact card211
  · exact card212
  · exact card213
  · exact card214
  · exact card215
  · exact card216
  · exact card217
  · exact card218
  · exact card219
  · exact card220
  · exact card221

lemma cards171_222 (m : ℕ) (hl : 171 ≤ m) (hu : m < 222) : covered m := by
  by_cases h171 : m < 188
  · exact cards171_188 m (by omega) h171
  by_cases h188 : m < 205
  · exact cards188_205 m (by omega) h188
  exact cards205_222 m (by omega) hu

end Neighbours.Sieve
