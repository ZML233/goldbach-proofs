import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AnCard
import Mathlib.Tactic.IntervalCases

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Checked rational parameters for each of the remaining lengths.
-/
namespace Neighbours.Sieve

lemma card222 : covered 222 := ⟨62,435,0,13561,by decide +kernel⟩
lemma card223 : covered 223 := ⟨62,426,0,13686,by decide +kernel⟩
lemma card224 : covered 224 := ⟨62,416,0,13748,by decide +kernel⟩
lemma card225 : covered 225 := ⟨63,490,0,13811,by decide +kernel⟩
lemma card226 : covered 226 := ⟨62,397,0,13873,by decide +kernel⟩
lemma card227 : covered 227 := ⟨63,471,0,13999,by decide +kernel⟩
lemma card228 : covered 228 := ⟨63,461,0,14061,by decide +kernel⟩
lemma card229 : covered 229 := ⟨63,452,0,14187,by decide +kernel⟩
lemma card230 : covered 230 := ⟨63,442,0,14249,by decide +kernel⟩
lemma card231 : covered 231 := ⟨63,433,0,14312,by decide +kernel⟩
lemma card232 : covered 232 := ⟨64,508,0,14375,by decide +kernel⟩
lemma card233 : covered 233 := ⟨64,498,0,14501,by decide +kernel⟩
lemma card234 : covered 234 := ⟨64,489,0,14564,by decide +kernel⟩
lemma card235 : covered 235 := ⟨64,479,0,14627,by decide +kernel⟩
lemma card236 : covered 236 := ⟨64,470,0,14690,by decide +kernel⟩
lemma card237 : covered 237 := ⟨64,460,0,14753,by decide +kernel⟩
lemma card238 : covered 238 := ⟨64,451,0,14816,by decide +kernel⟩

lemma cards222_239 (m : ℕ) (hl : 222 ≤ m) (hu : m < 239) : covered m := by
  interval_cases m
  · exact card222
  · exact card223
  · exact card224
  · exact card225
  · exact card226
  · exact card227
  · exact card228
  · exact card229
  · exact card230
  · exact card231
  · exact card232
  · exact card233
  · exact card234
  · exact card235
  · exact card236
  · exact card237
  · exact card238

lemma card239 : covered 239 := ⟨65,527,0,14943,by decide +kernel⟩
lemma card240 : covered 240 := ⟨65,517,0,15006,by decide +kernel⟩
lemma card241 : covered 241 := ⟨65,508,0,15133,by decide +kernel⟩
lemma card242 : covered 242 := ⟨65,498,0,15196,by decide +kernel⟩
lemma card243 : covered 243 := ⟨65,489,0,15259,by decide +kernel⟩
lemma card244 : covered 244 := ⟨66,566,0,15323,by decide +kernel⟩
lemma card245 : covered 245 := ⟨65,470,0,15386,by decide +kernel⟩
lemma card246 : covered 246 := ⟨66,547,0,15450,by decide +kernel⟩
lemma card247 : covered 247 := ⟨66,538,0,15513,by decide +kernel⟩
lemma card248 : covered 248 := ⟨66,528,0,15577,by decide +kernel⟩
lemma card249 : covered 249 := ⟨66,519,0,15641,by decide +kernel⟩
lemma card250 : covered 250 := ⟨67,597,0,15704,by decide +kernel⟩
lemma card251 : covered 251 := ⟨66,500,0,15832,by decide +kernel⟩
lemma card252 : covered 252 := ⟨67,578,0,15896,by decide +kernel⟩
lemma card253 : covered 253 := ⟨66,481,0,15960,by decide +kernel⟩
lemma card254 : covered 254 := ⟨67,560,0,16024,by decide +kernel⟩
lemma card255 : covered 255 := ⟨67,550,0,16087,by decide +kernel⟩

lemma cards239_256 (m : ℕ) (hl : 239 ≤ m) (hu : m < 256) : covered m := by
  interval_cases m
  · exact card239
  · exact card240
  · exact card241
  · exact card242
  · exact card243
  · exact card244
  · exact card245
  · exact card246
  · exact card247
  · exact card248
  · exact card249
  · exact card250
  · exact card251
  · exact card252
  · exact card253
  · exact card254
  · exact card255

lemma card256 : covered 256 := ⟨67,541,0,16151,by decide +kernel⟩
lemma card257 : covered 257 := ⟨67,531,0,16280,by decide +kernel⟩
lemma card258 : covered 258 := ⟨67,522,0,16344,by decide +kernel⟩
lemma card259 : covered 259 := ⟨68,601,0,16408,by decide +kernel⟩
lemma card260 : covered 260 := ⟨67,503,0,16472,by decide +kernel⟩
lemma card261 : covered 261 := ⟨68,583,0,16536,by decide +kernel⟩
lemma card262 : covered 262 := ⟨68,573,0,16600,by decide +kernel⟩
lemma card263 : covered 263 := ⟨68,564,0,16729,by decide +kernel⟩
lemma card264 : covered 264 := ⟨68,554,0,16793,by decide +kernel⟩
lemma card265 : covered 265 := ⟨68,545,0,16858,by decide +kernel⟩
lemma card266 : covered 266 := ⟨68,535,0,16922,by decide +kernel⟩
lemma card267 : covered 267 := ⟨68,526,0,16987,by decide +kernel⟩
lemma card268 : covered 268 := ⟨69,607,0,17051,by decide +kernel⟩
lemma card269 : covered 269 := ⟨69,598,0,17180,by decide +kernel⟩
lemma card270 : covered 270 := ⟨69,588,0,17245,by decide +kernel⟩
lemma card271 : covered 271 := ⟨69,579,0,17374,by decide +kernel⟩
lemma card272 : covered 272 := ⟨69,569,0,17439,by decide +kernel⟩

lemma cards256_273 (m : ℕ) (hl : 256 ≤ m) (hu : m < 273) : covered m := by
  interval_cases m
  · exact card256
  · exact card257
  · exact card258
  · exact card259
  · exact card260
  · exact card261
  · exact card262
  · exact card263
  · exact card264
  · exact card265
  · exact card266
  · exact card267
  · exact card268
  · exact card269
  · exact card270
  · exact card271
  · exact card272

lemma cards222_273 (m : ℕ) (hl : 222 ≤ m) (hu : m < 273) : covered m := by
  by_cases h222 : m < 239
  · exact cards222_239 m (by omega) h222
  by_cases h239 : m < 256
  · exact cards239_256 m (by omega) h239
  exact cards256_273 m (by omega) hu

end Neighbours.Sieve
