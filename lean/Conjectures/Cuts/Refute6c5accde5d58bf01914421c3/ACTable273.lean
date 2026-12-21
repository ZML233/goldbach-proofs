import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AnCard
import Mathlib.Tactic.IntervalCases

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Checked rational parameters for each of the remaining lengths.
-/
namespace Neighbours.Sieve

lemma card273 : covered 273 := ⟨69,560,0,17504,by decide +kernel⟩
lemma card274 : covered 274 := ⟨70,642,0,17569,by decide +kernel⟩
lemma card275 : covered 275 := ⟨70,633,0,17633,by decide +kernel⟩
lemma card276 : covered 276 := ⟨70,623,0,17698,by decide +kernel⟩
lemma card277 : covered 277 := ⟨70,614,0,17828,by decide +kernel⟩
lemma card278 : covered 278 := ⟨70,605,0,17893,by decide +kernel⟩
lemma card279 : covered 279 := ⟨70,595,0,17958,by decide +kernel⟩
lemma card280 : covered 280 := ⟨70,586,0,18023,by decide +kernel⟩
lemma card281 : covered 281 := ⟨71,669,0,18153,by decide +kernel⟩
lemma card282 : covered 282 := ⟨70,567,0,18218,by decide +kernel⟩
lemma card283 : covered 283 := ⟨71,650,0,18349,by decide +kernel⟩
lemma card284 : covered 284 := ⟨71,641,0,18414,by decide +kernel⟩
lemma card285 : covered 285 := ⟨71,632,0,18479,by decide +kernel⟩
lemma card286 : covered 286 := ⟨71,622,0,18544,by decide +kernel⟩
lemma card287 : covered 287 := ⟨71,613,0,18610,by decide +kernel⟩
lemma card288 : covered 288 := ⟨71,603,0,18675,by decide +kernel⟩
lemma card289 : covered 289 := ⟨72,688,0,18740,by decide +kernel⟩

lemma cards273_290 (m : ℕ) (hl : 273 ≤ m) (hu : m < 290) : covered m := by
  interval_cases m
  · exact card273
  · exact card274
  · exact card275
  · exact card276
  · exact card277
  · exact card278
  · exact card279
  · exact card280
  · exact card281
  · exact card282
  · exact card283
  · exact card284
  · exact card285
  · exact card286
  · exact card287
  · exact card288
  · exact card289

lemma card290 : covered 290 := ⟨72,678,0,18806,by decide +kernel⟩
lemma card291 : covered 291 := ⟨72,669,0,18871,by decide +kernel⟩
lemma card292 : covered 292 := ⟨72,660,0,18937,by decide +kernel⟩
lemma card293 : covered 293 := ⟨72,651,0,19068,by decide +kernel⟩
lemma card294 : covered 294 := ⟨72,641,0,19134,by decide +kernel⟩
lemma card295 : covered 295 := ⟨72,632,0,19199,by decide +kernel⟩
lemma card296 : covered 296 := ⟨73,717,0,19265,by decide +kernel⟩
lemma card297 : covered 297 := ⟨72,613,0,19331,by decide +kernel⟩
lemma card298 : covered 298 := ⟨73,699,0,19396,by decide +kernel⟩
lemma card299 : covered 299 := ⟨72,594,0,19462,by decide +kernel⟩
lemma card300 : covered 300 := ⟨73,680,0,19528,by decide +kernel⟩
lemma card301 : covered 301 := ⟨73,671,0,19594,by decide +kernel⟩
lemma card302 : covered 302 := ⟨73,661,0,19660,by decide +kernel⟩
lemma card303 : covered 303 := ⟨73,652,0,19726,by decide +kernel⟩
lemma card304 : covered 304 := ⟨73,643,0,19792,by decide +kernel⟩
lemma card305 : covered 305 := ⟨73,633,0,19858,by decide +kernel⟩
lemma card306 : covered 306 := ⟨73,624,0,19924,by decide +kernel⟩

lemma cards290_307 (m : ℕ) (hl : 290 ≤ m) (hu : m < 307) : covered m := by
  interval_cases m
  · exact card290
  · exact card291
  · exact card292
  · exact card293
  · exact card294
  · exact card295
  · exact card296
  · exact card297
  · exact card298
  · exact card299
  · exact card300
  · exact card301
  · exact card302
  · exact card303
  · exact card304
  · exact card305
  · exact card306

lemma card307 : covered 307 := ⟨74,711,0,20056,by decide +kernel⟩
lemma card308 : covered 308 := ⟨74,702,0,20122,by decide +kernel⟩
lemma card309 : covered 309 := ⟨74,692,0,20188,by decide +kernel⟩
lemma card310 : covered 310 := ⟨74,683,0,20255,by decide +kernel⟩
lemma card311 : covered 311 := ⟨74,674,0,20387,by decide +kernel⟩
lemma card312 : covered 312 := ⟨74,664,0,20453,by decide +kernel⟩
lemma card313 : covered 313 := ⟨74,655,0,20586,by decide +kernel⟩
lemma card314 : covered 314 := ⟨75,743,0,20652,by decide +kernel⟩
lemma card315 : covered 315 := ⟨75,734,0,20719,by decide +kernel⟩
lemma card316 : covered 316 := ⟨75,725,0,20785,by decide +kernel⟩
lemma card317 : covered 317 := ⟨75,715,0,20918,by decide +kernel⟩
lemma card318 : covered 318 := ⟨75,706,0,20985,by decide +kernel⟩
lemma card319 : covered 319 := ⟨75,697,0,21051,by decide +kernel⟩
lemma card320 : covered 320 := ⟨75,687,0,21118,by decide +kernel⟩
lemma card321 : covered 321 := ⟨75,678,0,21184,by decide +kernel⟩
lemma card322 : covered 322 := ⟨76,767,0,21251,by decide +kernel⟩
lemma card323 : covered 323 := ⟨76,758,0,21318,by decide +kernel⟩

lemma cards307_324 (m : ℕ) (hl : 307 ≤ m) (hu : m < 324) : covered m := by
  interval_cases m
  · exact card307
  · exact card308
  · exact card309
  · exact card310
  · exact card311
  · exact card312
  · exact card313
  · exact card314
  · exact card315
  · exact card316
  · exact card317
  · exact card318
  · exact card319
  · exact card320
  · exact card321
  · exact card322
  · exact card323

lemma cards273_324 (m : ℕ) (hl : 273 ≤ m) (hu : m < 324) : covered m := by
  by_cases h273 : m < 290
  · exact cards273_290 m (by omega) h273
  by_cases h290 : m < 307
  · exact cards290_307 m (by omega) h290
  exact cards307_324 m (by omega) hu

end Neighbours.Sieve
