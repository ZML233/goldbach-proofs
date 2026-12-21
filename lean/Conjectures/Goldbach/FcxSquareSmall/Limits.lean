import Conjectures.Goldbach.FcxSquareSmall.Master

/-
SPDX-License-Identifier: Apache-2.0
Integer consequences of the local comparison for the square-small orientation.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include Integrals.
-/


noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {x y z p t u v : ℕ} {X Y' : ℤ}

def limitIso (neg : Bool) (z : ℕ) : ℝ :=
  57534 + (if neg then 50000 else 0) * log 2 +
  (if 3 ∣ z then 28392 else 75000)*log 3 - (if 2 ∣ z then 17664 else 0)*log 2

def inRange (neg : Bool) (p z : ℕ) :=
  (4639*(p:ℝ) - 37518)*log z < limitIso neg z

lemma range_of_signature (neg : Bool) (hp : 11 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : Signed (y^3) (z^p) (x^2) X Y') (hn : ¬ IsSquare (-3*X*Y'))
    (hm : max (y^3) (max (z^p) (x^2)) ≤ (if neg then 2 else 1)*z^p) :
    inRange neg p z := by
  have hl : Carrier (z^p) z := ⟨hz,fun _ hq hd => hq.dvd_of_dvd_pow hd⟩
  have hh := signature_bound h hn (Full.pow hy 3)
    ((Full.pow hz p).mono hp) (Full.pow hx 2) hl
  have hh' : (0:ℝ) < (max (y^3) (max (z^p) (x^2)) : ℕ) :=
    by exact_mod_cast lt_of_lt_of_le (pow_pos hy 3) (le_max_left _ _)
  have hu : logHt (y^3) (z^p) (x^2) ≤
      (if neg then log 2 else 0) + (p:ℝ)*log z := by
    have he := log_le_log hh' (by exact_mod_cast hm :
      ((max (y^3) (max (z^p) (x^2)) : ℕ):ℝ) ≤ (((if neg then 2 else 1)*z^p : ℕ):ℝ))
    rw [Nat.cast_mul,log_mul (by split <;> norm_num) (by positivity),Nat.cast_pow,log_pow] at he
    cases neg <;> simpa [logHt] using he
  have h₂ : 2 ∣ z^p ↔ 2 ∣ z :=
    ⟨Nat.prime_two.dvd_of_dvd_pow,fun h => dvd_pow h (by omega)⟩
  have h₃ : 3 ∣ z^p ↔ 3 ∣ z :=
    ⟨Nat.prime_three.dvd_of_dvd_pow,fun h => dvd_pow h (by omega)⟩
  rw [Nat.cast_pow,log_pow,dyadicBonus,triadicCost] at hh
  simp only [h₂,h₃] at hh
  have he : (if neg then log 2 else 0) = (if neg then 1 else 0:ℝ)*log 2 := by
    split <;> simp
  rw [he] at hu
  unfold inRange limitIso
  have h₁ : (if neg then 50000 else 0:ℝ) = 50000*(if neg then 1 else 0:ℝ) := by
    split <;> norm_num
  have h₄ : (if 3 ∣ z then 28392 else 75000:ℝ) = 300000*(if 3 ∣ z then 0.09464 else 0.25:ℝ) := by
    split <;> norm_num
  have h₅ : (if 2 ∣ z then 17664 else 0:ℝ) = 300000*(if 2 ∣ z then 0.05888 else 0:ℝ) := by
    split <;> norm_num
  rw [h₁,h₄,h₅]
  linarith only [hh,hu]

lemma range_base {neg : Bool} (hp : 11 ≤ p) (hz : 1 < z) (h : inRange neg p z) :
    13511 * log z < limitIso neg z := by
  have ha : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hb : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  unfold inRange at h
  linarith only [h,mul_le_mul_of_nonneg_right ha hb]

lemma limit_general (neg : Bool) (z : ℕ) : limitIso neg z < 174587.281 := by
  unfold limitIso
  split_ifs <;> linarith only [log_two_lt_d9, log_three_lt_d9, log_two_gt_d9]

lemma range_p {neg : Bool} (_hp : 11 ≤ p) (hz : 1 < z) (h : inRange neg p z) : p ≤ 62 := by
  have hl : (0:ℝ) < log z := log_pos (by exact_mod_cast hz)
  have hu : log (2:ℝ) ≤ log z := log_le_log (by norm_num) (by exact_mod_cast hz)
  by_contra! hp'
  have hh : (63:ℝ) ≤ p := by exact_mod_cast hp'
  have ht := h.trans (limit_general _ _)
  linarith only [ht,hu,log_two_gt_d9,mul_le_mul_of_nonneg_right hh hl.le]

private lemma log_base_31469 : 10356758211/1000000000 ≤ log 31469 := by
  simpa using (enclose 31469 1 10356758211 10356758216 (by decide) (by decide +kernel)).1

private lemma log_base_409161 : 12921863998/1000000000 ≤ log 409161 := by
  simpa using (enclose 409161 1 12921863998 12921864003 (by decide) (by decide +kernel)).1

private lemma log_base_12715 : 9450537675/1000000000 ≤ log 12715 := by
  simpa using (enclose 12715 1 9450537675 9450537680 (by decide) (by decide +kernel)).1

private lemma log_base_165323 : 12015656413/1000000000 ≤ log 165323 := by
  simpa using (enclose 165323 1 12015656413 12015656418 (by decide) (by decide +kernel)).1

private lemma log_base_712 : 6568077909/1000000000 ≤ log 712 := by
  simpa using (enclose 712 1 6568077909 6568077914 (by decide) (by decide +kernel)).1

private lemma log_base_9247 : 9132054451/1000000000 ≤ log 9247 := by
  simpa using (enclose 9247 1 9132054451 9132054456 (by decide) (by decide +kernel)).1

private lemma log_base_288 : 5662960478/1000000000 ≤ log 288 := by
  simpa using (enclose 288 1 5662960478 5662960483 (by decide) (by decide +kernel)).1

private lemma log_base_3737 : 8226038427/1000000000 ≤ log 3737 := by
  simpa using (enclose 3737 1 8226038427 8226038432 (by decide) (by decide +kernel)).1

private lemma log_base_2124 : 7661056380/1000000000 ≤ log 2124 := by
  simpa using (enclose 2124 1 7661056380 7661056385 (by decide) (by decide +kernel)).1

private lemma log_base_69 : 4234106502/1000000000 ≤ log 69 := by
  simpa using (enclose 69 1 4234106502 4234106507 (by decide) (by decide +kernel)).1

private lemma log_base_32 : 3465735900/1000000000 ≤ log 32 := by
  simpa using (enclose 32 1 3465735900 3465735905 (by decide) (by decide +kernel)).1

private lemma log_base_13 : 2564949355/1000000000 ≤ log 13 := by
  simpa using (enclose 13 1 2564949355 2564949360 (by decide) (by decide +kernel)).1

private lemma log_base_7 : 1945910147/1000000000 ≤ log 7 := by
  simpa using (enclose 7 1 1945910147 1945910152 (by decide) (by decide +kernel)).1

private lemma log_base_6 : 1791759467/1000000000 ≤ log 6 := by
  simpa using (enclose 6 1 1791759467 1791759472 (by decide) (by decide +kernel)).1

private lemma log_base_4 : 1386294359/1000000000 ≤ log 4 := by
  simpa using (enclose 4 1 1386294359 1386294364 (by decide) (by decide +kernel)).1

private lemma log_base_3 : 1098612286/1000000000 ≤ log 3 := by
  simpa using (enclose 3 1 1098612286 1098612291 (by decide) (by decide +kernel)).1

lemma range_power (hp : 11 ≤ p) (hz : 1 < z) (h : inRange false p z) :
    z ≤ 31468 := by
  by_contra! hn
  have ht' : log 31469 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 31469 ≤ z from hn))
  have hu := range_base hp hz h
  unfold limitIso at hu
  rw [ite_eq_right (show ¬ false = true by decide)] at hu
  split_ifs at hu <;> linarith only [ht',hu,log_base_31469,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

lemma range_cube (hp : 11 ≤ p) (hz : 1 < z) (h : inRange true p z) :
    z ≤ 409160 := by
  by_contra! hn
  have ht' : log 409161 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 409161 ≤ z from hn))
  have hu := range_base hp hz h
  unfold limitIso at hu
  rw [ite_eq_left (show true = true from rfl)] at hu
  split_ifs at hu <;> linarith only [ht',hu,log_base_409161,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

lemma range_power_even (hp : 11 ≤ p) (hz : 1 < z) (h : inRange false p z) (he : 2 ∣ z) :
    z ≤ 12714 := by
  by_contra! hn
  have ht' : log 12715 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 12715 ≤ z from hn))
  have hu := range_base hp hz h
  unfold limitIso at hu
  rw [ite_eq_right (show ¬ false = true by decide)] at hu
  simp only [he,↓reduceIte] at hu
  split_ifs at hu <;> linarith only [ht',hu,log_base_12715,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

lemma range_cube_even (hp : 11 ≤ p) (hz : 1 < z) (h : inRange true p z) (he : 2 ∣ z) :
    z ≤ 165322 := by
  by_contra! hn
  have ht' : log 165323 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 165323 ≤ z from hn))
  have hu := range_base hp hz h
  unfold limitIso at hu
  rw [ite_eq_left (show true = true from rfl)] at hu
  simp only [he,↓reduceIte] at hu
  split_ifs at hu <;> linarith only [ht',hu,log_base_165323,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

lemma range_power_three (hp : 11 ≤ p) (hz : 1 < z) (h : inRange false p z) (ht : 3 ∣ z) :
    z ≤ 711 := by
  by_contra! hn
  have ht' : log 712 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 712 ≤ z from hn))
  have hu := range_base hp hz h
  unfold limitIso at hu
  rw [ite_eq_right (show ¬ false = true by decide)] at hu
  simp only [ht,↓reduceIte] at hu
  split_ifs at hu <;> linarith only [ht',hu,log_base_712,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

lemma range_cube_three (hp : 11 ≤ p) (hz : 1 < z) (h : inRange true p z) (ht : 3 ∣ z) :
    z ≤ 9246 := by
  by_contra! hn
  have ht' : log 9247 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 9247 ≤ z from hn))
  have hu := range_base hp hz h
  unfold limitIso at hu
  rw [ite_eq_left (show true = true from rfl)] at hu
  simp only [ht,↓reduceIte] at hu
  split_ifs at hu <;> linarith only [ht',hu,log_base_9247,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

lemma range_power_even_three (hp : 11 ≤ p) (hz : 1 < z) (h : inRange false p z) (he : 2 ∣ z) (ht : 3 ∣ z) :
    z ≤ 287 := by
  by_contra! hn
  have ht' : log 288 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 288 ≤ z from hn))
  have hu := range_base hp hz h
  unfold limitIso at hu
  rw [ite_eq_right (show ¬ false = true by decide)] at hu
  simp only [he,↓reduceIte] at hu
  simp only [ht,↓reduceIte] at hu
  linarith only [ht',hu,log_base_288,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

lemma range_cube_even_three (hp : 11 ≤ p) (hz : 1 < z) (h : inRange true p z) (he : 2 ∣ z) (ht : 3 ∣ z) :
    z ≤ 3736 := by
  by_contra! hn
  have ht' : log 3737 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 3737 ≤ z from hn))
  have hu := range_base hp hz h
  unfold limitIso at hu
  rw [ite_eq_left (show true = true from rfl)] at hu
  simp only [he,↓reduceIte] at hu
  simp only [ht,↓reduceIte] at hu
  linarith only [ht',hu,log_base_3737,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

lemma range_13 {neg : Bool} (hp : 13 ≤ p) (hz : 1 < z) (h : inRange neg p z) :
    z ≤ 2123 := by
  by_contra! hn
  have ht : log 2124 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 2124 ≤ z from hn))
  have h0 : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  have hu := h.trans (limit_general _ _)
  have h₁ : (13:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [ht,hu,log_base_2124,mul_le_mul_of_nonneg_right h₁ h0]

lemma range_17 {neg : Bool} (hp : 17 ≤ p) (hz : 1 < z) (h : inRange neg p z) :
    z ≤ 68 := by
  by_contra! hn
  have ht : log 69 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 69 ≤ z from hn))
  have h0 : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  have hu := h.trans (limit_general _ _)
  have h₁ : (17:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [ht,hu,log_base_69,mul_le_mul_of_nonneg_right h₁ h0]

lemma range_19 {neg : Bool} (hp : 19 ≤ p) (hz : 1 < z) (h : inRange neg p z) :
    z ≤ 31 := by
  by_contra! hn
  have ht : log 32 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 32 ≤ z from hn))
  have h0 : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  have hu := h.trans (limit_general _ _)
  have h₁ : (19:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [ht,hu,log_base_32,mul_le_mul_of_nonneg_right h₁ h0]

lemma range_23 {neg : Bool} (hp : 23 ≤ p) (hz : 1 < z) (h : inRange neg p z) :
    z ≤ 12 := by
  by_contra! hn
  have ht : log 13 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 13 ≤ z from hn))
  have h0 : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  have hu := h.trans (limit_general _ _)
  have h₁ : (23:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [ht,hu,log_base_13,mul_le_mul_of_nonneg_right h₁ h0]

lemma range_29 {neg : Bool} (hp : 29 ≤ p) (hz : 1 < z) (h : inRange neg p z) :
    z ≤ 6 := by
  by_contra! hn
  have ht : log 7 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 7 ≤ z from hn))
  have h0 : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  have hu := h.trans (limit_general _ _)
  have h₁ : (29:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [ht,hu,log_base_7,mul_le_mul_of_nonneg_right h₁ h0]

lemma range_31 {neg : Bool} (hp : 31 ≤ p) (hz : 1 < z) (h : inRange neg p z) :
    z ≤ 5 := by
  by_contra! hn
  have ht : log 6 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 6 ≤ z from hn))
  have h0 : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  have hu := h.trans (limit_general _ _)
  have h₁ : (31:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [ht,hu,log_base_6,mul_le_mul_of_nonneg_right h₁ h0]

lemma range_37 {neg : Bool} (hp : 37 ≤ p) (hz : 1 < z) (h : inRange neg p z) :
    z ≤ 3 := by
  by_contra! hn
  have ht : log 4 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ z from hn))
  have h0 : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  have hu := h.trans (limit_general _ _)
  have h₁ : (37:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [ht,hu,log_base_4,mul_le_mul_of_nonneg_right h₁ h0]

lemma range_43 {neg : Bool} (hp : 43 ≤ p) (hz : 1 < z) (h : inRange neg p z) :
    z ≤ 2 := by
  by_contra! hn
  have ht : log 3 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ z from hn))
  have h0 : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  have hu := h.trans (limit_general _ _)
  have h₁ : (43:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [ht,hu,log_base_3,mul_le_mul_of_nonneg_right h₁ h0]

end OrderTriple
end
