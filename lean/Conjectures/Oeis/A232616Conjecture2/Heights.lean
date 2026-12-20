import Conjectures.Oeis.A232616Conjecture2.Bounds

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_2, The Formal Conjectures Authors.
-- Explicit sixth-degree height bounds for x^n - n = y^m, reusing PowerPlus.fiber_general.

namespace PowerMinus.Six

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem height_general {M J : ℝ} (hvalid : Fiber.six.Valid M J) {x y n m : ℕ} {c : ℝ}
    (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (hm : M ≤ (m : ℝ))
    (he : x ^ n - n = y ^ m) (hc : 0 ≤ c)
    (hord : ∀ l : ℕ, l.Prime → l ∣ x ^ n / Nat.gcd (x ^ n) n →
      (1 : ℝ) ≤ (c + 1 / 6) * ((x ^ n / Nat.gcd (x ^ n) n).factorization l : ℝ)) :
    let g := Nat.gcd (x ^ n) n
    let u := x ^ n / g
    let v := y ^ m / g
    let w := n / g
    J * Real.log v - (c * Real.log u + (5 / 6) * Real.log w) ≤
      max 9 (Real.log ((u : ℝ) ^ (2 / 6 : ℝ) + (w : ℝ) ^ (2 / 6 : ℝ))) + 3.002 := by
  intro g u v w
  obtain ⟨hgx, hgy, hgn, hadd, hcop, hvm, _⟩ :=
    gcd_valuation_props_minus hx hy hn he
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) n) hgx) hgpos
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hgpos
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hgpos
  have hsub' : v + w = u := hadd
  have hd : ((u : ℤ) - v).natAbs = w := by
    have hzw : (u : ℤ) - v = (w : ℤ) := by omega
    rw [hzw]
    simp
  refine PowerPlus.fiber_general hvalid u v w c hu hv hw hcop hd hc ?_ ?_
  · intro l
    by_cases hdl : l.Prime ∧ l ∣ u
    · right
      have h1 := hord l hdl.1 hdl.2
      linarith only [h1]
    · left
      by_cases hp : l.Prime
      · have hnd : ¬ l ∣ u := fun h => hdl ⟨hp, h⟩
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.cast_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime u hp, Nat.cast_zero]
  · intro l
    by_cases hdl : l.Prime ∧ l ∣ v
    · right
      have h1 := hvm l hdl.1 hdl.2
      exact hm.trans (by exact_mod_cast h1)
    · left
      by_cases hp : l.Prime
      · have hnd : ¬ l ∣ v := fun h => hdl ⟨hp, h⟩
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.cast_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime v hp, Nat.cast_zero]

theorem height_a232616_n3 {x y m : ℕ} {c : ℝ}
    (hx : 1 < x) (hy : 1 < y) (hm : 5 ≤ m)
    (he : x ^ 3 - 3 = y ^ m) (hc : 0 ≤ c)
    (hcm : (1 : ℝ) ≤ (c + 1 / 6) * (m : ℝ)) :
    0.40026 * Real.log (x ^ 3 : ℕ) - (c * Real.log (y ^ m : ℕ) + (5 / 6) * Real.log (3 : ℕ)) ≤
      max 9 (Real.log (((y ^ m : ℕ) : ℝ) ^ (2 / 6 : ℝ) + ((3 : ℕ) : ℝ) ^ (2 / 6 : ℝ))) + 3.002 := by
  have hlt := n_lt_pow_base_b (n := 3) hx
  have hadd : y ^ m + 3 = x ^ 3 := by omega
  have hndvd3 : ¬ 3 ∣ y := by
    intro h3y
    have h9y : 9 ∣ y ^ m := by
      obtain ⟨k, rfl⟩ := h3y
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_trans (by decide : 9 ∣ 3 ^ 2) (pow_dvd_pow 3 (by omega))) _
    have h3x : 3 ∣ x ^ 3 := by omega
    have h3x' : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow h3x
    have h9x : 9 ∣ x ^ 3 := by
      obtain ⟨k, rfl⟩ := h3x'
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (by decide : 9 ∣ 3 ^ 3) _
    omega
  have hcop : Nat.Coprime (y ^ m) 3 :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hndvd3).symm).pow_left m
  have hd : (((y ^ m : ℕ) : ℤ) - (x ^ 3 : ℕ)).natAbs = 3 := by
    have hzw : ((y ^ m : ℕ) : ℤ) - (x ^ 3 : ℕ) = -(3 : ℤ) := by omega
    rw [hzw]
    decide
  refine PowerPlus.fiber_general Fiber.valid_six (y ^ m) (x ^ 3) 3 c
    (pow_pos (by omega) m) (pow_pos (by omega) 3) (by decide) hcop hd hc ?_ ?_
  · intro l
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : y.factorization l = 0
    · left; rw [h0, Nat.mul_zero, Nat.cast_zero]
    · right
      have h1 : (m : ℝ) ≤ ((m * y.factorization l : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero h0)
      have hnonneg : (0 : ℝ) ≤ c + 1 / 6 := by linarith only [hc]
      nlinarith only [hcm, h1, hnonneg]
  · intro l
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : x.factorization l = 0
    · left; rw [h0, Nat.mul_zero, Nat.cast_zero]
    · right
      exact_mod_cast Nat.le_mul_of_pos_right 3 (Nat.pos_of_ne_zero h0)

private lemma small_gap {u w : ℕ} (hwu : w^2 ≤ u) (hbig : 2^64 ≤ u) :
    (1000:ℝ)^3 * w ≤ u := by
  have h : 1000^3 * w ≤ u := by
    by_cases hw : w ≤ 1000^3
    · omega
    · exact (Nat.mul_le_mul_right w (le_of_not_ge hw)).trans (by rwa [← sq])
  exact_mod_cast h

private lemma arch {u w : ℕ} (hw : 0 < w) (hwu : w^2 ≤ u) (hbig : 2^64 ≤ u) :
    max 9 (Real.log ((u : ℝ) ^ (2 / 6 : ℝ) + (w : ℝ) ^ (2 / 6 : ℝ))) ≤
      2/6 * log u + 0.001 := by
  have hu : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := log_nat_two hbig
  norm_num at hl
  have hh := Real.rpow_le_rpow (by positivity) (small_gap hwu hbig)
    (show (0:ℝ) ≤ 2/6 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      show ((3:ℕ):ℝ)*(2/6) = 1 by norm_num, Real.rpow_one] at hh
  have hsum : (u:ℝ) ^ (2/6:ℝ) + (w:ℝ) ^ (2/6:ℝ) ≤ (u:ℝ) ^ (2/6:ℝ) * 1.001 :=
    by linarith only [hh]
  refine max_le (by linarith only [hl,log_two_gt_d9]) ?_
  have he := log_le_log (by positivity) hsum
  rw [log_mul (by positivity) (by norm_num), log_rpow hu] at he
  linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.001)]

lemma real_bound {u v w : ℕ} {c r : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huv : u ≤ v + w) (hwu : w^2 ≤ u) (hr2 : r ≤ 2)
    (hc : r/30 ≤ 0.40026 - c - 2/6)
    (he : 0.40026 * log v - (c * log u + 5/6 * log w) ≤
      max 9 (log ((u:ℝ) ^ (2/6:ℝ) + (w:ℝ) ^ (2/6:ℝ))) + 3.002) :
    r * log u ≤ 130 * log 2 + 25 * log w := by
  by_cases hbig : 2^64 ≤ u
  · have hle : (u:ℝ) ≤ v + (w:ℝ) := by exact_mod_cast huv
    have hh : (u:ℝ) ≤ v * (1.001:ℝ) := by linarith only [hle,small_gap hwu hbig]
    have hl := log_le_log (by positivity) hh
    rw [log_mul (by positivity) (by norm_num)] at hl
    have hc' := mul_le_mul_of_nonneg_right hc (log_natCast_nonneg u)
    linarith only [he,hc',hl,arch hw hwu hbig,log_two_gt_d9,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.001)]
  · have hl := log_nat_upper (k := 64) hu (by omega)
    norm_num at hl
    linarith only [hl,mul_le_mul_of_nonneg_right hr2 (log_natCast_nonneg u),
      log_two_gt_d9,log_natCast_nonneg w]

variable {x y n m g u v w : ℕ}

lemma reduced_log (hx : 1 < x) (hy : 1 < y) (hn : 4 ≤ n) (hm : 3 ≤ m)
    (he : x^n - n = y^m) {r : ℝ} (hr : r = 1 ∨ r = 2)
    (ho : ∀ p : ℕ, p.Prime → p ∣ x^n / Nat.gcd (x^n) n →
      r + 4 ≤ (((x^n / Nat.gcd (x^n) n).factorization p):ℝ)) :
    r * log (x^n : ℕ) ≤ 130 * log 2 + 25 * log n := by
  have h := reduce hx hy hn he
  let c := (2-r)/30
  have hr2 : r ≤ 2 := by rcases hr with h|h <;> linarith
  have he' := height_general (c := c) Fiber.valid_six hx hy (by omega) (by exact_mod_cast hm) he
    (by unfold c; linarith) (by
      intro l hl hd
      have hv := ho l hl hd
      unfold c
      rcases hr with hr|hr <;> rw [hr] at hv ⊢ <;> linarith only [hv])
  apply unscale_log h (by linarith)
  exact real_bound h.up h.vp h.wp (by rw [← h.eqn]) h.small hr2 (by unfold c; linarith) he'

lemma low {n : ℕ} (hn : n = 5 ∨ n = 8) (hx : 1 < x) (hy : 1 < y) (hm : 3 ≤ m)
    (he : x^n - n = y^m) : x^n ≤ 2^130 * n^25 := by
  have h := reduce hx hy (by omega) he
  have hl := reduced_log hx hy (by omega) hm he (r := 1) (Or.inl rfl) (by
    intro p hp hd
    have hh : 5 ≤ (x^n / Nat.gcd (x^n) n).factorization p := by
      rcases hn with hn|hn
      · subst n
        have hc := (sqfree_gap hx (by decide) (by omega) (by decide +kernel) he).1
        rw [hc.gcd_eq_one,Nat.div_one] at hd ⊢
        exact fac_full hx hp hd
      · have hv := h.uord p hp hd
        have hb : 2 ^ n.factorization p ≤ n :=
          (Nat.pow_le_pow_left hp.two_le _).trans
            (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p))
        have ht : n.factorization p < 4 :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
        omega
    exact_mod_cast (show 1 + 4 ≤ (x^n / Nat.gcd (x^n) n).factorization p from hh))
  have hcert := log_nat_cert (r := 1) (a := 130) (b := 25)
    (pow_pos (by omega : 0 < x) n) (by omega : 0 < n) (by push_cast; simpa using hl)
  rwa [pow_one] at hcert

lemma high (hx : 1 < x) (hy : 1 < y) (hn : 6 ≤ n) (h8 : n = 8 → Odd x) (hm : 3 ≤ m)
    (he : x^n - n = y^m) : n < 180 ∧ (x^n)^2 ≤ 2^130 * n^25 := by
  have h := reduce hx hy (by omega) he
  have hl := reduced_log hx hy (by omega) hm he (r := 2) (Or.inr rfl) (by
    intro p hp hd
    have hh : 6 ≤ (x^n / Nat.gcd (x^n) n).factorization p := by
      by_cases hn9 : 9 ≤ n
      · have hv := h.uord p hp hd
        have := val_seven hp hn9
        omega
      · have hc : Nat.Coprime (x^n) n := by
          by_cases hn8 : n = 8
          · subst n
            have hcx := (Nat.prime_two.coprime_iff_not_dvd.mpr (h8 rfl).not_two_dvd_nat).symm
            exact (hcx.pow_left 8).pow_right 3
          have hs : Squarefree n := by
            rcases (show n = 6 ∨ n = 7 by omega) with rfl|rfl <;> decide +kernel
          exact (sqfree_gap hx (by omega) (by omega) hs he).1
        rw [hc.gcd_eq_one,Nat.div_one] at hd ⊢
        exact hn.trans (fac_full hx hp hd)
    exact_mod_cast (show 2 + 4 ≤ (x^n / Nat.gcd (x^n) n).factorization p from hh))
  constructor
  · have hl' := log_nat_two (Nat.pow_le_pow_left hx n)
    have hn' := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)
    have hnlt : (n:ℝ) < 180 := by
      linarith only [hl,hl',hn',log_growth (by omega : 0 < n),log_two_lt_d9]
    exact_mod_cast hnlt
  · exact log_nat_cert (by positivity) (by omega) (by push_cast; simpa using hl)

lemma swapped (hx : 1 < x) (hy : 1 < y) (hn : n = 3 ∨ n = 5) (hm : 7 ≤ m)
    (he : x^n - n = y^m) : (y^m)^2 ≤ 2^130 * n^25 := by
  have hnp : 0 < n := by omega
  have hxp : 0 < x^n := pow_pos (by omega) _
  have hyp : 0 < y^m := pow_pos (by omega) _
  have hlt := n_lt_pow_base_b (n := n) hx
  have hadd : y^m + n = x^n := by omega
  have hs : Squarefree n := by rcases hn with rfl|rfl <;> decide +kernel
  have hc := (sqfree_gap hx (by omega) (by omega) hs he).2
  have hd : (((y^m : ℕ) : ℤ) - (x^n : ℕ)).natAbs = n := by
    have hzw : ((y^m : ℕ) : ℤ) - (x^n : ℕ) = -(n : ℤ) := by omega
    rw [hzw]
    simp
  have h := PowerPlus.fiber_general Fiber.valid_six (y^m) (x^n) n 0 hyp hxp hnp hc hd le_rfl
    (by
      intro l
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      by_cases hz : y.factorization l = 0
      · left; simp [hz]
      · have h7 : (7:ℝ) ≤ ((m*y.factorization l:ℕ):ℝ) := by
          exact_mod_cast (hm.trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hz)))
        right; linarith)
    (by
      intro l
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      by_cases hz : x.factorization l = 0
      · left; simp [hz]
      · right
        exact_mod_cast (show 3 ≤ n by omega).trans
          (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hz)))
  have hwu : n^2 ≤ y^m :=
    (show n^2 ≤ 2^7 by rcases hn with rfl|rfl <;> decide).trans
      ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right (by omega) hm))
  have hl := real_bound (r := 2) hyp hxp hnp (by omega) hwu le_rfl (by norm_num) h
  exact log_nat_cert hyp hnp (by push_cast; simpa using hl)

lemma three_five (hx : 1 < x) (hy : 1 < y) (he : x^3 - 3 = y^5) : y < 2^34 := by
  have h := height_a232616_n3 (c := 1/30) hx hy le_rfl he (by norm_num) (by norm_num)
  have hlt := n_lt_pow_base_b (n := 3) hx
  have hxp : 0 < x^3 := by positivity
  have hyp : 0 < y^5 := by positivity
  have hwu : 3^2 ≤ y^5 := (by decide : 3^2 ≤ 2^5).trans (Nat.pow_le_pow_left hy _)
  have hl := real_bound (r := 1) hyp hxp (by decide : 0 < 3)
    (by omega) hwu (by norm_num) (by norm_num) h
  have h1 := log_nat_cert (r := 1) (a := 130) (b := 25) hyp (by decide : 0 < 3)
    (by push_cast; simpa using hl)
  rw [pow_one] at h1
  by_contra! hy'
  exact (by decide : ¬ (2^34)^5 ≤ 2^130 * 3^25) ((Nat.pow_le_pow_left hy' 5).trans h1)

lemma eight_even (hx : 1 < x) (hy : 1 < y) (hm : 3 ≤ m) (hx2 : Even x)
    (he : x^8 - 8 = y^m) : m = 3 ∧ x < 2^26 := by
  have hlt := n_lt_pow_base_b (n := 8) hx
  have hadd : y^m + 8 = x^8 := by omega
  have h16 : 16 ∣ x^8 := (by decide : 16 ∣ 2^8).trans
    (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hx2) 8)
  have h2 := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ y^m)
  constructor
  · by_contra! h
    have hd : 16 ∣ y^m := (show 2^4 ∣ 2^m from pow_dvd_pow 2 (by omega)).trans
      (pow_dvd_pow_of_dvd h2 m)
    omega
  · have hl := low (Or.inr rfl) hx hy hm he
    by_contra! hb
    exact (by decide : ¬ (2^26)^8 ≤ 2^130 * 8^25) ((Nat.pow_le_pow_left hb 8).trans hl)

open OAI.NumberTheory.Beal.Cyclic.Fiber OAI.NumberTheory.Beal.Cyclic.Shape

private lemma amplify {m J L : ℝ} (lo : 3 ≤ m) (capped : J ≤ 2 / 3 * ((m - 1) / m))
    (pos : 0 ≤ L) (sqr : L ^ 2 * (8/9) ≤ ((m-1)/m)*(2*1-(m-1)/m))
    (cost : J ≤ L * (0.40026 + 16/23) - 16/23) : six.Valid m J := by
  refine ⟨by simpa [minM] using lo, by simpa [cap] using capped, ?_⟩
  have hh : L * √(8/9) ≤ √(((m-1)/m)*(2*1-(m-1)/m)) := by
    apply Real.le_sqrt_of_sq_le
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8/9)]
  have bound (b : Bool) :
      L * (six.unitGain 3 b + 16/23) ≤ six.unitGain m b + 16/23 := by
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ exp (-(six.s.weightLog b) / 2) * √(31/8) by positivity)
    simp only [unitGain, score, Fiber.q]
    rw [show ((3:ℝ)-1)/3*(2*1-(3-1)/3)=8/9 by norm_num]
    linear_combination (16/23) * hh'
  have h := mul_le_mul_of_nonneg_left valid_six.tame pos
  linarith only [h, cost, bound true, bound six.same]

private lemma valid_five : six.Valid 5 0.442 := by
  apply amplify (L := 1039/1000) <;> norm_num

private lemma smaller_gap {u w : ℕ} (hwu : w^2 ≤ u) (hbig : 2^40 ≤ u) :
    (100:ℝ)^3 * w ≤ u := by
  have h : 100^3 * w ≤ u := by
    by_cases hw : w ≤ 100^3
    · omega
    · exact (Nat.mul_le_mul_right w (le_of_not_ge hw)).trans (by rwa [← sq])
  exact_mod_cast h

private lemma arch_five {u w : ℕ} (hw : 0 < w) (hwu : w^2 ≤ u) (hbig : 2^40 ≤ u) :
    max 9 (Real.log ((u : ℝ) ^ (2 / 6 : ℝ) + (w : ℝ) ^ (2 / 6 : ℝ))) ≤
      2/6 * log u + 0.01 := by
  have hu : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := log_nat_two hbig
  norm_num at hl
  have hh := Real.rpow_le_rpow (by positivity) (smaller_gap hwu hbig)
    (show (0:ℝ) ≤ 2/6 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      show ((3:ℕ):ℝ)*(2/6) = 1 by norm_num, Real.rpow_one] at hh
  have hsum : (u:ℝ) ^ (2/6:ℝ) + (w:ℝ) ^ (2/6:ℝ) ≤ (u:ℝ) ^ (2/6:ℝ) * 1.01 :=
    by linarith only [hh]
  refine max_le (by linarith only [hl,log_two_gt_d9]) ?_
  have he := log_le_log (by positivity) hsum
  rw [log_mul (by positivity) (by norm_num), log_rpow hu] at he
  linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.01)]

private lemma sharper {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huv : v + w = u) (hwu : w^2 ≤ u)
    (he : 0.442 * log v - (0 * log u + 5/6 * log w) ≤
      max 9 (log ((u:ℝ) ^ (2/6:ℝ) + (w:ℝ) ^ (2/6:ℝ))) + 3.002) :
    1 * log u ≤ 41 * log 2 + 8 * log w := by
  by_cases hbig : 2^40 ≤ u
  · have hle : (u:ℝ) = v + (w:ℝ) := by exact_mod_cast huv.symm
    have hh : (u:ℝ) ≤ v * (1.001:ℝ) := by linarith only [hle, smaller_gap hwu hbig]
    have hl := log_le_log (by positivity) hh
    rw [log_mul (by positivity) (by norm_num)] at hl
    linarith only [he, hl, arch_five hw hwu hbig,
      log_two_gt_d9, log_natCast_nonneg w,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.001)]
  · have hl := log_nat_upper (k := 40) hu (by omega)
    norm_num at hl
    linarith only [hl, log_two_gt_d9, log_natCast_nonneg w]

lemma higher (hx : 1 < x) (hy : 1 < y) (hn : 6 ≤ n) (h8 : n = 8 → Odd x) (hm : 5 ≤ m)
    (he : x^n - n = y^m) : n < 100 ∧ x^n ≤ 2^41 * n^8 := by
  have h := reduce hx hy (by omega) he
  have hf := height_general (c := 0) valid_five hx hy (by omega) (by exact_mod_cast hm) he le_rfl (by
    intro p hp hd
    have hh : 6 ≤ (x^n / Nat.gcd (x^n) n).factorization p := by
      by_cases hn9 : 9 ≤ n
      · have hv := h.uord p hp hd
        have := val_seven hp hn9
        omega
      · have hc : Nat.Coprime (x^n) n := by
          by_cases hn8 : n = 8
          · subst n
            have hcx := (Nat.prime_two.coprime_iff_not_dvd.mpr (h8 rfl).not_two_dvd_nat).symm
            exact (hcx.pow_left 8).pow_right 3
          have hs : Squarefree n := by
            rcases (show n = 6 ∨ n = 7 by omega) with rfl|rfl <;> decide +kernel
          exact (sqfree_gap hx (by omega) (by omega) hs he).1
        rw [hc.gcd_eq_one,Nat.div_one] at hd ⊢
        exact hn.trans (fac_full hx hp hd)
    have hh' : (6:ℝ) ≤ ((x^n / Nat.gcd (x^n) n).factorization p : ℝ) := by exact_mod_cast hh
    linarith only [hh'])
  have hl := unscale_log h (by norm_num : (1:ℝ) ≤ 8) (sharper h.up h.vp h.wp h.eqn h.small hf)
  constructor
  · have hl' := log_nat_two (Nat.pow_le_pow_left hx n)
    have hn' := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)
    have hnlt : (n:ℝ) < 100 := by
      linarith only [hl,hl',hn',log_growth (by omega : 0 < n),log_two_lt_d9]
    exact_mod_cast hnlt
  · have ht := log_nat_cert (r := 1) (a := 41) (b := 8)
      (pow_pos (by omega : 0 < x) n) (by omega : 0 < n) (by push_cast; simpa using hl)
    rwa [pow_one] at ht

end PowerMinus.Six
