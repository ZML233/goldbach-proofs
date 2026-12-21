import Conjectures.Erdos.Oai14Beal.CyclicPart01

/-
SPDX-License-Identifier: Apache-2.0
Arithmetic of the exact-order-three product in Section 7 of
OpenAI, Beal's conjecture and primes of order three (14 December 2026).
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

def selected (n : ℕ) :=
  n.primeFactors.filter (fun p => 5 ≤ p ∧ n.factorization p = 3)

def base (n : ℕ) := ∏ p ∈ selected n, p

def mass (n : ℕ) := 3 * log (base n)

def cost (n : ℕ) (p : Nat.Primes) : ℝ :=
  if 5 ≤ p.val ∧ n.factorization p.val = 3 then 3 else 0

theorem selected_prime {p n : ℕ} (hp : p ∈ selected n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem base_pos (n : ℕ) : 0 < base n :=
  Finset.prod_pos fun _ hp => (selected_prime hp).pos

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n :=
  mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast base_pos n))

theorem base_factorization (n p : ℕ) :
    (base n).factorization p = if p ∈ selected n then 1 else 0 := by
  unfold base
  rw [Nat.factorization_prod_apply (fun _ h => (selected_prime h).ne_zero)]
  calc
    _ = ∑ q ∈ selected n, if q = p then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(selected_prime hq).factorization, Finsupp.single_apply]
    _ = _ := by simp

theorem prime_mass (n : ℕ) : HasPrimeSum (cost n) (mass n) := by
  refine ((HasPrimeSum.factorization (base n)).const_mul 3).congr ?_
  intro p
  simp only [base_factorization, selected, Finset.mem_filter, cost]
  by_cases h : 5 ≤ p.val ∧ n.factorization p.val = 3
  · have hm : p.val ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, h.2]
      decide
    simp [h, hm]
  · simp [h]

theorem base_large (n : ℕ) : base n = 1 ∨ 5 ≤ base n := by
  rcases (selected n).eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [base,h]
  right
  exact (Finset.mem_filter.mp hp).2.1.trans
    (Nat.le_of_dvd (base_pos n) (Finset.dvd_prod_of_mem (fun q => q) hp))

theorem mass_gap (n : ℕ) : mass n = 0 ∨ 4.828 < mass n := by
  rcases base_large n with h|h
  · left
    simp [mass,h]
  right
  have hl := log_le_log (by norm_num : (0:ℝ) < 5) (show (5:ℝ) ≤ base n by exact_mod_cast h)
  unfold mass
  linarith only [hl, log_five_gt_d9]

theorem base_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    base (a*b) = base a * base b := by
  have hd := hc.disjoint_primeFactors
  have hh : selected (a*b) = selected a ∪ selected b := by
    ext p
    simp only [selected, Finset.mem_union, Finset.mem_filter, Nat.primeFactors_mul ha.ne' hb.ne',
      Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    by_cases hpa : p ∈ a.primeFactors
    · have hpb := Finset.disjoint_left.mp hd hpa
      have hz : b.factorization p = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hpb
      simp [hpa, hpb, hz]
    have hz : a.factorization p = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hpa
    simp [hpa,hz]
  have hdis : Disjoint (selected a) (selected b) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold base
  rw [hh, Finset.prod_union hdis]

theorem mass_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    mass (a*b) = mass a + mass b := by
  have pa := base_pos a
  have pb := base_pos b
  rw [mass, base_mul ha hb hc, Nat.cast_mul, log_mul (by positivity) (by positivity), mul_add]
  rfl

theorem mass_triple {a b c : ℕ} (h : PrimitiveSum a b c) :
    mass (a*b*c) = mass a + mass b + mass c := by
  rw [mass_mul (mul_pos h.a_pos h.b_pos) h.c_pos (h.ac.mul_left h.bc),
    mass_mul h.a_pos h.b_pos h.ab]

theorem full_three {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p^3 ∣ n) : Full 3 n :=
  fun p hp hd => (hp.pow_dvd_iff_le_factorization hn.ne').mp (h p hp hd)

theorem primitive {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a+b=c) (hc : a.Coprime b) : PrimitiveSum a b c := by
  subst c
  exact ⟨ha,hb,by omega,hc,Nat.coprime_add_self_right.mpr hc.symm,
    Nat.coprime_self_add_right.mpr hc,Or.inr (Or.inr rfl)⟩

theorem clear_powers {c n k l t : ℕ} (hc : 0 < c)
    (h : k * log c < k * (t * log 2) + l * log (base n)) :
    c^k < (2^t : ℕ)^k * (base n)^l := by
  have hp := base_pos n
  have hh : (c : ℝ)^k < ((2:ℝ)^t)^k * (base n : ℝ)^l := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow]
    exact h
  exact_mod_cast hh

theorem clear_triple {c n : ℕ} (hc : 0 < c)
    (h : 4362877 * (log c - 42 * log 2) < 5850000 * mass n) :
    c^4362877 < (2^42 : ℕ)^4362877 * (base n)^17550000 := by
  apply clear_powers hc
  push_cast
  unfold mass at h
  linarith only [h]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Kernel-checked logarithm enclosures using the rational interval package.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal.Numerics

theorem enclose (n d : ℕ) (l u : ℤ) (hd : 0 < d)
    (h : (I.exact ⟨n,d⟩).logOK 38 1000000000000000000000000
      ⟨⟨l,1000000000⟩,⟨u,1000000000⟩⟩ = true) :
    (l:ℝ)/1000000000 ≤ log ((n:ℝ)/d) ∧ log ((n:ℝ)/d) ≤ (u:ℝ)/1000000000 := by
  have hx : P ((n:ℝ)/d) (I.exact ⟨n,d⟩) := by
    simp [P, I.exact, Q.val_mk _ _ hd]
  have ht := hx.log _ _ _ h
  norm_num [P, Q.val_mk _ _ (by decide : (0:ℕ) < 1000000000)] at ht
  exact ht

theorem log4 : log 4 = 2*log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]

theorem log12 : log 12 = 2*log 2 + log 3 := by
  rw [show (12:ℝ) = 4*3 by norm_num, log_mul (by norm_num) (by norm_num), log4]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Local tests on the two frequency profiles, Sections 4 and 5 of
OpenAI, Beal's conjecture and primes of order three (14 December 2026).
-/

noncomputable section
namespace OrderTriple
open Real MeasureTheory Set
open OAI.NumberTheory.Beal.Cyclic

/-- Logarithmic coordinates on a band. The argument of the minimum
is the valuation after division by the frequency. -/
def cut (a b w c : ℝ) := ∫ t in log a..log b, min w (c * exp (-t))

theorem cut_add {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (w c u d : ℝ) :
    cut a b w c + cut a b u d ≤ cut a b (w+u) (c+d) := by
  have hi (x y : ℝ) :
      IntervalIntegrable (fun t => min x (y * exp (-t))) volume (log a) (log b) :=
    Continuous.intervalIntegrable (by fun_prop) ..
  rw [cut, cut, cut, ← intervalIntegral.integral_add (hi ..) (hi ..)]
  refine intervalIntegral.integral_mono_on (log_le_log ha hab) ((hi ..).add (hi ..)) (hi ..) ?_
  intro t _
  rw [add_mul]
  exact le_min (add_le_add (min_le_left ..) (min_le_left ..))
    (add_le_add (min_le_right ..) (min_le_right ..))

theorem cut_smul (a b w c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    cut a b (x*w) (x*c) = x * cut a b w c := by
  simp only [cut, mul_assoc, ← mul_min_of_nonneg _ _ hx, intervalIntegral.integral_const_mul]

theorem cut_eval {a b w c z : ℝ} (ha : 0 < a) (haz : a ≤ z) (hzb : z ≤ b)
    (hw : 0 ≤ w) (hl : w*z ≤ c ∨ z = a) (hr : c ≤ w*z ∨ z = b) :
    cut a b w c = (log z - log a)*w + c * (z⁻¹ - b⁻¹) := by
  have hz := ha.trans_le haz
  have hb := hz.trans_le hzb
  have h₁ := log_le_log ha haz
  have h₂ := log_le_log hz hzb
  have hc : Continuous fun t => min w (c * exp (-t)) := by fun_prop
  have hleft : (∫ t in log a..log z, min w (c * exp (-t))) = ∫ _t in log a..log z, w := by
    rcases hl with h|rfl
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le h₁] at ht
      change min w (c * exp (-t)) = w
      rw [exp_neg, ← div_eq_mul_inv, min_eq_left]
      rw [le_div_iff₀ (exp_pos _)]
      exact (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr ht.2).trans_eq (exp_log hz)) hw).trans h
    · simp
  have hright : (∫ t in log z..log b, min w (c * exp (-t))) =
      ∫ t in log z..log b, c * exp (-t) := by
    rcases hr with h|rfl
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le h₂] at ht
      apply min_eq_right
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      exact h.trans (mul_le_mul_of_nonneg_left
        ((exp_log hz).symm.trans_le (exp_le_exp.mpr ht.1)) hw)
    · simp
  rw [cut, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (log a) (log z)) (hc.intervalIntegrable (log z) (log b)),
    hleft, hright, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg,
    integral_exp, exp_neg, exp_neg, exp_log hz, exp_log hb]

abbrev fee := Shape.weightLog .hex

def two (w c d t : ℝ) :=
  min w (min (2*c*exp (-t) - w) (d*exp (-t)))

def one (w c t : ℝ) := min (w/2) (c * exp (-t) - w/2)

def gainD (s w c d : ℝ) :=
  ((∫ t in log 1..log 2, two w c d t) +
    (∫ t in log 2..log 5, one w c t) - s*w)/(13/10)

def gainX (s w c d : ℝ) :=
  ((∫ t in log 1..log 4, two w c d t) - s*w)/(3/2)

lemma one_int (w c : ℝ) :
    (∫ t in log 2..log 5, one w c t) = cut 2 5 w c - (log 5 - log 2)*(w/2) := by
  have hi : Continuous (fun t => min w (c * exp (-t))) := by fun_prop
  rw [cut, show (log 5 - log 2)*(w/2) = ∫ _t in log 2..log 5, w/2 by
      rw [intervalIntegral.integral_const, smul_eq_mul],
    ← intervalIntegral.integral_sub (hi.intervalIntegrable ..) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [one]
  grind

lemma gainD_cuts {s w c d : ℝ} (hw : 0 ≤ w) (hwc : 2*w ≤ c) :
    gainD s w c d = (cut 1 2 w d + cut 2 5 w c - (log 5 - log 2)*(w/2) - s*w)/(13/10) := by
  have h : (∫ t in log 1..log 2, two w c d t) = cut 1 2 w d := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (log_le_log (by norm_num) (by norm_num : (1:ℝ) ≤ 2))] at ht
    have h₁ : exp t ≤ 2 := (exp_le_exp.mpr ht.2).trans_eq (exp_log (by norm_num))
    have h₂ : w ≤ 2*c*exp (-t)-w := by
      rw [le_sub_iff_add_le, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
      nlinarith
    rw [two, ← min_assoc, min_eq_left h₂]
  rw [gainD, h, one_int, ← add_sub_assoc]

lemma gainX_cuts {s w c d : ℝ} (hd : d ≤ c) :
    gainX s w c d =
    (cut 1 4 w d + cut 1 4 w (2*c-d) - log 4 * w - s*w)/(3/2) := by
  have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (log 1) (log 4) :=
    Continuous.intervalIntegrable (by fun_prop) ..
  rw [gainX, cut, cut, ← intervalIntegral.integral_add (hi _) (hi _),
    show log 4 * w = ∫ _t in log 1..log 4, w by simp,
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  congr 2
  apply intervalIntegral.integral_congr
  intro t _
  simp only [two, sub_mul]
  have h := mul_le_mul_of_nonneg_right hd (exp_pos (-t)).le
  grind

lemma gainD_inc {s w c d u x : ℝ} (hw : 0 ≤ w) (hc : 2*w ≤ c)
    (hu : 0 ≤ u) (hu' : 2*u ≤ 1) (hx : 0 ≤ x) :
    gainD s w c d + x*gainD s u 1 1 ≤ gainD s (w+x*u) (c+x) (d+x) := by
  rw [gainD_cuts hw hc, gainD_cuts hu hu',
    gainD_cuts (show 0 ≤ w+x*u by positivity) (by nlinarith)]
  have h₁ := cut_add (a := 1) (b := 2) (by norm_num) (by norm_num) w d (x*u) (x*1)
  have h₂ := cut_add (a := 2) (b := 5) (by norm_num) (by norm_num) w c (x*u) (x*1)
  rw [cut_smul _ _ _ _ hx, mul_one] at h₁ h₂
  linarith only [h₁,h₂]

lemma gainX_inc {s w c d u x : ℝ} (hd : d ≤ c) (hx : 0 ≤ x) :
    gainX s w c d + x*gainX s u 1 1 ≤ gainX s (w+x*u) (c+x) (d+x) := by
  rw [gainX_cuts hd, gainX_cuts le_rfl, gainX_cuts (add_le_add_left hd _),
    show 2*(c+x)-(d+x) = 2*c-d+x by ring, show (2:ℝ)*1-1=1 by norm_num]
  have h (k : ℝ) := cut_add (a := 1) (b := 4) (by norm_num) (by norm_num) w k (x*u) (x*1)
  have he (k : ℝ) := h k
  have hh₁ := he d
  have hh₂ := he (2*c-d)
  rw [cut_smul _ _ _ _ hx, mul_one] at hh₁ hh₂
  linarith only [hh₁,hh₂]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Rational weights from Section 5, Table of local gains.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal.Cyclic

lemma fee_short : fee true < 0.071921 := by
  change log (4/3) / 4 < _
  rw [log_div (by norm_num) (by norm_num), log4]
  linarith only [log_two_lt_d9,log_three_gt_d9]

lemma fee_long : fee false < 0.621227 := by
  change log 12 / 4 < _
  rw [log12]
  linarith only [log_two_lt_d9,log_three_lt_d9]

private lemma log50Over47 : 61875403/1000000000 ≤ log ((50:ℝ)/47) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 47 61875403 61875404 (by decide) (by decide +kernel)).1

private lemma log150Over47 : 1160487692/1000000000 ≤ log ((150:ℝ)/47) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 150 47 1160487692 1160487693 (by decide) (by decide +kernel)).1

private lemma log25Over18 : 328504066/1000000000 ≤ log ((25:ℝ)/18) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 18 328504066 328504068 (by decide) (by decide +kernel)).1

private lemma log25Over6 : 1427116355/1000000000 ≤ log ((25:ℝ)/6) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 6 1427116355 1427116356 (by decide) (by decide +kernel)).1

private lemma log100Over77 : 261364764/1000000000 ≤ log ((100:ℝ)/77) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 100 77 261364764 261364765 (by decide) (by decide +kernel)).1

private lemma log200Over77 : 954511944/1000000000 ≤ log ((200:ℝ)/77) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 200 77 954511944 954511945 (by decide) (by decide +kernel)).1

private lemma log50Over29 : 544727175/1000000000 ≤ log ((50:ℝ)/29) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 29 544727175 544727176 (by decide) (by decide +kernel)).1

private lemma log100Over29 : 1237874355/1000000000 ≤ log ((100:ℝ)/29) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 100 29 1237874355 1237874357 (by decide) (by decide +kernel)).1

lemma log50Over17 : 1078809661/1000000000 ≤ log ((50:ℝ)/17) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 17 1078809661 1078809662 (by decide) (by decide +kernel)).1

theorem rowD3short :
    0.299692 < gainD (fee true) 0.47 1.5 0.5 := by
  rw [gainD_cuts, cut_eval (z := 50/47), cut_eval (z := 150/47)] <;> norm_num
  linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log_five_lt_d9, log50Over47, log150Over47]

theorem rowD3long :
    0.126089 < gainD (fee false) 0.36 1.5 0.5 := by
  rw [gainD_cuts, cut_eval (z := 25/18), cut_eval (z := 25/6)] <;> norm_num
  linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log_five_lt_d9, log25Over18, log25Over6]

theorem rowD4short :
    0.487962 < gainD (fee true) 0.77 2 1 := by
  rw [gainD_cuts, cut_eval (z := 100/77), cut_eval (z := 200/77)] <;> norm_num
  linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log_five_lt_d9, log100Over77, log200Over77]

theorem rowD4long :
    0.204498 < gainD (fee false) 0.58 2 1 := by
  rw [gainD_cuts, cut_eval (z := 50/29), cut_eval (z := 100/29)] <;> norm_num
  linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log_five_lt_d9, log50Over29, log100Over29]

theorem rowD1short :
    0.293492 < gainD (fee true) 0.50 1 1 := by
  rw [gainD_cuts, cut_eval (z := 2), cut_eval (z := 2)] <;> norm_num
  linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log_five_lt_d9]

theorem rowD1long :
    0.107545 < gainD (fee false) 0.34 1 1 := by
  rw [gainD_cuts, cut_eval (z := 2), cut_eval (z := 50/17)] <;> norm_num
  linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log_five_lt_d9, log50Over17]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Rational weights from Section 5, Table of local gains.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal.Cyclic

private lemma log25Over17 : 385662480/1000000000 ≤ log ((25:ℝ)/17) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 17 385662480 385662481 (by decide) (by decide +kernel)).1

private lemma log25Over13 : 653926467/1000000000 ≤ log ((25:ℝ)/13) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 13 653926467 653926468 (by decide) (by decide +kernel)).1

private lemma log50Over13 : 1347073647/1000000000 ≤ log ((50:ℝ)/13) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 13 1347073647 1347073649 (by decide) (by decide +kernel)).1

private lemma log300Over187 : 472673857/1000000000 ≤ log ((300:ℝ)/187) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 300 187 472673857 472673858 (by decide) (by decide +kernel)).1

private lemma log500Over187 : 983499481/1000000000 ≤ log ((500:ℝ)/187) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 500 187 983499481 983499482 (by decide) (by decide +kernel)).1

private lemma log150Over71 : 747955416/1000000000 ≤ log ((150:ℝ)/71) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 150 71 747955416 747955418 (by decide) (by decide +kernel)).1

private lemma log250Over71 : 1258781040/1000000000 ≤ log ((250:ℝ)/71) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 250 71 1258781040 1258781041 (by decide) (by decide +kernel)).1

private lemma log25Over12 : 733969175/1000000000 ≤ log ((25:ℝ)/12) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 12 733969175 733969176 (by decide) (by decide +kernel)).1

private lemma log100Over37 : 994252273/1000000000 ≤ log ((100:ℝ)/37) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 100 37 994252273 994252274 (by decide) (by decide +kernel)).1

theorem rowX3short :
    0.819006 < gainX (fee true) 1.36 3 2 := by
  rw [gainX_cuts, cut_eval (z := 25/17), cut_eval (z := 50/17)] <;> norm_num
  linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, log25Over17, log50Over17]

theorem rowX3long :
    0.382145 < gainX (fee false) 1.04 3 2 := by
  rw [gainX_cuts, cut_eval (z := 25/13), cut_eval (z := 50/13)] <;> norm_num
  linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, log25Over13, log50Over13]

theorem rowX4short :
    1.157454 < gainX (fee true) 1.87 4 3 := by
  rw [gainX_cuts, cut_eval (z := 300/187), cut_eval (z := 500/187)] <;> norm_num
  linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, log300Over187, log500Over187]

theorem rowX4long :
    0.559256 < gainX (fee false) 1.42 4 3 := by
  rw [gainX_cuts, cut_eval (z := 150/71), cut_eval (z := 250/71)] <;> norm_num
  linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, log150Over71, log250Over71]

theorem rowX1short :
    0.309777 < gainX (fee true) 0.48 1 1 := by
  rw [gainX_cuts, cut_eval (z := 25/12), cut_eval (z := 25/12)] <;> norm_num
  linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, log25Over12]

theorem rowX1long :
    0.155309 < gainX (fee false) 0.37 1 1 := by
  rw [gainX_cuts, cut_eval (z := 100/37), cut_eval (z := 100/37)] <;> norm_num
  linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, log100Over37]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The order-three and order-four rates and all higher order increments.
-/

noncomputable section
namespace OrderTriple
open Real

def rateD (j : Bool) : ℝ := if j then 0.12199 else 0.05112
def lossD (j : Bool) : ℝ := if j then 0.02210 else 0.00910

def wD (j : Bool) (m : ℕ) : ℝ :=
  if m = 3 then (if j then 0.47 else 0.36)
  else (if j then 0.77 else 0.58) + ((m:ℝ)-4)/2*(if j then 0.50 else 0.34)

def wX (j : Bool) (m : ℕ) : ℝ :=
  if m = 3 then (if j then 1.36 else 1.04)
  else (if j then 1.87 else 1.42) + ((m:ℝ)-4)*(if j then 0.48 else 0.37)

theorem weightD_le (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    0 ≤ wD j m ∧ 2 * wD j m ≤ (m:ℝ)/2 := by
  have hh : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  cases j <;> unfold wD <;> split_ifs <;> constructor <;> norm_num <;> linarith

theorem weightX_le (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    0 ≤ wX j m ∧ 2 * wX j m ≤ (m:ℝ) := by
  have hh : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  cases j <;> unfold wX <;> split_ifs <;> constructor <;> norm_num <;> linarith

theorem order_gainD (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    (m:ℝ) * rateD j - (if m = 3 then 3 else 0) * lossD j <
      gainD (fee j) (wD j m) (m/2) (m/2-1) := by
  rcases hm.eq_or_lt with e|h
  · subst m
    cases j
    · norm_num [rateD,lossD,wD]
      linarith only [show 0.126089 < gainD (fee false) (9/25) (3/2) (1/2) by
        convert rowD3long using 2 <;> norm_num]
    · norm_num [rateD,lossD,wD]
      linarith only [show 0.299692 < gainD (fee true) (47/100) (3/2) (1/2) by
        convert rowD3short using 2 <;> norm_num]
  have hx : 0 ≤ ((m:ℝ)-4)/2 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    linarith
  simp only [wD, ite_eq_right h.ne', zero_mul, sub_zero]
  have h₁ : 2 + ((m:ℝ)-4)/2 = (m:ℝ)/2 := by ring
  have h₂ : 1 + ((m:ℝ)-4)/2 = (m:ℝ)/2 - 1 := by ring
  cases j
  · have hb := gainD_inc (s := fee false) (w := 0.58) (c := 2) (d := 1) (u := 0.34)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
    rw [h₁,h₂] at hb
    apply lt_of_lt_of_le _ hb
    change (m:ℝ) * 0.05112 < _
    linarith only [rowD4long, mul_le_mul_of_nonneg_left rowD1long.le hx,hx]
  · have hb := gainD_inc (s := fee true) (w := 0.77) (c := 2) (d := 1) (u := 0.50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
    rw [h₁,h₂] at hb
    apply lt_of_lt_of_le _ hb
    change (m:ℝ) * 0.12199 < _
    linarith only [rowD4short, mul_le_mul_of_nonneg_left rowD1short.le hx,hx]

theorem order_gainX {m : ℕ} (hm : 3 ≤ m) :
    (m:ℝ) * 0.10729 - (if m = 3 then 3 else 0) * 0.00720 <
      (gainX (fee true) (wX true m) m (m-1) + gainX (fee false) (wX false m) m (m-1))/4 := by
  rcases hm.eq_or_lt with e|h
  · subst m
    have h₁ := rowX3short
    have h₂ := rowX3long
    norm_num [wX] at *
    linarith only [h₁,h₂]
  have hx : 0 ≤ (m:ℝ)-4 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    linarith
  have h₁ := gainX_inc (s := fee true) (w := 1.87) (c := 4) (d := 3) (u := 0.48)
    (by norm_num) hx
  have h₂ := gainX_inc (s := fee false) (w := 1.42) (c := 4) (d := 3) (u := 0.37)
    (by norm_num) hx
  rw [show 4+((m:ℝ)-4) = m by ring, show 3+((m:ℝ)-4) = m-1 by ring] at h₁ h₂
  simp only [wX, ite_eq_right h.ne', Bool.false_eq_true, ↓reduceIte]
  linarith only [h₁,h₂,hx,rowX4short,rowX4long,
    mul_le_mul_of_nonneg_left rowX1short.le hx, mul_le_mul_of_nonneg_left rowX1long.le hx]

lemma zero_two {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 ≤ ℓ) :
    (∫ t in log a..log b, two 0 0 (-ℓ) t) = -ℓ * (a⁻¹-b⁻¹) := by
  have he (t : ℝ) : two 0 0 (-ℓ) t = -ℓ * exp (-t) := by
    have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (exp_pos (-t)).le
    simp only [two, mul_zero, zero_mul, sub_zero, min_eq_right h]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg,
    integral_exp, exp_neg, exp_neg, exp_log ha, exp_log hb]

theorem zeroD (s : ℝ) {ℓ : ℝ} (hl : 0 ≤ ℓ) :
    gainD s 0 0 (-ℓ) = -5*ℓ/13 := by
  rw [gainD, zero_two (by norm_num) (by norm_num) hl]
  simp [one]
  ring

theorem zeroX (s : ℝ) {ℓ : ℝ} (hl : 0 ≤ ℓ) :
    gainX s 0 0 (-ℓ) = -ℓ/2 := by
  rw [gainX, zero_two (by norm_num) (by norm_num) hl]
  ring

theorem off_gainX (s : ℝ) {m : ℕ} (hm : 3 ≤ m) :
    gainX s 0 0 (-(max 0 (1 - (m:ℝ)/4))) = -(if m = 3 then 3 else 0)/24 := by
  rw [zeroX _ (le_max_left ..)]
  rcases hm.eq_or_lt with e | h
  · subst m
    norm_num
  have hh : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  rw [max_eq_left (by linarith), ite_eq_right h.ne']
  norm_num

end OrderTriple
end
