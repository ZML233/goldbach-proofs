import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Grid
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Series
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Detect
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Mult

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

private def gate (v t : ℝ) : ℝ := if v ≤ t then 1 else 0

private lemma gate_mono (v : ℝ) : Monotone (gate v) := by
  intro a b hab
  by_cases ha : v ≤ a
  · simp [gate, ha, ha.trans hab]
  · simp only [gate, ite_eq_right ha]
    split <;> norm_num

private def bucketGate (K m n i : ℕ) : ℝ :=
  (∑ p ∈ bucket K m i, gate (y K n) (1-y K p) * (1/(p:ℝ))) / mass K m i

private lemma bucketGate_bounds {K m n i : ℕ} (hp : 0 < mass K m i) :
    gate (y K n) (knot m i) ≤ bucketGate K m n i ∧
    bucketGate K m n i ≤ gate (y K n) (knot m (i+1)) := by
  unfold bucketGate
  rw [le_div_iff₀ hp, div_le_iff₀ hp, mass, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun p hmem => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact gate_mono _ (mem_filter.mp hmem).2.1
  · refine sum_le_sum fun p hmem => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact gate_mono _ (mem_filter.mp hmem).2.2.le

private lemma bucketGate_cast (K m n i : ℕ) :
    (bucketGate K m n i : ℂ) =
    (∑ p ∈ bucket K m i, if y K n ≤ 1-y K p then 1/(p:ℂ) else 0) /
      (mass K m i:ℂ) := by
  rw [bucketGate, Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases ht : y K n ≤ 1-y K p <;> simp [gate, ht]

private lemma exp_decay_norm {s : ℂ} (hs : 2 ≤ s.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-s * (t:ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht

private lemma exp_decay_lip {s : ℂ} (hs : 2 ≤ s.re) {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) :
    ‖Complex.exp (-s*(t:ℂ)) - Complex.exp (-s*(a:ℂ))‖ ≤ ‖s‖ * (t-a) := by
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => Complex.exp (-s*(u:ℂ)))
      (Complex.exp (-s*(x:ℂ)) * (-s)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (-s) (x := x)).cexp
  have hb (x : ℝ) (hx : x ∈ Set.Ici (0:ℝ)) :
      ‖Complex.exp (-s*(x:ℂ)) * (-s)‖ ≤ ‖s‖ := by
    rw [norm_mul, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_decay_norm hs hx)
  have hl := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hb (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans ht))
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hl

private def gatedExp (v : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  if v ≤ t then Complex.exp (-s*(t:ℂ)) else 0

private lemma gatedExp_int (v : ℝ) (s : ℂ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (gatedExp v s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hi : IntegrableOn (fun t : ℝ => Complex.exp (-s*(t:ℂ))) (Set.Icc a b) :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-s*(t:ℂ)))).integrableOn_Icc
  exact hi.indicator (measurableSet_Ici (a := v))

private lemma gatedExp_point {v a b t r : ℝ} {s : ℂ} (hs : 2 ≤ s.re)
    (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hr : gate v a ≤ r ∧ r ≤ gate v b) :
    ‖gatedExp v s t - Complex.exp (-s*(a:ℂ)) * (r:ℂ)‖ ≤
      ‖s‖ * (b-a) + (gate v b - gate v a) := by
  have hg : |gate v t - r| ≤ gate v b - gate v a := by
    have h1 := gate_mono v hat
    have h2 := gate_mono v htb
    exact abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (-s*(a:ℂ)) * (gate v t:ℂ)) _).trans ?_
  apply add_le_add
  · by_cases hv : v ≤ t
    · simp only [gatedExp, gate, ite_eq_left hv, Complex.ofReal_one, mul_one]
      exact (exp_decay_lip hs ha hat).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    · simp only [gatedExp, gate, ite_eq_right hv, Complex.ofReal_zero, mul_zero, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hat.trans htb))
  · rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_decay_norm hs ha)).trans hg

private lemma knot_len (m i : ℕ) :
    knot m (i+1) - knot m i = 1 / (4*(m:ℝ)) := by
  simp only [knot, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left]

private lemma knot_step_le (m i : ℕ) : knot m i ≤ knot m (i+1) := by
  rw [← sub_nonneg, knot_len]
  positivity

private lemma gatedExp_cell {K m n i : ℕ} {s : ℂ} (hs : 2 ≤ s.re)
    (hp : 0 < mass K m i) :
    ‖(∫ t in knot m i..knot m (i+1), gatedExp (y K n) s t) -
      Complex.exp (-s*(knot m i:ℂ)) * (bucketGate K m n i:ℂ) / (4*(m:ℂ))‖ ≤
      (‖s‖ * (1/(4*(m:ℝ))) +
        (gate (y K n) (knot m (i+1)) - gate (y K n) (knot m i))) * (1/(4*(m:ℝ))) := by
  let z := Complex.exp (-s*(knot m i:ℂ)) * (bucketGate K m n i:ℂ)
  have hc : z / (4*(m:ℂ)) = ∫ _t in knot m i..knot m (i+1), z := by
    rw [intervalIntegral.integral_const, knot_len, Complex.real_smul]
    push_cast
    ring
  have hab := knot_step_le m i
  rw [hc, ← intervalIntegral.integral_sub (gatedExp_int _ _ hab) intervalIntegrable_const,
    ← knot_len m i]
  nth_rw 2 [← abs_of_nonneg (sub_nonneg.mpr hab)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [Set.uIoc_of_le hab] at ht
  exact gatedExp_point hs (by unfold knot; positivity) ht.1.le ht.2 (bucketGate_bounds hp)

private lemma testCoeff_cells {K m n : ℕ} (hk : 2 ≤ K) (hm : 0 < (m:ℝ))
    (hn : 1 ≤ n) {s : ℂ} (hs : 2 ≤ s.re) :
    testCoeff K n s =
      ∑ i ∈ range m, ∫ t in knot m i..knot m (i+1), gatedExp (y K n) s t := by
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  have hlast : knot m m = 1/4 := by
    unfold knot
    field_simp
  have hfirst : knot m 0 = 0 := by simp [knot]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := knot m)
    (fun i _ => gatedExp_int _ _ (knot_step_le m i)), hfirst, hlast,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/4),
    ← integral_Icc_eq_integral_Ioc, testCoeff, ← eval_indicator hs (y_nonneg hk hn)]
  exact mul_div_cancel_left₀ _ hs0

private lemma sampleCoeff_cells (K m n : ℕ) (s : ℂ) :
    sampleCoeff K m n s =
      ∑ i ∈ range m, Complex.exp (-s*(knot m i:ℂ)) *
        (bucketGate K m n i:ℂ) / (4*(m:ℂ)) := by
  simp only [sampleCoeff, bucketGate_cast, Finset.sum_div]

/-- The oscillation of the step function telescopes over all cells. -/
private lemma gatedExp_sum {m : ℕ} (hm : 0 < (m:ℝ)) (v : ℝ) (s : ℂ) :
    (∑ i ∈ range m, (‖s‖ * (1/(4*(m:ℝ))) +
        (gate v (knot m (i+1)) - gate v (knot m i))) * (1/(4*(m:ℝ)))) ≤
        (‖s‖/4 + 1) / (4*(m:ℝ)) := by
  rw [← Finset.sum_mul, sum_add_distrib, sum_range_sub (fun i => gate v (knot m i)),
    sum_const, card_range, nsmul_eq_mul]
  have hmul : (m:ℝ) * (‖s‖ * (1/(4*(m:ℝ)))) = ‖s‖ / 4 := by
    field_simp
  have hd : gate v (knot m m) - gate v (knot m 0) ≤ 1 := by
    unfold gate
    split <;> split <;> norm_num
  rw [hmul, ← mul_one_div (‖s‖ / 4 + 1)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem testCoeff_sub_sampleCoeff {K m n : ℕ} (hk : 2 ≤ K) (hm : Fine K m)
    (hn : n ∈ Finset.Icc 1 K) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖testCoeff K n s - sampleCoeff K m n s‖ ≤ 1000 * (1 + ‖s‖) / h K := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm.1)
  have hh : 0 < h K := hm0.trans_le hm.2.2.1
  have hp (i : ℕ) (hi : i ∈ range m) : 0 < mass K m i :=
    lt_of_lt_of_le (by positivity) (hm.2.2.2 i hi)
  rw [testCoeff_cells hk hm0 (mem_Icc.mp hn).1 hs, sampleCoeff_cells, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun i hi => gatedExp_cell (n := n) hs (hp i hi))).trans ?_
  refine (gatedExp_sum hm0 (y K n) s).trans ?_
  rw [div_le_div_iff₀ (by positivity) hh]
  have hk' : h K ≤ 100 * (m:ℝ) := by linarith [hm.2.1]
  refine (mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ ‖s‖/4 + 1)).trans ?_
  nlinarith [mul_nonneg (norm_nonneg s) hm0.le]

end SM4
end
end

section
noncomputable section
open V17 Finset MeasureTheory Filter
open scoped Classical
namespace SM4

lemma sample_eq_sum_coeff (K m : ℕ) (x : X K) (s : ℂ) :
    sample K m x s = ∑ n ∈ Icc 1 K, SM4.a K x n * sampleCoeff K m n s := by
  simp only [sample, meanPre, SM4.pre, sum_filter, sampleCoeff, sum_div, mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  split <;> ring

lemma test_eq_sum_coeff {K : ℕ} (hk : 2 ≤ K) (x : X K) {s : ℂ} (hs : 2 ≤ s.re) :
    test K x s = ∑ n ∈ Icc 1 K, SM4.a K x n * testCoeff K n s := by
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  apply mul_left_cancel₀ hs0
  rw [eval_test hk x hs, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [testCoeff, mul_left_comm, mul_div_cancel₀ _ hs0]

lemma test_sub_sample_eq {K : ℕ} (hk : 2 ≤ K) (m : ℕ) (x : X K) {s : ℂ}
    (hs : 2 ≤ s.re) :
    test K x s - sample K m x s =
      ∑ n ∈ Icc 1 K, SM4.a K x n * (testCoeff K n s - sampleCoeff K m n s) := by
  rw [test_eq_sum_coeff hk x hs, sample_eq_sum_coeff, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

lemma test_sub_sample_parseval {K : ℕ} (hk : 2 ≤ K) (m : ℕ) {s : ℂ} (hs : 2 ≤ s.re) :
    Integrable (fun x => ‖test K x s - sample K m x s‖ ^ 2) (μ K) ∧
    (∫ x, ‖test K x s - sample K m x s‖ ^ 2 ∂μ K) =
      ∑ n ∈ Icc 1 K, ‖testCoeff K n s - sampleCoeff K m n s‖ ^ 2 / (n : ℝ) := by
  let c := fun n => (testCoeff K n s - sampleCoeff K m n s) / (Real.sqrt n : ℂ)
  have he (x : X K) : test K x s - sample K m x s =
      ∑ n ∈ Icc 1 K, c n * mult K x n := by
    rw [test_sub_sample_eq hk m x hs]
    refine sum_congr rfl fun n _ => ?_
    unfold SM4.a c
    ring
  simp_rw [he]
  refine ⟨integrable_mult_sum_norm_sq K _ c, ?_⟩
  rw [mult_parseval_of_subset K _ c (Finset.Subset.refl _)]
  refine sum_congr rfl fun n _ => ?_
  unfold c
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma test_sub_sample_moment {K m : ℕ} (hk : 2 ≤ K) (hf : Fine K m) {s : ℂ}
    (hs : 2 ≤ s.re)
    (hc : ∀ n ∈ Icc 1 K,
      ‖testCoeff K n s - sampleCoeff K m n s‖ ≤ 1000 * (1 + ‖s‖) / h K) :
    Integrable (fun x => ‖test K x s - sample K m x s‖ ^ 2) (μ K) ∧
    (∫ x, ‖test K x s - sample K m x s‖ ^ 2 ∂μ K) ≤
      10 ^ 7 * (1 + ‖s‖) ^ 2 / h K := by
  obtain ⟨hi, he⟩ := test_sub_sample_parseval hk m hs
  refine ⟨hi, he.trans_le ?_⟩
  have hh : 1 ≤ h K := (show 1 ≤ (m : ℝ) by exact_mod_cast hf.1).trans hf.2.2.1
  have hp : 0 < h K := lt_of_lt_of_le zero_lt_one hh
  have hsum : (∑ n ∈ Icc 1 K, (1 : ℝ) / n) ≤ 1 + h K := by
    simpa only [h, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div] using harmonic_le_one_add_log K
  calc
    _ ≤ (1000 * (1 + ‖s‖) / h K) ^ 2 * ∑ n ∈ Icc 1 K, (1 : ℝ) / n := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc n hn) 2)
        (Nat.cast_nonneg _)
    _ ≤ (1000 * (1 + ‖s‖) / h K) ^ 2 * (10 * h K) :=
      mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) (sq_nonneg _)
    _ = _ := by
      field_simp
      ring

end SM4
end
end
