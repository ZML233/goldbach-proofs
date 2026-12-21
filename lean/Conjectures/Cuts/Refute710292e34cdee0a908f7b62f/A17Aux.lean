import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Goal
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Base
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Anal
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Mult

section SourceTwop
noncomputable section
open Finset Filter
open scoped Classical
namespace V17

namespace QuotientMass

lemma low_exp {x γ : ℝ} {l : ℕ} (hx : 1 ≤ x) (hg : 0 < γ) (hg' : γ < 1)
    (hl : 12 / γ < (l : ℝ)) :
    Real.exp (6 * (x ^ (-γ))^2 * Real.log (1+x)) ≤ Real.exp (l : ℝ) := by
  have hx0 := zero_lt_one.trans_le hx
  have hp := Real.rpow_pos_of_pos hx0 γ
  have hb : γ * Real.log (1+x) ≤ 2 * (x ^ γ)^2 := by
    rw [← Real.log_rpow (by positivity)]
    calc
      _ ≤ (1+x) ^ γ := Real.log_le_self (by positivity)
      _ ≤ (2*x) ^ γ := Real.rpow_le_rpow (by positivity) (by linarith) hg.le
      _ = (2 : ℝ) ^ γ * x ^ γ := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 * (x ^ γ)^2 := by
        have ht : (2 : ℝ) ^ γ ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg'.le
        exact mul_le_mul ht (by nlinarith [Real.one_le_rpow hx hg.le]) hp.le (by norm_num)
  rw [Real.exp_le_exp, Real.rpow_neg hx0.le]
  refine le_trans ?_ hl.le
  field_simp
  linarith only [hb]

lemma high_power {x γ : ℝ} {l : ℕ} (hx : 1 ≤ x) (hg : 0 < γ)
    (hl : 12 / γ < (l : ℝ)) :
    ((x ^ (-γ)) ^ l)^2 * (1+x)^16 ≤ 2^16 := by
  have hx0 := zero_lt_one.trans_le hx
  have he : ((x ^ (-γ)) ^ l)^2 ≤ (x^16)⁻¹ := by
    rw [← pow_mul, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_natCast x 16,
      ← Real.rpow_neg hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith only [(div_lt_iff₀ hg).mp hl]
  calc
    _ ≤ (x^16)⁻¹ * (2*x)^16 :=
      mul_le_mul he (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
        (by positivity)
    _ = _ := by rw [mul_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

lemma exp_four {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ 3 * Real.log (1+x)) :
    Real.exp (4*y) ≤ (1+x)^12 := by
  have hx0 := zero_lt_one.trans_le hx
  rw [← Real.exp_log (show 0 < (1+x)^12 by positivity), Real.log_pow, Real.exp_le_exp]
  push_cast
  linarith

lemma high_sq {c : ℂ} {C r : ℝ} {k l : ℕ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hk : l ≤ k) (hc : ‖c‖ ≤ C * r ^ (min k l) * 2 ^ (k-l)) :
    ‖c‖^2 ≤ C^2 * (r^l)^2 * 4^k := by
  rw [min_eq_right hk] at hc
  calc
    _ ≤ (C * r^l * 2^k)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) (hc.trans ?_)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul (2:ℝ) k 2, Nat.mul_comm k 2, pow_mul (2:ℝ) 2 k]
      norm_num

lemma full_primes {K : ℕ} {D r : ℝ} {S : Finset ℕ} (hK : 0 < K) (hd : 0 ≤ D)
    (hD : D ≤ h K) (hr : r ≤ 1)
    (hS : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p ≤ K ∧ Real.log p ≤ D*r) :
    ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ Real.log p ≤ D*r := by
  intro p
  rw [hS]
  refine ⟨fun ⟨hp, _, hy⟩ => ⟨hp, hy⟩, fun ⟨hp, hy⟩ => ⟨hp, ?_, hy⟩⟩
  have he : Real.log p ≤ Real.log K := hy.trans ((mul_le_of_le_one_right hd hr).trans hD)
  exact Nat.cast_le.mp ((Real.log_le_log_iff (Nat.cast_pos.mpr hp.pos)
    (Nat.cast_pos.mpr hK)).mp he)

lemma split_sum (K : ℕ) (S U : Finset ℕ) (c : ℕ → ℂ) {C H D r : ℝ} (l : ℕ)
    (hC : 0 ≤ C) (hd : 1 ≤ D) (hr : 0 < r) (hr' : r ≤ 1)
    (hS : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ Real.log p ≤ D*r)
    (hU : ∀ n ∈ U, 0 < n)
    (hb : ∀ n, ‖c n‖ ≤ C * r ^ (min (S.filter (· ∣ n)).card l) *
      2 ^ ((S.filter (· ∣ n)).card - l))
    (hlo : ∀ n, (S.filter (· ∣ n)).card ≤ l → c n ≠ 0 →
      Real.log n ∈ Set.Ioo (H-4*D) (H-D+(l:ℝ)*D))
    (hhi : ∀ n, 0 < n → c n ≠ 0 → ∃ A ⊆ S, ∃ m ∈ Icc 1 K, n = m * ∏ p ∈ A, p) :
    ∑ n ∈ U, ‖c n‖^2 / (n:ℝ) ≤
      C^2 * ((10+(l:ℝ))/r * Real.exp (2*r^2 * ∑ p ∈ S, 1/(p:ℝ))) +
      C^2 * (r^l)^2 * ((1+h K)^4 * Real.exp (4 * ∑ p ∈ S, 1/(p:ℝ))) := by
  let V := U.filter (fun n => c n ≠ 0)
  let small := fun n : ℕ => (S.filter (· ∣ n)).card ≤ l
  have he : ∑ n ∈ V, ‖c n‖^2 / (n:ℝ) = ∑ n ∈ U, ‖c n‖^2 / (n:ℝ) := by
    refine sum_subset (filter_subset _ _) ?_
    intro n hn hv
    have hz : c n = 0 := Classical.byContradiction fun hc => hv (mem_filter.mpr ⟨hn, hc⟩)
    simp [hz]
  have hpos (n) (hn : n ∈ V) : 0 < n := hU n (mem_filter.mp hn).1
  rw [← he, ← sum_filter_add_sum_filter_not V small]
  apply add_le_add
  · have hs := lowKHarmonicWindow S (V.filter small) l (H := H) hd hr hr' hS
      (fun n hn => hpos n (mem_filter.mp hn).1) (by
        intro n hn
        obtain ⟨hv,hk⟩ := mem_filter.mp hn
        have hi := hlo n hk (mem_filter.mp hv).2
        exact ⟨hi.1.le, hi.2.le⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg C))
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hk : (S.filter (· ∣ n)).card ≤ l := (mem_filter.mp hn).2
    have hh := hb n
    rw [min_eq_left hk, Nat.sub_eq_zero_of_le hk, pow_zero, mul_one] at hh
    rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh _) (by positivity)
  · have ht := heavy_harmonic_bound K S (fun p hp => ((hS p).mp hp).1)
    have hi : V.filter (fun n => ¬ small n) ⊆
        (Icc 1 K ×ˢ S.powerset).image (fun u => u.1 * ∏ p ∈ u.2, p) := by
      intro n hn
      have hv := (mem_filter.mp hn).1
      obtain ⟨A, hA, m, hm, heq⟩ := hhi n (hpos n hv) (mem_filter.mp hv).2
      exact mem_image.mpr ⟨(m,A), mem_product.mpr ⟨hm, mem_powerset.mpr hA⟩, heq.symm⟩
    have hs := (sum_le_sum_of_subset_of_nonneg hi (f := fun n =>
      (4:ℝ) ^ (S.filter (· ∣ n)).card / n) (fun _ _ _ => by positivity)).trans ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hk : l < (S.filter (· ∣ n)).card := lt_of_not_ge (mem_filter.mp hn).2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (high_sq hC hr.le hk.le (hb n)) (by positivity)

lemma combine {x γ y C : ℝ} {l : ℕ} (hx : 1 ≤ x) (hg : 0 < γ) (hg' : γ < 1)
    (hl : 12 / γ < (l : ℝ)) (hy : y ≤ 3 * Real.log (1+x)) :
    C^2 * ((10+(l:ℝ))/x^(-γ) * Real.exp (2*(x^(-γ))^2 * y)) +
      C^2 * ((x^(-γ))^l)^2 * ((1+x)^4 * Real.exp (4*y)) ≤
      (C^2 * ((10+(l:ℝ)) * Real.exp (l : ℝ) + 2^16)) * x^γ := by
  have hx0 := zero_lt_one.trans_le hx
  have he : Real.exp (2*(x^(-γ))^2 * y) ≤ Real.exp (l : ℝ) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (low_exp hx hg hg' hl)
    exact (mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*(x^(-γ))^2 by positivity)).trans
      (le_of_eq (by ring))
  have hh : ((x^(-γ))^l)^2 * ((1+x)^4 * Real.exp (4*y)) ≤ 2^16 := by
    refine le_trans ?_ (high_power hx hg hl)
    rw [show (16:ℕ) = 4 + 12 by decide, pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_four hx hy) (by positivity)) (by positivity)
  rw [← mul_assoc (C^2) ((10+(l:ℝ))/x^(-γ)), mul_assoc (C^2) (((x^(-γ))^l)^2),
    mul_add (C^2), add_mul]
  apply add_le_add
  · refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
    rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
    exact le_of_eq (by ring)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh.trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx hg.le))) (sq_nonneg C)

end QuotientMass

/-- Uniform in the radius, dyadic scale, twist, prime cutoff and ambient finite set. -/
theorem quotient_coeff_sq_sum_on (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ), 0 < γ → γ < 1 → 12 / γ < (l : ℝ) →
      ∀ (K : ℕ) (H D : ℝ) (w : ℂ) (S U : Finset ℕ),
      3 ≤ K → 1 ≤ D → D ≤ H → H ≤ h K → ‖w‖ ≤ 7 →
      (∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p ≤ K ∧ Real.log p ≤ D * h K ^ (-γ)) →
      (∀ n ∈ U, 0 < n) →
      ∑ n ∈ U, ‖Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n))
        (dyadicWeight H D (h K) w) ((H - Real.log n) / D)‖^2 / (n:ℝ) ≤
        C * h K ^ γ := by
  obtain ⟨C, hC, hb⟩ := dyadicWeight_log_coeff_bound l
  refine ⟨C^2 * ((10+(l:ℝ)) * Real.exp (l : ℝ) + 2^16), by positivity, ?_⟩
  intro γ hg hg' hl K H D w S U hK hd hdH hH hw hS hU
  let r := h K ^ (-γ)
  have hK0 : 0 < K := by omega
  have hd0 := zero_lt_one.trans_le hd
  have hx := hd.trans (hdH.trans hH)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  have hr' : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hg.le)
  have hs := QuotientMass.full_primes hK0 hd0.le (hdH.trans hH) hr' hS
  have hp : ∀ p ∈ S, Nat.Prime p := fun p hps => ((hs p).mp hps).1
  have hy := prime_recip_sum_le K hK S hp (fun p hps => ((hS p).mp hps).2.1)
  have hstep (n : ℕ) (p : ℕ) (hp : p ∈ S.filter (· ∣ n)) : Real.log p ≤ D*r :=
    ((hs p).mp (mem_filter.mp hp).1).2
  refine le_trans ?_ (QuotientMass.combine (C := C) hx hg hg' hl hy)
  refine QuotientMass.split_sum K S U (fun n =>
    Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n))
      (dyadicWeight H D (h K) w) ((H - Real.log n) / D)) (H := H) l hC.le hd hr hr'
      hs hU ?_ ?_ ?_
  · intro n
    exact hb H D (h K) w hd hdH hH hw _ r hr.le (hstep n) _
  · intro n hk hc
    exact dyadicWeight_log_coeff_support hd0 (fun p hps =>
      (hstep n p hps).trans (mul_le_of_le_one_right hd0.le hr')) hk hc
  · intro n hn hc
    exact quotient_coeff_preimage hK0 hH hd0 hp (fun x hx =>
      dyadicWeight_zero H D (h K) w (Or.inl (hx.le.trans zero_le_one))) hn hc

/-- The precise index set on the right of quotient_coeff, including indices above K. -/
theorem quotient_coeff_sq_sum (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ), 0 < γ → γ < 1 → 12 / γ < (l : ℝ) →
      ∀ (K : ℕ) (H D : ℝ) (w : ℂ) (S : Finset ℕ),
      3 ≤ K → 1 ≤ D → D ≤ H → H ≤ h K → ‖w‖ ≤ 7 →
      (∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p ≤ K ∧ Real.log p ≤ D * h K ^ (-γ)) →
      ∑ n ∈ (Icc 1 (K * ∏ p ∈ S, p)).filter
        (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ K),
        ‖Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n))
          (dyadicWeight H D (h K) w) ((H - Real.log n) / D)‖^2 / (n:ℝ) ≤
        C * h K ^ γ := by
  obtain ⟨C, hC, hb⟩ := quotient_coeff_sq_sum_on l
  refine ⟨C, hC, ?_⟩
  intro γ hg hg' hl K H D w S hK hd hdH hH hw hS
  exact hb γ hg hg' hl K H D w S _ hK hd hdH hH hw hS
    (fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1)

end V17
end
end SourceTwop

section SourceMark
noncomputable section
open MeasureTheory Filter
namespace V17

theorem exists_disk_bad {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : Y → ℂ → ℂ) {C D : ℝ}
    (hm : ∀ w, ‖w‖ ≤ 7 → Measurable (fun y => f y w))
    (hf : ∀ y w, ‖w‖ ≤ 7 → AnalyticAt ℂ (f y) w)
    (hi : ∀ w, ‖w‖ ≤ 7 → Integrable (fun y => ‖f y w‖ ^ 2) ν)
    (hC : ∀ w, ‖w‖ ≤ 7 → (∫ y, ‖f y w‖ ^ 2 ∂ν) ≤ C)
    (hD : 0 < D) :
    ∃ E : Set Y, MeasurableSet E ∧ ν.real E ≤ 10000 * C / D ^ 2 ∧
      ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 → ‖f y w‖ ≤ D := by
  obtain ⟨J, hJm, _, hJf, hJi, hJC⟩ := exists_disk_majorant ν f hm hf hi hC
  refine ⟨{y | D ^ 2 ≤ J y ^ 2}, measurableSet_le measurable_const (hJm.pow_const 2), ?_, ?_⟩
  · have hMark := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun y => sq_nonneg (J y)) hJi (D ^ 2)
    rw [le_div_iff₀ (pow_pos hD 2), mul_comm, mul_comm (10000 : ℝ)]
    exact hMark.trans hJC
  · intro y hy w hw
    apply (hJf y w hw).trans
    exact le_of_not_gt fun hgt => hy (pow_le_pow_left₀ hD.le hgt.le 2)

theorem exists_euler_disk_bad {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : Y → ℂ → ℂ) (P : Y → ℂ)
    {C D τ ρ : ℝ} (hP : Measurable P) (hτ : 0 < τ)
    (hρ : ν.real {y | ‖P y‖ < τ} ≤ ρ)
    (hm : ∀ w, ‖w‖ ≤ 7 → Measurable (fun y => f y w * P y))
    (hf : ∀ y w, ‖w‖ ≤ 7 → AnalyticAt ℂ (fun z => f y z * P y) w)
    (hi : ∀ w, ‖w‖ ≤ 7 → Integrable (fun y => ‖f y w * P y‖ ^ 2) ν)
    (hC : ∀ w, ‖w‖ ≤ 7 → (∫ y, ‖f y w * P y‖ ^ 2 ∂ν) ≤ C)
    (hD : 0 < D) :
    ∃ E : Set Y, MeasurableSet E ∧ ν.real E ≤ ρ + 10000 * C / (D * τ) ^ 2 ∧
      ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 → ‖f y w‖ ≤ D := by
  obtain ⟨E, hEm, hE, hgood⟩ := exists_disk_bad ν (fun y w => f y w * P y)
    hm hf hi hC (mul_pos hD hτ)
  refine ⟨{y | ‖P y‖ < τ} ∪ E, (measurableSet_lt hP.norm measurable_const).union hEm,
    (measureReal_union_le _ _).trans (add_le_add hρ hE), ?_⟩
  intro y hy w hw
  have hp : τ ≤ ‖P y‖ := le_of_not_gt fun hlt => hy (Or.inl hlt)
  have hm' := hgood y (fun he => hy (Or.inr he)) w hw
  rw [norm_mul] at hm'
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans hm') hτ

theorem eventually_euler_disk_rate {η C : ℝ} (hη : 0 < η) (hC : 0 < C) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, 10000 * C * x ^ (η / 10) /
      (x ^ (η / 2) * x ^ (-η / 10)) ^ 2 ≤ (Real.log x) ^ (-A) := by
  have hs : 0 < 7 * η / 10 := by positivity
  have hlim := ((isLittleO_log_rpow_rpow_atTop A hs).const_mul_left (10000 * C)).eventuallyLE
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlim] with x hx hbound
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hstep : 10000 * C * (Real.log x) ^ A ≤ x ^ (7 * η / 10) := by
    simpa only [Real.norm_of_nonneg (show 0 ≤ 10000 * C * (Real.log x) ^ A by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] using hbound
  rw [Real.rpow_neg hl.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ = 10000 * C * (Real.log x) ^ A * x ^ (η / 10) := by ring
    _ ≤ x ^ (7 * η / 10) * x ^ (η / 10) := mul_le_mul_of_nonneg_right hstep (by positivity)
    _ = _ := by
      rw [sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring

theorem eventually_euler_disk_log13 {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ K : ℕ in atTop, 10000 * C * (h K) ^ (η / 10) /
      ((h K) ^ (η / 2) * (h K) ^ (-η / 10)) ^ 2 ≤ (Real.log (h K)) ^ (-13 : ℝ) := by
  have ht : Tendsto h atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact ht.eventually (eventually_euler_disk_rate hη hC 13)

end V17
end
end SourceMark

section SourceEdge
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace V17

def edge (K : ℕ) (H a : ℝ) (x : X K) (w : ℂ) : ℂ :=
  ∑ n ∈ headSet K H, mult K x n *
    Complex.exp (-Complex.I * ((a : ℂ) + w / (h K : ℂ)) * (Real.log n : ℂ)) /
    (Real.sqrt n : ℂ) * (χ (H - Real.log n) : ℂ)

theorem edge_continuous (K : ℕ) (H a : ℝ) (w : ℂ) :
    Continuous (fun x => edge K H a x w) := by
  unfold edge
  exact continuous_finsetSum _ fun n _ =>
    (((continuous_mult K n).mul continuous_const).div_const _).mul continuous_const

theorem edge_measurable (K : ℕ) (H a : ℝ) (w : ℂ) :
    Measurable (fun x => edge K H a x w) :=
  (edge_continuous K H a w).measurable

theorem edge_analyticAt (K : ℕ) (H a : ℝ) (x : X K) (w : ℂ) :
    AnalyticAt ℂ (edge K H a x) w := by
  refine Differentiable.analyticAt ?_ w
  unfold edge
  fun_prop

theorem edge_integrable (K : ℕ) (H a : ℝ) (w : ℂ) :
    Integrable (fun x => ‖edge K H a x w‖ ^ 2) (μ K) :=
  ((edge_continuous K H a w).norm.pow 2).integrableOn_Icc

def edgeBand (K : ℕ) (H : ℝ) : Finset ℕ :=
  (headSet K H).filter fun n => H - Real.log n < 2

def edgeCoeff (K : ℕ) (H a : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  Complex.exp (-Complex.I * ((a : ℂ) + w / (h K : ℂ)) * (Real.log n : ℂ)) /
    (Real.sqrt n : ℂ) * (χ (H - Real.log n) : ℂ)

theorem edge_eq_sum (K : ℕ) (H a : ℝ) (x : X K) (w : ℂ) :
    edge K H a x w = ∑ n ∈ edgeBand K H, edgeCoeff K H a w n * mult K x n := by
  unfold edge edgeBand
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  split
  · unfold edgeCoeff
    ring
  · rename_i hn
    simp [χ_zero (le_of_not_gt hn)]

theorem edgeBand_subset (K : ℕ) (H : ℝ) : edgeBand K H ⊆ Icc 1 K := by
  unfold edgeBand headSet
  exact (filter_subset _ _).trans (filter_subset _ _)

theorem edgeBand_mass (K : ℕ) (H : ℝ) :
    ∑ n ∈ edgeBand K H, (n : ℝ)⁻¹ ≤ 3 := by
  have hpos : ∀ n ∈ edgeBand K H, 0 < n :=
    fun _ hn => (mem_Icc.mp (edgeBand_subset K H hn)).1
  refine (Am17.logIntervalUpper _ 2 (by norm_num) hpos ?_).trans (by norm_num)
  intro m hm n hn
  simp only [edgeBand, headSet, mem_filter] at hm hn
  linarith [hm.1.2, hn.2]

theorem edgeCoeff_sq_le {K : ℕ} {H : ℝ} (a : ℝ) {w : ℂ} {n : ℕ}
    (hH : 1 ≤ H) (hHK : H ≤ h K) (hw : ‖w‖ ≤ 7) (hn : n ∈ headSet K H) :
    ‖edgeCoeff K H a w n‖ ^ 2 ≤ Real.exp 14 * (n : ℝ)⁻¹ := by
  have hh : 0 < h K := by linarith
  simp only [headSet, mem_filter, mem_Icc] at hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn.1.1
  have hlog := Real.log_nonneg hn1
  have hle : Real.log n ≤ h K := hn.2.trans hHK
  have him : w.im ≤ 7 := (Complex.im_le_norm w).trans hw
  have hex : w.im / h K * Real.log n ≤ 7 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]
    exact (mul_le_mul_of_nonneg_right him hlog).trans
      (mul_le_mul_of_nonneg_left hle (by norm_num))
  have hc := χ_mem (H - Real.log n)
  have hc2 : χ (H - Real.log n) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hc.1 hc.2 2
  unfold edgeCoeff
  rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg hc.1, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) hc2).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [sq, ← Real.exp_add, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.div_ofReal_im,
    mul_zero, sub_zero, zero_add, neg_zero, zero_mul, neg_mul, one_mul, zero_sub, neg_neg]
  linarith

theorem edge_parseval (K : ℕ) (H a : ℝ) (w : ℂ) :
    (∫ x, ‖edge K H a x w‖ ^ 2 ∂μ K) =
      ∑ n ∈ edgeBand K H, ‖edgeCoeff K H a w n‖ ^ 2 := by
  simp_rw [edge_eq_sum]
  exact mult_parseval_of_subset K _ _ (edgeBand_subset K H)

theorem edge_second_moment {K : ℕ} {H : ℝ} (a : ℝ) {w : ℂ}
    (hH : 1 ≤ H) (hHK : H ≤ h K) (hw : ‖w‖ ≤ 7) :
    (∫ x, ‖edge K H a x w‖ ^ 2 ∂μ K) ≤ 3 * Real.exp 14 := by
  rw [edge_parseval]
  calc
    _ ≤ ∑ n ∈ edgeBand K H, Real.exp 14 * (n : ℝ)⁻¹ :=
      sum_le_sum fun _ hn => edgeCoeff_sq_le a hH hHK hw (mem_filter.mp hn).1
    _ ≤ 3 * Real.exp 14 := by
      rw [← mul_sum, mul_comm (3 : ℝ)]
      exact mul_le_mul_of_nonneg_left (edgeBand_mass K H) (Real.exp_pos _).le

end V17
end
end SourceEdge

section Sourcedyad
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace V17

def dyadN (H : ℝ) : ℕ := ⌊Real.log H / Real.log 2⌋₊ + 1

def dyadEdge (K : ℕ) (H : ℝ) (χ : ℝ → ℝ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ (Icc 1 K).filter (fun n : ℕ => 0 ≤ H - Real.log n ∧ H - Real.log n ≤ 2),
    f n * (χ (H - Real.log n) : ℂ)

def dyadPiece (K : ℕ) (H : ℝ) (χ : ℝ → ℝ) (D : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Icc 1 K, f n *
    ((χ ((H - Real.log n) / (2 * D)) - χ ((H - Real.log n) / D) : ℝ) : ℂ)

lemma dyadN_top {H : ℝ} (hH : 1 ≤ H) : H < (2 : ℝ) ^ dyadN H := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Real.log_lt_log_iff (by linarith : 0 < H) (by positivity), Real.log_pow,
    ← div_lt_iff₀ h2]
  simpa [dyadN] using Nat.lt_floor_add_one (Real.log H / Real.log 2)

lemma dyadN_scale {H : ℝ} (hH : 1 ≤ H) {j : ℕ} (hj : j ∈ range (dyadN H)) :
    1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ H := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj' : j ≤ ⌊Real.log H / Real.log 2⌋₊ :=
    Nat.le_of_lt_succ (mem_range.mp hj)
  refine ⟨one_le_pow₀ (by norm_num), ?_⟩
  rw [← Real.log_le_log_iff (by positivity) (by linarith : 0 < H), Real.log_pow,
    ← le_div_iff₀ h2]
  exact (Nat.cast_le.mpr hj').trans (Nat.floor_le (div_nonneg (Real.log_nonneg hH) h2.le))

lemma dyad_point {H : ℝ} (hH : 1 ≤ H) {χ : ℝ → ℝ}
    (h1 : ∀ x, x ≤ 1 → χ x = 1) (h2 : ∀ x, 2 ≤ x → χ x = 0)
    {x : ℝ} (hx : x ≤ H) :
    (if 0 ≤ x then (1 : ℝ) else 0) =
    (if 0 ≤ x ∧ x ≤ 2 then χ x else 0) +
    ∑ j ∈ range (dyadN H), (χ (x / (2 * 2 ^ j)) - χ (x / 2 ^ j)) := by
  have ht : (∑ j ∈ range (dyadN H), (χ (x / (2 * 2 ^ j)) - χ (x / 2 ^ j))) =
      χ (x / 2 ^ dyadN H) - χ x := by
    simpa only [pow_succ', pow_zero, div_one] using
      sum_range_sub (fun j : ℕ => χ (x / 2 ^ j)) (dyadN H)
  rw [ht, h1 _ ((div_le_one (by positivity)).mpr (hx.trans (dyadN_top hH).le))]
  by_cases hx0 : 0 ≤ x
  · by_cases hx2 : x ≤ 2
    · simp [hx0, hx2]
    · simp [hx0, hx2, h2 x (le_of_not_ge hx2)]
  · simp [hx0, h1 x (by linarith)]

lemma dyad_sum (K : ℕ) {H : ℝ} (hH : 1 ≤ H) {χ : ℝ → ℝ}
    (h1 : ∀ x, x ≤ 1 → χ x = 1) (h2 : ∀ x, 2 ≤ x → χ x = 0) (f : ℕ → ℂ) :
    (∑ n ∈ (Icc 1 K).filter (fun n : ℕ => Real.log n ≤ H), f n) =
    dyadEdge K H χ f + ∑ j ∈ range (dyadN H), dyadPiece K H χ (2 ^ j) f := by
  unfold dyadEdge dyadPiece
  rw [sum_filter, sum_filter, sum_comm (s := range (dyadN H)), ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have hp := dyad_point hH h1 h2 (x := H - Real.log n)
    (sub_le_self H (Real.log_nonneg hn'))
  simpa only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_one, Complex.ofReal_zero,
    apply_ite, mul_ite, mul_add, mul_sum, mul_one, mul_zero, sub_nonneg] using
    congrArg (fun y : ℝ => f n * (y : ℂ)) hp

lemma dyadN_count {H b : ℝ} (hH : 1 ≤ H) (hub : H ≤ b) (hb : 4 ≤ Real.log b) :
    (dyadN H : ℝ) + 1 ≤ 4 * Real.log b := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log H ≤ Real.log b := Real.log_le_log (by linarith) hub
  have hq : Real.log H / Real.log 2 ≤ 2 * Real.log b := by
    rw [div_le_iff₀ h2]
    nlinarith [Real.log_two_gt_d9]
  have hf := Nat.floor_le (div_nonneg (Real.log_nonneg hH) h2.le)
  unfold dyadN
  push_cast
  linarith

lemma dyad_budget {η : ℝ} (hη : 0 < η) :
    ∀ᶠ K : ℕ in atTop, ∀ H : ℝ, 1 ≤ H → H ≤ h K →
      ((dyadN H : ℝ) + 1) * Real.log (h K) ^ (-12 : ℝ) ≤ Real.log (h K) ^ (-10 : ℝ) ∧
      ((dyadN H : ℝ) + 1) * h K ^ (η / 2) ≤ h K ^ η := by
  have ht : Tendsto h atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < η / 2 by linarith)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [ht.eventually_gt_atTop 0, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 4,
    ht.eventually hsmall] with K hk hl hs
  intro H hH hub
  change 4 ≤ Real.log (h K) at hl
  have hl' : 0 < Real.log (h K) := by linarith
  have hn := dyadN_count hH hub hl
  constructor
  · have hn' : (dyadN H : ℝ) + 1 ≤ Real.log (h K) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    apply (mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg hl'.le (-12))).trans
    rw [← Real.rpow_add hl']
    norm_num
  · change ‖Real.log (h K)‖ ≤ 1 / 4 * ‖h K ^ (η / 2)‖ at hs
    rw [Real.norm_of_nonneg hl'.le, Real.norm_of_nonneg (Real.rpow_nonneg hk.le _)] at hs
    have hn' : (dyadN H : ℝ) + 1 ≤ h K ^ (η / 2) := by linarith
    apply (mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg hk.le (η / 2))).trans
    rw [← Real.rpow_add hk, add_halves]

def dyadControl {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (δ A : ℝ)
    (T : Y → ℂ → ℂ) : Prop :=
  ∃ E : Set Y, MeasurableSet E ∧ ν.real E ≤ δ ∧
    ∀ y, y ∉ E → ∀ w : ℂ, ‖w‖ ≤ 6 → ‖T y w‖ ≤ A

lemma dyad_join {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {δ A δ' A' : ℝ} {N : ℕ} {S U : Y → ℂ → ℂ} {T : ℕ → Y → ℂ → ℂ}
    (hs : ∀ y w, S y w = U y w + ∑ j ∈ range N, T j y w)
    (hu : dyadControl ν δ A U)
    (ht : ∀ j ∈ range N, dyadControl ν δ A (T j))
    (hp : ((N : ℝ) + 1) * δ ≤ δ') (hb : ((N : ℝ) + 1) * A ≤ A') :
    dyadControl ν δ' A' S := by
  obtain ⟨E, hE, pE, bE⟩ := hu
  unfold dyadControl at ht
  choose! F hF pF bF using ht
  refine ⟨E ∪ ⋃ j ∈ range N, F j,
    hE.union (MeasurableSet.biUnion (range N).countable_toSet hF), ?_, ?_⟩
  · apply (measureReal_union_le _ _).trans
    calc
      _ ≤ δ + ∑ _j ∈ range N, δ := add_le_add pE
        ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum pF))
      _ = ((N : ℝ) + 1) * δ := by rw [sum_const, nsmul_eq_mul, card_range]; ring
      _ ≤ _ := hp
  · intro y hy w hw
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hy
    rw [hs y w]
    apply (norm_add_le _ _).trans
    calc
      _ ≤ A + ∑ _j ∈ range N, A := add_le_add (bE y hy.1 w hw)
        (norm_sum_le_of_le _ fun j hj => bF j hj y (hy.2 j hj) w hw)
      _ = ((N : ℝ) + 1) * A := by rw [sum_const, nsmul_eq_mul, card_range]; ring
      _ ≤ _ := hb

lemma dyad_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ K : ℕ in atTop, ∀ (H : ℝ), 1 ≤ H → H ≤ h K →
      ∀ (χ : ℝ → ℝ), (∀ x, x ≤ 1 → χ x = 1) → (∀ x, 2 ≤ x → χ x = 0) →
      ∀ (Y : Type*) [MeasurableSpace Y] (ν : Measure Y)
        (f : Y → ℂ → ℕ → ℂ),
      dyadControl ν (Real.log (h K) ^ (-12 : ℝ)) (h K ^ (η / 2))
        (fun y w => dyadEdge K H χ (f y w)) →
      (∀ j ∈ range (dyadN H),
        dyadControl ν (Real.log (h K) ^ (-12 : ℝ)) (h K ^ (η / 2))
          (fun y w => dyadPiece K H χ (2 ^ j) (f y w))) →
      dyadControl ν (Real.log (h K) ^ (-10 : ℝ)) (h K ^ η)
        (fun y w => ∑ n ∈ (Icc 1 K).filter (fun n : ℕ => Real.log n ≤ H), f y w n) := by
  filter_upwards [dyad_budget hη] with K hk
  intro H hH hub χ h1 h2 Y _ ν f hE hP
  obtain ⟨hp, hb⟩ := hk H hH hub
  exact dyad_join (T := fun j y w => dyadPiece K H χ (2 ^ j) (f y w))
    (fun y w => dyad_sum K hH h1 h2 (f y w)) hE hP hp hb

lemma dyadPiece_rescale (K : ℕ) (H : ℝ) (χ : ℝ → ℝ) (D : ℝ) (f : ℕ → ℂ) :
    dyadPiece K H χ D f =
      ∑ n ∈ Icc 1 K, f n *
        ((χ ((H - Real.log n) / D / 2) - χ ((H - Real.log n) / D) : ℝ) : ℂ) := by
  simp only [dyadPiece, div_div, mul_comm D (2 : ℝ)]

end V17
end
end Sourcedyad

section Sourceagg
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace V17

variable {Y ι : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- A second moment bound controls the first moment on any event. -/
lemma agg_setIntegral_le {f : Y → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => f x ^ 2) ν) (h2 : ∫ x, f x ^ 2 ∂ν ≤ H ^ 2)
    (A : Set Y) : ∫ x in A, f x ∂ν ≤ H * Real.sqrt (ν.real A) := by
  have hconj := Real.HolderConjugate.two_two
  have hf2 : MemLp f (ENNReal.ofReal 2) (ν.restrict A) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      (hi.mono_measure Measure.restrict_le_self)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ hf0) (ae_of_all _ (fun _ => zero_le_one)) hf2 (memLp_const (1 : ℝ))
  have hsq : ∫ x in A, f x ^ 2 ∂ν ≤ H ^ 2 :=
    (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun x => sq_nonneg (f x))) hi).trans h2
  simp only [mul_one, Real.rpow_two, one_pow, setIntegral_const, smul_eq_mul,
    ← Real.sqrt_eq_rpow] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hH)) (Real.sqrt_nonneg _))

/-- Remove the large errors and a measurable null cover of the exceptional points. -/
lemma exists_small_on_event {U : Y → ℝ} {S : Set Y} {p κ : ℝ} {Q : Y → Prop}
    (hUm : Measurable U) (hU0 : ∀ x, 0 ≤ U x) (hUi : Integrable U ν)
    (hS : MeasurableSet S) (hp : p ≤ ν.real S) (hκ : 0 < κ)
    (hb : ∫ x, U x ∂ν ≤ κ * p / 2) (hQ : ∀ᵐ x ∂ν, Q x) :
    ∃ B : Set Y, MeasurableSet B ∧ B ⊆ S ∧ p / 2 ≤ ν.real B ∧
      ∀ x ∈ B, U x ≤ κ ∧ Q x := by
  obtain ⟨N, hsub, hN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
  let A := {x | κ ≤ U x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hUm
  have hprob : ν.real A ≤ p / 2 := by
    apply le_of_mul_le_mul_left _ hκ
    rw [← mul_div_assoc]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hU0) hUi κ).trans hb
  refine ⟨(S \ A) \ N, (hS.diff hA).diff hN, fun x hx => hx.1.1, ?_, ?_⟩
  · have hn : ν.real N = 0 := by simp [measureReal_def, hnull]
    rw [measureReal_sdiff_null hn]
    exact le_trans (by linarith : p / 2 ≤ ν.real S - ν.real A) (le_measureReal_sdiff (measure_ne_top ν A))
  · intro x hx
    exact ⟨(lt_of_not_ge hx.1.2).le, Classical.byContradiction fun h => hx.2 (hsub h)⟩

/-- Total error of a finite family. All tail indices are charged in full. -/
def aggError (s T : Finset ι) (w : ι → ℝ) (E : ι → Set Y) (J : ι → Y → ℝ)
    (d : ℝ) (x : Y) : ℝ :=
  (∑ r ∈ s, w r * {y | r ∈ T ∨ y ∈ E r}.indicator (J r) x) +
    d * (∑ r ∈ s, J r x)

omit [MeasurableSpace Y] in
lemma aggError_eq (s T : Finset ι) (w : ι → ℝ) (E : ι → Set Y) (J : ι → Y → ℝ)
    (d : ℝ) (x : Y) :
    aggError s T w E J d x =
      (∑ r ∈ s, w r * (if r ∈ T ∨ x ∈ E r then 1 else 0) * J r x) +
        d * (∑ r ∈ s, J r x) := by
  unfold aggError
  congr 1
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ T ∨ x ∈ E r <;> simp [Set.indicator, hr]

omit [MeasurableSpace Y] in
/-- A filtered tail can be absorbed into the predicate of a single sum. -/
lemma aggError_filter_eq (s : Finset ι) (tail : ι → Prop) [DecidablePred tail]
    (w : ι → ℝ) (E : ι → Set Y) (J : ι → Y → ℝ) (d : ℝ) (x : Y) :
    aggError s (s.filter tail) w E J d x =
      (∑ r ∈ s with tail r ∨ x ∈ E r, w r * J r x) + d * (∑ r ∈ s, J r x) := by
  rw [aggError_eq, sum_filter]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  by_cases ht : tail r ∨ x ∈ E r <;> simp [mem_filter, hr, ht]

variable {s T : Finset ι} {w : ι → ℝ} {E : ι → Set Y} {J : ι → Y → ℝ}
  {H τ ρ d : ℝ}

theorem aggError_spec
    (hw : ∀ r ∈ s, 0 ≤ w r) (hw1 : ∑ r ∈ s, w r = 1)
    (hT : T ⊆ s) (hτ : ∑ r ∈ T, w r ≤ τ)
    (hE : ∀ r ∈ s, r ∉ T → MeasurableSet (E r))
    (hρ : ∀ r ∈ s, r ∉ T → ν.real (E r) ≤ ρ)
    (hm : ∀ r ∈ s, Measurable (J r)) (h1 : ∀ r ∈ s, ∀ x, 1 ≤ J r x)
    (hi : ∀ r ∈ s, Integrable (fun x => J r x ^ 2) ν)
    (h2 : ∀ r ∈ s, ∫ x, J r x ^ 2 ∂ν ≤ H ^ 2)
    (hH : 0 ≤ H) (hd : 0 ≤ d) :
    Measurable (aggError s T w E J d) ∧ (∀ x, 0 ≤ aggError s T w E J d x) ∧
    Integrable (aggError s T w E J d) ν ∧
    (∫ x, aggError s T w E J d x ∂ν) ≤ H * (τ + Real.sqrt ρ + d * s.card) := by
  let A : ι → Set Y := fun r => {x | r ∈ T ∨ x ∈ E r}
  let W := fun r x => w r * (A r).indicator (J r) x
  have hA (r) (hr : r ∈ s) : MeasurableSet (A r) := by
    by_cases ht : r ∈ T
    · simp [A, ht]
    · simpa [A, ht] using hE r hr ht
  have h0 (r) (hr : r ∈ s) (x) : 0 ≤ J r x := zero_le_one.trans (h1 r hr x)
  have hJi (r) (hr : r ∈ s) : Integrable (J r) ν :=
    ((memLp_two_iff_integrable_sq (hm r hr).aestronglyMeasurable).mpr (hi r hr)).integrable
      (by norm_num)
  have hWi (r) (hr : r ∈ s) : Integrable (W r) ν :=
    ((hJi r hr).indicator (hA r hr)).const_mul (w r)
  have hWm (r) (hr : r ∈ s) : Measurable (W r) :=
    measurable_const.mul ((hm r hr).indicator (hA r hr))
  have hW0 (r) (hr : r ∈ s) (x) : 0 ≤ W r x := by
    apply mul_nonneg (hw r hr)
    exact Set.indicator_nonneg (fun y _ => h0 r hr y) x
  have hJle (r) (hr : r ∈ s) : ∫ x, J r x ∂ν ≤ H := by
    simpa using agg_setIntegral_le hH (hm r hr) (h0 r hr) (hi r hr) (h2 r hr) Set.univ
  have hWle (r) (hr : r ∈ s) :
      ∫ x, W r x ∂ν ≤ ((if r ∈ T then w r else 0) + w r * Real.sqrt ρ) * H := by
    unfold W
    rw [integral_const_mul, integral_indicator (hA r hr)]
    by_cases ht : r ∈ T
    · have ha : A r = Set.univ := by simp [A, ht]
      rw [ha, setIntegral_univ, ite_eq_left ht]
      exact (mul_le_mul_of_nonneg_left (hJle r hr) (hw r hr)).trans
        (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg (hw r hr) (Real.sqrt_nonneg _))) hH)
    · have ha : A r = E r := by simp [A, ht]
      rw [ha, ite_eq_right ht, zero_add, mul_assoc, mul_comm (Real.sqrt ρ) H]
      exact mul_le_mul_of_nonneg_left
        ((agg_setIntegral_le hH (hm r hr) (h0 r hr) (hi r hr) (h2 r hr) (E r)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hρ r hr ht)) hH)) (hw r hr)
  have hsumW : ∑ r ∈ s, (∫ x, W r x ∂ν) ≤ (τ + Real.sqrt ρ) * H := by
    refine (sum_le_sum hWle).trans ?_
    rw [← sum_mul, sum_add_distrib, ← sum_mul, hw1, one_mul,
      ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hT]
    exact mul_le_mul_of_nonneg_right (add_le_add_left hτ _) hH
  have hsumJ : ∑ r ∈ s, (∫ x, J r x ∂ν) ≤ (s.card : ℝ) * H := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hJle
  have hiW := integrable_finsetSum s hWi
  have hiJ := integrable_finsetSum s hJi
  refine ⟨(s.measurable_fun_sum hWm).add (measurable_const.mul (s.measurable_fun_sum hm)),
    fun x => add_nonneg (sum_nonneg fun r hr => hW0 r hr x)
      (mul_nonneg hd (sum_nonneg fun r hr => h0 r hr x)), hiW.add (hiJ.const_mul d), ?_⟩
  change (∫ x, (∑ r ∈ s, W r x) + d * (∑ r ∈ s, J r x) ∂ν) ≤ _
  rw [integral_add hiW (hiJ.const_mul d), integral_const_mul, integral_finsetSum s hWi,
    integral_finsetSum s hJi]
  exact (add_le_add hsumW (mul_le_mul_of_nonneg_left hsumJ hd)).trans_eq (by ring)

theorem exists_aggError
    (hw : ∀ r ∈ s, 0 ≤ w r) (hw1 : ∑ r ∈ s, w r = 1)
    (hT : T ⊆ s) (hτ : ∑ r ∈ T, w r ≤ τ)
    (hE : ∀ r ∈ s, r ∉ T → MeasurableSet (E r))
    (hρ : ∀ r ∈ s, r ∉ T → ν.real (E r) ≤ ρ)
    (hm : ∀ r ∈ s, Measurable (J r)) (h1 : ∀ r ∈ s, ∀ x, 1 ≤ J r x)
    (hi : ∀ r ∈ s, Integrable (fun x => J r x ^ 2) ν)
    (h2 : ∀ r ∈ s, ∫ x, J r x ^ 2 ∂ν ≤ H ^ 2)
    (hH : 0 ≤ H) (hd : 0 ≤ d) :
    ∃ U : Y → ℝ, Measurable U ∧ (∀ x, 0 ≤ U x) ∧ Integrable U ν ∧
      (∀ x, U x = (∑ r ∈ s, w r * (if r ∈ T ∨ x ∈ E r then 1 else 0) * J r x) +
        d * (∑ r ∈ s, J r x)) ∧
      (∫ x, U x ∂ν) ≤ H * (τ + Real.sqrt ρ + d * s.card) := by
  obtain ⟨hmU, hU0, hiU, hb⟩ := aggError_spec hw hw1 hT hτ hE hρ hm h1 hi h2 hH hd
  exact ⟨_, hmU, hU0, hiU, aggError_eq s T w E J d, hb⟩

theorem aggError_good {S : Set Y} {p κ : ℝ} {Q : Y → Prop}
    (hw : ∀ r ∈ s, 0 ≤ w r) (hw1 : ∑ r ∈ s, w r = 1)
    (hT : T ⊆ s) (hτ : ∑ r ∈ T, w r ≤ τ)
    (hE : ∀ r ∈ s, r ∉ T → MeasurableSet (E r))
    (hρ : ∀ r ∈ s, r ∉ T → ν.real (E r) ≤ ρ)
    (hm : ∀ r ∈ s, Measurable (J r)) (h1 : ∀ r ∈ s, ∀ x, 1 ≤ J r x)
    (hi : ∀ r ∈ s, Integrable (fun x => J r x ^ 2) ν)
    (h2 : ∀ r ∈ s, ∫ x, J r x ^ 2 ∂ν ≤ H ^ 2)
    (hH : 0 ≤ H) (hd : 0 ≤ d)
    (hS : MeasurableSet S) (hp : p ≤ ν.real S) (hκ : 0 < κ)
    (hb : H * (τ + Real.sqrt ρ + d * s.card) ≤ κ * p / 2) (hQ : ∀ᵐ x ∂ν, Q x) :
    ∃ B : Set Y, MeasurableSet B ∧ B ⊆ S ∧ p / 2 ≤ ν.real B ∧
      ∀ x ∈ B, aggError s T w E J d x ≤ κ ∧ Q x := by
  obtain ⟨hmU, hU0, hiU, hle⟩ := aggError_spec hw hw1 hT hτ hE hρ hm h1 hi h2 hH hd
  exact exists_small_on_event hmU hU0 hiU hS hp hκ (hle.trans hb) hQ

end V17
end
end Sourceagg
