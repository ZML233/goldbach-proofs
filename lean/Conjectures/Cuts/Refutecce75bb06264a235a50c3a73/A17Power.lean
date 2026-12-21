import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Aux

section Sourcequo
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace V17

def dyadicSum (K : ℕ) (H D a : ℝ) (x : X K) (w : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 K, mult K x n * e (-(a * Real.log n)) / (Real.sqrt n : ℂ) *
    dyadicWeight H D (h K) w ((H - Real.log n) / D)

def dyadicQuotient (K : ℕ) (H D a : ℝ) (S : Finset ℕ) (x : X K) (w : ℂ) : ℂ :=
  dyadicSum K H D a x w * EulerTail.prod K S a x

theorem mult_at_prime {K p : ℕ} (x : X K) (hp : Nat.Prime p) (hpK : p ≤ K) :
    mult K x p = e (2 * Real.pi * x (Fin.ofNat (K+1) p)) := by
  have hj : (Fin.ofNat (K+1) p).val = p :=
    (Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hpK))
  have he : arg K x p = x (Fin.ofNat (K+1) p) := by
    unfold arg
    rw [sum_eq_single_of_mem (Fin.ofNat (K+1) p) (mem_univ _)]
    · rw [hj, hp.factorization_self, Nat.cast_one, one_mul]
    · intro i _ hi
      have hne : p ≠ i.val := fun heq => hi (Fin.ext (heq.symm.trans hj.symm))
      simp [hp.factorization, hne]
  rw [mult, he]

theorem quotient_twist_mul (K : ℕ) (a : ℝ) (x : X K) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    mult K x (m*n) * e (-(a * Real.log (m*n : ℕ))) =
      mult K x m * e (-(a * Real.log m)) * (mult K x n * e (-(a * Real.log n))) := by
  rw [mult_mul K x hm hn, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    mul_add, neg_add, e, Complex.ofReal_add, mul_add, Complex.exp_add]
  unfold e
  ring

theorem quotient_twist_prod {K : ℕ} {S : Finset ℕ} (a : ℝ) (x : X K)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ K) :
    EulerTail.prod K S a x =
      ∏ p ∈ S, (1 - mult K x p * e (-(a * Real.log p)) / (Real.sqrt p : ℂ)) := by
  apply prod_congr rfl
  intro p hp
  rw [mult_at_prime x (hS p hp).1 (hS p hp).2, EulerTail.split_phase,
    EulerTail.phase, mul_div_assoc]

theorem quotient_twist_parseval (K : ℕ) (a : ℝ) (U : Finset ℕ) (c : ℕ → ℂ)
    (hu : ∀ n ∈ U, 0 < n) (hp : ∀ n ∈ U, ∀ p ∈ n.primeFactors, p ≤ K) :
    (∫ x, ‖∑ n ∈ U, mult K x n * e (-(a * Real.log n)) / (Real.sqrt n : ℂ) *
        c n‖ ^ 2 ∂μ K) = ∑ n ∈ U, ‖c n‖ ^ 2 / (n : ℝ) := by
  let b (n : ℕ) := c n * e (-(a * Real.log n)) / (Real.sqrt n : ℂ)
  have he (x : X K) :
      (∑ n ∈ U, mult K x n * e (-(a * Real.log n)) / (Real.sqrt n : ℂ) * c n) =
        ∑ n ∈ U, b n * mult K x n := by
    refine sum_congr rfl fun n _ => ?_
    unfold b
    ring
  simp only [he, mult_parseval K U b hu hp]
  refine sum_congr rfl fun n _ => ?_
  unfold b
  rw [norm_div, norm_mul, EulerTail.norm_e, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (by positivity)]

theorem dyadicQuotient_parseval {K : ℕ} {H D : ℝ} {S : Finset ℕ} (a : ℝ) (w : ℂ)
    (hK : 0 < K) (hH : H ≤ h K) (hD : 0 < D)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ K) :
    (∫ x, ‖dyadicQuotient K H D a S x w‖ ^ 2 ∂μ K) =
      ∑ n ∈ (Icc 1 (K * ∏ p ∈ S, p)).filter
        (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ K),
        ‖Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n))
          (dyadicWeight H D (h K) w) ((H - Real.log n) / D)‖^2 / (n : ℝ) := by
  let c (n : ℕ) := Am17Audit.coeff (fun p => Real.log p / D) (S.filter (· ∣ n))
    (dyadicWeight H D (h K) w) ((H - Real.log n) / D)
  let U := (Icc 1 (K * ∏ p ∈ S, p)).filter
    (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ K)
  have he (x : X K) : dyadicQuotient K H D a S x w =
      ∑ n ∈ U, mult K x n * e (-(a * Real.log n)) / (Real.sqrt n : ℂ) * c n := by
    rw [dyadicQuotient, quotient_twist_prod a x hS]
    exact quotient_coeff (χ := fun n => mult K x n * e (-(a * Real.log n)))
      (f := dyadicWeight H D (h K) w) hK hH hD hS (quotient_twist_mul K a x)
      (fun _ ht => dyadicWeight_zero _ _ _ _ (.inl (ht.le.trans zero_le_one)))
  simp only [he]
  refine quotient_twist_parseval K a U c (fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1) ?_
  intro n hn p hp
  exact (mem_filter.mp hn).2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem continuous_dyadicQuotient (K : ℕ) (H D a : ℝ) (S : Finset ℕ) (w : ℂ) :
    Continuous (fun x => dyadicQuotient K H D a S x w) := by
  unfold dyadicQuotient dyadicSum EulerTail.prod
  apply Continuous.mul
  · refine continuous_finsetSum _ fun n _ => ?_
    exact (((continuous_mult K n).mul continuous_const).div_const _).mul continuous_const
  · unfold e
    fun_prop

theorem measurable_dyadicQuotient (K : ℕ) (H D a : ℝ) (S : Finset ℕ) (w : ℂ) :
    Measurable (fun x => dyadicQuotient K H D a S x w) :=
  (continuous_dyadicQuotient K H D a S w).measurable

theorem integrable_dyadicQuotient_norm_sq (K : ℕ) (H D a : ℝ) (S : Finset ℕ) (w : ℂ) :
    Integrable (fun x => ‖dyadicQuotient K H D a S x w‖ ^ 2) (μ K) :=
  ((continuous_dyadicQuotient K H D a S w).norm.pow 2).integrableOn_Icc

theorem analyticAt_dyadicQuotient (K : ℕ) (H D a : ℝ) (S : Finset ℕ) (x : X K) (w : ℂ) :
    AnalyticAt ℂ (dyadicQuotient K H D a S x) w := by
  apply Differentiable.analyticAt
  change Differentiable ℂ (fun z : ℂ => dyadicSum K H D a x z * EulerTail.prod K S a x)
  unfold dyadicSum dyadicWeight
  fun_prop

theorem dyadicSum_eq (K : ℕ) (H D a : ℝ) (x : X K) (w : ℂ) (hD : D ≠ 0) :
    dyadicSum K H D a x w =
      ∑ n ∈ Icc 1 K,
        mult K x n * Complex.exp (-Complex.I * ((a : ℂ) + w / (h K : ℂ)) *
          (Real.log n : ℂ)) / (Real.sqrt n : ℂ) *
          ((χ ((H - Real.log n) / (2 * D)) - χ ((H - Real.log n) / D) : ℝ) : ℂ) := by
  refine sum_congr rfl fun n _ => ?_
  rw [dyadicWeight_eval H D (h K) (Real.log n) w hD, e, Complex.ofReal_neg, Complex.ofReal_mul]
  have he : -Complex.I * ((a : ℂ) + w / (h K : ℂ)) * (Real.log n : ℂ) =
      Complex.I * -((a : ℂ) * (Real.log n : ℂ)) +
      -Complex.I * w * (Real.log n : ℂ) / (h K : ℂ) := by ring
  rw [he, Complex.exp_add]
  ring

end V17
end
end Sourcequo

section SourceMid
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace V17

lemma neg_log_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    x ^ (-(n:ℝ)) = (x^n)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

lemma mid_log_budget {x : ℝ} (hx : 2 ≤ x) :
    (x ^ (13:ℕ))⁻¹ + x ^ (-13:ℝ) ≤ x ^ (-12:ℝ) := by
  have hp : 0 < x := by linarith
  have h1 := neg_log_pow x hp.le 13
  have h2 := neg_log_pow x hp.le 12
  norm_num only [Nat.cast_ofNat] at h1 h2
  rw [h1,h2,show x ^ 13 = x ^ 12 * x by ring]
  field_simp
  linarith

lemma mid_edge_rate {x C η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) (hc : 0 < C) :
    10000 * C / (x ^ (η / 2)) ^ 2 ≤
      10000 * C * x ^ (η / 10) / (x ^ (η / 2) * x ^ (-η / 10)) ^ 2 := by
  have hp : 0 < x := by linarith
  have h1 : 1 ≤ x ^ (η/10) := Real.one_le_rpow hx (by positivity)
  have h2 : x ^ (-η/10) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  exact div_le_div₀ (by positivity) (le_mul_of_one_le_right (by positivity) h1) (by positivity)
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) h2) 2)

lemma edge_as_dyad (K : ℕ) (H b : ℝ) (x : X K) (w : ℂ) :
    dyadEdge K H χ (fun n => mult K x n *
        Complex.exp (-Complex.I * ((b:ℂ)+w/(h K:ℂ)) * (Real.log n:ℂ)) /
          (Real.sqrt n : ℂ)) = edge K H b x w := by
  unfold dyadEdge edge headSet
  apply sum_subset
  · intro n hn
    obtain ⟨hn,ha,hb⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,sub_nonneg.mp ha⟩
  · intro n hn hm
    obtain ⟨hn,hl⟩ := mem_filter.mp hn
    have h2 : 2 ≤ H - Real.log n :=
      le_of_not_gt fun hx => hm (mem_filter.mpr ⟨hn,sub_nonneg.mpr hl,hx.le⟩)
    simp [χ_zero h2]

lemma dyadic_exceptional {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ K in atTop, ∀ (H D b : ℝ), 1 ≤ D → D ≤ H → H ≤ h K →
      dyadControl (μ K) ((Real.log (h K)) ^ (-12 : ℝ)) (h K ^ (η/2)) (dyadicSum K H D b) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (12 / (η / 10))
  obtain ⟨C,hC,hs⟩ := quotient_coeff_sq_sum l
  have hg : 0 < η / 10 := by positivity
  filter_upwards [euler_prod_tail (η / 10) hg 13, eventually_euler_disk_log13 hη hC,
    eventually_ge_atTop 3, h_tendsto.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp h_tendsto).eventually_ge_atTop 2] with K ht hr hK hh hlog
  change 2 ≤ Real.log (h K) at hlog
  have hp : 0 < h K := by linarith
  intro H D b hd hdH hH
  let S := (range (K+1)).filter (fun p => Nat.Prime p ∧ Real.log p ≤ D * h K ^ (-(η/10)))
  have hmem (p : ℕ) : p ∈ S ↔ p.Prime ∧ p ≤ K ∧ Real.log p ≤ D * h K ^ (-(η/10)) := by
    simp only [S,mem_filter,mem_range,Nat.lt_succ_iff]
    tauto
  have hS (p) (h : p ∈ S) : Nat.Prime p ∧ p ≤ K :=
    ⟨((hmem p).mp h).1, ((hmem p).mp h).2.1⟩
  have htail := ht S b hS (prime_recip_sum_le K hK S
    (fun p h => (hS p h).1) (fun p h => (hS p h).2))
  have ht0 : 0 < h K ^ (-(η/10)) := by positivity
  have hm : Measurable (EulerTail.prod K S b) := by
    unfold EulerTail.prod e
    fun_prop
  have hbound (w : ℂ) (hw : ‖w‖ ≤ 7) :
      (∫ x, ‖dyadicSum K H D b x w * EulerTail.prod K S b x‖^2 ∂μ K) ≤ C * h K ^ (η/10) := by
    change (∫ x, ‖dyadicQuotient K H D b S x w‖^2 ∂μ K) ≤ _
    rw [dyadicQuotient_parseval b w (by omega) hH (by linarith) hS]
    exact hs (η/10) hg (by linarith) hl K H D w S hK hd hdH hH hw hmem
  obtain ⟨E,hE,hE',hgood⟩ := exists_euler_disk_bad (μ K) (dyadicSum K H D b)
    (EulerTail.prod K S b) (D := h K ^ (η/2)) hm ht0 htail
    (fun w _ => measurable_dyadicQuotient K H D b S w)
    (fun x w _ => analyticAt_dyadicQuotient K H D b S x w)
    (fun w _ => integrable_dyadicQuotient_norm_sq K H D b S w) hbound (by positivity)
  refine ⟨E,hE,hE'.trans ?_,hgood⟩
  rw [← mul_assoc,← neg_div]
  exact (add_le_add le_rfl hr).trans (mid_log_budget hlog)

lemma mid_eventually {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ K in atTop, MidGoal K η := by
  have hc : 0 < 3 * Real.exp 14 := by positivity
  filter_upwards [dyadic_exceptional hη hη', dyad_eventually hη,
    eventually_euler_disk_log13 hη hc, h_tendsto.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp h_tendsto).eventually_ge_atTop 2] with K hdy hjoin hr hh hlog
  change 2 ≤ Real.log (h K) at hlog
  have hp : 0 < h K := by linarith
  intro H hH htop b
  let f := fun (x : X K) (w : ℂ) (n : ℕ) => mult K x n *
    Complex.exp (-Complex.I * ((b:ℂ)+w/(h K:ℂ)) * (Real.log n:ℂ)) / (Real.sqrt n : ℂ)
  have he (x : X K) (w : ℂ) : dyadEdge K H χ (f x w) = edge K H b x w :=
    edge_as_dyad K H b x w
  have hb : dyadControl (μ K) (Real.log (h K) ^ (-12:ℝ)) (h K ^ (η/2))
      (fun y w => dyadEdge K H χ (f y w)) := by
    obtain ⟨E,hm,hp',hgood⟩ := exists_disk_bad (μ K) (edge K H b) (D := h K ^ (η/2))
      (fun w _ => edge_measurable K H b w)
      (fun x w _ => edge_analyticAt K H b x w)
      (fun w _ => edge_integrable K H b w)
      (fun _ hw => edge_second_moment b hH htop hw) (by positivity)
    refine ⟨E,hm,hp'.trans ?_,fun x hx w hw => by
      change ‖dyadEdge K H χ (f x w)‖ ≤ _
      rw [he]
      exact hgood x hx w hw⟩
    exact ((mid_edge_rate hh hη hc).trans hr).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ (Real.log (h K) ^ (13:ℕ))⁻¹)).trans
        (mid_log_budget hlog))
  have hx (j) (hj : j ∈ range (dyadN H)) :
      dyadControl (μ K) (Real.log (h K) ^ (-12 : ℝ)) (h K ^ (η / 2))
        (fun y w => dyadPiece K H χ (2 ^ j) (f y w)) := by
    obtain ⟨hd,hD⟩ := dyadN_scale hH hj
    have heq : (fun y w => dyadPiece K H χ (2 ^ j) (f y w)) = dyadicSum K H (2 ^ j) b := by
      funext x w
      exact (dyadicSum_eq K H _ b x w (by positivity)).symm
    rw [heq]
    exact hdy H _ b hd hD htop
  have hresult := hjoin H hH htop χ (fun _ => χ_one) (fun _ => χ_zero) (X K) (μ K) f hb hx
  have hn := neg_log_pow (Real.log (h K)) (by linarith) 10
  norm_num only [Nat.cast_ofNat] at hn
  rw [hn] at hresult
  exact hresult

end V17
end
end SourceMid
