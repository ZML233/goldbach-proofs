import Conjectures.Erdos.P114.M0447
import Conjectures.Erdos.P114.M0466
import Conjectures.Erdos.P114.M0269
import Conjectures.Erdos.P114.M0010
section
noncomputable section
open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace EHP
theorem low_congruent_pair_classification (n j k : ℕ) (hn : 2 ≤ n)
    (hc : (j : ZMod n) = (k : ZMod n)) (hs : j+k ≤ n+1) :
    j = k ∨ (j = 0 ∧ k = n) ∨ (j = n ∧ k = 0) := by
  have ordered (j k : ℕ) (hc : (j : ZMod n) = (k : ZMod n))
      (hs : j+k ≤ n+1) (hjk : j < k) : j = 0 ∧ k = n := by
    have he := (ZMod.natCast_eq_natCast_iff' j k n).mp hc
    have hjn : j < n := by omega
    have hkn : n ≤ k := by
      by_contra! hk
      rw [Nat.mod_eq_of_lt hjn, Nat.mod_eq_of_lt hk] at he
      omega
    have hk : k = n ∨ k = n+1 := by omega
    rcases hk with rfl | rfl
    · rw [Nat.mod_eq_of_lt hjn, Nat.mod_self] at he
      exact ⟨he, rfl⟩
    · rw [Nat.mod_eq_of_lt hjn, Nat.add_mod, Nat.mod_self,
        Nat.mod_eq_of_lt (show 1 < n by omega)] at he
      simp only [zero_add, Nat.mod_eq_of_lt (show 1 < n by omega)] at he
      omega
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact Or.inr (Or.inl (ordered j k hc hs hjk))
  · exact Or.inl hjk
  · have hh := ordered k j hc.symm (by omega) hjk
    exact Or.inr (Or.inr ⟨hh.2, hh.1⟩)
theorem pair_exponent_le_one_iff (n j k : ℕ) (hn : 0 < n) :
    ((j : ℝ)+(k : ℝ)-1)*(n : ℝ)⁻¹ ≤ 1 ↔ j+k ≤ n+1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← div_eq_mul_inv, div_le_iff₀ hnR]
  constructor
  · intro h
    have hh : (j : ℝ)+(k : ℝ) ≤ (n : ℝ)+1 := by linarith
    exact_mod_cast hh
  · intro h
    have hh : (j : ℝ)+(k : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast h
    linarith
theorem first_pair_two_arm_phase (a : ℂ) (θ : ℝ) :
    (a*Complex.exp (((-θ : ℝ) : ℂ)*I) + conj a*Complex.exp ((θ : ℂ)*I) +
      a*Complex.exp (((-(Real.pi-θ) : ℝ) : ℂ)*I) +
      conj a*Complex.exp (((Real.pi-θ : ℝ) : ℂ)*I)).re = 4*a.im*Real.sin θ := by
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg,
    Real.cos_pi_sub, Real.sin_pi_sub]
  ring
end EHP
end
end
section
noncomputable section
open Real Set MeasureTheory
open scoped Topology
namespace EHP
theorem square_scale_hasDerivAt (τ r : ℝ) :
    HasDerivAt (fun r : ℝ => (τ*r)^2) (2*τ^2*r) r := by
  convert! (((hasDerivAt_id r).const_mul τ).pow 2) using 1; simp; ring
theorem square_scale_image (τ : ℝ) (hτ : 0 < τ) :
    (fun r : ℝ => (τ*r)^2) '' Ioo (0 : ℝ) (1/τ) = Ioo (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    have ht : 0 < τ*r := mul_pos hτ hr.1
    have ht1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hr.2]
    exact ⟨sq_pos_of_pos ht, by nlinarith⟩
  · intro hy
    have hg : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy.1
    have hg1 : Real.sqrt y < 1 := by nlinarith [Real.sq_sqrt hy.1.le, hy.2]
    refine ⟨Real.sqrt y/τ, ⟨div_pos hg hτ, (div_lt_div_iff_of_pos_right hτ).mpr hg1⟩, ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hτ.ne', Real.sq_sqrt hy.1.le]
theorem square_scale_injOn (τ : ℝ) (hτ : 0 < τ) :
    InjOn (fun r : ℝ => (τ*r)^2) (Ioo (0 : ℝ) (1/τ)) := by
  intro r hr s hs he
  have hh := (sq_eq_sq₀ (mul_nonneg hτ.le hr.1.le) (mul_nonneg hτ.le hs.1.le)).mp he
  exact mul_left_cancel₀ hτ.ne' hh
theorem square_scale_beta_kernel (τ x r : ℝ) (hτ : 0 < τ)
    (hr : r ∈ Ioo (0 : ℝ) (1/τ)) :
    |2*τ^2*r| *((τ*r)^2)^(x/2-1)*(1-(τ*r)^2)^((1 : ℝ)/2-1) =
      (2*τ^x)*(r^(x-1)/Real.sqrt (1-(τ*r)^2)) := by
  have ht : 0 < τ*r := mul_pos hτ hr.1
  have hr0 : 0 < r := hr.1
  have ht1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hr.2]
  have hd : 0 ≤ 1-(τ*r)^2 := by nlinarith
  have hp : ((τ*r)^2)^(x/2-1) = τ^(x-2)*r^(x-2) := by
    rw [← Real.rpow_natCast_mul ht.le 2]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*(x/2-1) = x-2 by ring, Real.mul_rpow hτ.le hr.1.le]
  have hpτ : τ^2*τ^(x-2) = τ^x := by
    rw [← Real.rpow_two, ← Real.rpow_add hτ]
    congr 1
    ring
  have hpr : r*r^(x-2) = r^(x-1) := by
    calc
      _ = r^(1 : ℝ)*r^(x-2) := by rw [Real.rpow_one]
      _ = r^(x-1) := by rw [← Real.rpow_add hr.1]; congr 1; ring
  rw [abs_of_pos (by positivity), hp,
    show (1 : ℝ)/2-1 = -(1/2) by norm_num, Real.rpow_neg hd,
    ← Real.sqrt_eq_rpow]
  calc
    _ = 2*(τ^2*τ^(x-2))*(r*r^(x-2))/Real.sqrt (1-(τ*r)^2) := by ring
    _ = _ := by rw [hpτ, hpr]; ring
theorem curved_first_pair_beta_integral (τ x : ℝ) (hτ : 0 < τ) (hx : 0 < x) :
    IntegrableOn (fun r : ℝ => r^(x-1)/Real.sqrt (1-(τ*r)^2)) (Ioo 0 (1/τ)) ∧
      (∫ r in Ioo (0 : ℝ) (1/τ), r^(x-1)/Real.sqrt (1-(τ*r)^2)) =
        τ^(-x)/2*realBetaIntegral (x/2) (1/2) := by
  let w : ℝ → ℝ := fun r => r^(x-1)/Real.sqrt (1-(τ*r)^2)
  let b : ℝ → ℝ := fun y => y^(x/2-1)*(1-y)^((1 : ℝ)/2-1)
  have hb : IntegrableOn b (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (realBetaIntegral_convergent (x/2) (1/2) (by positivity) (by norm_num))
  have hj : IntegrableOn (fun r => |2*τ^2*r| • b ((τ*r)^2)) (Ioo 0 (1/τ)) := by
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioo (0 : ℝ) (1/τ)) measurableSet_Ioo
      (fun r _ => (square_scale_hasDerivAt τ r).hasDerivWithinAt)
      (square_scale_injOn τ hτ) b).mp
    rw [square_scale_image τ hτ]
    exact hb
  have hscaled : IntegrableOn (fun r => (2*τ^x)*w r) (Ioo 0 (1/τ)) := by
    apply hj.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    dsimp only [b, w, smul_eq_mul]
    simpa only [← mul_assoc] using square_scale_beta_kernel τ x r hτ hr
  have hc : 2*τ^x ≠ 0 := by positivity
  have hi : IntegrableOn w (Ioo 0 (1/τ)) := by
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) w).mp hscaled
  refine ⟨hi, ?_⟩
  have hh := integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (0 : ℝ) (1/τ)) measurableSet_Ioo
    (fun r _ => (square_scale_hasDerivAt τ r).hasDerivWithinAt)
    (square_scale_injOn τ hτ) b
  rw [square_scale_image τ hτ] at hh
  have he : realBetaIntegral (x/2) (1/2) =
      (2*τ^x)*(∫ r in Ioo (0 : ℝ) (1/τ), w r) := by
    rw [realBetaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    change (∫ y in Ioo (0 : ℝ) 1, b y) = _
    rw [hh, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only [b, w, smul_eq_mul]
    simpa only [← mul_assoc] using square_scale_beta_kernel τ x r hτ hr
  rw [Real.rpow_neg hτ.le]
  dsimp only [w] at he
  simp only [mul_pow] at he
  field_simp [(Real.rpow_pos_of_pos hτ x).ne']
  nlinarith only [he]
end EHP
end
end
section
noncomputable section
open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace EHP
theorem first_inverse_pair_sum (n : ℕ) (a : ℕ → ℂ) (x r θ : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1) :
    inversePairTerm a x r θ (n,0) + inversePairTerm a x r θ (0,n) =
      ((r^(x-2) : ℝ) : ℂ)*
        (a n*Complex.exp (((-θ : ℝ) : ℂ)*I) + conj (a n)*Complex.exp ((θ : ℂ)*I)) := by
  have he : -1-((n : ℝ)-1)*x = x-2 := by nlinarith only [hnx]
  have hp : -(n : ℝ)*x*θ = -θ := by linear_combination -θ*hnx
  have hq : -(-(n : ℝ))*x*θ = θ := by linear_combination θ*hnx
  simp only [inversePairTerm, Nat.cast_zero, add_zero, zero_add, sub_zero, zero_sub,
    ha0, map_one, one_mul, mul_one, he, hp, hq]
  ring
theorem first_inverse_pairs_two_angles (n : ℕ) (a : ℕ → ℂ) (x r θ : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1) :
    (inversePairTerm a x r θ (n,0) + inversePairTerm a x r θ (0,n) +
      (inversePairTerm a x r (Real.pi-θ) (n,0) +
        inversePairTerm a x r (Real.pi-θ) (0,n))).re =
      r^(x-2)*(4*(a n).im*Real.sin θ) := by
  rw [first_inverse_pair_sum n a x r θ ha0 hnx,
    first_inverse_pair_sum n a x r (Real.pi-θ) ha0 hnx, ← mul_add]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simpa only [add_assoc] using first_pair_two_arm_phase (a n) θ
theorem first_inverse_pairs_straight_cancel (n : ℕ) (a : ℕ → ℂ) (x r : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1) :
    (inversePairTerm a x r 0 (n,0) + inversePairTerm a x r 0 (0,n) +
      (inversePairTerm a x r Real.pi (n,0) + inversePairTerm a x r Real.pi (0,n))).re = 0 := by
  simpa using first_inverse_pairs_two_angles n a x r 0 ha0 hnx
def firstCurvedPairContribution (n : ℕ) (a : ℕ → ℂ) (x τ r : ℝ) : ℝ :=
  (curvedPairTerm n a x τ 0 1 (n,0) r + curvedPairTerm n a x τ 0 1 (0,n) r +
    (curvedPairTerm n a x τ Real.pi (-1) (n,0) r +
      curvedPairTerm n a x τ Real.pi (-1) (0,n) r)).re
theorem first_curved_pair_density (n : ℕ) (a : ℕ → ℂ) (x τ r : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hτ : 0 < τ) (hr : r ∈ Ioo (0 : ℝ) (1/τ)) :
    firstCurvedPairContribution n a x τ r =
      (4*(a n).im*τ)*(r^(x-1)/Real.sqrt (1-(τ*r)^2)) := by
  have htr : 0 ≤ τ*r := mul_nonneg hτ.le hr.1.le
  have htr1 : τ*r ≤ 1 := by nlinarith [(lt_div_iff₀ hτ).mp hr.2]
  unfold firstCurvedPairContribution curvedPairTerm
  simp only [ZMod.natCast_self, Nat.cast_zero, ite_true, zero_add, one_mul, neg_one_mul,
    ← sub_eq_add_neg]
  rw [← add_div, ← add_div, ← add_div]
  rw [Complex.div_ofReal_re, first_inverse_pairs_two_angles n a x r _ ha0 hnx,
    Real.sin_arcsin (by linarith) htr1]
  have hp : r^(x-2)*r = r^(x-1) := by
    calc
      _ = r^(x-2)*r^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr.1]; congr 1; ring
  calc
    _ = (4*(a n).im*τ)*(r^(x-2)*r)/Real.sqrt (1-(τ*r)^2) := by ring
    _ = _ := by rw [hp]; ring
theorem first_curved_pair_integral_bound (n : ℕ) (a : ℕ → ℂ) (x τ s : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s) (_hst : s < 1/τ) :
    IntegrableOn (firstCurvedPairContribution n a x τ) (Ioo s (1/τ)) ∧
      (∫ r in Ioo s (1/τ), firstCurvedPairContribution n a x τ r) ≤
        2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*τ^(1-x) := by
  let w : ℝ → ℝ := fun r => r^(x-1)/Real.sqrt (1-(τ*r)^2)
  obtain ⟨hiW, hbeta⟩ := curved_first_pair_beta_integral τ x hτ hx
  have hsub : Ioo s (1/τ) ⊆ Ioo (0 : ℝ) (1/τ) :=
    fun r hr => ⟨hs.trans hr.1, hr.2⟩
  have hiWs : IntegrableOn w (Ioo s (1/τ)) := hiW.mono_set hsub
  have hi : IntegrableOn (firstCurvedPairContribution n a x τ) (Ioo s (1/τ)) := by
    apply (hiWs.const_mul (4*(a n).im*τ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (first_curved_pair_density n a x τ r ha0 hnx hτ (hsub hr)).symm
  refine ⟨hi, ?_⟩
  have he : (∫ r in Ioo s (1/τ), firstCurvedPairContribution n a x τ r) =
      (4*(a n).im*τ)*(∫ r in Ioo s (1/τ), w r) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo
      (fun r hr => first_curved_pair_density n a x τ r ha0 hnx hτ (hsub hr))
  have hnW (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (1/τ)) : 0 ≤ w r :=
    div_nonneg (Real.rpow_nonneg hr.1.le _) (Real.sqrt_nonneg _)
  have hint : 0 ≤ ∫ r in Ioo s (1/τ), w r :=
    setIntegral_nonneg measurableSet_Ioo (fun r hr => hnW r (hsub hr))
  have hmono : (∫ r in Ioo s (1/τ), w r) ≤ ∫ r in Ioo (0 : ℝ) (1/τ), w r := by
    apply setIntegral_mono_set hiW
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hnW r hr
    · exact Filter.Eventually.of_forall hsub
  have hp : τ*τ^(-x) = τ^(1-x) := by
    calc
      _ = τ^(1 : ℝ)*τ^(-x) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hτ]; congr 1
  rw [he]
  calc
    _ ≤ (4*max 0 (a n).im*τ)*(∫ r in Ioo s (1/τ), w r) := by gcongr; exact le_max_right _ _
    _ ≤ (4*max 0 (a n).im*τ)*(∫ r in Ioo (0 : ℝ) (1/τ), w r) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (4*max 0 (a n).im*τ)*(τ^(-x)/2*realBetaIntegral (x/2) (1/2)) := by rw [hbeta]
    _ = 2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*(τ*τ^(-x)) := by ring
    _ = _ := by rw [hp]
end EHP
end
end
