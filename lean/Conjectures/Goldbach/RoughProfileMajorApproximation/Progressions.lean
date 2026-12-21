import Mathlib
import Conjectures.Goldbach.RoughProfileMajorApproximation.Weights
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionSiegelWalfisz

/-! # Prime distribution in arithmetic progressions with a logarithmic weight -/

section RPAbelPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real Finset

lemma harmonic_compare (c : ℕ → ℝ) {a b u δ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (he : ∀ t ∈ Set.Icc a b, |t⁻¹ * (∑ k ∈ Icc 0 ⌊t⌋₊, c k) - u| ≤ δ) :
    |(∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (k:ℝ)⁻¹ * c k) - (log b - log a)*u| ≤
        (2 + (log b - log a))*δ := by
  have hp (x : ℝ) (hx : x ∈ Set.Icc a b) := ha.trans_le hx.1
  have hi : IntegrableOn (deriv fun x : ℝ => x⁻¹) (Set.Icc a b) := by
    rw [deriv_inv']
    exact ContinuousOn.integrableOn_Icc
      (((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hp x hx).ne')).neg)
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t :=
    differentiableAt_inv (hp t ht).ne'
  rw [sum_mul_eq_sub_sub_integral_mul c ha.le hab hd hi, ← intervalIntegral.integral_of_le hab]
  let g := fun t : ℝ => deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k
  have gi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc c ha.le hi)
  have ki (r : ℝ) : IntervalIntegrable (fun t : ℝ => r * t⁻¹) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (hp x hx).ne')).integrableOn_Icc
  have hh (t : ℝ) (ht : t ∈ Set.Icc a b) :
      (-u-δ)*t⁻¹ ≤ g t ∧ g t ≤ (-u+δ)*t⁻¹ := by
    have h := abs_le.mp (he t ht)
    dsimp only [g]
    rw [deriv_inv, ← inv_pow]
    constructor
    · convert mul_le_mul_of_nonneg_right (show -u-δ ≤ -(t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
        by linarith) (inv_nonneg.mpr (hp t ht).le) using 1
      ring
    · convert mul_le_mul_of_nonneg_right (show -(t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) ≤ -u+δ
        by linarith) (inv_nonneg.mpr (hp t ht).le) using 1
      ring
  have hlo := intervalIntegral.integral_mono_on hab (ki (-u-δ)) gi (fun t ht => (hh t ht).1)
  have hup := intervalIntegral.integral_mono_on hab gi (ki (-u+δ)) (fun t ht => (hh t ht).2)
  have nz : (0:ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; exact fun h => ha.not_ge h.1
  rw [intervalIntegral.integral_const_mul, integral_inv nz,
    log_div (ha.trans_le hab).ne' ha.ne'] at hlo hup
  have h1 := abs_le.mp (he a (Set.left_mem_Icc.mpr hab))
  have h2 := abs_le.mp (he b (Set.right_mem_Icc.mpr hab))
  change |(_ : ℝ) - (∫ t in a..b, g t) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith

end RPM
end

end RPAbelPart

section RPSWPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real Finset AnalyticNumberTheory.PrimeDistribution

def coef (q a p : ℕ) : ℝ := if p.Prime ∧ p ≡ a [MOD q] then log (p:ℝ) else 0

lemma theta_sum (t : ℝ) (q a : ℕ) : ∑ p ∈ Icc 0 ⌊t⌋₊, coef q a p = thetaAP t q a := by
  have h : Icc 0 ⌊t⌋₊ = insert 0 (Icc 1 ⌊t⌋₊) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [h, sum_insert (by simp), thetaAP, sum_filter]
  simp [coef]

lemma sw (n : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ q a : ℕ, 1 ≤ q →
    (q:ℝ) ≤ log (X:ℝ)^500 → a.Coprime q →
    ∀ t : ℝ, exp (bot X) ≤ t →
    |t⁻¹ * (∑ p ∈ Icc 0 ⌊t⌋₊, coef q a p) - (q.totient:ℝ)⁻¹| ≤ 1 / log (X:ℝ)^n := by
  obtain ⟨C,hC,c,hc,h⟩ := siegelWalfisz_thetaAP siegelWalfisz ((2*500:ℕ):ℝ) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (sqrt_decay C c hc (2*n))
  filter_upwards [bot_large 3000000, bot_large T, bot_large (log 2),
      log_large 1] with X hX ht0 ht2 hL
  intro q a hq hqL ha t ht
  have hp := (exp_pos _).trans_le ht
  have hu := (le_log_iff_exp_le hp).mpr ht
  have h2 := (log_le_log_iff (by norm_num) hp).mp (ht2.trans hu)
  have htlog : 0 ≤ log t := by linarith
  have h1 := sq_major hX hu
  have hpow (r : ℕ) : log (X:ℝ)^r ≤ log t ^ (2*r) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (log_natCast_nonneg X) h1 _
  have hsw := h t q a h2 hq (by rw [rpow_natCast];exact hqL.trans (hpow _)) ha
  have hd : C * exp (-c * √(log t)) ≤ 1/log (X:ℝ)^n := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hpow n) (by positivity)).trans (hT _ (ht0.trans hu))
  rw [theta_sum]
  calc
    _ = |thetaAP t q a - t / q.totient| / t := by
      rw [show t⁻¹ * thetaAP t q a - (q.totient:ℝ)⁻¹ =
            (thetaAP t q a - t/q.totient) / t by field_simp, abs_div, abs_of_pos hp]
    _ ≤ C * exp (-c * √(log t)) := by
      rw [div_le_iff₀ hp]
      convert hsw using 1
      ring
    _ ≤ _ := hd

lemma discrepancy (n : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ q a : ℕ, 1 ≤ q →
    (q:ℝ) ≤ log (X:ℝ)^500 → a.Coprime q → ∀ v : ℝ,
      |(disc X q a).real (Set.Iic v) - (cont X q).real (Set.Iic v)| ≤
        4 / log (X:ℝ)^n := by
  filter_upwards [sw (n+1), log_large 1, eventually_ge_atTop 2] with X hsw hL hX
  intro q a hq hqL ha v
  have hp : 0 < log (X:ℝ) := by linarith
  rw [disc_Iic, cont_Iic]
  by_cases hv : bot X ≤ min (top X) v
  · rw [max_eq_left (sub_nonneg.mpr hv)]
    have h := harmonic_compare (coef q a) (exp_pos (bot X)) (exp_le_exp.mpr hv)
      (fun t ht => hsw q a hq hqL ha t ht.1)
    rw [log_exp,log_exp] at h
    refine h.trans ?_
    rw [← mul_div_assoc,mul_one, pow_succ, ← div_div, div_right_comm]
    apply div_le_div_of_nonneg_right _ (pow_pos hp n).le
    rw [div_le_iff₀ hp]
    have hb : 0 ≤ bot X := by unfold bot; positivity
    linarith [min_le_left (top X) v,top_le hX]
  · rw [Ioc_eq_empty_of_le (Nat.floor_mono (exp_le_exp.mpr (not_le.mp hv).le)),
      sum_empty, max_eq_right (sub_nonpos.mpr (not_le.mp hv).le), zero_mul, sub_zero, abs_zero]
    positivity

end RPM
end

end RPSWPart
