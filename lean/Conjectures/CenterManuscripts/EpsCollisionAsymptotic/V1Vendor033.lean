import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor031
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor032
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor006

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.GoodBandSelectionPrimeSums =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionPrimeSums with local module paths and explicit expressions.

namespace AllScalesEPSElliott

open Real Filter Finset MeasureTheory
open scoped Topology

noncomputable section

private def classCoeff (ones : Bool) (n : ℕ) : ℝ :=
  if n.Prime ∧ decide (n % 5 = 1) = ones then log n else 0

private def density (ones : Bool) : ℝ := if ones then 1/4 else 3/4

private theorem classCoeff_sum (ones : Bool) (x : ℝ) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, classCoeff ones n = thetaModFive ones x := by
  unfold thetaModFive primesTo classCoeff
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp [Nat.mem_primesLE, and_left_comm,and_assoc,and_comm]

private theorem uniform_theta (h : ModFiveThetaInput) :
    ∀ᶠ x : ℝ in atTop, ∀ ones : Bool, |thetaModFive ones x - density ones*x| ≤ x/100 := by
  obtain ⟨c,hc,B,hB,hθ⟩ := h.estimate
  have ht := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    (100*B/c)
  filter_upwards [hθ,ht,eventually_ge_atTop (1:ℝ)] with x hx hbig hx1 ones
  change 100*B/c ≤ √(log x) at hbig
  have hE : 100*B ≤ exp (c*√(log x)) := by
    have hb := (div_le_iff₀ hc).mp hbig
    linarith only [hb,Real.add_one_le_exp (c*√(log x))]
  refine (hx ones).trans ?_
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right hE (by linarith only [hx1] : 0 ≤ x)]

private theorem class_weight_comparison (ones : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hθ : ∀ x ∈ Set.Icc a b, |thetaModFive ones x-density ones*x| ≤ x/100)
    (hfd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hfi : IntegrableOn (deriv f) (Set.Icc a b))
    (hn : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ deriv f x ≤ 0) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * classCoeff ones n) -
      density ones * (∫ x in a..b, f x)| ≤ ((∫ x in a..b, f x) + 2*a*f a)/100 := by
  let C := density ones
  let D := fun x => deriv f x * x
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi
  have hiD : IntervalIntegrable D volume a b := hi.mul_continuousOn continuousOn_id
  have hiθ : IntervalIntegrable (fun x => deriv f x * thetaModFive ones x) volume a b := by
    simp_rw [← classCoeff_sum]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc (classCoeff ones) ha hfi)
  have hsum := sum_mul_eq_sub_sub_integral_mul (classCoeff ones) ha hab hfd hfi
  simp_rw [classCoeff_sum] at hsum
  rw [← intervalIntegral.integral_of_le hab] at hsum
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) := (hfd x (Set.uIcc_of_le hab ▸ hx)).hasDerivAt
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hi intervalIntegrable_const
  simp only [mul_one,id_eq] at hI
  have hlow := intervalIntegral.integral_mono_on hab ((hiD.const_mul (C+1/100))) hiθ
    (fun x hx => by
      change (C+1/100)*(deriv f x*x) ≤ deriv f x*thetaModFive ones x
      have hh := (abs_le.mp (hθ x hx)).2
      have := mul_le_mul_of_nonpos_left
        (show thetaModFive ones x ≤ (C+1/100)*x by dsimp [C]; linarith only [hh]) (hn x hx).2
      linarith only [this])
  have hhigh := intervalIntegral.integral_mono_on hab hiθ ((hiD.const_mul (C-1/100)))
    (fun x hx => by
      change deriv f x*thetaModFive ones x ≤ (C-1/100)*(deriv f x*x)
      have hh := (abs_le.mp (hθ x hx)).1
      have := mul_le_mul_of_nonpos_left
        (show (C-1/100)*x ≤ thetaModFive ones x by dsimp [C]; linarith only [hh]) (hn x hx).2
      linarith only [this])
  rw [intervalIntegral.integral_const_mul] at hlow hhigh
  have hend (x : ℝ) (hx : x ∈ Set.Icc a b) :
      -(f x*x/100) ≤ f x*(thetaModFive ones x-C*x) ∧
        f x*(thetaModFive ones x-C*x) ≤ f x*x/100 := by
    have hh := abs_le.mp (hθ x hx)
    exact ⟨by dsimp [C]; linarith only [mul_le_mul_of_nonneg_left hh.1 (hn x hx).1],
      by dsimp [C]; linarith only [mul_le_mul_of_nonneg_left hh.2 (hn x hx).1]⟩
  have hb := hend b ⟨hab,le_rfl⟩
  have ha' := hend a ⟨le_rfl,hab⟩
  change ∫ t in a..b, f t = f b*b-f a*a-∫ t in a..b, D t at hI
  rw [hsum,hI,abs_le]
  change _ ≤ _ - C*_ ∧ _ - C*_ ≤ _
  constructor <;> linarith only [ha'.1,ha'.2,hb.1,hb.2,hlow,hhigh]

private def recWeight (x : ℝ) := (x * log x)⁻¹

private theorem recWeight_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt recWeight (-(log x+1)/(x*log x)^2) x := by
  have hp := zero_lt_one.trans hx
  convert ((hasDerivAt_id x).mul (hasDerivAt_log hp.ne')).inv
    (mul_pos hp (log_pos hx)).ne' using 1
  · rfl
  · dsimp
    field_simp

private theorem recWeight_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, recWeight t) = log (log b) - log (log a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => log (log x))
  · intro x hx
    have hx1 := ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1
    have hh := (hasDerivAt_log (log_pos hx1).ne').comp x (hasDerivAt_log (zero_lt_one.trans hx1).ne')
    simpa [recWeight,mul_comm, Function.comp_def] using hh
  · apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.mul (continuousOn_id.log (fun x hx =>
      (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)).ne'))).inv₀
      fun x hx => by
        have hx1 := ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1
        exact (mul_pos (zero_lt_one.trans hx1) (log_pos hx1)).ne'

def modFiveInterval (ones : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter fun n => n.Prime ∧ decide (n % 5=1) = ones

theorem modFive_interval_reciprocal (h : ModFiveThetaInput) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, ∀ ones : Bool,
      |primeMass (modFiveInterval ones a b) -
        (if ones then 1/4 else 3/4)*(log (log b)-log (log a))| ≤
      ((log (log b)-log (log a))+2)/100 := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (uniform_theta h)
  filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop (exp 1)] with a hax ha b hab ones
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le ha
  have hx1 {x : ℝ} (hx : x ∈ Set.Icc a b) := ha1.trans_le hx.1
  have hc : ContinuousOn (deriv recWeight) (Set.Icc a b) := by
    have hl : ContinuousOn log (Set.Icc a b) :=
      continuousOn_id.log (fun x hx => (zero_lt_one.trans (hx1 hx)).ne')
    apply ContinuousOn.congr (f := fun x => -(log x + 1)/(x*log x)^2) _ (fun x hx => (recWeight_deriv (hx1 hx)).deriv)
    exact (hl.add continuousOn_const).neg.div ((continuousOn_id.mul hl).pow 2)
      fun x hx => pow_ne_zero 2 (mul_pos (zero_lt_one.trans (hx1 hx)) (log_pos (hx1 hx))).ne'
  have hh := class_weight_comparison ones (zero_lt_one.trans ha1).le hab recWeight
    (fun x hx => hx₀ x (hax.trans hx.1) ones)
    (fun x hx => (recWeight_deriv (hx1 hx)).differentiableAt) hc.integrableOn_Icc
    (fun x hx => by
      rw [(recWeight_deriv (hx1 hx)).deriv]
      have := (log_pos (hx1 hx)).le
      constructor
      · exact inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans (hx1 hx)).le this)
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [this]) (sq_nonneg _))
  have hsum : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, recWeight n * classCoeff ones n) =
      primeMass (modFiveInterval ones a b) := by
    rw [primeMass,modFiveInterval,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hh : n.Prime ∧ decide (n % 5=1) = ones
    · have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hh.1.one_lt)
      simp [classCoeff,hh,recWeight]
      field_simp
    · simp [classCoeff,hh]
  rw [hsum,recWeight_integral ha1 hab] at hh
  refine hh.trans ?_
  have hla : 1 ≤ log a := (le_log_iff_exp_le (zero_lt_one.trans ha1)).mpr ha
  have ha0 := zero_lt_one.trans ha1
  have hal : a * recWeight a = (log a)⁻¹ := by unfold recWeight; field_simp
  linarith only [show 2*a*recWeight a ≤ 2 by
    rw [mul_assoc,hal]; linarith only [inv_le_one_of_one_le₀ hla]]

theorem modFive_interval_log_weight (h : ModFiveThetaInput) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, ∀ ones : Bool,
      |(∑ p ∈ modFiveInterval ones a b, log p / p) -
        (if ones then 1/4 else 3/4)*(log b-log a)| ≤ ((log b-log a)+2)/100 := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (uniform_theta h)
  filter_upwards [eventually_ge_atTop x₀,eventually_gt_atTop (0:ℝ)] with a hax ha b hab ones
  have hp {x : ℝ} (hx : x ∈ Set.Icc a b) := ha.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt (fun t : ℝ => t⁻¹) (-(x^2)⁻¹) x := by
    convert (hasDerivAt_id x).inv (hp hx).ne' using 1
    · rfl
    · simp [div_eq_mul_inv]
  have H : ContinuousOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) :=
    (((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hp hx).ne')).neg).congr
      (fun x hx => (hd x hx).deriv)
  have hh := class_weight_comparison ones ha.le hab (fun t : ℝ => t⁻¹)
    (fun x hx => hx₀ x (hax.trans hx.1) ones) (fun x hx => (hd x hx).differentiableAt)
    H.integrableOn_Icc (fun x hx => ⟨inv_nonneg.mpr (hp hx).le,
      (hd x hx).deriv ▸ neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))⟩)
  rw [integral_inv_of_pos ha (ha.trans_le hab), log_div (ha.trans_le hab).ne' ha.ne'] at hh
  have heq : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (n:ℝ)⁻¹ * classCoeff ones n) =
      ∑ p ∈ modFiveInterval ones a b, log p / p := by
    rw [modFiveInterval,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Prime ∧ decide (n % 5=1) = ones <;> simp [classCoeff,h,div_eq_mul_inv,mul_comm]
  simpa [heq, density, mul_assoc,ha.ne'] using hh

end
end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.TiltedEffectiveMass =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMass with local module paths and explicit expressions.

namespace AllScalesEPSElliott

open Finset Filter Real
open scoped Topology

noncomputable section

def effectivePaddingWeight (t : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∏ p ∈ t, (4*r p/p)

def effectiveInclusion (p : ℕ) (r : ℕ → ℝ) : ℝ := 4*r p/((p:ℝ)+4*r p)

def effectivePaddingLaw (Q : Finset ℕ) (r : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  effectivePaddingWeight t r / effectivePaddingMass Q r

theorem effectivePaddingMass_eq_sum (Q : Finset ℕ) (r : ℕ → ℝ) :
    effectivePaddingMass Q r = ∑ t ∈ Q.powerset, effectivePaddingWeight t r :=
  Finset.prod_one_add Q

private theorem mass_pos (Q : Finset ℕ) {r : ℕ → ℝ} (hr : ∀ p, 0 ≤ r p) :
    0 < effectivePaddingMass Q r := by
  apply prod_pos
  intro p _
  have := hr p
  positivity

private theorem weight_nonneg (t : Finset ℕ) {r : ℕ → ℝ} (hr : ∀ p, 0 ≤ r p) :
    0 ≤ effectivePaddingWeight t r := by
  apply prod_nonneg
  intro p _
  have := hr p
  positivity

theorem effectivePaddingLaw_total (Q : Finset ℕ) (r : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p) :
    ∑ t ∈ Q.powerset, effectivePaddingLaw Q r t = 1 := by
  simp only [effectivePaddingLaw, ← sum_div, ← effectivePaddingMass_eq_sum,div_self (mass_pos Q hr).ne']

theorem effectiveInclusion_le {p : ℕ} (hp : 0 < p) (r : ℕ → ℝ)
    (hr : r p ∈ Set.Icc 0 1) : effectiveInclusion p r ≤ 4/((p:ℝ)+4) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hρ := hr.1
  rw [effectiveInclusion,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hr.2 hp'.le]

theorem effectivePaddingLaw_bernoulli (Q t : Finset ℕ) (ht : t ⊆ Q) (r : ℕ → ℝ)
    (hQ : ∀ p ∈ Q, 0 < p) (hr : ∀ p, 0 ≤ r p) :
    effectivePaddingLaw Q r t =
      (∏ p ∈ t, effectiveInclusion p r) * ∏ p ∈ Q \ t, (1-effectiveInclusion p r) := by
  let a (p : ℕ) := 4*r p/(p:ℝ)
  have heq (p : ℕ) (hp : p ∈ Q) :
      effectiveInclusion p r = a p / (1+a p) ∧ 1-effectiveInclusion p r = 1/(1+a p) := by
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hQ p hp
    have hr0 := hr p
    have hd : 0 < (p:ℝ)+4*r p := by positivity
    dsimp [effectiveInclusion,a]
    constructor <;> field_simp
    ring
  rw [effectivePaddingLaw,effectivePaddingMass,effectivePaddingWeight]
  change (∏ p ∈ t, a p) / (∏ p ∈ Q, (1+a p)) = _
  rw [prod_congr rfl (fun p hp => (heq p (ht hp)).1),
    prod_congr rfl (fun p hp => (heq p (mem_sdiff.mp hp).1).2),
    prod_div_distrib (fun p => a p) (fun p => 1+a p),
    prod_div_distrib (fun _ => (1:ℝ)) (fun p => 1+a p),prod_const_one,div_mul_div_comm,mul_one,
    mul_comm (∏ p ∈ t, (1+a p)),prod_sdiff ht]

theorem effectivePaddingMoment (Q : Finset ℕ) (r F : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p)
    (hQ : ∀ p ∈ Q, 0 < p) :
    ∑ t ∈ Q.powerset, effectivePaddingWeight t r * ∑ p ∈ t, F p =
      effectivePaddingMass Q r * ∑ p ∈ Q, effectiveInclusion p r * F p := by
  induction Q using Finset.induction_on with
  | empty => simp [effectivePaddingWeight]
  | @insert a Q ha ih =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast hQ a (mem_insert_self ..)
    have hs : 0 < (a:ℝ)+4*r a := by have := hr a; positivity
    have Hz : 1+4*r a/(a:ℝ) ≠ 0 := by have := hr a; positivity
    have hA : effectiveInclusion a r = (4*r a/a)/(1+4*r a/a) := by
      unfold effectiveInclusion
      field_simp
    rw [sum_powerset_insert ha]
    have e (t : Finset ℕ) (ht : t ∈ Q.powerset) :
        effectivePaddingWeight (insert a t) r * ∑ p ∈ insert a t, F p =
          (4*r a/a)*F a*effectivePaddingWeight t r +
            (4*r a/a)*(effectivePaddingWeight t r * ∑ p ∈ t, F p) := by
      have hh := Finset.notMem_mono (Finset.mem_powerset.mp ht) ha
      simp only [effectivePaddingWeight,prod_insert hh,sum_insert hh]
      ring
    rw [sum_congr rfl e,sum_add_distrib,← mul_sum,← mul_sum,← effectivePaddingMass_eq_sum,
      ih (fun p hp => hQ p (mem_insert_of_mem hp)),sum_insert ha,hA]
    rw [show effectivePaddingMass (insert a Q) r = (1+4*r a/a)*effectivePaddingMass Q r from prod_insert ha]
    field_simp
    ring

set_option maxRecDepth 2048 in

theorem padding_prime_sums_modFive (h : ModFiveThetaInput) :
    ∀ᶠ L : ℝ in atTop, ∀ l : ℕ, let Q := paddingPrimes L 100 l
      (∑ p ∈ Q, 4*log p/(p:ℝ)) ≤ 4*L ∧ (∑ p ∈ Q, 4/(p:ℝ)) ≤ 4*log L := by
  obtain ⟨a₁,h₁⟩ := eventually_atTop.mp (modFive_interval_reciprocal h)
  obtain ⟨a₂,h₂⟩ := eventually_atTop.mp (modFive_interval_log_weight h)
  filter_upwards [(tendsto_pow_atTop (α := ℝ) (by decide : (100:ℕ) ≠ 0)).eventually_ge_atTop
    (max (max a₁ a₂) (exp 1)),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with L hcut hlog hL l
  let a : ℝ := L^(100:ℕ)
  let b : ℝ := exp L
  let Q := paddingPrimes L 100 l
  let I := modFiveInterval false a b
  have ha1 : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans hcut
  have ha2 : a₂ ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans hcut
  have hex : exp 1 ≤ a := (le_max_right _ _).trans hcut
  have hap : 0 < a := (exp_pos 1).trans_le hex
  have hal : 1 ≤ log a := (le_log_iff_exp_le hap).mpr hex
  have haq : Q ⊆ I := by
    intro p hp
    obtain ⟨hp',hpL,hm,_⟩ := mem_filter.mp hp
    obtain ⟨hpp,hpx⟩ := mem_primesTo.mp hp'
    apply mem_filter.mpr
    exact ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hap.le).mpr hpL,Nat.le_floor hpx⟩,hpp,decide_eq_false hm⟩
  by_cases hab : a ≤ b
  · have hrec := (abs_le.mp (h₁ a ha1 b hab false)).2
    have hlogp := (abs_le.mp (h₂ a ha2 b hab false)).2
    simp only [b,log_exp,Bool.false_eq_true,↓reduceIte] at hrec hlogp
    have hl₀ := Real.log_nonneg hal
    have h₁' := primeMass_mono haq
    have h₂' : (∑ p ∈ Q, log p / p) ≤ ∑ p ∈ I, log p / p :=
      sum_le_sum_of_subset_of_nonneg haq fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    change ∑ p ∈ I, log p / p - _ ≤ _ at hlogp
    change primeMass I - _ ≤ _ at hrec
    change (∑ p ∈ Q, 4*log p/(p:ℝ)) ≤ _ ∧ (∑ p ∈ Q, 4/(p:ℝ)) ≤ _
    simp_rw [mul_div_assoc]
    rw [← mul_sum,show (∑ p ∈ Q, 4/(p:ℝ)) = 4*primeMass Q by simp [primeMass,div_eq_mul_inv,mul_sum]]
    constructor <;> linarith only [hL,hlog,hal,hl₀,hlogp,hrec,h₁',h₂']
  · have he : I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      exact (not_lt_of_ge (Nat.floor_mono (le_of_not_ge hab))) (hlo.trans_le hhi)
    have hQ : Q = ∅ := subset_empty.mp (he ▸ haq)
    change (∑ p ∈ Q, _) ≤ _ ∧ (∑ p ∈ Q, _) ≤ _
    simp [hQ,show 0 ≤ L by linarith only [hL],show 0 ≤ log L by linarith only [hlog]]

private theorem retained_ge_half (Q : Finset ℕ) (r : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p) {L : ℝ} (hL : 0 < L) (hlog : 0 < log L)
    (h1 : (∑ t ∈ Q.powerset, effectivePaddingWeight t r * ∑ p ∈ t, log p) ≤ effectivePaddingMass Q r * (4 * L))
    (h2 : (∑ t ∈ Q.powerset, effectivePaddingWeight t r * (t.card : ℝ)) ≤ effectivePaddingMass Q r * (4 * log L)) :
    effectivePaddingMass Q r / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
      (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), effectivePaddingWeight t r := by
  let good (t : Finset ℕ) := (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L
  have h (t : Finset ℕ) : effectivePaddingWeight t r ≤
      (if good t then effectivePaddingWeight t r else 0) +
      effectivePaddingWeight t r * (∑ p ∈ t, log p) / (98 * L) +
      effectivePaddingWeight t r * t.card / (100 * log L) := by
    have hw := weight_nonneg t hr
    have hsum : 0 ≤ ∑ p ∈ t, log p := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have hc : 0 ≤ effectivePaddingWeight t r * t.card / (100 * log L) := by positivity
    have hs : 0 ≤ effectivePaddingWeight t r * (∑ p ∈ t, log p) / (98 * L) := by positivity
    by_cases hg : good t
    · simp only [hg, ↓reduceIte]; linarith only [hs, hc]
    · simp only [hg, ↓reduceIte, zero_add]
      rcases not_and_or.mp hg with hb | hb
      · have ht : 98 * L ≤ ∑ p ∈ t, log p := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 98 * L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hc]
      · have ht : 100 * log L ≤ t.card := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 100 * log L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hs]
  have hh := Finset.sum_le_sum (s := Q.powerset) (fun t _ => h t)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_div,
    ← effectivePaddingMass_eq_sum] at hh
  have h1' := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 98 * L)
  have h2' := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 100 * log L)
  have e1 : effectivePaddingMass Q r * (4 * L) / (98 * L) = (4 / 98 : ℝ) * effectivePaddingMass Q r := by
    field_simp
  have e2 : effectivePaddingMass Q r * (4 * log L) / (100 * log L) = (4 / 100 : ℝ) * effectivePaddingMass Q r := by
    field_simp
  rw [e1] at h1'
  rw [e2] at h2'
  change _ ≤ ∑ t ∈ Q.powerset.filter good, effectivePaddingWeight t r
  linarith only [hh, h1', h2', (mass_pos Q hr).le]

theorem effectivePaddingMass_retained (h : ModFiveThetaInput) :
    ∀ᶠ L : ℝ in atTop, ∀ (l : ℕ) (r : ℕ → ℝ), (∀ p, 0 ≤ r p) →
      let Q := paddingPrimes L 100 l
      (∀ p ∈ Q, r p ≤ 1) →
      effectivePaddingMass Q r / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
        (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), effectivePaddingWeight t r := by
  filter_upwards [padding_prime_sums_modFive h,eventually_gt_atTop (1:ℝ)] with L hsum hL
  intro l r hr Q hr1
  have hp (p : ℕ) (ht : p ∈ Q) : 0 < p :=
    (Nat.prime_of_mem_primesLE (mem_filter.mp ht).1).pos
  have H (p : ℕ) (ht : p ∈ Q) : effectiveInclusion p r ≤ 4/(p:ℝ) :=
    (effectiveInclusion_le (hp p ht) r ⟨hr p,hr1 p ht⟩).trans
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp p ht) (by linarith))
  apply retained_ge_half _ _ hr (zero_lt_one.trans hL) (log_pos hL)
  · rw [effectivePaddingMoment Q r _ hr hp]
    apply mul_le_mul_of_nonneg_left _ (mass_pos Q hr).le
    refine (sum_le_sum ?_).trans (hsum l).1
    intro p ht
    simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right (H p ht) (log_natCast_nonneg p)
  · have hh := effectivePaddingMoment Q r (fun _ => 1) hr hp
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    rw [hh]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum H).trans (hsum l).2) (mass_pos Q hr).le

end
end AllScalesEPSElliott
