import Conjectures.TriangleLogSaving.Fb03.CutBase
import Conjectures.TriangleLogSaving.Fb13.Harmonic

noncomputable section
namespace Rect
open Filter Finset
open scoped Classical BigOperators
open Real (log exp)

private def smallPrimes (Q : ℕ) := (Icc 2 Q).filter Nat.Prime

-- Bound the absolute sum by allowing every squarefree combination of small primes.
private lemma model_abs_product (Q x : ℕ) :
    |model Q x (0,0)| ≤ ∏ p ∈ smallPrimes Q, (1 + |loc p x 0 0|) := by
  let T := (Icc 1 Q).filter Squarefree
  have hinj : Set.InjOn Nat.primeFactors T := by
    intro a ha b hb he
    have h₁ := Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2
    have h₂ := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2
    rw [he] at h₁
    exact h₁.symm.trans h₂
  have hsub : T.image Nat.primeFactors ⊆ (smallPrimes Q).powerset := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
    obtain ⟨hp, hu⟩ := mem_Icc.mp (mem_filter.mp hq).1
    refine mem_powerset.mpr fun p h => ?_
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, (Nat.le_of_dvd hp hd).trans hu⟩, hpr⟩
  have he : model Q x (0,0) = ∑ q ∈ T, ∏ p ∈ q.primeFactors, loc p x 0 0 := by
    simp only [model, atom, T, sum_filter]
  rw [he, prod_one_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_prod]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun s _ _ => prod_nonneg fun p _ => abs_nonneg _))
  rw [sum_image hinj]

private def spike (x p : ℕ) : ℝ := if p ∣ x then 15 else 0
private def bumps (Q x : ℕ) : ℝ := ∏ p ∈ smallPrimes Q, (1 + spike x p)
private def majorant (Q : ℕ) (a : ℝ) := ∏ p ∈ smallPrimes Q, (1 + a / p)

private lemma loc_fourth {p : ℕ} (hp : 2 ≤ p) (x : ℕ) :
    (1 + |loc p x 0 0|)^4 ≤ (1 + 2/(p:ℝ))^4 * (1 + spike x p) := by
  by_cases hd : p ∣ x
  · have h : 1 ≤ (1 + 2/(p:ℝ))^4 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    simp only [loc, Nat.mod_eq_zero_of_dvd hd, zero_mul, Nat.zero_mod, ite_true,
      abs_neg, abs_one, spike, hd]
    linarith only [h]
  · have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hpos : 0 < (p:ℝ) - 1 := by linarith
    have hne := mt Nat.dvd_of_mod_eq_zero hd
    simp only [loc, zero_mul, Nat.zero_mod, ite_eq_right hne,
      abs_of_pos (by positivity : 0 < 1/((p:ℝ)-1)), spike, ite_eq_right hd, add_zero, mul_one]
    apply pow_le_pow_left₀ (by positivity)
    refine add_le_add_right ?_ _
    field_simp
    linarith only [hp']

private lemma model_fourth (Q x : ℕ) :
    (model Q x (0,0))^4 ≤ (majorant Q 2)^4 * bumps Q x := by
  have habs : (model Q x (0,0))^4 = |model Q x (0,0)|^4 :=
    by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [habs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (model_abs_product Q x) 4).trans ?_
  unfold majorant bumps
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun p _ => by positivity)
    (fun p hp => loc_fourth (mem_Icc.mp (mem_filter.mp hp).1).1 x)

private lemma spike_subset {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (x : ℕ) :
    (∏ p ∈ s, spike x p) =
      if (∏ p ∈ s, p) ∣ x then (15:ℝ)^s.card else 0 := by
  by_cases hd : (∏ p ∈ s, p) ∣ x
  · rw [ite_eq_left hd, ← prod_const]
    refine prod_congr rfl fun p hp => ?_
    exact ite_eq_left (dvd_trans (dvd_prod_of_mem id hp) hd)
  · have ht : ¬ ∀ p ∈ s, p ∣ x :=
      fun h => hd (prod_primes_dvd x (fun p hp => (hs p hp).prime) h)
    push Not at ht
    obtain ⟨p, hp, hn⟩ := ht
    rw [ite_eq_right hd]
    exact prod_eq_zero hp (ite_eq_right hn)

private lemma spike_mean {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (N : ℕ) :
    (∑ x ∈ (range N.succ).filter (· ≠ 0), ∏ p ∈ s, spike x p) ≤
      (N:ℝ) * ∏ p ∈ s, (15:ℝ)/p := by
  simp_rw [spike_subset hs]
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, Nat.card_multiples',
    prod_div_distrib, prod_const, ← Nat.cast_prod]
  refine (mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)).trans ?_
  exact le_of_eq (by ring)

private lemma bumps_mean (Q N : ℕ) :
    (∑ x ∈ (range N.succ).filter (· ≠ 0), bumps Q x) ≤ (N:ℝ) * majorant Q 15 := by
  unfold bumps majorant
  simp_rw [prod_one_add]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun s hs => spike_mean (fun p hp => ?_) N
  exact (mem_filter.mp (mem_powerset.mp hs hp)).2

private lemma model_mean (Q N : ℕ) :
    (∑ x ∈ (range N.succ).filter (· ≠ 0), (model Q x (0,0))^4) ≤
      (N:ℝ) * ((majorant Q 2)^4 * majorant Q 15) := by
  refine (sum_le_sum (fun x _ => model_fourth Q x)).trans ?_
  rw [← mul_sum, mul_left_comm (N:ℝ)]
  exact mul_le_mul_of_nonneg_left (bumps_mean Q N) (by positivity)

-- The square-root induction follows our FB05 bound for squarefree weights.
private def reciprocalSum (n : ℕ) : ℝ := ∑ p ∈ smallPrimes n, 1/(p:ℝ)

private lemma prime_subset {m n : ℕ} (h : m ≤ n) : smallPrimes m ⊆ smallPrimes n := by
  intro p hp
  obtain ⟨hi, hpr⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu.trans h⟩, hpr⟩

private lemma reciprocal_increment {m n : ℕ} (h : m ≤ n) :
    reciprocalSum n - reciprocalSum m ≤ ∑ p ∈ (Icc m n).filter Nat.Prime, 1/(p:ℝ) := by
  unfold reciprocalSum
  rw [← sum_sdiff_eq_sub (prime_subset h)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
  intro p hp
  obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
  obtain ⟨hi, hpr⟩ := mem_filter.mp h₁
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  have hn : ¬ p ≤ m := fun hm => h₂ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hm⟩, hpr⟩)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(not_le.mp hn).le, hu⟩, hpr⟩

private lemma sqrt_cover {n : ℕ} (h : 3 ≤ n.sqrt) : n ≤ n.sqrt^6 := by
  have h₂ : n.sqrt.succ ≤ n.sqrt^2 := by
    rw [sq]
    have := Nat.mul_le_mul_right n.sqrt h
    omega
  calc
    _ ≤ n.sqrt.succ^2 := (Nat.lt_succ_sqrt' n).le
    _ ≤ (n.sqrt^2)^2 := Nat.pow_le_pow_left h₂ _
    _ = n.sqrt^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

private lemma loglog_gap {m n : ℕ} (hm : 3 ≤ m) (hL : 2 ≤ log m) (hmn : m^2 ≤ n) :
    1/(log m)^2 ≤ log (log n) - log (log m) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hl : 0 < log m := by linarith
  have hx := Real.log_le_log (by positivity : 0 < (m:ℝ)^2)
    (show (m:ℝ)^2 ≤ n by exact_mod_cast hmn)
  rw [Real.log_pow, Nat.cast_ofNat] at hx
  have hy := Real.log_le_log (by positivity) hx
  rw [Real.log_mul (by norm_num) hl.ne'] at hy
  have hu : 1/(log m)^2 ≤ 1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hL]
  linarith only [hu, hy, Real.log_two_gt_d9]

-- Each step covers the primes from the square root to the current endpoint.
private lemma reciprocal_bound (hh : FB.Harmonic) :
    ∀ᶠ n : ℕ in atTop, reciprocalSum n ≤ 3 * log (log n) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((eventually_ge_atTop 3).and (ht.eventually (eventually_ge_atTop 2))).and hh)
  have aux (n : ℕ) (hn : N ≤ n) :
      reciprocalSum n ≤ reciprocalSum (N^2) + 2 * log (log n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨⟨hn₃, hL⟩, _⟩ := hN n hn
      by_cases h : n ≤ N^2
      · have hs : reciprocalSum n ≤ reciprocalSum (N^2) :=
          sum_le_sum_of_subset_of_nonneg (prime_subset h) fun p _ _ => by positivity
        have hll := Real.log_nonneg (by linarith only [hL] : 1 ≤ log n)
        linarith only [hs, hll]
      have hNm := Nat.le_sqrt'.mpr (not_le.mp h).le
      obtain ⟨⟨hm, hLm⟩, hstep⟩ := hN n.sqrt hNm
      have hsmall := ih n.sqrt (Nat.sqrt_lt_self (by omega)) hNm
      have h₁ := (abs_le.mp (hstep n (Nat.sqrt_le_self n) (sqrt_cover hm))).2
      have h₂ := loglog_gap hm hLm (Nat.sqrt_le' n)
      have h₃ := reciprocal_increment (Nat.sqrt_le_self n)
      linarith only [hsmall, h₁, h₂, h₃]
  have htt : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop N,
    htt.eventually (eventually_ge_atTop (reciprocalSum (N^2)))] with n hn hll
  change reciprocalSum (N^2) ≤ log (log n) at hll
  linarith only [aux n hn, hll]

private lemma maj_exp (Q : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    majorant Q a ≤ exp (a * reciprocalSum Q) := by
  unfold majorant reciprocalSum
  simp_rw [mul_sum, mul_one_div]
  exact Real.prod_one_add_le_exp_sum _ (fun p => by positivity)

private lemma combined_bound : ∀ᶠ Q : ℕ in atTop,
    (majorant Q 2)^4 * majorant Q 15 ≤ (log Q)^69 := by
  filter_upwards [reciprocal_bound FB.prime_harmonic, eventually_gt_atTop 1] with Q hQ h
  have hl : 0 < log Q := Real.log_pos (by exact_mod_cast h)
  have hmaj (a : ℝ) (ha : 0 ≤ a) : 0 ≤ majorant Q a :=
    prod_nonneg fun p _ => by positivity
  calc
    _ ≤ exp (2 * reciprocalSum Q)^4 * exp (15 * reciprocalSum Q) :=
      mul_le_mul (pow_le_pow_left₀ (hmaj 2 (by norm_num)) (maj_exp Q 2 (by norm_num)) _)
        (maj_exp Q 15 (by norm_num)) (hmaj 15 (by norm_num)) (by positivity)
    _ ≤ exp ((69:ℕ) * log (log Q)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      linarith only [hQ]
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hl]

private lemma log_two_mul {X : ℕ} (hx : 2 ≤ X) : log (2*X) ≤ 2 * log X := by
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ X by exact_mod_cast hx)
  linarith only [hl]

private lemma log_saving (k : ℕ) (a : ℝ) (ha₀ : 0 < a) : ∀ᶠ u : ℝ in atTop, (a * log u)^k ≤ u := by
  have hs := (isLittleO_log_rpow_rpow_atTop ((k:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1)).bound (show (0:ℝ) < 1/a^k by positivity)
  filter_upwards [hs, eventually_ge_atTop 1] with u hu h
  have hp := Real.log_nonneg h
  have ha : (log u)^k ≤ 1/a^k * u := by
    simpa only [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (zero_le_one.trans h),
      Real.norm_of_nonneg (pow_nonneg hp k)] using hu
  rw [mul_pow, mul_comm]
  rw [one_div, inv_mul_eq_div] at ha
  exact (le_div_iff₀ (by positivity)).mp ha

private lemma small_majorant : ∀ᶠ X : ℕ in atTop,
    (majorant (limitQ X) 2)^4 * majorant (limitQ X) 15 ≤ 2 * (log X)^4 := by
  have hu : Tendsto (fun X : ℕ => log (2*X)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
  have hQ : Tendsto limitQ atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : 240 ≠ 0)).comp hu)
  have hl : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hQ.eventually combined_bound, hQ.eventually (eventually_ge_atTop 1),
    hu.eventually (log_saving 69 240 (by norm_num)), hu.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2] with X hc hp hs h₁ h₂ hx
  change 1 ≤ log (2*X) at h₁
  change 1 ≤ log X at h₂
  have hpow : (limitQ X:ℝ) ≤ (log (2*X))^240 := Nat.floor_le (by positivity)
  have hlog := Real.log_le_log (show 0 < (limitQ X:ℝ) by exact_mod_cast hp) hpow
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  refine hc.trans ((pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 69).trans (hs.trans ?_))
  exact (log_two_mul hx).trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ h₂ (by decide : 4 ≠ 0)) (by norm_num))

-- Exclude zero before averaging the divisor indicators.
private def modelPower (Q x : ℕ) : ℝ :=
  if x ≠ 0 then (model Q x (0,0))^4 else 0

private lemma modelPower_nonneg (Q x : ℕ) : 0 ≤ modelPower Q x := by
  unfold modelPower
  split <;> positivity

private lemma sum_modelPower {X Q : ℕ}
    (h : (majorant Q 2)^4 * majorant Q 15 ≤ 2 * (log X)^4) :
    (∑ z : Z X, modelPower Q z.val) ≤ ((4*X+1:ℕ):ℝ) * (2 * (log X)^4) := by
  have hi : (univ : Finset (Z X)).image ZMod.val ⊆ range (4*X+1) := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr z.val_lt
  calc
    _ = ∑ x ∈ (univ : Finset (Z X)).image ZMod.val, modelPower Q x :=
      (sum_image (ZMod.val_injective _).injOn).symm
    _ ≤ ∑ x ∈ range (4*X+1), modelPower Q x :=
      sum_le_sum_of_subset_of_nonneg hi fun x _ _ => modelPower_nonneg Q x
    _ = ∑ x ∈ (range (4*X+1)).filter (· ≠ 0), (model Q x (0,0))^4 := by
      rw [sum_filter]
      rfl
    _ ≤ ((4*X:ℕ):ℝ) * ((majorant Q 2)^4 * majorant Q 15) := model_mean Q _
    _ ≤ ((4*X:ℕ):ℝ) * (2 * (log X)^4) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

private lemma sub_fourth {a c : ℝ} (ha : |a| ≤ c) (b : ℝ) :
    (a-b)^4 ≤ 16 * (c^4 + b^4) := by
  have h := abs_sub a b
  rw [← abs_of_nonneg (by positivity : 0 ≤ (a-b)^4), abs_pow]
  by_cases hb : |b| ≤ c
  · refine (pow_le_pow_left₀ (abs_nonneg _) (show |a-b| ≤ 2*c by linarith only [h,ha,hb]) 4).trans ?_
    linarith only [show 0 ≤ b^4 by positivity]
  · refine (pow_le_pow_left₀ (abs_nonneg _) (show |a-b| ≤ 2*|b| by linarith only [h,ha,hb]) 4).trans ?_
    rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ b^4)]
    linarith only [show 0 ≤ c^4 by positivity]

private lemma signal_power {X : ℕ} (hx : 2 ≤ X) (z : Z X) :
    (signal X z)^4 ≤ 16 * ((2 * log X)^4 + modelPower (limitQ X) z.val) := by
  unfold signal
  split
  next hz =>
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
    have hp : 0 < z.val := by omega
    rw [modelPower, ite_eq_left hp.ne']
    apply sub_fourth
    split
    · rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
      refine (Real.log_le_log (by positivity) ?_).trans (log_two_mul hx)
      exact_mod_cast h₂
    · rw [abs_zero]
      positivity
  · rw [zero_pow (by decide : 4 ≠ 0)]
    have hm := modelPower_nonneg (limitQ X) z.val
    positivity

theorem moment : Moment := by
  refine ⟨288, by norm_num, ?_⟩
  filter_upwards [small_majorant, eventually_ge_atTop 2] with X hs hx
  rw [fourth, Fintype.expect_eq_sum_div_card, ZMod.card]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (sum_le_sum fun z _ => signal_power hx z).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ZMod.card]
  have hm := sum_modelPower hs
  linarith only [hm]

end Rect
end
