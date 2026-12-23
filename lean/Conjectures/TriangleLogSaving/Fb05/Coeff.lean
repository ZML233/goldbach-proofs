import Conjectures.TriangleLogSaving.Fb05.Model
import Conjectures.TriangleLogSaving.Fb13.Harmonic

noncomputable section
namespace Band
open Filter Finset
open Real (log exp)

private lemma prime_floor {p n : ℕ} (hp : p ∈ primes n) : (3:ℝ) ≤ p := by
  exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1

theorem coeff_nonneg {n : ℕ} {s : Finset ℕ} (hs : s ⊆ primes n) : 0 ≤ coeff s := by
  refine prod_nonneg fun p hp => ?_
  exact div_nonneg zero_le_one (by linarith only [prime_floor (hs hp)])

private def reciprocalSum (n : ℕ) : ℝ := ∑ p ∈ primes n, 1/(p:ℝ)

private lemma prime_subset {m n : ℕ} (h : m ≤ n) : primes m ⊆ primes n := by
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

private lemma coeff_sum_exp (n : ℕ) :
    (∑ s ∈ (primes n).powerset, coeff s) ≤ exp (3 * reciprocalSum n) := by
  unfold coeff reciprocalSum
  rw [← prod_one_add, mul_sum]
  refine le_trans ?_ (Real.prod_one_add_le_exp_sum (primes n)
    (f := fun p => 3 * (1/(p:ℝ))) (fun p => by positivity))
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have h : 0 < (p:ℝ) - 2 := by linarith only [prime_floor hp]
    positivity
  · intro p hp
    have h : 0 < (p:ℝ) - 2 := by linarith only [prime_floor hp]
    have hp' : 0 < (p:ℝ) := by linarith only [prime_floor hp]
    refine add_le_add_right ?_ _
    field_simp
    linarith only [prime_floor hp]

private lemma coeff_sum_of_harmonic (hh : FB.Harmonic) :
    ∀ᶠ n : ℕ in atTop, (∑ s ∈ (primes n).powerset, coeff s) ≤ (log n)^20 := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [reciprocal_bound hh, ht.eventually (eventually_ge_atTop 1)] with n hs hl
  change 1 ≤ log n at hl
  have hll := Real.log_nonneg hl
  calc
    _ ≤ exp (3 * reciprocalSum n) := coeff_sum_exp n
    _ ≤ exp ((20:ℕ) * log (log n)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hs,hll]
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hl)]

theorem coeff_total : ∀ᶠ n : ℕ in Filter.atTop,
    (∑ s ∈ (primes n).powerset, coeff s) ≤ (Real.log n)^20 :=
  coeff_sum_of_harmonic FB.prime_harmonic

end Band
end
