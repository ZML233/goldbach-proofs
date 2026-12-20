import Conjectures.Goldbach.BuchstabD1aMultibandL2c.LowFull

/- The unmarked lower bound needs no preliminary sieve. Its entire
   modulus support is below the GRH small-modulus cutoff.

   The prime-power comparison is adapted
   from PortWangSieveS1BaseCountLowerPremise/{Combination,Prefixes}.lean
   (Goldbach-Proofs contributors, Apache-2.0). -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI (rosserArithmeticWeight rosserArithmeticWeight_support
  rosserArithmeticWeight_abs_le_one rosser_divisor_sum_sandwich rosser_lower_density
  oddModuli oddTotientMass HasPrimeSupport divisorSum sieveSetIndicator)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open private WangSieve.prime_divisor_sum from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes
open private WangSieve.nonprime_sum from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes

private def rootD (N : ℕ) := ⌊(N:ℝ)^(4988/10000:ℝ)⌋₊
private def rootW (N : ℕ) := rosserArithmeticWeight (primeSet (7/100) N) (rootD N) false

private theorem root_support {N d : ℕ} (h : rootW N d ≠ 0) :
    Odd d ∧ d ≤ rootD N ∧ Nat.Coprime N d := by
  have hs (m : ℕ) (hm : rootW N m ≠ 0) :=
    rosserArithmeticWeight_support (primeSet (7/100) N) (rootD N) false
      (fun _ hp => ⟨(primeSet_mem.mp hp).1,(primeSet_mem.mp hp).2.1⟩) hm
  have hp : HasPrimeSupport (primeSet (7/100) N) (rootW N) :=
    fun m hm => (hs m hm).2.2.2
  exact ⟨(hs d h).2.1,(hs d h).2.2.1.le,
    prime_support_coprime (fun _ hq => (primeSet_mem.mp hq).2.2.1) hp h⟩

private theorem root_distribution (hgrh : DirichletGRH) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (N:ℝ) * oddTotientMass (rootD N) (rootW N) - e * base N ≤
        FIGold.upperSum N (rootW N) := by
  filter_upwards [low_any hgrh he,eventually_ge_atTop 1] with N h hN hev
  have hD : rootD N ≤ ⌊(N:ℝ)^(499/1000:ℝ)⌋₊ := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1:ℝ) ≤ N) (by norm_num))
  have h₁ := h hev _ hD (rootW N) (rosserArithmeticWeight_abs_le_one _ _ _)
    (fun _ hw => root_support hw)
  linarith only [(abs_le.mp h₁).1]

private theorem root_pointwise :
    ∀ᶠ N : ℕ in atTop, ∀ m ≠ 0,
      divisorSum (rootW N) m ≤ sieveSetIndicator (primeSet (7/100) N) m := by
  filter_upwards [cut_level (by norm_num : (0:ℝ) ≤ 7/100) zero_lt_one
    (by norm_num : (7:ℝ)/100*1 < 4988/10000),
    (floor_power_tendsto (by norm_num : (0:ℝ) < 4988/10000)).eventually_ge_atTop 2]
    with N hc hd m hm
  rw [div_one, Real.rpow_one] at hc
  have hD (p) (hp : p ∈ primeSet (7/100) N) : p < rootD N :=
    (Nat.cast_lt (α := ℝ)).mp ((primeSet_mem.mp hp).2.2.2.trans_lt hc)
  exact (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (primeSet_mem.mp hp).1) hD hd).1

private theorem root_term {N n : ℕ} (hn : n ∈ Ico 1 N)
    (hs : ∀ m ≠ 0, divisorSum (rootW N) m ≤ sieveSetIndicator (primeSet (7/100) N) m) :
    vonMangoldt n * divisorSum (rootW N) (N-n) ≤
      (if n ∈ primeInputs N then Real.log n * sieveSetIndicator (primeSet (7/100) N) (N-n) else 0) +
        (if n.Prime ∧ n ∣ N then Real.log n else 0) +
        (if ¬n.Prime then vonMangoldt n else 0) := by
  have hlt := (mem_Ico.mp hn).2
  have h := hs _ (Nat.sub_ne_zero_of_lt hlt)
  have h1 : divisorSum (rootW N) (N-n) ≤ 1 := h.trans (by unfold sieveSetIndicator; split <;> norm_num)
  by_cases hp : n.Prime
  · have hl := Real.log_natCast_nonneg n
    rw [vonMangoldt_apply_prime hp]
    by_cases hd : n ∣ N
    · simpa [primeInputs,hp,hd] using mul_le_of_le_one_right hl h1
    simpa [primeInputs,hp,hd,hlt] using mul_le_mul_of_nonneg_left h hl
  simpa [primeInputs,hp] using mul_le_of_le_one_right vonMangoldt_nonneg h1

private theorem root_upper :
    ∀ᶠ N : ℕ in atTop, FIGold.upperSum N (rootW N) ≤
      sifted primeInputs (fun _ _ => 1) N + Real.log N + 2 * Real.sqrt N * Real.log N := by
  filter_upwards [root_pointwise,eventually_gt_atTop 0] with N hs hN
  have h := sum_le_sum (s := (Ico 1 N).filter Odd)
    (fun n hn => root_term (mem_filter.mp hn).1 hs)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter] at h
  refine h.trans (add_le_add (add_le_add ?_ (WangSieve.prime_divisor_sum hN))
    (WangSieve.nonprime_sum hN))
  simp only [sifted,mul_one]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro p _ _
    apply mul_nonneg (Real.log_natCast_nonneg _)
    unfold sieveSetIndicator
    split <;> norm_num

private theorem root_error {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop,
      Real.log N + 2 * Real.sqrt N * Real.log N ≤ e * base N := by
  have hlog : ∀ᶠ N : ℕ in atTop, Real.log N ^ 2 ≤ e/6 * Real.sqrt N := by
    have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
      (by positivity : 0 < e/6)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ho] with N hn
    rw [Real.sqrt_eq_rpow]
    simp only [Real.rpow_two,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1:ℝ)/2))] at hn
    exact (le_abs_self _).trans hn
  filter_upwards [hlog,eventually_gt_atTop 1] with N hs hN
  have ho : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hr : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt ho
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [base, ← mul_div_assoc, le_div_iff₀ hl]
  calc
    _ = (1 + 2 * Real.sqrt N) * Real.log N ^ 2 := by ring
    _ ≤ 3 * Real.sqrt N * (e/6 * Real.sqrt N) :=
      mul_le_mul (by linarith) hs (sq_nonneg _) (by positivity)
    _ = e * ((1/2) * N) := by
      rw [show 3 * Real.sqrt N * (e/6 * Real.sqrt N) = e*(1/2*Real.sqrt N ^ 2) by ring,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sing_half N) (Nat.cast_nonneg _)) he.le

private theorem root_main {K : ℝ}
    (hK : K < densityLimit (7/100) * suzukiContinuousLowerFactor (57/8)) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ N : ℕ in atTop, (K+2*e)*base N ≤
      (N:ℝ) * oddTotientMass (rootD N) (rootW N) := by
  let D := densityLimit (7/100)
  let F := suzukiContinuousLowerFactor (57/8)
  have hd : 0 < D := by unfold D densityLimit; positivity
  let e := (D*F-K)/(D+4)
  have he : 0 < e := div_pos (sub_pos.mpr hK) (by positivity)
  have heq : e*(D+4) = D*F-K := div_mul_cancel₀ _ (by positivity)
  have hg : K+2*e < D*(F-e) := by linarith only [he,heq]
  have hlim := (densityRatio_tendsto (by norm_num : (0:ℝ) < 7/100) (by norm_num)).mul_const (F-e)
  refine ⟨e,he,?_⟩
  filter_upwards [hlim.eventually_const_le hg,eventually_gt_atTop 1,
    cut_level (by norm_num : (0:ℝ) ≤ 7/100) (by norm_num : (0:ℝ) < 57/8)
      (by norm_num : (7:ℝ)/100*(57/8) < 4988/10000),
    (floor_power_tendsto (by norm_num : (0:ℝ) < 4988/10000)).eventually
      (rosser_lower_density (by norm_num : (2:ℝ) ≤ 57/8) he)] with N hrate hN hcut hmass
  have hp (p) (h : p ∈ primeSet (7/100) N) : p.Prime ∧ 2 < p := by
    obtain ⟨hpr,ho,_⟩ := primeSet_mem.mp h
    exact ⟨hpr,lt_of_le_of_ne hpr.two_le (by rintro rfl; exact (by decide : ¬Odd (2:ℕ)) ho)⟩
  have h := hmass _ hp (fun _ h => Nat.lt_ceil.mpr ((primeSet_mem.mp h).2.2.2.trans_lt hcut))
  refine (mul_le_mul_of_nonneg_right hrate (base_pos universal_half hN).le).trans ?_
  rw [mul_right_comm _ (F-e),densityRatio_eq hN,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem root_of_price (hgrh : DirichletGRH) {K : ℝ}
    (hK : K < densityLimit (7/100) * suzukiContinuousLowerFactor (57/8)) :
    ∀ᶠ N : ℕ in atTop, Even N → K * base N ≤ sifted primeInputs (fun _ _ => 1) N := by
  obtain ⟨e,he,hmain⟩ := root_main hK
  filter_upwards [hmain,root_distribution hgrh he,root_upper,root_error he]
    with N hm hd hu he' hN
  linarith only [hm,hd hN,hu,he']

theorem root (hgrh : DirichletGRH) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (16041645 / 1000000 : ℝ) * base N ≤ sifted primeInputs (fun _ _ => 1) N :=
  root_of_price hgrh root_price

end L2cCurve
end
