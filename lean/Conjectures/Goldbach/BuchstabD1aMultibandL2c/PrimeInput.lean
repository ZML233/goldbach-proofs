import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Root

section
/- The comparison of prime powers follows the treatment in
   PortWangSieveS1BaseCountLowerPremise/Prefixes.lean (Goldbach-Proofs
   contributors, Apache-2.0). Here the absolute value is taken before the
   summation, since a marked divisor sum can have either sign. -/
noncomputable section
namespace L2cAlt
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI (divisorSum oddTotientMass)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open private WangSieve.prime_divisor_sum from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes
open private WangSieve.nonprime_sum from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes

private theorem input_odd {N : ℕ} (he : Even N) :
    ((Ico 1 N).filter Odd).filter (fun n => n ∈ primeInputs N) = primeInputs N := by
  ext n
  rw [mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨hlt,hp,hd⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.pos,mem_range.mp hlt⟩,?_⟩
  rcases hp.eq_two_or_odd' with rfl|ho
  · exact (hd (even_iff_two_dvd.mp he)).elim
  exact ho

private theorem delta_term {N n : ℕ} (hn : n ∈ Ico 1 N)
    {u b : ℝ} (hu : |u| ≤ b) :
    |vonMangoldt n * u - (if n ∈ primeInputs N then Real.log n * u else 0)| ≤
      ((if n.Prime ∧ n ∣ N then Real.log n else 0) +
       (if ¬n.Prime then vonMangoldt n else 0))*b := by
  have hlt := (mem_Ico.mp hn).2
  by_cases hp : n.Prime
  · rw [vonMangoldt_apply_prime hp]
    have hl := Real.log_natCast_nonneg n
    by_cases hd : n ∣ N
    · simpa [primeInputs,hp,hd,abs_mul,abs_of_nonneg hl] using
        mul_le_mul_of_nonneg_left hu hl
    simp [primeInputs,hp,hd,hlt]
  simpa [primeInputs,hp,abs_mul,abs_of_nonneg vonMangoldt_nonneg] using
    mul_le_mul_of_nonneg_left hu (show 0 ≤ vonMangoldt n from vonMangoldt_nonneg)

private theorem weighted_delta {N : ℕ} (hN : 0 < N) (he : Even N)
    {w : ArithmeticFunction ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ m, 0 < m → m ≤ N → |divisorSum w m| ≤ b) :
    |FIGold.upperSum N w -
      ∑ p ∈ primeInputs N, Real.log p * divisorSum w (N-p)| ≤
      (Real.log N + 2 * Real.sqrt N * Real.log N)*b := by
  have h := sum_le_sum (s := (Ico 1 N).filter Odd)
    (fun n hn => delta_term (mem_filter.mp hn).1
      (hw (N-n) (Nat.sub_pos_of_lt (mem_Ico.mp (mem_filter.mp hn).1).2) (Nat.sub_le ..)))
  rw [← sum_mul,sum_add_distrib] at h
  have hm : (∑ p ∈ primeInputs N, Real.log p * divisorSum w (N-p)) =
      ∑ n ∈ Ico 1 N with Odd n,
        if n ∈ primeInputs N then Real.log n * divisorSum w (N-n) else 0 := by
    rw [← sum_filter,input_odd he]
  rw [hm,FIGold.upperSum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (h.trans
    (mul_le_mul_of_nonneg_right (add_le_add (WangSieve.prime_divisor_sum hN)
      (WangSieve.nonprime_sum hN)) hb))

private theorem divisor_uniform {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    {w : ArithmeticFunction ℝ} (hw : ∀ d, |w d| ≤ 1) :
    |divisorSum w m| ≤ (4:ℝ)^16 * (N:ℝ)^(1/4:ℝ) := by
  have hd : (m.divisors.card:ℝ) ≤ (4:ℝ)^16 * (m:ℝ)^(1/4:ℝ) := by
    simpa only [Nat.cast_ofNat,show (2:ℕ)^4 = 16 by decide] using
      card_divisors_le_rpow 4 m (by decide) hm.ne'
  unfold divisorSum
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ m.divisors, (1:ℝ) := sum_le_sum fun d _ => hw d
    _ = (m.divisors.card:ℝ) := by simp
    _ ≤ _ := hd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmN) (by norm_num))
      (by positivity))

private theorem delta_error {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop,
      (Real.log N + 2 * Real.sqrt N * Real.log N) * (c*(N:ℝ)^(1/4:ℝ)) ≤ e*base N := by
  have hlog : ∀ᶠ N : ℕ in atTop,
      Real.log N ^ 2 ≤ e/(6*c) * (N:ℝ)^(1/4:ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/4)).bound
      (by positivity : 0 < e/(6*c))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ho] with N hn
    simp only [Real.rpow_two,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1:ℝ)/4))] at hn
    exact (le_abs_self _).trans hn
  filter_upwards [hlog,eventually_gt_atTop 1] with N hs hN
  have ho : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hr : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt ho
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hp : (0:ℝ) < N := by linarith
  have hh : (N:ℝ)^(1/4:ℝ) * (N:ℝ)^(1/4:ℝ) = Real.sqrt N := by
    rw [← Real.rpow_add hp,show (1:ℝ)/4+1/4=1/2 by norm_num,Real.sqrt_eq_rpow]
  rw [base,← mul_div_assoc,le_div_iff₀ hl]
  calc
    _ = (1 + 2 * Real.sqrt N) * Real.log N ^ 2 * (c*(N:ℝ)^(1/4:ℝ)) := by ring
    _ ≤ 3 * Real.sqrt N * (e/(6*c) * (N:ℝ)^(1/4:ℝ)) * (c*(N:ℝ)^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) hs (sq_nonneg _) (by positivity)) (by positivity)
    _ = e * (1/2 * (Real.sqrt N * ((N:ℝ)^(1/4:ℝ)*(N:ℝ)^(1/4:ℝ)))) := by
      field_simp
      <;> ring
    _ = e * (1/2 * N) := by
      rw [hh,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sing_half N) (Nat.cast_nonneg _)) he.le

theorem prime_transfer {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (T : ℕ) (w : ArithmeticFunction ℝ),
      (∀ d, |w d| ≤ 1) →
      |FIGold.upperSum N w - (N:ℝ) * oddTotientMass T w| ≤ e * base N →
      |(∑ p ∈ primeInputs N, Real.log p * divisorSum w (N-p)) -
        (N:ℝ) * oddTotientMass T w| ≤ 2*e*base N := by
  filter_upwards [delta_error (by norm_num : (0:ℝ) < 4^16) he,
    eventually_gt_atTop 0] with N hd hN
  intro hEven T w hw hmain
  have hdiff := (weighted_delta (w:=w) hN hEven
    (by positivity : 0 ≤ (4:ℝ)^16 * (N:ℝ)^(1/4:ℝ))
    (fun _ hm hmN => divisor_uniform hm hmN hw)).trans hd
  rw [abs_sub_comm] at hdiff
  exact (abs_sub_le _ (FIGold.upperSum N w) _).trans
    ((add_le_add hdiff hmain).trans_eq (by ring))

end L2cAlt
end
end
