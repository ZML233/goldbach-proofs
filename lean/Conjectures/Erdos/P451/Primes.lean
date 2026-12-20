import Conjectures.Erdos.P451.Defs

/-!
Prime products for Erdős 451. A weighted term of the binomial expansion
controls the product in the interval of length at most δ k.
-/

noncomputable section

namespace Erdos451

open Filter Finset Real

private lemma prime_band_mem {k p : ℕ} (hp : p ∈ band k) :
    p.Prime ∧ k < p ∧ p < 2 * k := by
  obtain ⟨hint, hprime⟩ := mem_filter.mp hp
  exact ⟨hprime, mem_Ioo.mp hint⟩

private lemma band_product_le_choose {k m : ℕ} {P : Finset ℕ}
    (hP : P ⊆ band k) (hm : m ≤ k) (hend : ∀ p ∈ P, p ≤ k + m) :
    pp P ≤ (k + m).choose m := by
  apply Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_left m k))
  unfold pp
  refine Finset.prod_primes_dvd _ (fun p hp => (prime_band_mem (hP hp)).1.prime) ?_
  intro p hp
  obtain ⟨hprime, hkp, _⟩ := prime_band_mem (hP hp)
  exact hprime.dvd_choose (hm.trans_lt hkp) (by omega) (hend p hp)

private lemma weighted_band_log {k m : ℕ} {P : Finset ℕ}
    (hP : P ⊆ band k) (hm : m ≤ k) (hend : ∀ p ∈ P, p ≤ k + m)
    {u : ℝ} (hu : 0 < u) :
    log (pp P : ℝ) ≤ 2 * (k : ℝ) * u + (m : ℝ) * |log u| := by
  have hpos : 0 < pp P := by
    unfold pp
    exact Finset.prod_pos fun p hp => (prime_band_mem (hP hp)).1.pos
  have hw : u ^ m * (pp P : ℝ) ≤ (u + 1) ^ (k + m) := by
    calc
      _ ≤ u ^ m * ((k + m).choose m : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu.le m)
        exact_mod_cast band_product_le_choose hP hm hend
      _ ≤ _ := by
        rw [add_pow]
        simp only [one_pow, mul_one]
        exact Finset.single_le_sum (f := fun j => u ^ j * ((k + m).choose j : ℝ))
          (fun j _ => by positivity) (mem_range.mpr (by omega))
  have hlog := Real.log_le_log (by positivity) hw
  rw [Real.log_mul (pow_ne_zero m hu.ne') (Nat.cast_ne_zero.mpr hpos.ne'),
    Real.log_pow, Real.log_pow, Nat.cast_add] at hlog
  have hlogu : log (u + 1) ≤ u := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < u + 1 by positivity)
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast hm
  have hupper : ((k : ℝ) + m) * log (u + 1) ≤ 2 * k * u := by
    calc
      _ ≤ ((k : ℝ) + m) * u := mul_le_mul_of_nonneg_left hlogu (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hmk]) hu.le
  have herror := mul_le_mul_of_nonneg_left (neg_le_abs (log u)) (Nat.cast_nonneg (α := ℝ) m)
  linarith only [hlog, hupper, herror]

private lemma card_log_le_twice_log_pp {k : ℕ} {P : Finset ℕ} (hk : 2 ≤ k)
    (hP : P ⊆ band k) :
    (P.card : ℝ) * log (2 * (k : ℝ)) ≤ 2 * log (pp P : ℝ) := by
  have hn : ∀ p ∈ P, (p : ℝ) ≠ 0 := by
    intro p hp
    exact_mod_cast (prime_band_mem (hP hp)).1.ne_zero
  unfold pp
  rw [Nat.cast_prod, Real.log_prod hn, Finset.mul_sum]
  calc
    _ = ∑ _p ∈ P, log (2 * (k : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hkp := (prime_band_mem (hP hp)).2.1.le
      have hsq : 2 * (k : ℝ) ≤ (p : ℝ) ^ 2 := by
        rw [sq]
        exact_mod_cast Nat.mul_le_mul (hk.trans hkp) hkp
      have hk0 : 0 < k := by omega
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hsq

theorem prime_bands (α : ℝ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ k : ℕ in atTop,
      log (pp (smallBand k δ) : ℝ) ≤ α * k ∧
      log (pp (largeBand k δ) : ℝ) ≤ 8 * k ∧
      ((largeBand k δ).card : ℝ) * log (2 * (k : ℝ)) ≤ 16 * k := by
  let u := α / 4
  have hu : 0 < u := div_pos hα (by norm_num)
  let δ := min (1 / 2 : ℝ) ((α / 2) / (|log u| + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδα : δ * |log u| ≤ α / 2 := by
    calc
      _ ≤ δ * (|log u| + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < |log u| + 1)).mp (min_le_right _ _)
  refine ⟨δ, hδ, hδ1, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hL : largeBand k δ ⊆ band k := filter_subset _ _
  have hQ : log (pp (largeBand k δ) : ℝ) ≤ 8 * k := by
    have hend : ∀ p ∈ largeBand k δ, p ≤ k + k := by
      intro p hp
      have := (prime_band_mem (hL hp)).2.2
      omega
    have hb := weighted_band_log hL le_rfl hend (u := 1) zero_lt_one
    simp only [log_one, abs_zero, mul_zero, add_zero, mul_one] at hb
    linarith only [hb, hk0]
  refine ⟨?_, hQ, (card_log_le_twice_log_pp hk hL).trans (by linarith only [hQ])⟩
  let m := ⌊δ * (k : ℝ)⌋₊
  have hm : (m : ℝ) ≤ δ * k := Nat.floor_le (mul_nonneg hδ.le hk0)
  have hmk : m ≤ k := by
    have h : (m : ℝ) ≤ k := hm.trans (mul_le_of_le_one_left hk0 hδ1.le)
    exact_mod_cast h
  have hS : smallBand k δ ⊆ band k := filter_subset _ _
  have hend : ∀ p ∈ smallBand k δ, p ≤ k + m := by
    intro p hp
    have hsub : p - k ≤ m := by
      apply Nat.le_floor
      rw [Nat.cast_sub (prime_band_mem (hS hp)).2.1.le]
      exact (mem_filter.mp hp).2.le
    omega
  have hcost : (m : ℝ) * |log u| ≤ α / 2 * k := by
    calc
      _ ≤ δ * k * |log u| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
      _ = δ * |log u| * k := mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hδα hk0
  apply (weighted_band_log hS hmk hend hu).trans
  unfold u at hcost ⊢
  linarith only [hcost]

end Erdos451
