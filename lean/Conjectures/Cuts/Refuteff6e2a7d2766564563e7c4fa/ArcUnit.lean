import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcUnitBounds
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ResidueCount

/-! Removing the prime divisors above K^500. Each additional prime changes
the normalizing product and can erase at most J / p + 1 terms. -/

namespace GN06.Arc

open Finset GN06.ColumnGraph GN06.ColumnGraph.Concrete
noncomputable section

variable {M K j d p : ℕ}

private def hit (p : ℕ) (z : ℤ) : ℝ := if (p : ℤ) ∣ z then 1 else 0

private theorem hit_nonneg (p : ℕ) (z : ℤ) : 0 ≤ hit p z := by
  unfold hit
  split <;> norm_num

private def hits (M K d : ℕ) (z : ℤ) : ℝ :=
  ∑ p ∈ omitted M K d, hit p z

private theorem hits_nonneg (M K d : ℕ) (z : ℤ) : 0 ≤ hits M K d z :=
  sum_nonneg fun _ _ => hit_nonneg _ _

private theorem hits_ge_one {z : ℤ} (hp : p ∈ omitted M K d) (hv : (p : ℤ) ∣ z) :
    1 ≤ hits M K d z := by
  have h : (1 : ℝ) = hit p z := (ite_eq_left hv).symm
  rw [h]
  exact single_le_sum (f := fun q => hit q z) (fun _ _ => hit_nonneg _ _) hp

private theorem sum_hit (hK : 2^160 ≤ K) (hp : p ∈ omitted M K d) (J r : ℕ) :
    ∑ t ∈ range J, hit p ((r : ℤ) + (M : ℤ)*t) ≤ (J : ℝ) / (K : ℝ)^500 + 1 := by
  obtain ⟨hpr,hm,_⟩ := omitted_spec hp
  obtain ⟨a,_,ha⟩ := ResidueMask.cover hpr hm (r : ℤ)
  let S := (range J).filter fun t : ℕ => (p : ℤ) ∣ (r : ℤ) + (M : ℤ)*t
  have hc : S.card ≤ J/p+1 := by
    refine le_trans ?_ (ResidueMask.quotient_bound p J (a : ℤ))
    apply card_le_card_of_injOn (fun t : ℕ => (t : ℤ))
    · intro t ht
      obtain ⟨ht,hv⟩ := mem_filter.mp ht
      have hlt := mem_range.mp ht
      have hi : (0 : ℤ) ≤ t ∧ (t : ℤ) ≤ (J : ℤ) - 1 := by omega
      exact mem_filter.mpr ⟨mem_Icc.mpr hi, ha t hv⟩
    · intro x _ y _ hxy
      exact Int.ofNat_injective hxy
  have hd : ((J/p : ℕ) : ℝ) ≤ (J : ℝ) / p := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hpr.pos)).mpr
    exact_mod_cast Nat.div_mul_le_self J p
  have hdiv : (J : ℝ) / p ≤ (J : ℝ) / (K : ℝ)^500 := by
    simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left (omitted_recip hK hp) (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
  calc
    _ = (S.card : ℝ) := by
      unfold hit S
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((J/p : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    _ ≤ _ := add_le_add_left (hd.trans hdiv) _

private theorem sum_hits (hd : 0 < d) (hK : 2^160 ≤ K) (hdK : d ≤ 2^(2*K)) (J r : ℕ) :
    ∑ t ∈ range J, hits M K d ((r : ℤ) + (M : ℤ)*t) ≤
      2 * (K : ℝ) * ((J : ℝ) / (K : ℝ)^500 + 1) := by
  unfold hits
  rw [sum_comm]
  have hsize : ((omitted M K d).card : ℝ) ≤ 2 * (K : ℝ) := by
    exact_mod_cast omitted_card (M := M) hd hdK
  calc
    _ ≤ ∑ _ ∈ omitted M K d, ((J : ℝ) / (K : ℝ)^500 + 1) :=
      sum_le_sum fun _ hp => sum_hit hK hp J r
    _ = (omitted M K d).card * ((J : ℝ) / (K : ℝ)^500 + 1) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)

private theorem model_difference (hd : 0 < d) (hj : 5 ≤ j) (hK : 2^160 ≤ K)
    (hdK : d ≤ 2^(2*K)) (hp : ∀ p ∈ primes M K, 2^j ≤ p ∧ p < 2^(1024*j))
    (z : ℤ) :
    |PrimeWeights.G (extra M d) z - PrimeWeights.G (common M K d) z| ≤
      (2 : ℝ)^161 * (2 / (K : ℝ)^499 + hits M K d z) := by
  let s := ∏ p ∈ extra M d, (1 - 1 / (p : ℝ))⁻¹
  let c := ∏ p ∈ omitted M K d, (1 - 1 / (p : ℝ))
  have hs : 0 ≤ s ∧ s ≤ (2 : ℝ)^161 := extra_normalization hd hj hK hdK hp
  have hc : 1 / 2 ≤ c ∧ c ≤ 1 ∧ 1 - c ≤ 2 / (K : ℝ)^499 :=
    omitted_product hd hK hdK
  have he : (∏ p ∈ common M K d, (1 - 1 / (p : ℝ))⁻¹) = s*c :=
    common_normalization_eq hd
  have hh := hits_nonneg M K d z
  unfold PrimeWeights.G
  by_cases ht : ∀ p ∈ common M K d, ¬(p : ℤ) ∣ z
  · rw [ite_eq_left ht, he]
    by_cases ha : ∀ p ∈ extra M d, ¬(p : ℤ) ∣ z
    · rw [ite_eq_left ha]
      change |s - s*c| ≤ _
      have hn := sub_nonneg.mpr hc.2.1
      rw [← mul_one s, mul_assoc s 1 c, one_mul, ← mul_sub, abs_of_nonneg (mul_nonneg hs.1 hn)]
      exact mul_le_mul hs.2 (hc.2.2.trans (le_add_of_nonneg_right hh)) hn (by positivity)
    · rw [ite_eq_right ha, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg hs.1 ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hc.1))]
      obtain ⟨p, hp', hv⟩ : ∃ p ∈ extra M d, (p : ℤ) ∣ z := by
        by_contra! hx
        exact ha hx
      have hu : p ∈ omitted M K d := mem_sdiff.mpr ⟨hp',fun h => ht p h hv⟩
      have hge : 1 ≤ 2 / (K : ℝ)^499 + hits M K d z :=
        (hits_ge_one hu hv).trans (le_add_of_nonneg_left (by positivity))
      exact (mul_le_of_le_one_right hs.1 hc.2.1).trans <|
        hs.2.trans (le_mul_of_one_le_right (by positivity) hge)
  · have ha : ¬ ∀ p ∈ extra M d, ¬(p : ℤ) ∣ z :=
      fun h => ht fun p ht' => h p (common_subset_extra hd ht')
    rw [ite_eq_right ha, ite_eq_right ht, sub_self, abs_zero]
    positivity

private theorem series_norm_bound (J M r : ℕ) (F G : ℤ → ℝ) (ξ : ℝ) :
    ‖series J M r F ξ - series J M r G ξ‖ ≤
      ∑ t ∈ range J, |F ((r : ℤ) + (M : ℤ)*t) - G ((r : ℤ) + (M : ℤ)*t)| := by
  unfold series
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun t _ => ?_
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, phase_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

private theorem collect_loss (x k y : ℝ) (hk : 0 < k) (hy : 0 < y) :
    x * (2 / y) + 2*k*(x / (y*k) + 1) = 4 * (x / y) + 2*k := by
  field_simp
  ring

private theorem loss_le (x k : ℝ) (hx : 0 ≤ x) (hk : 0 ≤ k) :
    (2 : ℝ)^161 * (4*x + 2*k) ≤ (2 : ℝ)^170 * (x+k) := by
  norm_num
  linarith only [hx, hk]

theorem series_extra_common (hd : 0 < d) (hj : 5 ≤ j) (hK : 2^160 ≤ K)
    (hdK : d ≤ 2^(2*K)) (hp : ∀ p ∈ primes M K, 2^j ≤ p ∧ p < 2^(1024*j))
    (J r : ℕ) (ξ : ℝ) :
    ‖series J M r (PrimeWeights.G (extra M d)) ξ -
      series J M r (PrimeWeights.G (common M K d)) ξ‖ ≤
      (2 : ℝ)^170 * ((J : ℝ) / (K : ℝ)^499 + K) := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hK)
  apply (series_norm_bound _ _ _ _ _ _).trans
  calc
    _ ≤ ∑ t ∈ range J, (2 : ℝ)^161 *
          (2 / (K : ℝ)^499 + hits M K d ((r : ℤ) + (M : ℤ)*t)) :=
      sum_le_sum fun _ _ => model_difference hd hj hK hdK hp _
    _ = (2 : ℝ)^161 * ((J : ℝ) * (2 / (K : ℝ)^499) +
          ∑ t ∈ range J, hits M K d ((r : ℤ) + (M : ℤ)*t)) := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    _ ≤ (2 : ℝ)^161 * ((J : ℝ) * (2 / (K : ℝ)^499) +
          2 * (K : ℝ) * ((J : ℝ) / (K : ℝ)^500 + 1)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (sum_hits hd hK hdK J r) _) (by positivity)
    _ = (2 : ℝ)^161 * (4 * ((J : ℝ) / (K : ℝ)^499) + 2 * (K : ℝ)) := by
      rw [pow_succ (K : ℝ) 499, collect_loss _ _ _ hk (by positivity)]
    _ ≤ _ := loss_le _ _ (by positivity) hk.le

end
end GN06.Arc
