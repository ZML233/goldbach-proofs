import Conjectures.Erdos.P451.Defs

/-!
The frequency estimate of Adam Henriksson, Short intervals for the prime
avoidance problem of Erdős (2026), §4, https://zenodo.org/records/25166155.
For the cutoff T, the long geometric sums at heights above T and the
short geometric sums outside the near arc both cost at most H times N/T.
Thus we only need to use the weighted sum once.
-/

noncomputable section
namespace Erdos451
open Filter Finset Real
open scoped Topology

private theorem tail_twice_top : Tendsto (fun k : ℕ => 2 * (k : ℝ)) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_natCast_atTop_atTop

private theorem tail_scale_top : Tendsto scale atTop atTop := by
  have ht : Tendsto (fun k : ℕ => log (2 * (k : ℝ)) / (k : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 1 (by norm_num)).comp tail_twice_top
    apply h.congr'
    filter_upwards with k
    change log (2 * (k : ℝ)) ^ 1 / (1 / 2 * (2 * (k : ℝ)) + 0) = _
    rw [pow_one, add_zero, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  have hr : Tendsto (fun k : ℕ => log (2 * (k : ℝ)) / (k : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [tail_twice_top.eventually_gt_atTop 1, eventually_gt_atTop 0] with k hk hk0
    exact div_pos (log_pos hk) (Nat.cast_pos.mpr hk0 : 0 < (k : ℝ))
  change Tendsto (fun k : ℕ => (k : ℝ) / log (2 * (k : ℝ))) atTop atTop
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hr

private theorem tail_scalar (C η ρ : ℝ) (hC : 0 < C) (hη : 0 < η)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (B : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      (C + 1) * scale k ≤ η * k ∧
      exp (-(scale k)) + (B : ℝ) * ρ ^ (η * scale k) < 1 := by
  have hd : Tendsto (fun k => exp (-(scale k))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tail_scale_top)
  have he : Tendsto (fun k => ρ ^ (η * scale k)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_rpow_atTop_of_base_lt_one ρ (by linarith) hρ1).comp
      ((tendsto_const_mul_atTop_of_pos hη).mpr tail_scale_top)
  have hr : Tendsto (fun k => exp (-(scale k)) + (B : ℝ) * ρ ^ (η * scale k))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, add_zero] using hd.add (he.const_mul (B : ℝ))
  filter_upwards [(tendsto_log_atTop.comp tail_twice_top).eventually_ge_atTop ((C + 1) / η),
    hr.eventually (gt_mem_nhds zero_lt_one)] with k hk hsmall
  change (C + 1) / η ≤ log (2 * (k : ℝ)) at hk
  have hlog : 0 < log (2 * (k : ℝ)) := lt_of_lt_of_le (by positivity) hk
  refine ⟨?_, hsmall⟩
  rw [scale, ← mul_div_assoc, div_le_iff₀ hlog]
  calc
    _ ≤ log (2 * (k : ℝ)) * η * k :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hk) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem tail_sum {ι : Type} [Fintype ι] [DecidableEq ι] [Zero ι]
    (H g : ι → ℝ) (a u : ι → ℂ) (N T r δ : ℝ) (B : ℕ)
    (hN : 0 < N) (hT : 0 < T) (hr : 0 ≤ r)
    (hH : ∀ i, 1 ≤ H i)
    (hcard : (univ.filter fun i => H i ≤ T ∧ g i ≤ δ).card ≤ B)
    (ha : ∀ i, i ≠ 0 → g i ≤ δ → ‖a i‖ ≤ r)
    (hu : ∀ i, ‖u i‖ ≤ N)
    (hfar : ∀ i, δ < g i → ‖u i‖ ≤ N / T) :
    ‖∑ i ∈ univ.erase (0 : ι), a i * u i‖ ≤
      (∑ i, H i * ‖a i‖) * (N / T) + (B : ℝ) * (r * N) := by
  let q (i : ι) := H i ≤ T ∧ g i ≤ δ
  let _ : DecidablePred q := fun i => inferInstanceAs (Decidable (H i ≤ T ∧ g i ≤ δ))
  let extra (i : ι) := if H i ≤ T ∧ g i ≤ δ then r * N else 0
  have hc : (univ.filter q).card ≤ B := hcard
  have hx (i : ι) : 0 ≤ extra i := by
    unfold extra
    split <;> positivity
  have hm (i : ι) : 0 ≤ H i * ‖a i‖ * (N / T) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (hH i)) (norm_nonneg _)) (by positivity)
  have hsum : (∑ i, extra i) ≤ (B : ℝ) * (r * N) := by
    calc
      _ = ∑ _i ∈ univ.filter q, r * N := (sum_filter (s := univ) q (fun _ => r * N)).symm
      _ = ((univ.filter q).card : ℝ) * (r * N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  calc
    _ ≤ ∑ i ∈ univ.erase (0 : ι), ‖a i * u i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ univ.erase (0 : ι), (H i * ‖a i‖ * (N / T) + extra i) := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul]
      by_cases h : H i ≤ T ∧ g i ≤ δ
      · refine le_add_of_nonneg_of_le (hm i) ?_
        rw [show extra i = r * N from ite_eq_left h]
        exact mul_le_mul (ha i (mem_erase.mp hi).1 h.2) (hu i) (norm_nonneg _) hr
      · have he : ‖u i‖ ≤ H i * (N / T) := by
          by_cases hhi : H i ≤ T
          · refine (hfar i (lt_of_not_ge fun hgi => h ⟨hhi, hgi⟩)).trans ?_
            exact le_mul_of_one_le_left (by positivity) (hH i)
          · refine (hu i).trans ?_
            calc
              N = T * (N / T) := (mul_div_cancel₀ N hT.ne').symm
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge hhi) (by positivity)
        refine le_add_of_le_of_nonneg ?_ (hx i)
        rw [mul_comm (H i), mul_assoc]
        exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ ∑ i, (H i * ‖a i‖ * (N / T) + extra i) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => add_nonneg (hm i) (hx i)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      gcongr

theorem tail_bound (C η ρ : ℝ) (hC : 0 < C) (hη : 0 < η)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (B : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (N : ℕ), exp (2 * η * k) ≤ (N : ℝ) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Zero ι] (H g : ι → ℝ) (a u : ι → ℂ),
    (∀ i, 1 ≤ H i) →
    (∑ i, H i * ‖a i‖) ≤ exp (C * scale k) →
    (univ.filter fun i => H i ≤ exp ((C+1) * scale k) ∧ g i ≤ exp (-η*k)).card ≤ B →
    (∀ i, i ≠ 0 → g i ≤ exp (-η*k) → ‖a i‖ ≤ ρ ^ (η * scale k)) →
    (∀ i, ‖u i‖ ≤ (N : ℝ)) →
    (∀ i, exp (-η*k) < g i → ‖u i‖ ≤ exp (η*k)) →
    ‖∑ i ∈ univ.erase (0 : ι), a i * u i‖ < (N : ℝ) := by
  filter_upwards [tail_scalar C η ρ hC hη hρ hρ1 B] with k hk
  intro N hN ι _ _ _ H g a u hH hsum hcard ha hu hfar
  have hNp : 0 < (N : ℝ) := (exp_pos _).trans_le hN
  have ht : exp (η * (k : ℝ)) ≤ (N : ℝ) / exp ((C + 1) * scale k) := by
    rw [le_div_iff₀ (exp_pos _), ← exp_add]
    refine le_trans (exp_le_exp.mpr ?_) hN
    linarith only [hk.1]
  refine lt_of_le_of_lt (tail_sum H g a u N (exp ((C + 1) * scale k))
    (ρ ^ (η * scale k)) (exp (-η * k)) B hNp (exp_pos _) (rpow_nonneg hρ.le _)
    hH hcard ha hu (fun i hi => (hfar i hi).trans ht)) ?_
  calc
    _ ≤ exp (C * scale k) * ((N : ℝ) / exp ((C + 1) * scale k)) +
        (B : ℝ) * (ρ ^ (η * scale k) * N) := by
      gcongr
    _ = (exp (-(scale k)) + (B : ℝ) * ρ ^ (η * scale k)) * N := by
      rw [add_mul (exp (-scale k)), ← mul_assoc (B : ℝ), ← mul_div_assoc, mul_comm (exp (C * scale k)),
        mul_div_assoc, ← exp_sub, show C * scale k - (C + 1) * scale k = -scale k by ring,
        mul_comm (N : ℝ)]
    _ < (N : ℝ) := (mul_lt_mul_of_pos_right hk.2 hNp).trans_eq (one_mul _)

end Erdos451
