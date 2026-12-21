import Mathlib
import Conjectures.TwinPrimes.OddtwinBoxBasePeeling.Bound
/- Adapted from the Goldbach project DswLeastPrimeSignedBand, OddtwinBoxWeightExtension.Subband and OddtwinBoxBasePeeling.Bound.
The cutoff interval may vary with n within fixed exterior margins. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace SmallL
open DswLeastPrime
noncomputable section
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

private lemma noWeight (p : Prop) [Decidable p] (a : ℝ) (w : Poly → ℝ) (D Y : Poly) :
    (if p then a * Weighted.muw w D Y else 0) =
      w D * (if p then a * OddGoldbach.μ Y else 0) := by
  split <;> simp [Weighted.muw,mul_left_comm]

private lemma dropWeight {α β : Type} (S : Finset α) (V : Finset β)
    (g : α → ℝ) (hg : ∀ i, |g i| ≤ 1) (f : α → β → ℝ) :
    |∑ i ∈ S, ∑ j ∈ V, g i * f i j| ≤ ∑ i ∈ S, |∑ j ∈ V, f i j| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sum, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem single_row_subset_bound_power (p : ℕ) (d u U ε₀ : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hε₀ : 0 < ε₀) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ rho : Poly → ℝ, (∀ D, |rho D| ≤ 1) →
    ∀ U_sub : Finset ℕ, U_sub ⊆ degRange u U n →
    |∑ v ∈ primeDegRange d y n,
      ∑ u' ∈ U_sub.filter (fun u' => u' ≤ v),
        Weighted.relaxedCell rho d y n a h f v u'| ≤
      (ε₀ * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd_lt : d < 3 / 8 := by linarith
  let δ : ℝ := 1 + u - 4 * d
  have hδ : 0 < δ := by unfold δ; linarith
  let T : ℕ := p * 8
  let B : ℕ := T + 5
  obtain ⟨k_row, hk_row, hrow_main⟩ := dsw_realRow_all_odd δ hδ B
  let εs : ℝ := ε₀ / (2 : ℝ) ^ T
  have hεs : 0 < εs := by unfold εs; positivity
  let k : ℝ := min (min k_row (1 / 40)) (min 1 (εs / 1000))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_row : κ < k_row := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_40 : κ < 1 / 40 := hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_1 : κ ≤ 1 := hκk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_ε : κ < εs / 1000 := hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_row, hN_row⟩ := hrow_main κ hκ0 hκ_row
  let ε : ℝ := ε₀ * (κ ^ p) ^ 8
  have hε : 0 < ε := by unfold ε; positivity
  have hC_exp : 0 < (ε / 4) * κ ^ 2 * (euler 1) ^ 2 := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨N_exp, hN_exp⟩ := Filter.eventually_atTop.mp (rpow_tenth_eventually _ hC_exp)
  let N_near : ℕ := ⌈((1 + rate 2 0) * 16 / (ε * κ ^ 4)) ^ 2⌉₊ + 1
  let N_y : ℕ := max (⌈4 / κ ^ 2⌉₊ + 1) (max (⌈2 / κ⌉₊ + 1) 100)
  refine ⟨max (max N_row N_exp) (max N_near N_y), fun n hn => ?_⟩
  have hn_row : N_row ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_exp : N_exp ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_near : N_near ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn100 : 100 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_y
  have hn1 : 1 ≤ n := by omega
  intro y a ha h hh0 hh_top f hf rho hrho U_sub hU_sub
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    apply half_kappa_n_le_y hκ0
    have h1 : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ⌈2 / κ⌉₊ + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
    exact h1.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
  have hy1 : 1 ≤ y := by
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by
      have h1 : 2 / κ ≤ (n : ℝ) := by
        have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : ⌈2 / κ⌉₊ + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
        exact hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
      rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_sq_ge : n ≤ y ^ 2 := by
    have h4 : 4 / κ ^ 2 ≤ (n : ℝ) := by
      have hc : 4 / κ ^ 2 ≤ (⌈4 / κ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ⌈4 / κ ^ 2⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
      exact hc.trans (by exact_mod_cast (show ⌈4 / κ ^ 2⌉₊ ≤ n by omega))
    have h1 : (4 : ℝ) ≤ κ ^ 2 * (n : ℝ) := by rwa [div_le_iff₀ (by positivity), mul_comm] at h4
    have h2 : (n : ℝ) ≤ ((κ / 2) * (n : ℝ)) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have h3 : (n : ℝ) ≤ (y : ℝ) ^ 2 := h2.trans (pow_le_pow_left₀ (by positivity) hy_half 2)
    exact_mod_cast h3
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hny : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]
    linarith [hy_half]
  have hn2y2 : (n : ℝ) ^ 2 / (y : ℝ) ^ 2 ≤ 4 / κ ^ 2 := by
    calc
      (n : ℝ) ^ 2 / (y : ℝ) ^ 2 = ((n : ℝ) / (y : ℝ)) ^ 2 := (div_pow _ _ 2).symm
      _ ≤ (2 / κ) ^ 2 := pow_le_pow_left₀ (by positivity) hny 2
      _ = 4 / κ ^ 2 := by ring
  have hcell_near : ∀ v ∈ primeDegRange d y n,
      ∀ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2,
      |Weighted.relaxedCell rho d y n a h f v u'| ≤
        (1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by
    intro v hv u' hu'
    obtain ⟨hu'1, hnotfar⟩ := mem_filter.mp hu'
    obtain ⟨hu'deg, huv⟩ := mem_filter.mp hu'1
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hu'pos : 0 < u' := by
      by_contra h0
      have hu0' : u' = 0 := by omega
      apply hnotfar
      rw [hu0', Nat.sub_zero]
      exact hy_sq_ge.trans (Nat.pow_le_pow_left (by omega) 2)
    have huv_le : u' + v ≤ n := by
      have h1 : (2 * v : ℝ) < (n : ℝ) := by nlinarith
      have h2 : 2 * v < n := by exact_mod_cast h1
      omega
    have hm_sift : 3 + 8 * y ≤ n - u' - v := by
      have h1 : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : (3 : ℝ) + 8 * (y : ℝ) ≤ (n : ℝ) - (u' : ℝ) - (v : ℝ) := by
        have huvr : (u' : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
        have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        nlinarith
      have h3 : ((3 + 8 * y + u' + v : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      have h4 : 3 + 8 * y + u' + v ≤ n := by exact_mod_cast h3
      omega
    have hch : ∀ r : Poly × Poly, ∃ p1 p2 : Poly,
        r ∈ activeA y n v u' a h → (p1, p2) ∈ originA a h r.1 r.2 (n - v) (n - u') := by
      intro r
      by_cases hr : r ∈ activeA y n v u' a h
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (mem_filter.mp hr).2
        exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    rw [Weighted.relaxedCell_eq_activeA rho ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)]
    simp only [noWeight]
    refine (dropWeight _ _ (fun r : Poly × Poly => rho r.2) (fun r => hrho r.2) _).trans ?_
    have hterm : ∀ r ∈ activeA y n v u' a h,
        |∑ x ∈ vectors (n - u' - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then shareW d n f v A * OddGoldbach.μ C_val else 0| ≤
        (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h * (1 + rate 2 0) := by
      intro r hr
      obtain ⟨hE, hD⟩ := mem_product.mp (mem_filter.mp hr).1
      exact near_inner_bound ha hy1 hm_sift (Pick.prime_rough (mem_filter.mp hE).1 hvy)
        (Slice.marks_rough hD) (mem_filter.mp (hAC r hr)).2 (shareW_abs_le hf v)
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard_R : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2 := by
      have hsub : activeA y n v u' a h ⊆ Slice.outer v h ×ˢ Slice.marks y u' h := filter_subset _ _
      have hnat : (activeA y n v u' a h).card ≤ (Slice.outer v h).card * (Slice.marks y u' h).card :=
        (card_le_card hsub).trans_eq (card_product _ _)
      have hE_c : ((Slice.outer v h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
        have h1 : ((Slice.outer v h).card : ℝ) ≤ ((primes v).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card (filter_subset _ _))
        have h2 := duo_primes (by omega : 0 < v)
        have h3 : (𝓺 : ℝ) ^ v / (v : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hvy.le)
        exact h1.trans (h2.trans h3)
      have hD_c := Slice.marks_size h (by omega : 0 < y) hu'pos
      have hcast : ((activeA y n v u' a h).card : ℝ) ≤
          ((Slice.outer v h).card : ℝ) * ((Slice.marks y u' h).card : ℝ) := by exact_mod_cast hnat
      refine hcast.trans ((mul_le_mul hE_c hD_c (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
      rw [pow_add]
      ring
    have hpow : (𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v) = (𝓺 : ℝ) ^ n := by
      rw [← pow_add, show v + u' + (n - u' - v) = n by omega]
    have hnn : 0 ≤ (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h * (1 + rate 2 0) :=
      mul_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le)
        (add_nonneg zero_le_one (positive_rate 0).le)
    refine (mul_le_mul_of_nonneg_right hcard_R hnn).trans_eq ?_
    rw [div_mul_eq_mul_div, ← mul_assoc, ← mul_assoc, hpow]
    ring
  have hcell_far : ∀ v ∈ primeDegRange d y n,
      ∀ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter fun u' => n ≤ (v - u') ^ 2,
      |Weighted.relaxedCell rho d y n a h f v u'| ≤
        (if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
         else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        (𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
    intro v hv u' hu'
    obtain ⟨hu'1, hfar⟩ := mem_filter.mp hu'
    obtain ⟨hu'deg, huv⟩ := mem_filter.mp hu'1
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hu'lo : u * (n : ℝ) ≤ (u' : ℝ) := (mem_filter.mp (hU_sub hu'deg)).2.1
    have h2v : 2 * v ≤ n := by
      have h1 : (2 * v : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast h1.le
    have huv_le : u' + v ≤ n := by omega
    have h4v : 4 * (v : ℝ) + δ * (n : ℝ) ≤ (n : ℝ) + (u' : ℝ) := by
      unfold δ
      nlinarith
    have hch : ∀ r : Poly × Poly, ∃ p1 p2 : Poly,
        r ∈ activeA y n v u' a h → (p1, p2) ∈ originA a h r.1 r.2 (n - v) (n - u') := by
      intro r
      by_cases hr : r ∈ activeA y n v u' a h
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (mem_filter.mp hr).2
        exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    rw [Weighted.relaxedCell_eq_activeA rho ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)]
    simp only [noWeight]
    refine (dropWeight _ _ (fun r : Poly × Poly => rho r.2) (fun r => hrho r.2) _).trans ?_
    have hR_hyp : ∀ r ∈ activeA y n v u' a h,
        r.1 ∈ monics v ∧ r.2 ∈ monics u' ∧ Squarefree r.1 ∧ Squarefree r.2 ∧
        OddGoldbach.rough y r.1 ∧ OddGoldbach.rough y r.2 ∧
        IsCoprime r.1 h ∧ IsCoprime r.2 h ∧ IsCoprime r.1 r.2 := by
      intro r hr
      obtain ⟨hE, hD⟩ := mem_product.mp (mem_filter.mp hr).1
      have hEp := mem_primes.mp (mem_filter.mp hE).1
      have hDm := Pattern.Degree.mem_modelSet.mp (mem_filter.mp hD).1
      refine ⟨mem_monics.mpr ⟨hEp.1, hEp.2.2⟩, mem_monics.mpr ⟨hDm.1, hDm.2.1⟩,
        hEp.2.1.squarefree,
        (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hDm.1.ne_zero).mpr hDm.2.2.2,
        Pick.prime_rough (mem_filter.mp hE).1 hvy, hDm.2.2.1,
        (mem_filter.mp hE).2, (mem_filter.mp hD).2,
        coprime_of_originA hE (mem_filter.mp (hAC r hr)).2⟩
    have hAC_hyp : ∀ r ∈ activeA y n v u' a h,
        A₀ r ∈ monics (n - v) ∧ C₀ r ∈ monics (n - u') ∧
        r.2 * C₀ r = C a * r.1 * A₀ r + h := by
      intro r hr
      obtain ⟨hm, he⟩ := mem_filter.mp (hAC r hr)
      obtain ⟨h1, h2⟩ := mem_product.mp hm
      exact ⟨h1, h2, he⟩
    have hrow := hN_row n hn_row a ha h hh0 hh_top u' v huv h2v hfar h4v
      (activeA y n v u' a h) hR_hyp A₀ C₀ hAC_hyp (shareW d n f v) (shareW_abs_le hf v)
    refine hrow.trans ?_
    refine add_le_add ?_ le_rfl
    have hE_c : ((Slice.outer v h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
      have h1 : ((Slice.outer v h).card : ℝ) ≤ ((primes v).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      have h2 := duo_primes (by omega : 0 < v)
      have h3 : (𝓺 : ℝ) ^ v / (v : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hvy.le)
      exact h1.trans (h2.trans h3)
    have hsub : activeA y n v u' a h ⊆ Slice.outer v h ×ˢ Slice.marks y u' h := filter_subset _ _
    have hnat : (activeA y n v u' a h).card ≤ (Slice.outer v h).card * (Slice.marks y u' h).card :=
      (card_le_card hsub).trans_eq (card_product _ _)
    have hcast : ((activeA y n v u' a h).card : ℝ) ≤
        ((Slice.outer v h).card : ℝ) * ((Slice.marks y u' h).card : ℝ) := by exact_mod_cast hnat
    have hpow : (𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v) = (𝓺 : ℝ) ^ n := by
      rw [← pow_add, show v + u' + (n - u' - v) = n by omega]
    by_cases hu0' : u' = 0
    · rw [ite_eq_left hu0']
      have hD0 : ((Slice.marks y u' h).card : ℝ) ≤ 1 := by
        have hsub0 : Slice.marks y u' h ⊆ monics 0 := fun D hD =>
          mem_monics.mpr (hu0' ▸ Slice.marks_monic hD)
        have hc0 : (Slice.marks y u' h).card ≤ 1 := (card_le_card hsub0).trans_eq (by rw [card_monics, pow_zero])
        exact_mod_cast hc0
      have hR0 : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
        refine hcast.trans ((mul_le_mul hE_c hD0 (Nat.cast_nonneg _) (by positivity)).trans_eq (mul_one _))
      have hpow0 : (𝓺 : ℝ) ^ v * (𝓺 : ℝ) ^ (n - u' - v) = (𝓺 : ℝ) ^ n := by
        rw [← pow_add, show v + (n - u' - v) = n by omega]
      calc
        (2 : ℝ) ^ B * κ ^ B * ((activeA y n v u' a h).card : ℝ) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h
            ≤ (2 : ℝ) ^ B * κ ^ B * ((𝓺 : ℝ) ^ v / (y : ℝ)) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (2 : ℝ) ^ B * κ ^ B * ((𝓺 : ℝ) ^ v * (𝓺 : ℝ) ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) := by ring
        _ = (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) := by rw [hpow0]
    · rw [ite_eq_right hu0']
      have hD_c := Slice.marks_size h (by omega : 0 < y) (Nat.pos_of_ne_zero hu0')
      have hR1 : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2 := by
        refine hcast.trans ((mul_le_mul hE_c hD_c (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
        rw [pow_add]; ring
      calc
        (2 : ℝ) ^ B * κ ^ B * ((activeA y n v u' a h).card : ℝ) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h
            ≤ (2 : ℝ) ^ B * κ ^ B * ((𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (2 : ℝ) ^ B * κ ^ B * ((𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by ring
        _ = (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by rw [hpow]
  have hsplit :
      |∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ U_sub.filter (fun u' => u' ≤ v), Weighted.relaxedCell rho d y n a h f v u'| ≤
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |Weighted.relaxedCell rho d y n a h f v u'|) +
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |Weighted.relaxedCell rho d y n a h f v u'|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_filter_add_sum_filter_not (U_sub.filter fun u' => u' ≤ v)
      (fun u' => n ≤ (v - u') ^ 2), add_comm]
    exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
  have hV_card : ((primeDegRange d y n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : primeDegRange d y n ⊆ range n := fun v hv =>
      mem_range.mpr (mem_Ioo.mp (mem_filter.mp hv).1).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range n)
  have hnear_tot :
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |Weighted.relaxedCell rho d y n a h f v u'|) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hinner : ∀ v ∈ primeDegRange d y n,
        (∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |Weighted.relaxedCell rho d y n a h f v u'|) ≤
        ((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
      intro v hv
      refine (sum_le_sum fun u' hu' => hcell_near v hv u' hu').trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hsub : ((U_sub.filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2) ⊆
          Icc (v - Nat.sqrt n) v := by
        intro u' hu'
        obtain ⟨hu'1, hnf⟩ := mem_filter.mp hu'
        have huv : u' ≤ v := (mem_filter.mp hu'1).2
        have hlt : v - u' ≤ Nat.sqrt n := by
          by_contra hgt
          apply hnf
          have h1 : Nat.sqrt n + 1 ≤ v - u' := by omega
          exact (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left h1 2)
        exact mem_Icc.mpr ⟨by omega, huv⟩
      have hcard : (((U_sub.filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2).card : ℝ) ≤
          (Nat.sqrt n : ℝ) + 1 := by
        have hnat : ((U_sub.filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2).card ≤
            Nat.sqrt n + 1 := by
          refine (card_le_card hsub).trans ?_
          rw [Nat.card_Icc]
          omega
        exact_mod_cast hnat
      have hnn : 0 ≤ (1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (positive_rate 0).le) (by positivity))
          (avoid_positive y h).le) (by positivity)
      exact mul_le_mul_of_nonneg_right hcard hnn
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcoeff : (n : ℝ) * ((Nat.sqrt n : ℝ) + 1) * (1 + rate 2 0) / (y : ℝ) ^ 2 ≤
        (ε / 2) * κ ^ 2 := by
      have hsq : (Nat.sqrt n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
          exact_mod_cast Nat.sqrt_le n
        have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
          exact_mod_cast hn1
        linarith
      have hrtn : (1 + rate 2 0) * 16 / (ε * κ ^ 4) ≤ Real.sqrt (n : ℝ) := by
        have hr0 := (positive_rate 0).le
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
        have hc : ((1 + rate 2 0) * 16 / (ε * κ ^ 4)) ^ 2 ≤ (N_near : ℝ) := by
          dsimp only [N_near]
          push_cast
          linarith [Nat.le_ceil (((1 + rate 2 0) * 16 / (ε * κ ^ 4)) ^ 2)]
        exact hc.trans (by exact_mod_cast hn_near)
      have hdiv_sq : (n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2 ≤
          4 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by
        have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc
          (n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2
              = ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) / Real.sqrt (n : ℝ) := by
                field_simp
                nlinarith [hrt_sq]
          _ ≤ (4 / κ ^ 2) / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right hn2y2 hrt_pos.le
          _ = 4 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by rw [div_div]
      have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      calc
        (n : ℝ) * ((Nat.sqrt n : ℝ) + 1) * (1 + rate 2 0) / (y : ℝ) ^ 2
            ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) * (1 + rate 2 0) / (y : ℝ) ^ 2 := by
              have hr0 := (positive_rate 0).le
              gcongr
        _ = 2 * (1 + rate 2 0) * ((n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2) := by ring
        _ ≤ 2 * (1 + rate 2 0) * (4 / (κ ^ 2 * Real.sqrt (n : ℝ))) := by
              have hr0 := (positive_rate 0).le
              gcongr
        _ = 8 * (1 + rate 2 0) / (κ ^ 2 * Real.sqrt (n : ℝ)) := by ring
        _ ≤ (ε / 2) * κ ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              have hmul := (div_le_iff₀ (by positivity : 0 < ε * κ ^ 4)).mp hrtn
              linarith [show (ε / 2) * κ ^ 2 * (κ ^ 2 * Real.sqrt (n : ℝ)) =
                (Real.sqrt (n : ℝ) * (ε * κ ^ 4)) / 2 by ring]
    have hnn1 : 0 ≤ ((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) :=
      mul_nonneg (by positivity) (div_nonneg (mul_nonneg (mul_nonneg
        (add_nonneg zero_le_one (positive_rate 0).le) (by positivity)) (avoid_positive y h).le) (by positivity))
    calc
      ((primeDegRange d y n).card : ℝ) *
          (((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2))
          ≤ (n : ℝ) * (((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hV_card hnn1
      _ = ((n : ℝ) * ((Nat.sqrt n : ℝ) + 1) * (1 + rate 2 0) / (y : ℝ) ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
      _ ≤ ((ε / 2) * κ ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by positivity) (avoid_positive y h).le)
      _ ≤ ((ε / 2) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have hfar_tot :
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |Weighted.relaxedCell rho d y n a h f v u'|) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hinner : ∀ v ∈ primeDegRange d y n,
        (∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |Weighted.relaxedCell rho d y n a h f v u'|) ≤
        (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
        (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
      intro v hv
      set S := (U_sub.filter fun u' => u' ≤ v).filter fun u' => n ≤ (v - u') ^ 2
      refine (sum_le_sum fun u' hu' => hcell_far v hv u' hu').trans ?_
      rw [sum_add_distrib]
      have hpart1 :
          (∑ u' ∈ S,
            if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
            else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
          (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
        rw [← sum_filter_add_sum_filter_not S (fun u' => u' = 0)]
        have h0_le :
            (∑ u' ∈ S.filter (fun u' => u' = 0),
              if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
            (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) := by
          have hc0 : (S.filter (fun u' => u' = 0)).card ≤ 1 :=
            card_le_one.mpr fun x hx z hz => (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
          have hsum0 : (∑ u' ∈ S.filter (fun u' => u' = 0),
              if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) =
              ((S.filter (fun u' => u' = 0)).card : ℝ) *
                ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun u' hu' => ite_eq_left (mem_filter.mp hu').2
          rw [hsum0]
          exact mul_le_of_le_one_left (div_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le) hy_pos.le)
            (by exact_mod_cast hc0)
        have hpos_le :
            (∑ u' ∈ S.filter (fun u' => ¬ u' = 0),
              if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
            (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
          have hsub : S.filter (fun u' => ¬ u' = 0) ⊆ Icc 1 n := by
            intro u' hu'
            obtain ⟨hu'S, hne0⟩ := mem_filter.mp hu'
            have hu'r : u' < n + 1 := mem_range.mp (mem_filter.mp (hU_sub (mem_filter.mp (mem_filter.mp hu'S).1).1)).1
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          have hc1 : ((S.filter (fun u' => ¬ u' = 0)).card : ℝ) ≤ (n : ℝ) := by
            have hnat : (S.filter (fun u' => ¬ u' = 0)).card ≤ n := (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
            exact_mod_cast hnat
          have hsum1 : (∑ u' ∈ S.filter (fun u' => ¬ u' = 0),
              if u' = 0 then (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) =
              ((S.filter (fun u' => ¬ u' = 0)).card : ℝ) *
                ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun u' hu' => ite_eq_right (mem_filter.mp hu').2
          rw [hsum1]
          exact mul_le_mul_of_nonneg_right hc1
            (div_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le) (by positivity))
        exact add_le_add h0_le hpos_le
      have hpart2 :
          (∑ _u' ∈ S,
            (𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) ≤
          ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
        rw [sum_const, nsmul_eq_mul]
        have hScard : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
          have hsub : S ⊆ range (n + 1) := fun u' hu' =>
            (mem_filter.mp (hU_sub (mem_filter.mp (mem_filter.mp hu').1).1)).1
          exact_mod_cast (card_le_card hsub).trans_eq (card_range (n + 1))
        exact mul_le_mul_of_nonneg_right hScard (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact add_le_add hpart1 hpart2
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hsum_nn : 0 ≤ (2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
        (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
      have ha0 := (avoid_positive y h).le
      have hrpow0 : 0 ≤ Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    refine (mul_le_mul_of_nonneg_right hV_card hsum_nn).trans ?_
    have hmain_part :
        (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2)) ≤
        (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
      have hκ43 : κ ^ 4 ≤ κ ^ 3 := by nlinarith [pow_nonneg hκ0.le 3]
      have hcoef : (2 : ℝ) ^ B * κ ^ B * ((n : ℝ) / (y : ℝ)) +
          (2 : ℝ) ^ B * κ ^ B * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ (ε / 4) * κ ^ 2 := by
        have hbase : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ)) +
            (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ (εs / 4) * κ ^ 2 := by
          have h1 : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ)) ≤ 64 * κ ^ 4 := by
            calc
              (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ))
                  ≤ (2 : ℝ) ^ 5 * κ ^ 5 * (2 / κ) := by gcongr
              _ = 64 * κ ^ 4 := by field_simp; ring
          have h2 : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ 128 * κ ^ 3 := by
            calc
              (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)
                  ≤ (2 : ℝ) ^ 5 * κ ^ 5 * (4 / κ ^ 2) := by gcongr
              _ = 128 * κ ^ 3 := by field_simp; ring
          have h3 : 192 * κ ^ 3 ≤ (εs / 4) * κ ^ 2 := by
            have hk2 : 0 ≤ κ ^ 2 := by positivity
            nlinarith [hκ_ε]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hbase
          (show 0 ≤ (2 : ℝ) ^ T * κ ^ T by positivity)
        have hscale : (2 : ℝ) ^ T * εs = ε₀ := by
          exact mul_div_cancel₀ ε₀ (pow_ne_zero T (by norm_num : (2 : ℝ) ≠ 0))
        refine le_trans ?_ (hmul.trans_eq ?_)
        · apply le_of_eq
          rw [show B = T + 5 from rfl, pow_add, pow_add]
          ring
        · dsimp only [ε]
          rw [show (κ ^ p) ^ 8 = κ ^ T from (pow_mul κ p 8).symm, ← hscale]
          ring
      calc
        (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ B * κ ^ B * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2))
            = ((2 : ℝ) ^ B * κ ^ B * ((n : ℝ) / (y : ℝ)) +
                (2 : ℝ) ^ B * κ ^ B * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
        _ ≤ ((ε / 4) * κ ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg (by positivity) (avoid_positive y h).le)
        _ ≤ ((ε / 4) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
    have hexp_part :
        (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))))) ≤
        (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
      have hav := avoid_lower_n hy1 hyn h
      have hexp := hN_exp n hn_exp
      have hcoef : ((n : ℝ) + (n : ℝ) ^ 2) *
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
          (ε / 4) * κ ^ 2 * OddGoldbach.avoid y h := by
        have h1 : ((n : ℝ) + (n : ℝ) ^ 2) *
            Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
            (ε / 4) * κ ^ 2 * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2)]
          linarith [hexp]
        exact h1.trans (mul_le_mul_of_nonneg_left hav (by positivity))
      calc
        (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))))
            = (𝓺 : ℝ) ^ n * (((n : ℝ) + (n : ℝ) ^ 2) *
                Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by ring
        _ ≤ (𝓺 : ℝ) ^ n * ((ε / 4) * κ ^ 2 * OddGoldbach.avoid y h) :=
              mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ ≤ (𝓺 : ℝ) ^ n * ((ε / 4) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
    linarith [hmain_part, hexp_part]
  change _ ≤ ε * _ * _ * _
  linarith only [hsplit, hnear_tot, hfar_tot]
end
end SmallL
