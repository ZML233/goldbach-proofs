import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Weighted
import Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseError
import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseDouble
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Peel

section
/- Adapted from the public OddtwinEightBoxSecondVariable.Subband
   single_row_subset_bound_96 and OddtwinLowSquareRemainder.Weighted.
   Include zero mark degree, arbitrary bounded divisor weights and
   an adjustable power of the roughness parameter. -/

namespace LowDual

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open OddGoldbach.Pick SuperPolyChar2.Part52JointBinBound
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private theorem weighted_rows_le (W : Poly → ℝ) (hW : ∀ D, |W D| ≤ 1)
    {d : ℝ} {y n v u' : ℕ} {a : 𝓚} {h : Poly}
    (ha : a ≠ 0) (hv : y < v) (huv : u' + v ≤ n) (f : Multiset ℕ → ℝ)
    (A₀ C₀ : Poly × Poly → Poly)
    (hAC : ∀ r ∈ activeA y n v u' a h, (A₀ r, C₀ r) ∈ originA a h r.1 r.2 (n - v) (n - u')) :
    |DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'| ≤
      ∑ r ∈ activeA y n v u' a h,
        |∑ x ∈ vectors (n - u' - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then shareW d n f v A * OddGoldbach.μ C_val else 0| := by
  rw [DswLeastPrime.Weighted.relaxedCell_eq_activeA W ha hv huv f A₀ C₀ hAC]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (abs_nonneg _) (hW r.2))
  rw [← abs_mul, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only [DswLeastPrime.Weighted.muw]
  split <;> ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem single_row_subset_bound_power (p : ℕ) (d u U ε₀ : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (_huU : u < U) (_hU : U < 1 / 2)
    (h4d0 : 4 * d < 1) (hε₀ : 0 < ε₀) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ W : Poly → ℝ, (∀ D, |W D| ≤ 1) →
    ∀ U_sub : Finset ℕ, U_sub ⊆ degRange u U n →
    |∑ v ∈ primeDegRange d y n,
      ∑ u' ∈ U_sub.filter (fun u' => u' ≤ v),
        DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'| ≤
      (ε₀ * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have h4d : 4 * d < 1 + u := h4d0.trans_le (le_add_of_nonneg_right hu0)
  have hd_lt : d < 3 / 8 := by linarith
  let δ : ℝ := 1 + u - 4 * d
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨k_row, hk_row, hrow_main⟩ := dsw_realRow_all_odd δ hδ (p * 8 + 5)
  let εs : ℝ := ε₀ / (2 : ℝ) ^ (p * 8)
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
  intro y a ha h hh0 hh_top f hf W hW U_sub hU_sub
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
      |DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'| ≤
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
    refine (weighted_rows_le W hW ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)).trans ?_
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
      |DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'| ≤
        (if u' = 0 then (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
         else (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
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
    refine (weighted_rows_le W hW ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)).trans ?_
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
        (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((activeA y n v u' a h).card : ℝ) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h
            ≤ (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((𝓺 : ℝ) ^ v / (y : ℝ)) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((𝓺 : ℝ) ^ v * (𝓺 : ℝ) ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) := by ring
        _ = (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) := by rw [hpow0]
    · rw [ite_eq_right hu0']
      have hD_c := Slice.marks_size h (by omega : 0 < y) (Nat.pos_of_ne_zero hu0')
      have hR1 : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2 := by
        refine hcast.trans ((mul_le_mul hE_c hD_c (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
        rw [pow_add]; ring
      calc
        (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((activeA y n v u' a h).card : ℝ) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h
            ≤ (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by ring
        _ = (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by rw [hpow]
  have hsplit :
      |∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ U_sub.filter (fun u' => u' ≤ v), DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'| ≤
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'|) +
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'|) := by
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
          |DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'|) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hinner : ∀ v ∈ primeDegRange d y n,
        (∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'|) ≤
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
          |DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'|) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hinner : ∀ v ∈ primeDegRange d y n,
        (∑ u' ∈ (U_sub.filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |DswLeastPrime.Weighted.relaxedCell W d y n a h f v u'|) ≤
        (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
        (n : ℝ) * ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
      intro v hv
      set S := (U_sub.filter fun u' => u' ≤ v).filter fun u' => n ≤ (v - u') ^ 2
      refine (sum_le_sum fun u' hu' => hcell_far v hv u' hu').trans ?_
      rw [sum_add_distrib]
      have hpart1 :
          (∑ u' ∈ S,
            if u' = 0 then (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
            else (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
          (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
        rw [← sum_filter_add_sum_filter_not S (fun u' => u' = 0)]
        have h0_le :
            (∑ u' ∈ S.filter (fun u' => u' = 0),
              if u' = 0 then (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
            (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) := by
          have hc0 : (S.filter (fun u' => u' = 0)).card ≤ 1 :=
            card_le_one.mpr fun x hx z hz => (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
          have hsum0 : (∑ u' ∈ S.filter (fun u' => u' = 0),
              if u' = 0 then (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) =
              ((S.filter (fun u' => u' = 0)).card : ℝ) *
                ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun u' hu' => ite_eq_left (mem_filter.mp hu').2
          rw [hsum0]
          exact mul_le_of_le_one_left (div_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le) hy_pos.le)
            (by exact_mod_cast hc0)
        have hpos_le :
            (∑ u' ∈ S.filter (fun u' => ¬ u' = 0),
              if u' = 0 then (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
            (n : ℝ) * ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
          have hsub : S.filter (fun u' => ¬ u' = 0) ⊆ Icc 1 n := by
            intro u' hu'
            obtain ⟨hu'S, hne0⟩ := mem_filter.mp hu'
            have hu'r : u' < n + 1 := mem_range.mp (mem_filter.mp (hU_sub (mem_filter.mp (mem_filter.mp hu'S).1).1)).1
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          have hc1 : ((S.filter (fun u' => ¬ u' = 0)).card : ℝ) ≤ (n : ℝ) := by
            have hnat : (S.filter (fun u' => ¬ u' = 0)).card ≤ n := (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
            exact_mod_cast hnat
          have hsum1 : (∑ u' ∈ S.filter (fun u' => ¬ u' = 0),
              if u' = 0 then (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) =
              ((S.filter (fun u' => ¬ u' = 0)).card : ℝ) *
                ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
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
    have hsum_nn : 0 ≤ (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
        (n : ℝ) * ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
      have ha0 := (avoid_positive y h).le
      have hrpow0 : 0 ≤ Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    refine (mul_le_mul_of_nonneg_right hV_card hsum_nn).trans ?_
    have hmain_part :
        (n : ℝ) * ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2)) ≤
        (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
      have hκ43 : κ ^ 4 ≤ κ ^ 3 := by nlinarith [pow_nonneg hκ0.le 3]
      have hcoef : (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((n : ℝ) / (y : ℝ)) +
          (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ (ε / 4) * κ ^ 2 := by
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
          (show 0 ≤ (2 : ℝ) ^ (p * 8) * κ ^ (p * 8) by positivity)
        dsimp only [εs] at hmul
        dsimp only [ε]
        rw [pow_add, pow_add, ← pow_mul]
        refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
        · ring
        · have htwo : (2 : ℝ) ^ (p * 8) ≠ 0 := by positivity
          field_simp
      calc
        (n : ℝ) * ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2))
            = ((2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((n : ℝ) / (y : ℝ)) +
                (2 : ℝ) ^ (p * 8 + 5) * κ ^ (p * 8 + 5) * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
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

end LowDual
end

section
/- Adapted from public OddtwinBoxDoubleAuxiliary.Target.
   Split the two orders of the degree variables before estimating,
   including the diagonal in the weighted single row bound. -/
namespace LowDual

private lemma triangle_real (x y : ℝ) : |x - 0| ≤ |x - y| + |y - 0| := abs_sub_le x y 0

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem target_bound_power (p : ℕ) (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1) (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ W : Poly → ℝ, (∀ D, |W D| ≤ 1) →
    |BoxBase.targetRealSum W d u U y n a h f| ≤
      (ε * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd1 : d < 1 := by linarith only [h4d]
  obtain ⟨k₀, hk₀, hdouble⟩ :=
    BoxBase.double_row_subset_bound (p * 8 + 5) (by omega) d u U (ε / 4) hd0 hu0
      huU hU hd2U (by positivity)
  obtain ⟨k₁, hk₁, hsingle⟩ :=
    single_row_subset_bound_power p d u U (ε / 4) hd0 hu0 huU hU h4d (by positivity)
  refine ⟨min (min k₀ k₁) 1, by positivity, fun κ hκ0 hκk => ?_⟩
  obtain ⟨hκ, hκ1⟩ := lt_min_iff.mp hκk
  obtain ⟨N₀, hN₀⟩ := hdouble κ hκ0 (lt_min_iff.mp hκ).1
  obtain ⟨N₁, hN₁⟩ := hsingle κ hκ0 (lt_min_iff.mp hκ).2
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have hc_err : 0 < (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4) := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt ((2 : ℝ) ^ Q * 6 / ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 4)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max (max N₀ N₁) (max N_y 1), fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  intro y a ha h hh0 hh_top f hf W hW
  have hy1 : 1 ≤ y := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn_y
    have h1 : 2 / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith only [h2])
  have hyn : y ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) hκ1.le)
  have hy_ge_Y : Y_err ≤ y := by
    have hc := Nat.le_ceil (((Y_err : ℝ) + 1) / κ)
    have hle : ⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    have h1 : ((Y_err : ℝ) + 1) / κ ≤ (n : ℝ) :=
      hc.trans (by exact_mod_cast (show ⌈((Y_err : ℝ) + 1) / κ⌉₊ ≤ n by omega))
    have h2 : (Y_err : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by linarith only [h2])
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith only [hprod, heq]
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by
      linarith only [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by
      unfold M_Q
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      nlinarith only [h2, h3, Nat.cast_nonneg (α := ℝ) Q]
    exact_mod_cast h4
  have hQ_div : n / (y + 1) ≤ Q := floor_div_le_Q hκ0 hn1
  have hdiff := BoxBase.targetRealSum_sub_relaxed_le W hW (u := u) (U := U)
    (by omega : 0 < n) hd0 hd1 hU ha hh0 hh_top hQ_div f hf
  have hdouble_n := hN₀ n hn₀ a ha h hh0 hh_top f hf W hW (degRange u U n) (Finset.Subset.refl _)
  have hκpow : κ ^ (p * 8 + 5 - 5) = (κ ^ p) ^ 8 := by rw [Nat.add_sub_cancel, pow_mul]
  rw [hκpow] at hdouble_n
  have hsingle_n := hN₁ n hn₁ a ha h hh0 hh_top f hf W hW (degRange u U n) (Finset.Subset.refl _)
  have hrel :
      |∑ v ∈ primeDegRange d y n, ∑ t ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v t| ≤
      ((ε / 2) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hsplit :
        (∑ v ∈ primeDegRange d y n, ∑ t ∈ degRange u U n,
          BoxBase.relaxedCell W d y n a h f v t) =
        (∑ v ∈ primeDegRange d y n, ∑ t ∈ (degRange u U n).filter (fun t => v < t),
          BoxBase.relaxedCell W d y n a h f v t) +
        (∑ v ∈ primeDegRange d y n, ∑ t ∈ (degRange u U n).filter (fun t => t ≤ v),
          DswLeastPrime.Weighted.relaxedCell W d y n a h f v t) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have ht := sum_filter_add_sum_filter_not (degRange u U n) (fun t => v < t)
        (fun t => BoxBase.relaxedCell W d y n a h f v t)
      simp only [not_lt] at ht
      exact ht.symm
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hdouble_n hsingle_n).trans_eq (by ring))
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hdiff_le :
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y ≤
      ((ε / 2) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hexp_n : ((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 ≤ (𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_err y hy_ge_Y n hn_le_MQ
    have hav := avoid_lower_n hy1 hyn h
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith only [hn1']
    have h2 : (2 : ℝ) ^ Q * 6 ≤ ((C_err + 1 : ℕ) : ℝ) * ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4)) := by
      have hc := (div_lt_iff₀ hc_err).mp hC_err
      rw [Nat.cast_add, Nat.cast_one]
      have hge : (C_err : ℝ) ≤ (C_err : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      exact hc.le.trans (mul_le_mul_of_nonneg_right hge hc_err.le)
    have hcoef : (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y ≤
        (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * OddGoldbach.avoid y h := by
      rw [Pattern.Degree.tail, mul_one_div]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity))
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (4 * (n : ℝ) ^ 2)
            ≤ (n : ℝ) * (2 : ℝ) ^ Q * (6 * (n : ℝ)) * (4 * (n : ℝ) ^ 2) := by gcongr
        _ = 4 * ((2 : ℝ) ^ Q * 6) * (n : ℝ) ^ 4 := by ring
        _ ≤ 4 * (((C_err + 1 : ℕ) : ℝ) * ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4))) * (n : ℝ) ^ 4 := by gcongr
        _ = (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * (euler 1) ^ 2 * (((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4) := by ring
        _ ≤ (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * (euler 1) ^ 2 * (𝓺 : ℝ) ^ y := by gcongr
    calc
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y
          = (𝓺 : ℝ) ^ n * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = (𝓺 : ℝ) ^ n * (((ε / 2) * (κ ^ p) ^ 8) * κ ^ 2 * OddGoldbach.avoid y h) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * (((ε / 2) * (κ ^ p) ^ 8) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = ((ε / 2) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have htri : |BoxBase.targetRealSum W d u U y n a h f| ≤
      |BoxBase.targetRealSum W d u U y n a h f -
        ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v u'| +
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v u'| := by
    have h1 := triangle_real (BoxBase.targetRealSum W d u U y n a h f)
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v u')
    simpa only [sub_zero] using h1
  dsimp only [y] at htri hdiff hdiff_le hrel ⊢
  exact htri.trans ((add_le_add (hdiff.trans hdiff_le) hrel).trans_eq (by ring))

set_option maxRecDepth 8192 in
theorem target_bound_8256 (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1) (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ W : Poly → ℝ, (∀ D, |W D| ≤ 1) →
    |BoxBase.targetRealSum W d u U y n a h f| ≤
      (ε * (κ ^ 1032) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h :=
  target_bound_power 1032 d u U ε hd0 hu0 huU hU h4d hd2U hε

end LowDual
end

section
/- Adapted from the Apache-2.0 goldbach-proofs file
   OddtwinHalfSelectedSwitch.Peel. Here the left endpoint
   may be zero. The small-degree exclusion uses 4d < 1. -/
namespace ClosedLow

open Hat

open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open scoped Classical

private lemma clip_weight_le {f : ℕ → Multiset ℕ → ℝ} {W : Mark} (hb : Growth f W)
    (n : ℕ) (K : ℝ) (hK : 0 < K)
    {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |clip W K n deg S / K| ≤ 1 := by
  rw [abs_div, abs_of_pos hK]
  refine div_le_one_of_le₀ ?_ hK.le
  unfold clip
  split
  next h => exact (hb.W_bound n deg S).trans h
  next => exact abs_zero.trans_le hK.le

private lemma clipped_eq_Z_real {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p]
    (hp : 3 ≤ p) {n : ℕ} (hn : 1 ≤ n) {l e : ℝ} {W : Mark} (hW : Valid l e W)
    (K : ℝ) (hK : 0 < K)
    {G : Polynomial F} (hG : G.Monic) (hg : G.natDegree = n) (hsq : Squarefree G) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    Z (clip W K) n (DswLeastPrime.degType G) =
      K * BoxBase.Z_real
        (fun D => clip W K n Polynomial.natDegree (FqtShort.pr D) / K) l e n G := by
  let : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  refine (BoxSingle.sum_eq_Z_real hp hn l e (@clip W K n)
    ?_ ?_ hG hg hsq).trans ?_
  · intro ι η _ _ φ deg S hφ
    unfold clip
    rw [Finset.card_image_of_injective _ hφ, hW.1 n φ deg S hφ]
  · intro ι _ deg S hs
    unfold clip at hs
    split at hs
    next => exact hW.2 n deg S hs
    next => exact (hs rfl).elim
  · unfold BoxBase.Z_real
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hK.ne']

private lemma scale (K L E Q Y N H : ℝ) (h : K*K*L = 1) :
    6*K*K * (E * L * Q * (Y/N) * H) = (6*E) * Q * (Y*H) / N := by
  calc
    _ = (6*E) * (K*K*L) * Q * (Y*H) / N := by ring
    _ = _ := by rw [h, mul_one]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem uniform_peel (F : Type) [Field F] [Fintype F] (h2ne : (2 : F) ≠ 0)
    (d l e : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (h4d : 4*d < 1) (hle : l < e) (hde : d + 2 * e < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ (f : ℕ → Multiset ℕ → ℝ) (W : Mark), Valid l e W →
        (∀ (n : ℕ) (m : Multiset ℕ), (∀ x ∈ m, d ≤ (x : ℝ) / n) → f n m = 0) →
        Growth f W →
        ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F),
          Hat.good n s h → |Hat.emp κ n s h (f n) (Z W n)| ≤ ε := by
  classical
  have hp : 3 ≤ ringChar F := by
    have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2ne
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  let : OddCarrier.Data (ringChar F) := DswLeastPrime.mkOddData3 F _ hp
  have he : e < 1 / 2 := by linarith only [hd, hde]
  have ho : Odd (Fintype.card F) := TubeSieve.parity h2ne
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  obtain ⟨k_tail, hk_tail, htail_main⟩ :=
    BoxDual.tail_bound h2ne (by positivity : 0 < ε / 2)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / 6
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ :=
    LowDual.target_bound_8256 d l e ε_b hd hl hle he h4d hde hε_b
  let k : ℝ := min (min k_tail (k_body / 2)) (1 / 10)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk f W hW hf hb => ?_⟩
  have hκ_tail : κ ≤ k_tail := hκk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_body : κ < k_body := by
    have h1 : κ ≤ k_body / 2 := hκk.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hκ10 : κ ≤ 1 / 10 := hκk.trans (min_le_right _ _)
  obtain ⟨N_body, hN_body⟩ := hbody_main κ hκ0 hκ_body
  filter_upwards [htail_main κ hκ0 hκ_tail, Filter.eventually_ge_atTop (max N_body 100)]
    with n htail_n hn
  have hn_body : N_body ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_cut : Hat.y κ n = ⌊κ * (n : ℝ)⌋₊ := by
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h2 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) - 1 := by nlinarith only [h1, hκ10, hn100']
    have h3 : ⌊κ * (n : ℝ)⌋₊ ≤ n - 1 := by
      have : ⌊κ * (n : ℝ)⌋₊ + 1 ≤ n := by exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (n : ℝ) by linarith only [h2])
      omega
    exact min_eq_left h3
  set y0 : ℕ := ⌊κ * (n : ℝ)⌋₊
  intro s h hgood
  obtain ⟨hh0, hh_degLT⟩ := hgood
  have hsh : 0 < TubeSieve.sing h := TubeSieve.sing_pos ho hh0
  have hq_pos : 0 < FqtShort.orderF F := FqtShort.order_pos
  have hpre_nn : 0 ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) := by positivity
  have hsum_mon :
      Hat.emp κ n s h (f n) (Z W n) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then f n (TubeSieve.shape X) * Z W n (TubeSieve.shape Y)
          else 0 := by
    dsimp only [Hat.emp]
    rw [show Hat.sing h = TubeSieve.sing h from TubeSieve.series_eq h]
    congr 1
    refine (TubeSieve.mon_sum n (fun X =>
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ Hat.typ X, Hat.y κ n < j) ∧ (∀ j ∈ Hat.typ Y, Hat.y κ n < j)
      then f n (Hat.typ X) * Z W n (Hat.typ Y)
      else 0)).trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only [Hat.typ, TubeSieve.shape]
    rw [hy_cut]
    exact if_congr Iff.rfl rfl rfl
  rw [hsum_mon]
  let K := (κ⁻¹ ^ 516) ^ 8
  have hK : 0 < K := by unfold K; positivity
  let M_cut : ℝ := 6 * K
  have hM_pos : 0 < M_cut := by unfold M_cut; positivity
  let f_norm : Multiset ℕ → ℝ := fun m =>
    if (8 : ℝ) ^ m.card ≤ K then f n m / M_cut else 0
  have hf_norm : ∀ m, |f_norm m| ≤ 1 := fun m => by
    dsimp only [f_norm]
    split_ifs with hle
    · rw [abs_div, abs_of_pos hM_pos]
      refine div_le_one_of_le₀ ?_ hM_pos.le
      exact (hb.f_bound n m).trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 6))
    · norm_num
  have hm (x : Multiset ℕ) : M_cut * f_norm x =
      if (8:ℝ)^x.card ≤ K then f n x else 0 := by
    dsimp only [f_norm]
    split
    · exact mul_div_cancel₀ _ hM_pos.ne'
    · exact mul_zero _
  -- 按因子个数分开估计两个和。
  let bodySum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
      then (M_cut * f_norm (TubeSieve.shape X)) *
            Z (clip W K) n (TubeSieve.shape Y)
      else 0
  let tailSum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
      then f n (TubeSieve.shape X) * Z W n (TubeSieve.shape Y) -
        (M_cut * f_norm (TubeSieve.shape X)) * Z (clip W K) n (TubeSieve.shape Y)
      else 0
  have hdecomp :
      (∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
        then f n (TubeSieve.shape X) * Z W n (TubeSieve.shape Y)
        else 0) = bodySum + tailSum := by
    dsimp only [bodySum, tailSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    have cancel (a b : ℝ) : a + (b - a) = b := by ring
    rw [ite_add_ite, cancel, zero_add]
  have htail_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |tailSum| ≤ ε / 2 := by
    have h1 : |tailSum| ≤ ∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, TubeSieve.cutoff κ n < j) ∧
            (∀ j ∈ TubeSieve.shape Y, TubeSieve.cutoff κ n < j)
        then 12 * BoxDual.tail K (TubeSieve.shape X) (TubeSieve.shape Y)
        else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      dsimp only
      have hcut_eq : TubeSieve.cutoff κ n = y0 := hy_cut
      rw [hcut_eq]
      split
      · rw [hm]
        exact Hat.abs_sub_le f W hb n K _ _
      · rw [abs_zero]
    exact (mul_le_mul_of_nonneg_left h1 hpre_nn).trans (htail_n s h hh0 hh_degLT)
  have hh_vec : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh_degLT)
  let coeff := fun D : Polynomial F =>
    clip W K n Polynomial.natDegree (FqtShort.pr D) / K
  have hcoeff : ∀ D, |coeff D| ≤ 1 := fun D =>
    clip_weight_le hb n K hK _ (FqtShort.pr D)
  have hbody_eq : bodySum = M_cut * K * BoxBase.targetRealSum coeff d l e y0 n (s : F) h f_norm := by
    have h1 : bodySum = M_cut * ∑ X ∈ OddGoldbach.monics n,
        let Y := DswLeastPrime.dswG (s : F) h X
        if DswCartierPellet.dswRough y0 (X * Y) ∧
            (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
        then f_norm (DswLeastPrime.degType X) *
              Z (clip W K) n (DswLeastPrime.degType Y)
        else 0 := by
      dsimp only [bodySum]
      rw [← EightSecondProof.monics_eq_mon hp n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXm : X.Monic := (OddGoldbach.mem_monics.mp hX).1
      have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
      have hrough_iff := EightSecondProof.dswRough_iff_rough_shape hp (y := y0) (n := n) hXm hGmon.1
      dsimp only [DswLeastPrime.dswG, DswLeastPrime.degType, TubeSieve.shape] at hGmon hrough_iff ⊢
      by_cases hr : DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h))
      · trans M_cut * f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
          Z (clip W K) n
            ((UniqueFactorizationMonoid.normalizedFactors (Polynomial.C (s : F) * X + h)).map Polynomial.natDegree)
        · apply @ite_eq_left
          exact ⟨hGmon.1, hGmon.2, hrough_iff.mp hr⟩
        by_cases hex : ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)
        · simp only [hr, hex, and_self, ↓reduceIte]
          exact mul_assoc _ _ _
        · simp only [hex, and_false, ↓reduceIte, mul_zero]
          have hno : ∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
              d ≤ (j : ℝ) / n := by
            intro j hj
            exact (le_div_iff₀ hn_pos).mpr (le_of_not_gt (fun hlt => hex ⟨j, hj, hlt⟩))
          have hf0 : f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) = 0 := by
            dsimp only [f_norm]
            split
            · rw [hf n _ hno, zero_div]
            · rfl
          simp only [hf0, mul_zero, zero_mul]
      · have hncond : ¬ (DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h)) ∧
            ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)) := fun hc => hr hc.1
        simp only [hncond, ↓reduceIte, mul_zero]
        apply @ite_eq_right
        exact fun hc => hr (hrough_iff.mpr hc.2.2)
    rw [h1, mul_assoc M_cut K]
    unfold BoxBase.targetRealSum
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX => ?_
    dsimp only
    split
    next hc =>
      have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
      have hYsq : Squarefree (DswLeastPrime.dswG (s : F) h X) :=
        (squarefree_mul_iff.mp hc.1.1).2.2
      rw [clipped_eq_Z_real hp hn1 hW K hK hGmon.1 hGmon.2 hYsq, mul_left_comm]
      rfl
    next => exact (mul_zero K).symm
  set B_val : ℝ := (ε_b * (κ ^ 1032) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
      (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h
  have hbody_abs : |bodySum| ≤ M_cut * K * B_val := by
    have hmk := mul_pos hM_pos hK
    rw [hbody_eq, abs_mul, abs_of_pos hmk]
    exact mul_le_mul_of_nonneg_left
      (hN_body n hn_body (s : F) s.ne_zero h hh0 hh_vec f_norm hf_norm coeff hcoeff) hmk.le
  have hbody_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum| ≤ ε / 2 := by
    have hav := EightSecondProof.avoid_le_sing_ratio hp ho hh0 y0
    have hq_eq : (OddCarrier.𝓺 : ℝ) = FqtShort.orderF F := rfl
    have hMB : M_cut * K * B_val =
        (6 * ε_b) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by
      unfold M_cut B_val
      rw [hq_eq]
      apply scale
      unfold K
      rw [← mul_pow, ← pow_add, show (516:ℕ) + 516 = 1032 by decide,
        ← mul_pow, ← mul_pow, inv_mul_cancel₀ hκ0.ne', one_pow, one_pow]
    calc
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum|
          ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * (M_cut * K * B_val) :=
            mul_le_mul_of_nonneg_left hbody_abs hpre_nn
      _ = (6 * ε_b) * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / TubeSieve.sing h := by
            rw [hMB]
            have hqne : FqtShort.orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
            field_simp
      _ ≤ (6 * ε_b) * (TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F)) / TubeSieve.sing h := by
            gcongr
      _ = ε / 2 := by
            unfold ε_b
            field_simp
  rw [hdecomp, abs_mul, abs_of_nonneg hpre_nn]
  have htri := abs_add_le bodySum tailSum
  have hmul := mul_le_mul_of_nonneg_left htri hpre_nn
  rw [mul_add] at hmul
  linarith only [hbody_le, htail_le, hmul]

set_option maxRecDepth 8192 in
theorem peel (F : Type) [Field F] [Fintype F] (h2ne : (2 : F) ≠ 0)
    (d l e : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (h4d : 4*d < 1) (hle : l < e) (hde : d + 2 * e < 1)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (W : ℝ → Mark)
    (hW : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → Valid l e (W κ))
    (hf : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ (n : ℕ) (m : Multiset ℕ),
      (∀ x ∈ m, d ≤ (x : ℝ) / n) → f κ n m = 0)
    (hb : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → Growth (f κ) (W κ)) :
    Vanish (F := F) (fun κ n s h => Hat.emp (κ ^ 512) n s h (f κ n) (Z (W κ) n)) := by
  intro ε hε
  obtain ⟨k, hk, H⟩ := uniform_peel F h2ne d l e hd hl h4d hle hde ε hε
  refine ⟨min k (1 / 100), lt_min hk (by norm_num), fun κ hκ hκk => ?_⟩
  have hsmall : κ ≤ k := hκk.trans (min_le_left _ _)
  have h100 : κ ≤ 1 / 100 := hκk.trans (min_le_right _ _)
  have h1 : κ ≤ 1 := h100.trans (by norm_num)
  have hpow : κ ^ 512 ≤ κ := pow_le_of_le_one hκ.le h1 (by decide : (512 : ℕ) ≠ 0)
  exact H (κ ^ 512) (pow_pos hκ _) (hpow.trans hsmall) (f κ) (W κ)
    (hW κ hκ h100) (hf κ hκ h100) (hb κ hκ h100)

end ClosedLow
end
