import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Weighted
import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseError
import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseDouble
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Peel
import Conjectures.TwinPrimes.OddtwinHalfSelectedSwitch.Mark
import Conjectures.TwinPrimes.OddtwinHalfSelectedSwitch.Small
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear
import Conjectures.TwinPrimes.OddtwinHalfSelectedSwitch.Bind
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Model
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Squarefree.Basic
import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure05

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from goldbach-proofs, Conjectures/TwinPrimes/
OddtwinEightBoxSecondVariable/Subband.lean, single_row_subset_bound_96.
Here the mark carries a bounded polynomial weight, the lower endpoint
may be zero, and the exponent of the cutoff is arbitrary.
-/

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
open OddGoldbach.Pick SuperPolyChar2.Part52JointBinBound

namespace LowBandRows

private theorem weight_abs (W : Poly → ℝ) (hW : ∀ D, |W D| ≤ 1)
    (d : ℝ) (y n v t : ℕ) (a : 𝓚) (h : Poly) (f : Multiset ℕ → ℝ)
    (A₀ C₀ : Poly × Poly → Poly) :
    |∑ r ∈ activeA y n v t a h, ∑ x ∈ vectors (n - t - v),
      let A := A₀ r + r.2 * x
      let J := C₀ r + C a * r.1 * x
      if OddGoldbach.rough y A ∧ OddGoldbach.rough y J
      then shareW d n f v A * Weighted.muw W r.2 J else 0| ≤
    ∑ r ∈ activeA y n v t a h, |∑ x ∈ vectors (n - t - v),
      let A := A₀ r + r.2 * x
      let J := C₀ r + C a * r.1 * x
      if OddGoldbach.rough y A ∧ OddGoldbach.rough y J
      then shareW d n f v A * OddGoldbach.μ J else 0| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  let row := ∑ x ∈ vectors (n - t - v),
    let A := A₀ r + r.2 * x
    let J := C₀ r + C a * r.1 * x
    if OddGoldbach.rough y A ∧ OddGoldbach.rough y J
    then shareW d n f v A * OddGoldbach.μ J else 0
  refine le_trans (b := |W r.2 * row|) (le_of_eq ?_) ?_
  · apply congrArg abs
    unfold row
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [Weighted.muw]
    rw [mul_ite, mul_zero]
    split <;> ring
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hW _)

set_option maxHeartbeats 4000000 in
theorem single_row_subset_bound (p : ℕ) (d u U ε₀ : ℝ)
    (_hd0 : 0 < d) (_hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hε₀ : 0 < ε₀) :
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
  have hd_lt : d < 3 / 8 := by linarith only [huU, hU, h4d]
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
    rw [Weighted.relaxedCell_eq_activeA W ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)]
    refine (weight_abs W hW d y n v u' a h f A₀ C₀).trans ?_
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
    rw [Weighted.relaxedCell_eq_activeA W ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)]
    refine (weight_abs W hW d y n v u' a h f A₀ C₀).trans ?_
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
        calc
          _ = (2 : ℝ) ^ (p * 8) * κ ^ (p * 8) *
              ((2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ)) +
                (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) := by
              rw [pow_add, pow_add]
              ring
          _ ≤ _ := hmul
          _ = _ := by
              dsimp only [εs, ε]
              rw [← pow_mul]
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
end LowBandRows
end

section
/- Adapted from OddtwinBoxDoubleAuxiliary.Target.target_bound_power.
   The split into t ≤ v and v < t follows OddtwinEightBoxSecondVariable.Subband,
   target_real_subband_bound_96, with the same arbitrary weight in both sums. -/
namespace LowBandTarget

private lemma triangle_real (x y : ℝ) : |x - 0| ≤ |x - y| + |y - 0| := abs_sub_le x y 0

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem target_bound_power (p : ℕ) (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ W : Poly → ℝ, (∀ D, |W D| ≤ 1) →
    |BoxBase.targetRealSum W d u U y n a h f| ≤
      (ε * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd1 : d < 1 := by linarith only [hu0, huU, hd2U]
  obtain ⟨k_d, hk_d, hdouble⟩ :=
    BoxBase.double_row_subset_bound (p * 8 + 5) (by omega) d u U (ε / 4) hd0 hu0
      huU hU hd2U (by positivity)
  obtain ⟨k_s, hk_s, hsingle⟩ :=
    LowBandRows.single_row_subset_bound p d u U (ε / 4) hd0 hu0 huU hU h4d (by positivity)
  refine ⟨min (min k_d k_s) 1, by positivity, fun κ hκ0 hκk => ?_⟩
  obtain ⟨hκ, hκ1⟩ := lt_min_iff.mp hκk
  obtain ⟨hκ_d,hκ_s⟩ := lt_min_iff.mp hκ
  obtain ⟨N_d, hN_d⟩ := hdouble κ hκ0 hκ_d
  obtain ⟨N_s, hN_s⟩ := hsingle κ hκ0 hκ_s
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have hc_err : 0 < (ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4) := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt ((2 : ℝ) ^ Q * 6 / ((ε / 2) * ((κ ^ p) ^ 8 * κ ^ 2) * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 4)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max (max N_d N_s) (max N_y 1), fun n hn => ?_⟩
  have hn_d : N_d ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_s : N_s ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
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
  have hrel_eq :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v u') =
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u U n).filter (fun u' => u' ≤ v),
        BoxBase.relaxedCell W d y n a h f v u') +
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u U n).filter (fun u' => v < u'),
        BoxBase.relaxedCell W d y n a h f v u') := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have heq : (degRange u U n).filter (fun u' => ¬ u' ≤ v) =
        (degRange u U n).filter (fun u' => v < u') := by
      ext u'
      simp only [mem_filter, not_le]
    rw [← heq, sum_filter_add_sum_filter_not]
  have hd_b := hN_d n hn_d a ha h hh0 hh_top f hf W hW (degRange u U n) (Finset.Subset.refl _)
  have hs_b := hN_s n hn_s a ha h hh0 hh_top f hf W hW (degRange u U n) (Finset.Subset.refl _)
  have hκpow : κ ^ (p * 8 + 5 - 5) = (κ ^ p) ^ 8 := by rw [Nat.add_sub_cancel, pow_mul]
  rw [hκpow] at hd_b
  have hrel :
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, BoxBase.relaxedCell W d y n a h f v u'| ≤
      ((ε / 2) * (κ ^ p) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    rw [hrel_eq]
    refine (abs_add_le _ _).trans ((add_le_add hs_b hd_b).trans_eq ?_)
    ring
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
    (h4d : 4 * d < 1 + u) (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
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

end LowBandTarget
end

section
/- The truncation and carrier estimates follow OddtwinHalfSelectedSwitch.Peel.
   The new single-row estimate permits l = 0 even though the small prime has positive degree. -/

namespace LowBandPeel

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
    (d l e : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (h4d : 4 * d < 1 + l) (hle : l < e) (hde : d + 2 * e < 1)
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
    LowBandTarget.target_bound_8256 d l e ε_b hd hl hle he h4d hde hε_b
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
    (d l e : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (h4d : 4 * d < 1 + l) (hle : l < e) (hde : d + 2 * e < 1)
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

end LowBandPeel
end

section
/- Adapt the cutoff comparison from OddtwinHalfSelectedSwitch.{Mark,Compare,Cut}.
   Here the selected mass is allowed to be zero. The extra contribution from
   small factors is at most 1/100, giving a total mass of at most 1/4. -/
namespace LowBandCut
open Hat EightSecondProof Finset HalfSelected
open scoped Classical

private lemma valid_low (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ)
    (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 6/25) :
    Valid 0 (1/4) (W I g κ) := by
  constructor
  · intro n ι η _ _ f deg S hf
    have hmass (A : Finset ι) :
        (∑ x ∈ A.image f, (deg x : ℝ) / n) = ∑ x ∈ A, (deg (f x) : ℝ) / n :=
      sum_image hf.injOn
    simp only [W, Function.comp_apply, filter_image, ← image_sdiff _ _ hf, hmass]
  · intro n ι _ deg S hnz
    dsimp only [W] at hnz
    split at hnz
    next ht =>
      let A := S.filter fun x => Hat.y κ n < deg x
      have hA : (∑ x ∈ A, (deg x : ℝ) / n) ∈ I := ht.1
      have hB : (∑ x ∈ S \ A, (deg x : ℝ) / n) ≤ 1/100 := ht.2
      have hB0 : 0 ≤ ∑ x ∈ S \ A, (deg x : ℝ) / n := sum_nonneg fun _ _ => by positivity
      have hAS : A ⊆ S := filter_subset _ _
      rw [← sum_sdiff hAS]
      obtain ⟨hl, hr⟩ := hI _ hA
      exact ⟨by linarith only [hl, hB0], by linarith only [hr, hB]⟩
    next => exact (hnz rfl).elim


private lemma Z_W_bound (I : Set ℝ) (g : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |Z (W I g κ) n m| ≤ (2 : ℝ)^m.card := by
  unfold Z
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S : Finset ↥(mLabels m), (1 : ℝ) := by
      refine sum_le_sum fun S _ => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact W_bound I g κ hg n _ S
    _ = (2 : ℝ)^m.card := by
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
        nsmul_eq_mul, mul_one]
      norm_cast

private lemma compare_terms (I : Set ℝ) (g : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (κ K : ℝ) (hk : 0 < κ)
    (hK : ∀ N : ℕ, (8 : ℝ)^N ≤ K → κ * N ≤ 1 / 100)
    (n : ℕ) (f : Multiset ℕ → ℝ) (hf : ∀ m, |f m| ≤ (2 : ℝ)^m.card)
    (x y : Multiset ℕ) :
    |f x * restricted I g κ n y - f x * Z (W I g κ) n y| ≤ 12 * BoxDual.tail K x y := by
  by_cases hy : (8 : ℝ)^y.card ≤ K
  · rw [equal I g κ n y hk (hK _ hy), sub_self, abs_zero]
    unfold BoxDual.tail
    exact mul_nonneg (by norm_num)
      (add_nonneg (by split <;> positivity) (by split <;> positivity))
  have ht : (8 : ℝ)^y.card * 2^x.card ≤ BoxDual.tail K x y := by
    unfold BoxDual.tail
    rw [ite_eq_left (lt_of_not_ge hy)]
    exact le_add_of_nonneg_left (by split <;> positivity)
  have h2 : (2 : ℝ)^y.card ≤ 8^y.card :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hterm (a : ℝ) (ha : |a| ≤ (2 : ℝ)^y.card) :
      |f x * a| ≤ BoxDual.tail K x y := by
    rw [abs_mul, mul_comm]
    exact (mul_le_mul (ha.trans h2) (hf x) (abs_nonneg _) (by positivity)).trans ht
  have ht0 : 0 ≤ BoxDual.tail K x y := le_trans (by positivity) ht
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (hterm _ (restricted_bound I g hg κ n y))
      (hterm _ (Z_W_bound I g hg κ n y))).trans ?_
  linarith only [ht0]

private lemma emp_mon {F : Type} [Field F] [Fintype F]
    (ρ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f u : Multiset ℕ → ℝ) :
    emp ρ n s h f u =
      (n : ℝ)^2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, TubeSieve.cutoff ρ n < j) ∧
              (∀ j ∈ TubeSieve.shape Y, TubeSieve.cutoff ρ n < j)
          then f (TubeSieve.shape X) * u (TubeSieve.shape Y) else 0 := by
  dsimp only [Hat.emp]
  rw [show Hat.sing h = TubeSieve.sing h from TubeSieve.series_eq h]
  congr 1
  refine (TubeSieve.mon_sum n (fun X =>
    let Y := Polynomial.C (s : F) * X + h
    if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
        (∀ j ∈ Hat.typ X, Hat.y ρ n < j) ∧ (∀ j ∈ Hat.typ Y, Hat.y ρ n < j)
    then f (Hat.typ X) * u (Hat.typ Y)
    else 0)).trans ?_
  refine Finset.sum_congr rfl fun X _ => ?_
  dsimp only [Hat.typ, TubeSieve.shape, Hat.y, TubeSieve.cutoff]
  exact if_congr Iff.rfl rfl rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private lemma compare_low (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g : ℝ → ℝ)
    (hg : ∀ t ∈ I, |g t| ≤ 1)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (hf : ∀ κ n m, |f κ n m| ≤ (2 : ℝ)^m.card) :
    Vanish (F := F) (fun κ n s h =>
      emp (κ^512) n s h (f κ n) (restricted I g κ n) -
      emp (κ^512) n s h (f κ n) (Z (W I g κ) n)) := by
  intro ε hε
  obtain ⟨k₁, hk₁, htail⟩ := BoxDual.tail_bound h2 hε
  obtain ⟨k₂, hk₂, hsmall⟩ := HalfSelected.small
  refine ⟨min (min k₁ k₂) 1, lt_min (lt_min hk₁ hk₂) zero_lt_one, fun κ hk hκ => ?_⟩
  have hk1 : κ ≤ k₁ := hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hk2 : κ ≤ k₂ := hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hk3 : κ ≤ 1 := hκ.trans (min_le_right _ _)
  let ρ := κ ^ 512
  have hρ : ρ ≤ κ := pow_le_of_le_one hk.le hk3 (by decide : (512 : ℕ) ≠ 0)
  filter_upwards [htail ρ (pow_pos hk _) (hρ.trans hk1)] with n hn
  intro s h hh
  have hs : 0 < TubeSieve.sing h := TubeSieve.sing_pos (TubeSieve.parity h2) hh.1
  have hq : 0 < FqtShort.orderF F := FqtShort.order_pos
  have hp : 0 ≤ (n : ℝ)^2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) := by positivity
  rw [emp_mon ρ n s h (f κ n) (restricted I g κ n),
    emp_mon ρ n s h (f κ n) (Z (W I g κ) n), ← mul_sub, abs_mul, abs_of_nonneg hp,
    ← Finset.sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp) (hn s h hh.1 hh.2)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
  dsimp only
  split
  · exact compare_terms I g hg κ _ hk (hsmall κ hk hk2) n (f κ n) (hf κ n) _ _
  · rw [sub_self, abs_zero]


noncomputable section

private def extra (f : ℝ → ℕ → Multiset ℕ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if ∀ j ∈ m, Hat.y κ n < j then 0 else f κ n m

private lemma extra_zero (f : ℝ → ℕ → Multiset ℕ → ℝ)
    (κ : ℝ) (hκ : 0 < κ) (hk : κ ≤ 1/100) (n : ℕ) (m : Multiset ℕ)
    (h : ∀ j ∈ m, 1/50 ≤ (j:ℝ)/n) : extra f κ n m = 0 := by
  unfold extra
  apply ite_eq_left
  intro j hj
  have h1 := h _ hj
  have hn : 0 < (n:ℝ) := by
    by_contra! hnot
    have hz := le_antisymm hnot (Nat.cast_nonneg n)
    rw [hz, div_zero] at h1
    norm_num at h1
  have h2 : κ * (n:ℝ) < (j:ℝ) := (lt_div_iff₀ hn).mp (by linarith only [hk, h1])
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.floor_lt (by positivity) |>.mpr h2)

set_option maxHeartbeats 1200000 in
private lemma extra_eq {F : Type} [Field F] [Fintype F] (I : Set ℝ) (g : ℝ → ℝ)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (κ η : ℝ) (hκη : η ≤ κ)
    (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    emp η n s h (f κ n) (restricted I g κ n) - emp κ n s h (f κ n) (raw I g n) =
      emp η n s h (extra f κ n) (restricted I g κ n) := by
  have hcut : Hat.y η n ≤ Hat.y κ n :=
    min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right
      hκη (Nat.cast_nonneg n))) le_rfl
  have aux (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (x z : Multiset ℕ) :
      (if A ∧ B ∧ C ∧ (∀ j ∈ x, Hat.y η n < j) ∧ (∀ j ∈ z, Hat.y η n < j)
       then f κ n x * restricted I g κ n z else 0) -
      (if A ∧ B ∧ C ∧ (∀ j ∈ x, Hat.y κ n < j) ∧ (∀ j ∈ z, Hat.y κ n < j)
       then f κ n x * raw I g n z else 0) =
      (if A ∧ B ∧ C ∧ (∀ j ∈ x, Hat.y η n < j) ∧ (∀ j ∈ z, Hat.y η n < j)
       then extra f κ n x * restricted I g κ n z else 0) := by
    unfold restricted extra
    by_cases hz : ∀ j ∈ z, Hat.y κ n < j
    · by_cases hx : ∀ j ∈ x, Hat.y κ n < j
      · have hz' : ∀ j ∈ z, Hat.y η n < j :=
          fun j hj => hcut.trans_lt (hz j hj)
        have hx' : ∀ j ∈ x, Hat.y η n < j :=
          fun j hj => hcut.trans_lt (hx j hj)
        simp [eq_true hz, eq_true hx, eq_true hz', eq_true hx']
      · simp [hx]
    · simp [hz]
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  let X := Hat.enc n x
  let Y := Polynomial.C (s:F) * X + h
  exact aux Y.Monic (Y.natDegree = n) (Squarefree (X * Y)) (Hat.typ X) (Hat.typ Y)

theorem cut (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g : ℝ → ℝ) (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 6/25)
    (hg : ∀ t ∈ I, |g t| ≤ 1)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (hf : ∀ κ n m, |f κ n m| ≤ (2:ℝ)^m.card) :
    Vanish (F := F) (fun κ n s h =>
      emp (κ^512) n s h (f κ n) (restricted I g κ n) - emp κ n s h (f κ n) (raw I g n)) := by
  have hfb (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |extra f κ n m| ≤ (2:ℝ)^m.card := by
    unfold extra
    split
    · rw [abs_zero]; positivity
    · exact hf κ n m
  have ha := compare_low F h2 I g hg (extra f) hfb
  have hb := LowBandPeel.peel F h2 (1/50) 0 (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (extra f) (W I g) (fun κ _ _ => valid_low I g κ hI)
    (fun κ hκ hk => extra_zero f κ hκ hk)
    (fun κ _ _ => Or.inr ⟨fun n m => (hfb κ n m).trans
      ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 8) _).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 6))),
      fun n {_} [_] deg S => W_bound I g κ hg n deg S⟩)
  have hv := Hat.van_add ha hb
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨min k 1, lt_min hk zero_lt_one, fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ (hkκ.trans (min_le_left _ _))] with n hn s h hh
  have hh' := hn s h hh
  rw [sub_add_cancel] at hh'
  have hpow : κ^512 ≤ κ :=
    pow_le_of_le_one hκ.le (hkκ.trans (min_le_right _ _)) (by decide : (512:ℕ) ≠ 0)
  rw [extra_eq I g f κ _ hpow]
  exact hh'

end
end LowBandCut
end

section
/- Adapted under Apache 2.0 from OddtwinHalfSelectedSwitch/Bind.lean and
   OddtwinHalfSelectedSwitch/Model.lean. The low interval uses RemainderModel.lm_limit
   with the normalization 1/(1+c). Only the selected factors use model_small. -/
namespace LowBandSwitch
open HalfSelected
open Hat Finset EightSecondProof
open DswCubicOT DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned
open scoped Classical
noncomputable section

private lemma model_restricted_eq (I : Set ℝ) (g : ℝ → ℝ) (κ' κ : ℝ)
    (hκ : κ' ≤ κ) (n : ℕ) :
    model κ' n (restricted I g κ n) = model κ n (raw I g n) := by
  have hy : Hat.y κ' n ≤ Hat.y κ n :=
    min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg n))) le_rfl
  unfold model
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold restricted
  by_cases h : ∀ j ∈ p.parts, Hat.y κ n < j
  · have h' : ∀ j ∈ p.parts, Hat.y κ' n < j := fun j hj => hy.trans_lt (h j hj)
    simp only [ite_eq_left h, ite_eq_left h']
  · simp only [ite_eq_right h, mul_zero, ite_self]


private lemma low_model (c κ : ℝ) (n : ℕ) :
    model κ n (raw (Set.Ico 0 (6/25)) (fun t => (t-c)/(1+c)) n) =
      RemainderModel.lm c (Hat.y κ n) n / (1+c) := by
  unfold model RemainderModel.lm
  rw [sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_div_assoc]
  congr 1
  unfold raw RemainderModel.low
  rw [sum_div]
  refine sum_congr rfl fun S _ => ?_
  let t := mass n p.parts S
  change @ite ℝ (t ∈ Set.Ico (0:ℝ) (6/25)) (Classical.propDecidable _)
    ((t-c)/(1+c)*(-1:ℝ)^Sᶜ.card) 0 =
    (if t ∈ Set.Ico (0:ℝ) (6/25) then
      (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c)*(-1:ℝ)^Sᶜ.card else 0)/(1+c)
  by_cases h : t ∈ Set.Ico (0:ℝ) (6/25)
  · have hne : t ≠ 1/2 := by linarith [h.2]
    simp only [ite_eq_left h, ite_eq_right hne]
    ring
  · simp only [ite_eq_right h,zero_div]

private lemma small (c : ℝ) (hc : 0<c) (φ : ℝ → ℝ)
    (hp : ∀ t, |φ t| ≤ 1)
    (hp0 : ∀ t, t < 19 / 40 → φ t = 0) (ε : ℝ) (hε : 0 < ε) :
    let I := Set.Ico (0:ℝ) (6/25)
    let g := fun t : ℝ => (t-c)/(1+c)
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop,
        |model κ n (raw I g n)| ≤ ε ∧
        |model κ n (sel φ (1 / 2) n)| ≤ ε ∧
        |model (κ ^ 512) n (sel φ (1 / 2 - κ ^ 256) n)| ≤ ε ∧
        model (κ ^ 512) n (restricted I g κ n) = model κ n (raw I g n) := by
  intro I g
  obtain ⟨k,hk,H⟩ := RemainderModel.lm_limit hc hε
  obtain ⟨l,hl,L⟩ := HalfSelected.model_small ∅ (fun _ => 0) φ
    (by simp) (by simp) hp hp0 ε hε
  refine ⟨min k (min l 1), lt_min hk (lt_min hl zero_lt_one), ?_⟩
  intro κ hκ hkκ
  obtain ⟨hk',hl',h1⟩ := (show κ ≤ k ∧ κ ≤ l ∧ κ ≤ 1 by simpa only [le_min_iff] using hkκ)
  have hpow : κ ^ 512 ≤ κ := pow_le_of_le_one hκ.le h1 (by decide : (512 : ℕ) ≠ 0)
  filter_upwards [H κ hκ hk',L κ hκ hl'] with n hn hs
  refine ⟨?_,hs.2.1,hs.2.2.1,model_restricted_eq I g _ _ hpow n⟩
  unfold I g
  rw [low_model,abs_div,abs_of_pos (by positivity : 0 < 1+c)]
  exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1+c)).trans hn

private def lower (φ : ℝ → ℝ) (κ : ℝ) := sel φ (1/2 - κ^256)

private def rim (φ : ℝ → ℝ) (κ : ℝ) :=
  sel (fun t => if 1/2 - κ^256 < t then φ t else 0) (1/2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma rim_support (φ : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ)
    (h : rim φ κ n m ≠ 0) : ∃ S : Finset ↥(mLabels m),
      1/2 - κ^256 < mass n m S ∧ mass n m S ≤ 1/2 := by
  by_contra hs
  apply h
  unfold rim sel
  apply sum_eq_zero
  intro S _
  split
  next ht =>
    dsimp only
    rw [ite_eq_right (show ¬ 1/2 - κ^256 < mass n m S from
      fun hu => hs ⟨S, hu, ht⟩), mul_zero]
  · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma split_sel (φ : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :
    lower φ κ n m + rim φ κ n m = sel φ (1/2) n m := by
  unfold lower rim sel
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hk : 0 ≤ κ^256 := by positivity
  by_cases hl : mass n m S ≤ 1/2 - κ^256
  · have hu : mass n m S ≤ 1/2 := by linarith
    simp only [hl, hu, not_lt.mpr hl, ↓reduceIte, mul_zero, add_zero]
  · simp only [hl, lt_of_not_ge hl, ↓reduceIte, zero_add]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma split_emp {F : Type} [Field F] [Fintype F] (φ : ℝ → ℝ)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (g : Multiset ℕ → ℝ) :
    emp κ n s h (lower φ κ n) g + emp κ n s h (rim φ κ n) g =
      emp κ n s h (sel φ (1/2) n) g := by
  unfold emp
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_add_ite, ← add_mul, split_sel, zero_add]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma far_dir (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g φ : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ t, |φ t| ≤ 1) :
    Vanish (F:=F) (fun κ n s h =>
      dir (κ^512) n s h (lower φ κ n) (restricted I g κ n)) := by
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  have hv := far hq φ hp (restricted I g) (restricted_bound I g hg)
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ hkκ] with n hn s h hh
  have he (f g : Multiset ℕ → ℝ) :
      emp (κ^512) n s h f g = empiricalPairMeasure F (κ^512) n s h f g :=
    BoxUnsigned.emp_eq _ _ _ _ f g
  have hm (f : Multiset ℕ → ℝ) : model (κ^512) n f = modelMeasure (κ^512) n f := by
    unfold model modelMeasure lambdaWeight
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp [roughPartitions, Nat.Partition.restricted, Hat.y, roughCutoff]
  have hs : lower φ κ n = unsignedMarkType n (1/2-κ^256) φ := by
    funext m
    unfold lower sel unsignedMarkType
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  unfold dir
  rw [he, hm, hm, hs]
  exact hn s h ((BoxUnsigned.good_iff n s h).mp hh)


variable (cut : ∀ (F : Type) [Field F] [Fintype F], (2:F) ≠ 0 →
    ∀ (I : Set ℝ) (g : ℝ → ℝ), (∀ t ∈ I, 0 ≤ t ∧ t ≤ 6/25) →
      (∀ t ∈ I, |g t| ≤ 1) → ∀ f : ℝ → ℕ → Multiset ℕ → ℝ,
      (∀ κ n m, |f κ n m| ≤ (2:ℝ)^m.card) →
      Vanish (F := F) (fun κ n s h =>
        emp (κ^512) n s h (f κ n) (restricted I g κ n) - emp κ n s h (f κ n) (raw I g n)))
include cut

private lemma lower_emp (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (c : ℝ) (hc0 : 0<c) (φ : ℝ → ℝ) (hp : ∀ t, |φ t| ≤ 1)
    (hp0 : ∀ t, t < 19/40 → φ t = 0)
    (hg : ∀ t ∈ Set.Ico (0:ℝ) (6/25), |(t-c)/(1+c)| ≤ 1) :
    let I := Set.Ico (0:ℝ) (6/25)
    let g := fun t : ℝ => (t-c)/(1+c)
    Vanish (F:=F) (fun κ n s h => emp κ n s h (lower φ κ n) (raw I g n)) := by
  intro I g
  have hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 6/25 := fun _ h => ⟨h.1,h.2.le⟩
  have hv := far_dir F h2 I g φ hg hp
  have hc := cut F h2 I g hI hg (lower φ) (fun κ => sel_bound φ hp _)
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨k₁, hk₁, H₁⟩ := hv _ h3
  obtain ⟨k₂, hk₂, H₂⟩ := hc _ h3
  obtain ⟨k₃, hk₃, H₃⟩ := small c hc0 φ hp hp0 _ (lt_min h3 zero_lt_one)
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hkκ => ?_⟩
  obtain ⟨ha, hb⟩ := le_min_iff.mp hkκ
  obtain ⟨hb, hd⟩ := le_min_iff.mp hb
  filter_upwards [H₁ κ hκ ha, H₂ κ hκ hb, H₃ κ hκ hd] with n hn₁ hn₂ hn₃ s h hh
  obtain ⟨hm, _, hl, he⟩ := hn₃
  have hprod : |model (κ^512) n (lower φ κ n) * model (κ^512) n (restricted I g κ n)| ≤ ε/3 := by
    rw [abs_mul, he]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm.trans (min_le_right _ _))).trans
      (hl.trans (min_le_left _ _))
  have h₁ := hn₁ s h hh
  unfold dir at h₁
  have h₂ := hn₂ s h hh
  rw [abs_le] at h₁ h₂ hprod ⊢
  constructor <;> linarith only [h₁, h₂, hprod]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
theorem swap (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0<c) (φ : ℝ → ℝ) (hp : ∀ t, |φ t| ≤ 1)
    (hp0 : ∀ t, t < 19/40 → φ t = 0) :
    Hat.Vanish (F:=F) (fun κ n s h => Hat.D κ n s h
      (HalfSelected.raw (Set.Ico 0 (6/25)) (fun t => (t-c)/(1+c)) n)
      (HalfSelected.sel φ (1/2) n)) := by
  let I := Set.Ico (0:ℝ) (6/25)
  let g := fun t : ℝ => (t-c)/(1+c)
  have hg : ∀ t ∈ I, |g t| ≤ 1 := by
    intro t ht
    unfold g
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+c),div_le_iff₀ (by positivity),one_mul,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have hr := narrow F h2 (rim φ) (raw I g)
    (fun κ => sel_bound (fun t => if 1/2 - κ^256 < t then φ t else 0)
      (fun t => by split; exact hp t; norm_num) (1/2))
    (raw_bound I g hg) (rim_support φ)
  have hl : Vanish (F:=F) (fun κ n s h => emp κ n s h (lower φ κ n) (raw I g n)) :=
    lower_emp cut F h2 c hc φ hp hp0 hg
  have hv : Vanish (F:=F) (fun κ n s h => emp κ n s h (sel φ (1/2) n) (raw I g n)) := by
    have ha := Hat.van_add hl hr
    simp only [split_emp] at ha
    exact ha
  have hv' := Hat.van_flip F h2 _ _ hv
  intro ε hε
  obtain ⟨k₁, hk₁, H₁⟩ := hv _ (half_pos hε)
  obtain ⟨k₂, hk₂, H₂⟩ := hv' _ (half_pos hε)
  obtain ⟨k₃, hk₃, H₃⟩ := small c hc φ hp hp0 _ (lt_min (half_pos hε) zero_lt_one)
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hkκ => ?_⟩
  obtain ⟨ha, hb⟩ := le_min_iff.mp hkκ
  obtain ⟨hb, hd⟩ := le_min_iff.mp hb
  filter_upwards [H₁ κ hκ ha, H₂ κ hκ hb, H₃ κ hκ hd] with n hn₁ hn₂ hn₃ s h hh
  obtain ⟨hm, hs, _, _⟩ := hn₃
  have hprod : |model κ n (raw I g n) * model κ n (sel φ (1/2) n)| ≤ ε/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hs.trans (min_le_right _ _))).trans
      (hm.trans (min_le_left _ _))
  have h₁ := hn₁ s h hh
  have h₂ := hn₂ s h hh
  unfold D dir
  rw [abs_le] at h₁ h₂ hprod ⊢
  constructor <;> linarith only [h₁, h₂, hprod]

end
end LowBandSwitch
end

section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace LowestBandData

variable {F : Type} [Field F] [Fintype F]

def sing (h : Polynomial F) := ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
  if π.val ∣ h then (1 - ((Fintype.card F:ℝ) ^ π.val.natDegree)⁻¹)⁻¹
  else 1 - (((Fintype.card F:ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2

def enc (n : ℕ) (x : Fin n → F) := Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)

def good (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n

def labels (m : Multiset ℕ) := m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)

def wt (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) := (x.1.1:ℝ) / n

def Z (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) :=
  ∑ S : Finset ↥(labels m),
    let t := (∑ a ∈ S, wt n m a)
    if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0

def y (κ : ℝ) (n : ℕ) := min ⌊κ * n⌋₊ (n-1)

def typ (X : Polynomial F) := (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree

def emp (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  (n:ℝ)^2 / ((Fintype.card F:ℝ)^n * sing h) * ∑ x : Fin n → F,
    let X := enc n x
    let Y := Polynomial.C (s:F)*X+h
    if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
        (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
    then f (typ X) * g (typ Y) else 0

def vanish (H : ℝ → ℕ → Fˣ → Polynomial F → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε

def model (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :=
  ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
    ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
      ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts

def dir (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  emp κ n s h f g - model κ n f * model κ n g

def D (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  (dir κ n s h f g + dir κ n s h g f)/2

def mass (n : ℕ) (m : Multiset ℕ) (S : Finset ↥(labels m)) := ∑ x ∈ S, wt n m x

end LowestBandData
end
end

section
open Finset Polynomial Filter
open scoped Classical
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ClosureAssembly DswCubicOT.Char3ConcreteUnsigned
open DswCubicOT.Char3UnsignedClosure
namespace LowestBandData
variable {F : Type} [Field F] [Fintype F]

private theorem hu_sing (h : Polynomial F) : singularSeries F h = sing h := by
  unfold singularSeries sing
  refine tprod_congr fun π => ?_
  simp only [singularLocalFactor,polyNorm,π.property.1.ne_zero,↓reduceIte,Nat.cast_pow]

private theorem hu_model (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :
    modelMeasure κ n f = model κ n f := by
  unfold modelMeasure model
  refine sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [mem_roughPartitions,mem_filter,mem_univ,true_and]
  rfl

omit [Fintype F] in
private theorem hu_rough {n y : ℕ} {P Q : Polynomial F} (hp : P ∈ M F n) :
    (P ∈ Rough F n y ∧ Q ∈ Rough F n y ∧ Squarefree (P * Q)) ↔
    (Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
      (∀ j ∈ typ P, y < j) ∧ (∀ j ∈ typ Q, y < j)) := by
  constructor
  · rintro ⟨hP,hQ,hs⟩
    exact ⟨hQ.1.1,hQ.1.2,hs,factorDegreeType_gt_of_rough hP,factorDegreeType_gt_of_rough hQ⟩
  · rintro ⟨hm,hn,hs,hP,hQ⟩
    rw [mem_rough_iff_factors,mem_rough_iff_factors]
    exact ⟨⟨hp,hs.of_mul_left,fun p h => hP _ (Multiset.mem_map.mpr
      ⟨p, Multiset.mem_toFinset.mp h,rfl⟩)⟩,
      ⟨⟨hm,hn⟩,hs.of_mul_right,fun p h => hQ _ (Multiset.mem_map.mpr
      ⟨p, Multiset.mem_toFinset.mp h,rfl⟩)⟩,hs⟩

private theorem hu_reindex (n : ℕ) (f : Polynomial F → ℝ) :
    (∑ p : M F n, f p.val) = ∑ x : Fin n → F, f (enc n x) := by
  let e : M F n ≃ (Fin n → F) :=
    (monicEquivDegreeLT (R := F) n).trans (degreeLTEquiv F n).toEquiv
  symm
  refine Fintype.sum_equiv e.symm _ _ fun x => ?_
  change f (enc n x) = f (X^n + ∑ i : Fin n, monomial i.val (x i))
  simp only [enc,C_mul_X_pow_eq_monomial]

set_option maxHeartbeats 650000 in
theorem hu_dir (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n s h f g = dir κ n s h f g := by
  unfold directedRoughDiscrepancy dir
  rw [hu_model,hu_model]
  congr 1
  unfold empiricalPairMeasure pairSum emp
  rw [hu_sing]
  congr 1
  let w := fun P : Polynomial F =>
    let Q := affine F s h P
    if Q.Monic ∧ Q.natDegree=n ∧ Squarefree (P*Q) ∧
        (∀ j ∈ typ P, y κ n < j) ∧ (∀ j ∈ typ Q, y κ n < j)
    then f (typ P) * g (typ Q) else 0
  refine Eq.trans ?_ (hu_reindex n w)
  refine sum_congr rfl fun P _ => ?_
  dsimp only [w]
  have he := hu_rough (Q := affine F s h P.val) (y := roughCutoff κ n) P.property
  split
  · rename_i hx
    exact (ite_eq_left (he.mp hx)).symm
  · rename_i hx
    exact (ite_eq_right (mt he.mpr hx)).symm


end LowestBandData
end

section
namespace LowestBandData
open DswCubicOT.RoughDiscrepancy

variable {F : Type} [Field F] [Fintype F]

private theorem D_as_rough (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f z : Multiset ℕ → ℝ) :
    D κ n s h f z = roughDiscrepancy F κ n s h f z := by
  unfold D roughDiscrepancy
  rw [hu_dir, hu_dir]

theorem D_congr_left (κ : ℝ) {n : ℕ} (_hn : 0 < n) (s : Fˣ) (h : Polynomial F)
    (f g z : Multiset ℕ → ℝ)
    (hfg : ∀ m : Multiset ℕ, m.sum = n → (∀ j ∈ m, 0 < j) → f m = g m) :
    D κ n s h f z = D κ n s h g z := by
  rw [D_as_rough, D_as_rough]
  apply roughDiscrepancy_congr_left
  intro _ m hm hrough
  exact hfg m hm fun j hj => (Nat.zero_le _).trans_lt (hrough j hj)

theorem D_add_left (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g z : Multiset ℕ → ℝ) :
    D κ n s h (fun m => f m + g m) z = D κ n s h f z + D κ n s h g z := by
  simp only [D_as_rough, roughDiscrepancy_add_left]

theorem D_sub_left (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g z : Multiset ℕ → ℝ) :
    D κ n s h (fun m => f m - g m) z = D κ n s h f z - D κ n s h g z := by
  rw [eq_sub_iff_add_eq, ← D_add_left]
  simp only [sub_add_cancel]

theorem D_comm (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f z : Multiset ℕ → ℝ) :
    D κ n s h f z = D κ n s h z f := by
  unfold D
  rw [add_comm]

end LowestBandData
end

section
open Finset Filter LowestBandData DswCubicOT DswCubicOT.RoughDiscrepancy
open scoped Classical
noncomputable section
namespace LowestBandCut
variable {F : Type} [Field F] [Fintype F]

def R (c : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  ∑ S : Finset ↥(LowestBandData.labels m),
    let t := ∑ a ∈ S, LowestBandData.wt n m a
    if t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1)*(1-c-t)*(-1:ℝ)^S.card else 0

private def P (m : Multiset ℕ) := if m.card = 1 then (1:ℝ) else 0
private def T (c : ℝ) (n : ℕ) (I : Set ℝ) := LowestBandData.Z n I (fun t => t-c)

private lemma reflect (c : ℝ) {n : ℕ} (hn : 0 < n) {m : Multiset ℕ} (hm : m.sum = n) :
    P m - T c n (Set.Iic (1/2)) m = R c n m := by
  have hsum : ∑ i, wt n m i = 1 := sum_partWeight hn hm
  have hcard : Fintype.card ↥(labels m) = m.card :=
    (Fintype.card_coe _).trans (card_partLabels m)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero hm0
  have : Nonempty ↥(labels m) :=
    ⟨⟨(j,0),mem_partLabels.mpr ⟨hj, Multiset.count_pos.mpr hj⟩⟩⟩
  have start := Mark.prime_sub_Zc_marked_only (wt n m) hsum c
  rw [Mark.Zc_eq_Z_lower, Mark.p1, hcard] at start
  refine start.trans ?_
  unfold R
  refine sum_congr rfl fun S _ => ?_
  change Mark.lowerWeight (mass n m S) * (-1:ℝ)^S.card * (1-c-mass n m S) =
    if mass n m S ≤ 1/2 then (if mass n m S = 1/2 then (1:ℝ)/2 else 1)*(1-c-mass n m S)*(-1:ℝ)^S.card else 0
  simp only [Mark.lowerWeight, Mark.tieWeight]
  split_ifs <;> ring

private lemma splitT (c : ℝ) (n : ℕ) (r : ℝ) (hr : 6/25 ≤ r) (m : Multiset ℕ) :
    T c n (Set.Icc 0 r) m = T c n (Set.Ico 0 (6/25)) m + T c n (Set.Icc (6/25) r) m := by
  unfold T LowestBandData.Z
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  simp only [Set.mem_Icc,Set.mem_Ico]
  split_ifs <;> grind

private lemma halfT (c : ℝ) (n : ℕ) (m : Multiset ℕ) :
    T c n (Set.Iic (1/2)) m = T c n (Set.Icc 0 (1/2)) m := by
  unfold T LowestBandData.Z
  refine sum_congr rfl fun S _ => ?_
  have hnonneg : 0 ≤ ∑ x ∈ S, wt n m x := sum_nonneg fun x _ => by unfold wt; positivity
  simp only [Set.mem_Iic, Set.mem_Icc, hnonneg, true_and]

private lemma general (κ c : ℝ) {n : ℕ} (hn : 0 < n) (s : Fˣ) (h : Polynomial F)
    (g : Multiset ℕ → ℝ) :
    D κ n s h P g - D κ n s h (T c n (Set.Iic (1/2))) g = D κ n s h (R c n) g := by
  rw [← D_sub_left]
  exact D_congr_left κ hn s h _ _ _ fun _ hm _ => reflect c hn hm

private lemma low (κ c : ℝ) {n : ℕ} (hn : 0 < n) (s : Fˣ) (h : Polynomial F)
    (g : Multiset ℕ → ℝ) :
    D κ n s h P g - D κ n s h (T c n (Set.Ico 0 (6/25))) g -
      D κ n s h (T c n (Set.Icc (6/25) (1/2))) g = D κ n s h (R c n) g := by
  rw [← general κ c hn s h g, funext (halfT c n), funext (splitT c n (1/2) (by norm_num)), D_add_left]
  ring

set_option maxHeartbeats 800000 in
theorem lowClosed (H : ∀ (F : Type) [Field F] [Fintype F], (2:F) ≠ 0 → ∀ c:ℝ, 0<c →
    LowestBandData.vanish (F:=F) (fun κ n s h => LowestBandData.D κ n s h (R c n)
      (LowestBandData.Z n (Set.Ico 0 (6/25)) (fun t => t-c)))) : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let H := fun (n : ℕ) => Zc n c (Set.Icc (6/25) (1/2))
    let prime := fun (m : Multiset ℕ) => if m.card = 1 then (1:ℝ) else 0
    vanish (fun κ n s h => D κ n s h prime (L n) - D κ n s h (L n) (L n) - D κ n s h (H n) (L n))) := by
  classical
  intro F _ _ h2 c hc q sing enc good labels wt Z Zc y typ emp vanish model dir D L Hh prime ε he
  obtain ⟨k,hk,hK⟩ := H F h2 c hc ε he
  refine ⟨k,hk,?_⟩
  intro κ hκ hκ'
  filter_upwards [hK κ hκ hκ',eventually_gt_atTop (0:ℕ)] with n hN hn
  intro s h hg
  have e := hN s h hg
  exact (congrArg abs (low κ c hn s h (L n))).le.trans e
end LowestBandCut
end
end

section
open Finset Filter LowestBandData DswCubicOT.RoughDiscrepancy
open scoped Classical
noncomputable section
namespace LowestBandParts
variable {F : Type} [Field F] [Fintype F]

private def lo (c t : ℝ) := if 0 ≤ t ∧ t ≤ 19/40 then (1-c-t)/(1+c) else 0
private def hi (c t : ℝ) := if 19/40 < t ∧ t ≤ 1/2 then
    (if t = 1/2 then (1:ℝ)/2 else 1)*(1-c-t)/(1+c) else 0

private lemma part (c : ℝ) (hc : 0 < c) (t z : ℝ) (ht : 0 ≤ t) :
    (if t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1)*(1-c-t)*z else 0) =
    (1+c)*((if t ≤ 1/2 then z * hi c t else 0) +
      (if t ≤ 19/40 then z * lo c t else 0)) := by
  have h : 0 < 1+c := by positivity
  unfold lo hi
  split_ifs <;> first | exfalso; linarith | exfalso; grind | field_simp; ring

private lemma expandR (c : ℝ) (hc : 0 < c) (n : ℕ) :
    LowestBandCut.R c n = fun m => (1+c)*(HalfSelected.sel (hi c) (1/2) n m + HalfSelected.sel (lo c) (19/40) n m) := by
  funext m
  unfold LowestBandCut.R HalfSelected.sel
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro S _
  exact part c hc _ _ (sum_nonneg fun x _ => by unfold wt; positivity)

private def normG (c t : ℝ) := (t-c)/(1+c)

private lemma expandZ (c : ℝ) (hc : 0 < c) (n : ℕ) (I : Set ℝ) :
    Z n I (fun t => t-c) = fun m => (1+c)*Z n I (normG c) m := by
  funext m
  unfold Z normG
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  dsimp only
  have h : 0 < 1+c := by positivity
  split
  · field_simp
  · rw [mul_zero]

private lemma scaleD (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (u : ℝ)
    (f g : Multiset ℕ → ℝ) :
    D κ n s h (fun m => u*f m) (fun m => u*g m) = u^2 * D κ n s h f g := by
  unfold D
  simp only [← hu_dir, directedRoughDiscrepancy_const_mul_left,
    directedRoughDiscrepancy_const_mul_right]
  ring

private lemma bounded {x c : ℝ} (hc : 0 < c) (hx : -(1+c) ≤ x ∧ x ≤ 1+c) :
    |x/(1+c)| ≤ 1 := by
  rw [abs_div,abs_of_pos (show 0 < 1+c by positivity),div_le_iff₀ (by positivity),one_mul]
  exact abs_le.mpr hx

theorem joined
    (upper : ∀ (F : Type) [Field F] [Fintype F], (2:F) ≠ 0 →
      ∀ (c : ℝ), 0 < c → ∀ (φ : ℝ → ℝ), (∀ t, |φ t| ≤ 1) → (∀ t, t < 19/40 → φ t = 0) →
      LowestBandData.vanish (F:=F) (fun κ n s h => LowestBandData.D κ n s h
        (LowestBandData.Z n (Set.Ico 0 (6/25)) (fun t => (t-c)/(1+c))) (HalfSelected.sel φ (1/2) n)))
    (lower : ∀ (F : Type) [Field F] [Fintype F], (2:F) ≠ 0 →
      ∀ (I : Set ℝ) (g φ : ℝ → ℝ), (∀ t ∈ I, 0 ≤ t ∧ t ≤ 6/25) →
      (∀ t ∈ I, |g t| ≤ 1) → (∀ t, |φ t| ≤ 1) →
      LowestBandData.vanish (F:=F) (fun κ n s h => LowestBandData.D κ n s h (LowestBandData.Z n I g) (HalfSelected.sel φ (19/40) n))) :
    ∀ (F : Type) [Field F] [Fintype F], (2:F) ≠ 0 → ∀ c:ℝ, 0<c →
    LowestBandData.vanish (F:=F) (fun κ n s h => LowestBandData.D κ n s h (LowestBandCut.R c n)
      (LowestBandData.Z n (Set.Ico 0 (6/25)) (fun t => t-c))) := by
  intro F _ _ h2 c hc ε he
  let I := Set.Ico (0:ℝ) (6/25)
  have hg : ∀ t ∈ I, |normG c t| ≤ 1 := by
    intro t ht
    apply bounded hc
    constructor <;> linarith [ht.1,ht.2]
  have hhi : ∀ t, |hi c t| ≤ 1 := by
    intro t
    unfold hi
    split
    · rename_i ht
      apply bounded hc
      split <;> constructor <;> linarith [ht.1,ht.2]
    · norm_num
  have hlo : ∀ t, |lo c t| ≤ 1 := by
    intro t
    unfold lo
    split
    · rename_i ht
      apply bounded hc
      constructor <;> linarith [ht.1,ht.2]
    · norm_num
  have h0 : ∀ t, t < 19/40 → hi c t = 0 := by
    intro t ht
    exact ite_eq_right (fun h => (not_lt.mpr ht.le) h.1)
  let δ := ε / (2*(1+c)^2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk,hK⟩ := upper F h2 c hc (hi c) hhi h0 δ hd
  obtain ⟨l,hl,hL⟩ := lower F h2 I (normG c) (lo c) (fun _ ht => ⟨ht.1, ht.2.le⟩) hg hlo δ hd
  refine ⟨min k l,lt_min hk hl,?_⟩
  intro κ hκ hκ'
  filter_upwards [hK κ hκ (le_min_iff.mp hκ').1,hL κ hκ (le_min_iff.mp hκ').2] with n H L
  intro s h hh
  rw [expandR c hc,expandZ c hc,scaleD,D_add_left,D_comm κ n s h (HalfSelected.sel (hi c) _ n),
    D_comm κ n s h (HalfSelected.sel (lo c) _ n),abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (H s h hh) (L s h hh)))
    (sq_nonneg (1+c))).trans
  unfold δ
  have hp : 0 < 1+c := by positivity
  field_simp
  linarith

end LowestBandParts
end
end

section
open Finset Filter LowestBandData
open scoped Classical
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ClosureAssembly
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure

namespace LowestBandLow

private theorem lower_Z_bound (I : Set ℝ) (g : ℝ → ℝ)
    (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 6/25) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (n : ℕ) (m : Multiset ℕ) : |LowestBandData.Z n I g m| ≤ (2 : ℝ)^m.card := by
  unfold LowestBandData.Z
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S : Finset ↥(LowestBandData.labels m), (1 : ℝ) := by
      refine Finset.sum_le_sum fun S _ => ?_
      dsimp only
      split
      · rename_i ht
        have ht' : (∑ a ∈ S, LowestBandData.wt n m a) ≠ 1/2 := by linarith only [(hI _ ht).2]
        simpa only [ite_eq_right ht', one_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          using hg _ ht
      · norm_num
    _ = (2 : ℝ)^m.card := by
      have hcard : (LowestBandData.labels m).card = m.card := card_partLabels m
      simp [Fintype.card_finset, hcard]

theorem lower (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (I : Set ℝ) (g φ : ℝ → ℝ) (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 6/25)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (hφ : ∀ t, |φ t| ≤ 1) :
    LowestBandData.vanish (F:=F) (fun κ n s h => LowestBandData.D κ n s h (LowestBandData.Z n I g) (HalfSelected.sel φ (19/40) n)) := by
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2:F) ≠ 1 := by
      rw [← one_add_one_eq_two]
      exact fun h => one_ne_zero (add_right_cancel (h.trans (zero_add 1).symm))
    have ha : ({(2:F),1,0} : Finset F).card = 3 := by simp [h2,h21]
    exact ha.symm.le.trans (card_le_univ _)
  have hv := vanishesUniformly_unsignedMark_of_bounded hq (c := 19/40)
    (M_φ := 1) (C₁ := 0) (C₂ := 1) (by norm_num) (by norm_num)
    zero_le_one le_rfl zero_le_one φ hφ (fun n => LowestBandData.Z n I g)
    (fun n _ m _ _ => by simpa only [zero_add, one_mul] using lower_Z_bound I g hI hg n m)
  have hs := vanishesUniformly_directed_swap (f := fun n => unsignedMarkType n (19/40) φ)
    (g := fun n => LowestBandData.Z n I g) hv
  intro ε hε
  obtain ⟨k,hk,hv⟩ := hv ε hε
  obtain ⟨l,hl,hs⟩ := hs ε hε
  refine ⟨min k l,lt_min hk hl,fun κ hκ hk' => ?_⟩
  obtain ⟨hk',hl'⟩ := le_min_iff.mp hk'
  filter_upwards [hv κ hκ hk',hs κ hκ hl'] with n hn hn' s h hh
  have h₁ := hn s h hh
  have h₂ := hn' s h hh
  rw [hu_dir] at h₁ h₂
  dsimp only [LowestBandData.D]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((abs_add_le _ _).trans ((add_le_add h₂ h₁).trans_eq (mul_two ε).symm))

end LowestBandLow
end

section
set_option maxHeartbeats 1200000 in
theorem Conjectures.TwinPrimes.OddtwinLowClosedSwap : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let H := fun (n : ℕ) => Zc n c (Set.Icc (6/25) (1/2))
    let prime := fun (m : Multiset ℕ) => if m.card = 1 then (1:ℝ) else 0
    vanish (fun κ n s h => D κ n s h prime (L n) - D κ n s h (L n) (L n) - D κ n s h (H n) (L n))) := by
  classical
  refine LowestBandCut.lowClosed (LowestBandParts.joined ?_ LowestBandLow.lower)
  intro F _ _ h2 c hc φ hp hp0
  let I := Set.Ico (0 : ℝ) (6/25)
  let g := fun t : ℝ => (t-c)/(1+c)
  have hz (n : ℕ) : LowestBandData.Z n I g = HalfSelected.raw I g n := by
    funext m
    unfold LowestBandData.Z HalfSelected.raw
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only
    by_cases hx : (∑ a ∈ S, LowestBandData.wt n m a) ∈ I
    · have ht : (∑ a ∈ S, LowestBandData.wt n m a) ≠ 1/2 := by linarith only [hx.2]
      rw [ite_eq_right ht, one_mul]
      rfl
    · rw [ite_eq_right hx]
      exact (ite_eq_right (show ¬ Hat.mass n m S ∈ I from hx)).symm
  change LowestBandData.vanish (F:=F) (fun κ n s h => LowestBandData.D κ n s h (LowestBandData.Z n I g) (HalfSelected.sel φ (1/2) n))
  simp only [hz]
  exact LowBandSwitch.swap LowBandCut.cut F h2 c hc φ hp hp0
end
