import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import Conjectures.Goldbach.DswLeastPrimeSignedBand.SingleRow
import Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow

namespace AboveFar

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open scoped Classical
open OddGoldbach.Pick SuperPolyChar2.Part52JointBinBound

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma cell_zero {d : ℝ} {y n v t : ℕ} {a : 𝓚} {h : Poly}
    {f : Multiset ℕ → ℝ} (hf : ∀ m, f (v ::ₘ m) = 0) :
    relaxedCell d y n a h f v t = 0 := by
  have hshare (P : Poly) : shareW d n f v P = 0 := by
    simp only [shareW, hf, zero_div, ite_self]
  simp only [relaxedCell, hshare, zero_mul, ite_self, sum_const_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem relaxed_bound (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 < u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ S : Finset ℕ, S ⊆ degRange u U n →
    ∀ f : ℕ → Multiset ℕ → ℝ, (∀ t ∈ S, ∀ m, |f t m| ≤ 1) →
    (∀ t ∈ S, ∀ v m, f t (v ::ₘ m) ≠ 0 → t ≤ v ∧ n ≤ (v - t) ^ 2) →
    |∑ t ∈ S, ∑ v ∈ primeDegRange d y n, relaxedCell d y n a h (f t) v t| ≤
      ε * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd_lt : d < 3 / 8 := by linarith
  let δ : ℝ := 1 + u - 4 * d
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨k_row, hk_row, hrow_main⟩ := dsw_realRow_all_odd δ hδ 5
  let k := min k_row (min 1 (ε / 1000))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_row : κ < k_row := hκk.trans_le (min_le_left _ _)
  have hκ_1 : κ ≤ 1 := hκk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_ε : κ < ε / 1000 := hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_row, hN_row⟩ := hrow_main κ hκ0 hκ_row
  have hC_exp : 0 < (ε / 2) * κ ^ 2 * (euler 1) ^ 2 := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨N_exp, hN_exp⟩ := Filter.eventually_atTop.mp (rpow_tenth_eventually _ hC_exp)
  obtain ⟨N_y, hN_y⟩ := exists_nat_gt (2 / κ)
  refine ⟨max (max N_row N_exp) (max N_y 1), fun n hn => ?_⟩
  have hn_row : N_row ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_exp : N_exp ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  intro y a ha h hh0 hh_top S hS f hf hsupport
  have hy_large : 2 / κ ≤ (n : ℝ) := hN_y.le.trans (Nat.cast_le.mpr hn_y)
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := half_kappa_n_le_y hκ0 hy_large
  have hy1 : 1 ≤ y := by
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at hy_large
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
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
  have ht_pos : ∀ t ∈ S, 0 < t := by
    intro t ht
    have hlow := (mem_filter.mp (hS ht)).2.1
    exact_mod_cast ((mul_pos hu0 hn_pos).trans_le hlow)
  have hS_card : (S.card : ℝ) ≤ (n : ℝ) := by
    have hsub : S ⊆ Icc 1 n := by
      intro t ht
      have htle : t < n + 1 := mem_range.mp (mem_filter.mp (hS ht)).1
      exact mem_Icc.mpr ⟨ht_pos t ht, Nat.le_of_lt_succ htle⟩
    have hcard : S.card ≤ n := (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
    exact_mod_cast hcard
  have hV_card : ((primeDegRange d y n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : primeDegRange d y n ⊆ range n := fun v hv =>
      mem_range.mpr (mem_Ioo.mp (mem_filter.mp hv).1).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range n)
  let B := (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2
  let R := (𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))
  have hB : 0 ≤ B := by
    have hv := (avoid_positive y h).le
    unfold B
    positivity
  have hR : 0 ≤ R := mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hcell : ∀ t ∈ S, ∀ v ∈ primeDegRange d y n,
      |relaxedCell d y n a h (f t) v t| ≤ B + R := by
    intro u' hu'deg v hv
    by_cases hzero : relaxedCell d y n a h (f u') v u' = 0
    · rw [hzero, abs_zero]
      exact add_nonneg hB hR
    have hgap : u' ≤ v ∧ n ≤ (v - u') ^ 2 := by
      by_contra hbad
      apply hzero
      exact cell_zero fun m => Classical.byContradiction fun hne => hbad (hsupport u' hu'deg v m hne)
    obtain ⟨huv, hfar⟩ := hgap
    have hfn := hf u' hu'deg
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hu'lo : u * (n : ℝ) ≤ (u' : ℝ) := (mem_filter.mp (hS hu'deg)).2.1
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
    rw [relaxedCell_eq_activeA ha hvy huv_le (f u') A₀ C₀ (fun r hr => hAC r hr)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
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
      (activeA y n v u' a h) hR_hyp A₀ C₀ hAC_hyp (shareW d n (f u') v) (shareW_abs_le hfn v)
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
    have hD_c := Slice.marks_size h (by omega : 0 < y) (ht_pos u' hu'deg)
    have hR1 : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2 := by
      refine hcast.trans ((mul_le_mul hE_c hD_c (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
      rw [pow_add]; ring
    calc
      (2 : ℝ) ^ 5 * κ ^ 5 * ((activeA y n v u' a h).card : ℝ) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h
          ≤ (2 : ℝ) ^ 5 * κ ^ 5 * ((𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (2 : ℝ) ^ 5 * κ ^ 5 * ((𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by ring
      _ = (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by rw [hpow]
  have hsum : |∑ t ∈ S, ∑ v ∈ primeDegRange d y n, relaxedCell d y n a h (f t) v t| ≤
      (n : ℝ) * ((n : ℝ) * (B + R)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∀ t ∈ S, |∑ v ∈ primeDegRange d y n, relaxedCell d y n a h (f t) v t| ≤
        (n : ℝ) * (B + R) := by
      intro t ht
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (hcell t ht)).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hV_card (add_nonneg hB hR)
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hS_card (mul_nonneg (Nat.cast_nonneg n) (add_nonneg hB hR))
  have hmain_part :
      (n : ℝ) * ((n : ℝ) * B) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hcoef : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ (ε / 2) * κ ^ 2 := by
      calc
        (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)
            ≤ (2 : ℝ) ^ 5 * κ ^ 5 * (4 / κ ^ 2) := by gcongr
        _ = (128 * κ) * κ ^ 2 := by field_simp; ring
        _ ≤ (ε / 2) * κ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hκ_ε, hε]) (by positivity)
    calc
      (n : ℝ) * ((n : ℝ) * B)
          = ((2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) *
              ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by unfold B; ring
      _ ≤ ((ε / 2) * κ ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg (by positivity) (avoid_positive y h).le)
      _ ≤ ((ε / 2) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have hexp_part :
      (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))))) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hav := avoid_lower_n hy1 hyn h
    have hexp := hN_exp n hn_exp
    have hcoef : ((n : ℝ) + (n : ℝ) ^ 2) *
        Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
        (ε / 2) * κ ^ 2 * OddGoldbach.avoid y h := by
      have h1 : ((n : ℝ) + (n : ℝ) ^ 2) *
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
          (ε / 2) * κ ^ 2 * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2)]
        linarith [hexp]
      exact h1.trans (mul_le_mul_of_nonneg_left hav (by positivity))
    calc
      (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))))
          = (𝓺 : ℝ) ^ n * (((n : ℝ) + (n : ℝ) ^ 2) *
              Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 2) * κ ^ 2 * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 2) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have hexp_le : (n : ℝ) * ((n : ℝ) * R) ≤ (n : ℝ) * (((n : ℝ) + 1) * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hR) (Nat.cast_nonneg n)
  change (n : ℝ) * (((n : ℝ) + 1) * R) ≤ _ at hexp_part
  linarith only [hsum, hmain_part, hexp_le, hexp_part]

end AboveFar
