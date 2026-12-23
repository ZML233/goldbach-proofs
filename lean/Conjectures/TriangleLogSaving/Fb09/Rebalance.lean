import Conjectures.TriangleLogSaving.Fb09.Defs
import Conjectures.TriangleLogSaving.Fb09.Primorial
import Conjectures.TriangleLogSaving.Fb09.Constants
import Conjectures.TriangleLogSaving.Fb09.CrtCount
import Conjectures.TriangleLogSaving.Fb09.Mertens
import Conjectures.TriangleLogSaving.Fb09.Blocks
import Conjectures.TriangleLogSaving.Fb09.RebalanceCore

noncomputable section

namespace Fb09

open scoped Classical

private lemma coprime_mod_of_mem_JW {k q : ℕ} (hq : q ∈ JW k) :
    Nat.Coprime (q % W k) (W k) := by
  have hcop : Nat.Coprime q (W k) := (Finset.mem_filter.mp hq).2
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  rw [← Nat.gcd_rec (W k) q, Nat.gcd_comm]
  exact hcop

theorem p0_uniform_bounds :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ q ∈ JW k,
        0 ≤ p0 k (blkIdx k q) (q % W k) ∧
        ((W k : ℝ) / ((W k).totient * L k)) * (1 - 2 / L k) ≤ p0 k (blkIdx k q) (q % W k) ∧
        p0 k (blkIdx k q) (q % W k) ≤ ((W k : ℝ) / ((W k).totient * L k)) * (1 + 2 / L k) := by
  filter_upwards [p0_sandwich, W_le_L_sq, two_dvd_W, eventually_params,
    tendsto_L.eventually_ge_atTop 2] with k hsand hWle h2W hpar hL2 q hq
  have hnum : 1 ≤ numBlks k := by omega
  have hj : blkIdx k q < numBlks k := blkIdx_lt_numBlks hnum
  have ha : q % W k < W k := Nat.mod_lt q (W_pos k)
  have hcop : Nat.Coprime (q % W k) (W k) := coprime_mod_of_mem_JW hq
  have hbd := hsand hWle h2W (blkIdx k q) hj (q % W k) ha hcop
  have hLpos : 0 < L k := by linarith only [hL2]
  have h1sub : 0 ≤ 1 - 2 / L k := by
    have hdiv : 2 / L k ≤ 1 := (div_le_one hLpos).mpr hL2
    linarith only [hdiv]
  have hpref : 0 ≤ (W k : ℝ) / ((W k).totient * L k) := by positivity
  have hp0_nonneg : 0 ≤ p0 k (blkIdx k q) (q % W k) :=
    le_trans (mul_nonneg hpref h1sub) hbd.2.1
  exact ⟨hp0_nonneg, hbd.2.1, hbd.2.2⟩

private lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hlog : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [← hsq, Real.log_pow]
    norm_num
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
  linarith only [hlog, h1]

private lemma sqrt_floor_L_bounds {k : ℕ} (hL16 : 16 ≤ L k) (ht48 : 48 ≤ Real.log (L k)) :
    3 ≤ w k ∧ w k ≤ Nat.sqrt ⌊L k⌋₊ ∧ Real.log (L k) / 4 ≤ Real.log (Nat.sqrt ⌊L k⌋₊ : ℝ) := by
  set t : ℝ := Real.log (L k)
  set b : ℕ := Nat.sqrt ⌊L k⌋₊
  have hLpos : 0 < L k := by linarith only [hL16]
  have hw48 : 48 ≤ w k := Nat.le_floor ht48
  have hfl16 : 16 ≤ ⌊L k⌋₊ := Nat.le_floor hL16
  have hb4 : 4 ≤ b := Nat.le_sqrt.mpr (by omega)
  have hb_sq : L k / 8 ≤ (b : ℝ) ^ 2 := by
    have hfl_lt : ⌊L k⌋₊ < (b + 1) * (b + 1) := Nat.lt_succ_sqrt ⌊L k⌋₊
    have hstep_nat : (b + 1) * (b + 1) ≤ 4 * b ^ 2 := by nlinarith only [hb4]
    have hfl_lt_r : (⌊L k⌋₊ : ℝ) < 4 * (b : ℝ) ^ 2 := by
      exact_mod_cast lt_of_lt_of_le hfl_lt hstep_nat
    have hsub : L k - 1 < (⌊L k⌋₊ : ℝ) := Nat.sub_one_lt_floor (L k)
    linarith only [hL16, hsub, hfl_lt_r]
  have h8t2 : 8 * t ^ 2 ≤ L k := by
    have h3 : t ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp t :=
      Real.pow_div_factorial_le_exp t (by linarith only [ht48]) 3
    have hexp : Real.exp t = L k := Real.exp_log hLpos
    rw [hexp] at h3
    norm_num [Nat.factorial] at h3
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith only [ht48, ht2_nn, h3]
  have hw_le_b : w k ≤ b := by
    have ht_sq_le : t ^ 2 ≤ (b : ℝ) ^ 2 := by linarith only [h8t2, hb_sq]
    have hb_nn : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
    have ht_le_b : t ≤ (b : ℝ) := by nlinarith only [ht48, ht_sq_le, hb_nn]
    have hw_le_t : (w k : ℝ) ≤ t := Nat.floor_le (by linarith only [ht48])
    exact_mod_cast le_trans hw_le_t ht_le_b
  have hlog_b : t / 4 ≤ Real.log (b : ℝ) := by
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow]
      norm_num
      linarith only [log_two_lt]
    have hlog_div : Real.log (L k / 8) = t - Real.log 8 :=
      Real.log_div hLpos.ne' (by norm_num)
    have hlog_le : Real.log (L k / 8) ≤ Real.log ((b : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hb_sq
    rw [hlog_div, Real.log_pow] at hlog_le
    norm_num at hlog_le
    linarith only [ht48, hlog8, hlog_le]
  exact ⟨by omega, hw_le_b, hlog_b⟩

theorem M1_ratio_tendsto_zero (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in Filter.atTop, (((M1 k).totient : ℝ) / (M1 k : ℝ)) ≤ δ := by
  rcases sum_inv_primes_lower with ⟨C, _hC, hMert⟩
  set M : ℝ := max 1 (Real.exp (C - Real.log δ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_exp : Real.exp (C - Real.log δ) ≤ M := le_max_right _ _
  have hlogL : Filter.Tendsto (fun k : ℕ => Real.log (L k)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_L
  filter_upwards [tendsto_L.eventually_ge_atTop 16,
    hlogL.eventually_ge_atTop (max 48 ((8 * M) ^ 2))] with k hL16 ht_ge
  set t : ℝ := Real.log (L k)
  set b : ℕ := Nat.sqrt ⌊L k⌋₊
  set P : Finset ℕ := (Finset.Ioc (w k) b).filter Nat.Prime
  have ht48 : 48 ≤ t := le_trans (le_max_left _ _) ht_ge
  have htM : (8 * M) ^ 2 ≤ t := le_trans (le_max_right _ _) ht_ge
  have hbds := sqrt_floor_L_bounds hL16 ht48
  have hw3 : 3 ≤ w k := hbds.1
  have hwb : w k ≤ b := hbds.2.1
  have hlogb : t / 4 ≤ Real.log (b : ℝ) := hbds.2.2
  have hw_pos : (0 : ℝ) < (w k : ℝ) := by exact_mod_cast (by omega : 0 < w k)
  have hw_gt1 : (1 : ℝ) < (w k : ℝ) := by exact_mod_cast (by omega : 1 < w k)
  have hlogw_pos : 0 < Real.log (w k : ℝ) := Real.log_pos hw_gt1
  have hw_le_t : (w k : ℝ) ≤ t := Nat.floor_le (by linarith only [ht48])
  have hlogw_le : Real.log (w k : ℝ) ≤ 2 * Real.sqrt t :=
    le_trans (Real.log_le_log hw_pos hw_le_t) (log_le_two_sqrt (by linarith only [ht48]))
  have h8M_le : 8 * M ≤ Real.sqrt t := Real.le_sqrt_of_sq_le htM
  have hM_mul : M * Real.log (w k : ℝ) ≤ Real.log (b : ℝ) := by
    have h1 : M * Real.log (w k : ℝ) ≤ M * (2 * Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hlogw_le (by linarith only [hM1])
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith only [ht48])
    have h2 : M * (2 * Real.sqrt t) ≤ t / 4 := by
      have hs_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      nlinarith only [h8M_le, hsq, hs_nn]
    linarith only [h1, h2, hlogb]
  have hdiv_ge : Real.exp (C - Real.log δ) ≤ Real.log (b : ℝ) / Real.log (w k : ℝ) := by
    refine le_trans hM_exp ?_
    exact (le_div_iff₀ hlogw_pos).mpr hM_mul
  have hlog_div_ge : C - Real.log δ ≤ Real.log (Real.log (b : ℝ) / Real.log (w k : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos (C - Real.log δ)) hdiv_ge
    rwa [Real.log_exp] at h
  have hsum_ge : -Real.log δ ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
    have hm := hMert (w k) b hw3 hwb
    linarith only [hlog_div_ge, hm]
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_one : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP_prime p hp).one_le
  have htot : (((M1 k).totient : ℝ) / (M1 k : ℝ)) = ∏ p ∈ P, (1 - 1 / (p : ℝ)) :=
    totient_prod_primes hP_prime
  have hprod_le : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ Real.exp (- ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :=
    prod_one_sub_le_exp_neg_sum hP_one
  have hexp_le : Real.exp (- ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ δ := by
    have h1 : Real.exp (- ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ Real.exp (Real.log δ) :=
      Real.exp_le_exp.mpr (by linarith only [hsum_ge])
    rwa [Real.exp_log hδ] at h1
  rw [htot]
  exact le_trans hprod_le hexp_le

theorem M1_le_X_quarter :
    ∀ᶠ k : ℕ in Filter.atTop, (M1 k : ℝ) ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) := by
  filter_upwards [four_pow_sqrt_L_le] with k hfour
  set b : ℕ := Nat.sqrt ⌊L k⌋₊
  have hsub : (Finset.Ioc (w k) b).filter Nat.Prime ⊆ (Finset.Icc 1 b).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hprime⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, (Finset.mem_Ioc.mp hpIoc).2⟩, hprime⟩
  have hprod_le : M1 k ≤ ∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, p := by
    unfold M1
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
      (Finset.mem_filter.mp hp).2.one_le
  have hnat : M1 k ≤ 4 ^ b := le_trans hprod_le (primorial_le_four_pow b)
  have hreal : (M1 k : ℝ) ≤ (4 : ℝ) ^ b := by exact_mod_cast hnat
  exact le_trans hreal hfour

private lemma M1_pos (k : ℕ) : 0 < M1 k := by
  unfold M1
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private lemma blkHi_le_qHi_of_numBlks {k j : ℕ} (hnum : 1 ≤ numBlks k) :
    blkHi k j ≤ qHi k := by
  have hqle : qLo k ≤ qHi k := by
    by_contra h
    have h0 : qHi k - qLo k = 0 := by omega
    simp [numBlks, h0] at hnum
  unfold blkHi
  split_ifs with hlt
  · have hmul : (j + 1) * blkStep k ≤ numBlks k * blkStep k :=
      Nat.mul_le_mul_right _ (by omega)
    have hdiv : numBlks k * blkStep k ≤ qHi k - qLo k := by
      simpa [numBlks] using Nat.div_mul_le_self (qHi k - qLo k) (blkStep k)
    omega
  · exact le_rfl

private lemma half_rpow_half_le_blkStep (k : ℕ) :
    (1 / 2 : ℝ) * (X k : ℝ) ^ ((1 : ℝ) / 2) ≤ (blkStep k : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have h1 : 1 ≤ blkStep k := by
    unfold blkStep X
    exact Nat.le_sqrt.mpr (by simpa using Nat.one_le_two_pow (n := k))
  have hlt : X k < (blkStep k + 1) * (blkStep k + 1) := Nat.lt_succ_sqrt (X k)
  have hnat : X k ≤ (2 * blkStep k) ^ 2 := by nlinarith only [hlt, h1]
  have hreal : (X k : ℝ) ≤ (2 * (blkStep k : ℝ)) ^ 2 := by exact_mod_cast hnat
  have hsqrt : Real.sqrt (X k : ℝ) ≤ 2 * (blkStep k : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩
  linarith only [hsqrt]

private lemma p0_le_half_of_bounds {k j a : ℕ} (hL64 : 64 ≤ L k)
    (hWtot : (W k : ℝ) / ((W k).totient : ℝ) ≤ (w k : ℝ))
    (hp0_hi : p0 k j a ≤ ((W k : ℝ) / ((W k).totient * L k)) * (1 + 2 / L k)) :
    p0 k j a ≤ 1 / 2 := by
  have hLpos : 0 < L k := by linarith only [hL64]
  have hs8 : 8 ≤ Real.sqrt (L k) := Real.le_sqrt_of_sq_le (by linarith only [hL64])
  have hlog_le : Real.log (L k) ≤ 2 * Real.sqrt (L k) := log_le_two_sqrt hLpos
  have hlog_nn : 0 ≤ Real.log (L k) := Real.log_nonneg (by linarith only [hL64])
  have hw_le : (w k : ℝ) ≤ Real.log (L k) := Nat.floor_le hlog_nn
  have h12 : 1 + 2 / L k ≤ 2 := by
    have hdiv : 2 / L k ≤ 1 := (div_le_one hLpos).mpr (by linarith only [hL64])
    linarith only [hdiv]
  have hrew : ((W k : ℝ) / ((W k).totient * L k)) * (1 + 2 / L k) =
      ((W k : ℝ) / ((W k).totient : ℝ)) * ((1 + 2 / L k) / L k) := by ring
  have hstep1 : ((W k : ℝ) / ((W k).totient : ℝ)) * ((1 + 2 / L k) / L k) ≤
      Real.log (L k) * (2 / L k) :=
    mul_le_mul (le_trans hWtot hw_le) (div_le_div_of_nonneg_right h12 hLpos.le)
      (by positivity) hlog_nn
  have hstep2 : Real.log (L k) * (2 / L k) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hLpos]
    have hsq : Real.sqrt (L k) * Real.sqrt (L k) = L k := Real.mul_self_sqrt hLpos.le
    nlinarith only [hlog_le, hs8, hsq]
  linarith only [hp0_hi, hrew, hstep1, hstep2]

private lemma coprime_M1_card_le_of_bounds {k j a : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hk11 : 11 ≤ k) (hhi : hi k < (X k : ℝ)) (h2W : 2 ∣ W k)
    (hnum : 1 ≤ numBlks k) (hqHi : qHi k < X k)
    (hj : j < numBlks k) (ha : a < W k) (hcop : Nat.Coprime a (W k))
    (hWle : (W k : ℝ) ≤ (L k) ^ 2)
    (hM1_rat : (((M1 k).totient : ℝ) / (M1 k : ℝ)) ≤ δ / 2)
    (hM1_le : (M1 k : ℝ) ≤ (X k : ℝ) ^ ((1 : ℝ) / 4))
    (hL3_le : (L k) ^ 3 ≤ (X k : ℝ) ^ ((1 : ℝ) / 4))
    (hLmax : max 4 (8 / δ) ≤ L k) :
    (((Bja k j a).filter fun q => Nat.Coprime (X k - q) (M1 k)).card : ℝ) ≤
      δ * ((Bja k j a).card : ℝ) := by
  have hBja := Bja_eq_Ioc_modEq hk11 hhi h2W hnum hj ha hcop
  have hBX : blkHi k j ≤ X k := le_trans (blkHi_le_qHi_of_numBlks hnum) (le_of_lt hqHi)
  have hcrt := card_Ioc_modEq_coprime_shift_le (A := blkLo k j) (W_pos k) (M1_pos k)
    (coprime_M1_W k) ha hBX
  have hcard_lo := (card_Ioc_modEq_bounds (blkLo k j) (blkHi k j) (W k) a (W_pos k) ha).1
  rw [← hBja] at hcard_lo
  have hfilt : ((Bja k j a).filter fun q => Nat.Coprime (X k - q) (M1 k)) =
      (Finset.Ioc (blkLo k j) (blkHi k j)).filter fun q =>
        q % W k = a ∧ Nat.Coprime (X k - q) (M1 k) := by
    rw [hBja, Finset.filter_filter]
  rw [hfilt]
  have hdiv_le : (((blkHi k j - blkLo k j) / W k : ℕ) : ℝ) ≤ ((Bja k j a).card : ℝ) := by
    exact_mod_cast hcard_lo
  have hterm1 : (((M1 k).totient : ℝ) / (M1 k : ℝ)) *
      (((blkHi k j - blkLo k j) / W k : ℕ) : ℝ) ≤ (δ / 2) * ((Bja k j a).card : ℝ) :=
    mul_le_mul hM1_rat hdiv_le (Nat.cast_nonneg _) (by positivity)
  have hWpos : (0 : ℝ) < (W k : ℝ) := Nat.cast_pos.mpr (W_pos k)
  have hL4 : 4 ≤ L k := le_trans (le_max_left _ _) hLmax
  have hLδ : 8 / δ ≤ L k := le_trans (le_max_right _ _) hLmax
  have hX1 : (1 : ℝ) ≤ (X k : ℝ) := by
    unfold X
    exact_mod_cast Nat.one_le_two_pow (n := k)
  have hXpos : (0 : ℝ) < (X k : ℝ) := by linarith only [hX1]
  have hXq_le_Xh : (X k : ℝ) ^ ((1 : ℝ) / 4) ≤ (X k : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have h4W : 4 * (W k : ℝ) ≤ (X k : ℝ) ^ ((1 : ℝ) / 2) := by
    have h4L2 : 4 * (L k) ^ 2 ≤ (L k) ^ 3 := by nlinarith only [hL4]
    linarith only [hWle, h4L2, hL3_le, hXq_le_Xh]
  have hstep_div_le : blkStep k / W k ≤ (Bja k j a).card :=
    le_trans (Nat.div_le_div_right (blk_len_bounds hnum hj).1) hcard_lo
  have hBja_W_lo : (1 / 4 : ℝ) * (X k : ℝ) ^ ((1 : ℝ) / 2) ≤
      ((Bja k j a).card : ℝ) * (W k : ℝ) := by
    have hdm := Nat.div_add_mod (blkStep k) (W k)
    have hrem := Nat.mod_lt (blkStep k) (W_pos k)
    have hmul : W k * (blkStep k / W k) ≤ (Bja k j a).card * W k := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right (W k) hstep_div_le
    have hnat : blkStep k ≤ (Bja k j a).card * W k + W k := by omega
    have hreal : (blkStep k : ℝ) ≤ ((Bja k j a).card : ℝ) * (W k : ℝ) + (W k : ℝ) := by
      exact_mod_cast hnat
    have hs := half_rpow_half_le_blkStep k
    linarith only [hreal, hs, h4W]
  have hterm2 : (M1 k : ℝ) ≤ (δ / 2) * ((Bja k j a).card : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hWpos
    have hMW : (M1 k : ℝ) * (W k : ℝ) ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) * (L k) ^ 2 :=
      mul_le_mul hM1_le hWle hWpos.le (by positivity)
    have hL2_le : (L k) ^ 2 ≤ (δ / 8) * (X k : ℝ) ^ ((1 : ℝ) / 4) := by
      have h8le : 8 ≤ δ * L k := by
        have := (div_le_iff₀ hδ).mp hLδ
        linarith only [this]
      have hL2_nn : 0 ≤ (L k) ^ 2 := sq_nonneg (L k)
      have h1 : (L k) ^ 2 ≤ (δ / 8) * (L k) ^ 3 := by nlinarith only [h8le, hL2_nn]
      have h2 : (δ / 8) * (L k) ^ 3 ≤ (δ / 8) * (X k : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hL3_le (by positivity)
      linarith only [h1, h2]
    have hprod_rpow : (X k : ℝ) ^ ((1 : ℝ) / 4) * (X k : ℝ) ^ ((1 : ℝ) / 4) =
        (X k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hXpos]
      norm_num
    have hmid : (X k : ℝ) ^ ((1 : ℝ) / 4) * (L k) ^ 2 ≤
        (δ / 8) * (X k : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hL2_le (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 4))
      have h2 : (X k : ℝ) ^ ((1 : ℝ) / 4) * ((δ / 8) * (X k : ℝ) ^ ((1 : ℝ) / 4)) =
          (δ / 8) * (X k : ℝ) ^ ((1 : ℝ) / 2) := by
        calc
          (X k : ℝ) ^ ((1 : ℝ) / 4) * ((δ / 8) * (X k : ℝ) ^ ((1 : ℝ) / 4))
              = (δ / 8) * ((X k : ℝ) ^ ((1 : ℝ) / 4) * (X k : ℝ) ^ ((1 : ℝ) / 4)) := by ring
          _ = (δ / 8) * (X k : ℝ) ^ ((1 : ℝ) / 2) := by rw [hprod_rpow]
      linarith only [h1, h2]
    have hfinal : (δ / 8) * (X k : ℝ) ^ ((1 : ℝ) / 2) ≤
        ((δ / 2) * ((Bja k j a).card : ℝ)) * (W k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hBja_W_lo (by positivity : 0 ≤ δ / 2)
      linarith only [h1]
    linarith only [hMW, hmid, hfinal]
  linarith only [hcrt, hterm1, hterm2]

theorem rebalance_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (∀ q ∈ JW k, 0 ≤ pPrime k q ∧ pPrime k q ≤ 1) ∧
      (∀ j < numBlks k, ∀ a < W k, Nat.Coprime a (W k) →
        0 < (N0ja k j a).card ∧
        0 ≤ bonus k j a ∧
        bonus k j a ≤ ε * p0 k j a ∧
        (∑ q ∈ Bja k j a, pPrime k q) =
          (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / ((W k).totient : ℝ)) := by
  set ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'_le_ε : ε' ≤ ε := min_le_left ε 1
  have hε'_le_one : ε' ≤ 1 := min_le_right ε 1
  set δ : ℝ := ε' / (1 + ε')
  have hδ : 0 < δ := div_pos hε' (by linarith only [hε'])
  have hδ1 : δ < 1 := (div_lt_one (by linarith only [hε'])).mpr (by linarith only [hε'])
  have hδ_rat : δ / (1 - δ) ≤ ε' := by
    have hne : 1 + ε' ≠ 0 := by linarith only [hε']
    have heq : δ / (1 - δ) = ε' := by
      dsimp only [δ]
      field_simp [hne]
      ring
    linarith only [heq]
  filter_upwards [eventually_params, two_dvd_W, W_le_L_sq, W_div_totient_le_w,
    p0_sandwich, M1_ratio_tendsto_zero (δ / 2) (by positivity), M1_le_X_quarter,
    log_pow_le_X_rpow 3 ((1 : ℝ) / 4) (by norm_num),
    tendsto_L.eventually_ge_atTop (max 64 (8 / δ))] with
    k hpar h2W hWle hWtot hsand hM1_rat hM1_le hL3_rpow hLmax
  rcases hpar with ⟨hk11, _hw2, hstep4, hnum2, _hlohi, hhi, hqHi, _hHle⟩
  have hL3_le : (L k) ^ 3 ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) := by
    have heq : (L k) ^ (3 : ℝ) = (L k) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [heq] at hL3_rpow
  have hstep1 : 1 ≤ blkStep k := by omega
  have hnum1 : 1 ≤ numBlks k := by omega
  have hL64 : 64 ≤ L k := le_trans (le_max_left _ _) hLmax
  have hLmax4 : max 4 (8 / δ) ≤ L k := max_le (by linarith only [hL64]) (le_trans (le_max_right _ _) hLmax)
  have hY3 : (Nat.sqrt ⌊L k⌋₊) ^ 3 ≤ X k := by
    have hX1 : (1 : ℝ) ≤ (X k : ℝ) := by
      unfold X
      exact_mod_cast Nat.one_le_two_pow (n := k)
    have hXq_le_X : (X k : ℝ) ^ ((1 : ℝ) / 4) ≤ (X k : ℝ) := by
      calc
        (X k : ℝ) ^ ((1 : ℝ) / 4) ≤ (X k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = (X k : ℝ) := Real.rpow_one _
    have hsqrt_le : (Nat.sqrt ⌊L k⌋₊ : ℝ) ≤ L k := by
      have h1 : (Nat.sqrt ⌊L k⌋₊ : ℝ) ≤ (⌊L k⌋₊ : ℝ) := by
        exact_mod_cast Nat.sqrt_le_self ⌊L k⌋₊
      have h2 : (⌊L k⌋₊ : ℝ) ≤ L k := Nat.floor_le (by linarith only [hL64])
      linarith only [h1, h2]
    have hcube : ((Nat.sqrt ⌊L k⌋₊ : ℝ)) ^ 3 ≤ (L k) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hsqrt_le 3
    have hreal : (((Nat.sqrt ⌊L k⌋₊) ^ 3 : ℕ) : ℝ) ≤ (X k : ℝ) := by
      push_cast
      linarith only [hcube, hL3_le, hXq_le_X]
    exact_mod_cast hreal
  have hY2 : Nat.sqrt ⌊L k⌋₊ ≤ X k := by
    have hle3 : Nat.sqrt ⌊L k⌋₊ ≤ (Nat.sqrt ⌊L k⌋₊) ^ 3 := by
      rcases Nat.eq_zero_or_pos (Nat.sqrt ⌊L k⌋₊) with h0 | hpos
      · rw [h0]
        simp
      · exact Nat.le_self_pow (by norm_num) _
    exact le_trans hle3 hY3
  have hcell : ∀ j < numBlks k, ∀ a < W k, Nat.Coprime a (W k) →
      0 ≤ p0 k j a ∧
      p0 k j a ≤ 1 / 2 ∧
      0 < (N0ja k j a).card ∧
      0 ≤ bonus k j a ∧
      bonus k j a ≤ ε' * p0 k j a ∧
      (∑ q ∈ Bja k j a, pPrime k q) =
        (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / ((W k).totient : ℝ) := by
    intro j hj a ha hcop
    have hbd := hsand hWle h2W j hj a ha hcop
    have hBpos : 0 < (Bja k j a).card := hbd.1
    have hLpos : 0 < L k := by linarith only [hL64]
    have hp0_nn : 0 ≤ p0 k j a := by
      have h1sub : 0 ≤ 1 - 2 / L k := by
        have : 2 / L k ≤ 1 := (div_le_one hLpos).mpr (by linarith only [hL64])
        linarith only [this]
      exact le_trans (mul_nonneg (by positivity) h1sub) hbd.2.1
    have hp0_half : p0 k j a ≤ 1 / 2 := p0_le_half_of_bounds hL64 hWtot hbd.2.2
    have hC_le : (((Bja k j a).filter fun q => Nat.Coprime (X k - q) (M1 k)).card : ℝ) ≤
        δ * ((Bja k j a).card : ℝ) :=
      coprime_M1_card_le_of_bounds hδ hk11 hhi h2W hnum1 hqHi hj ha hcop
        hWle hM1_rat hM1_le hL3_le hLmax4
    have hZ_le : ((Z0ja k j a).card : ℝ) ≤ δ * ((Bja k j a).card : ℝ) := by
      have hsub : (Z0ja k j a).card ≤
          ((Bja k j a).filter fun q => Nat.Coprime (X k - q) (M1 k)).card :=
        Finset.card_le_card (Z0ja_subset_coprime_M1 hY3 hY2)
      have hcast : ((Z0ja k j a).card : ℝ) ≤
          (((Bja k j a).filter fun q => Nat.Coprime (X k - q) (M1 k)).card : ℝ) := by
        exact_mod_cast hsub
      exact le_trans hcast hC_le
    have hN_ge : (1 - δ) * ((Bja k j a).card : ℝ) ≤ ((N0ja k j a).card : ℝ) := by
      have hpart :
          ((Bja k j a).filter fun q => Nat.Coprime (X k - q) (M1 k)).card +
          ((Bja k j a).filter fun q => ¬ Nat.Coprime (X k - q) (M1 k)).card =
            (Bja k j a).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext q
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro q h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hsub : ((Bja k j a).filter fun q => ¬ Nat.Coprime (X k - q) (M1 k)).card ≤
          (N0ja k j a).card :=
        Finset.card_le_card (not_coprime_M1_subset_N0ja hY3 hY2)
      have hpart_r :
          (((Bja k j a).filter fun q => Nat.Coprime (X k - q) (M1 k)).card : ℝ) +
          (((Bja k j a).filter fun q => ¬ Nat.Coprime (X k - q) (M1 k)).card : ℝ) =
            ((Bja k j a).card : ℝ) := by exact_mod_cast hpart
      have hsub_r :
          (((Bja k j a).filter fun q => ¬ Nat.Coprime (X k - q) (M1 k)).card : ℝ) ≤
            ((N0ja k j a).card : ℝ) := by exact_mod_cast hsub
      linarith only [hpart_r, hsub_r, hC_le]
    have hrat := rebalance_ratio_le hδ.le hδ1 hδ_rat hBpos hZ_le hN_ge
    have hbon := bonus_bounds hp0_nn hrat.2
    have hidx : ∀ q ∈ Bja k j a, blkIdx k q = j := by
      intro q hq
      have hqB : q ∈ B k j := (Finset.mem_filter.mp hq).1
      have hqJW : q ∈ JW k := (Finset.mem_filter.mp hqB).1
      exact (blkIdx_spec hk11 hhi h2W hstep1 hnum1 hqJW hj).mp hqB
    have hmod : ∀ q ∈ Bja k j a, q % W k = a := fun q hq => (Finset.mem_filter.mp hq).2
    have hsum := sum_Bja_pPrime_eq hidx hmod hrat.1 (sum_Bja_p0 hBpos)
    exact ⟨hp0_nn, hp0_half, hrat.1, hbon.1, hbon.2, hsum⟩
  refine ⟨?_, ?_⟩
  · intro q hq
    have hj : blkIdx k q < numBlks k := blkIdx_lt_numBlks hnum1
    have ha : q % W k < W k := Nat.mod_lt q (W_pos k)
    have hcop : Nat.Coprime (q % W k) (W k) := coprime_mod_of_mem_JW hq
    rcases hcell (blkIdx k q) hj (q % W k) ha hcop with
      ⟨hp0_nn, hp0_half, _hN0, hbon0, hbon_le, _hsum⟩
    have hbon1 : bonus k (blkIdx k q) (q % W k) ≤ p0 k (blkIdx k q) (q % W k) := by
      calc
        bonus k (blkIdx k q) (q % W k) ≤ ε' * p0 k (blkIdx k q) (q % W k) := hbon_le
        _ ≤ 1 * p0 k (blkIdx k q) (q % W k) :=
          mul_le_mul_of_nonneg_right hε'_le_one hp0_nn
        _ = p0 k (blkIdx k q) (q % W k) := one_mul _
    exact pPrime_mem_Icc hq hp0_nn hp0_half ⟨hbon0, hbon1⟩
  · intro j hj a ha hcop
    rcases hcell j hj a ha hcop with ⟨hp0_nn, _hp0_half, hN0, hbon0, hbon_le, hsum⟩
    have hbon_ε : bonus k j a ≤ ε * p0 k j a :=
      le_trans hbon_le (mul_le_mul_of_nonneg_right hε'_le_ε hp0_nn)
    exact ⟨hN0, hbon0, hbon_ε, hsum⟩

end Fb09
