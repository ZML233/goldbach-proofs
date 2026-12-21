import Conjectures.TwinPrimes.OddtwinLowUnsignedCounts.Bound
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Peel
/- SPDX-License-Identifier: Apache-2.0
Source: CGandGameEngineLearner/goldbach-proofs, OddtwinHalfSelectedSwitch (PR #13068,
a399d7a2791003b33ef914a740fd632ef1fedd6a), contributor kanfanle233.
Adapted for this proof with local module references and names. -/

/- Adapted from OddtwinHalfSelectedSwitch, goldbach-proofs PR #13068 (a399d7a). -/
namespace SmallCut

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
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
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
    (d l e : ℝ) (hd : 0 < d) (hu : 0 ≤ l) (h4d : 4*d < 1+l) (hle : l < e) (hde : d + 2 * e < 1)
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
  letI : OddCarrier.Data (ringChar F) := DswLeastPrime.mkOddData3 F _ hp
  have he : e < 1 / 2 := by linarith only [hd, hde]
  have ho : Odd (Fintype.card F) := TubeSieve.parity h2ne
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  obtain ⟨k_tail, hk_tail, htail_main⟩ :=
    BoxDual.tail_bound h2ne (by positivity : 0 < ε / 2)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / 6
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ :=
    SmallL.target_bound_8256 d l e ε_b hd hu h4d hle he hde hε_b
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
    (d l e : ℝ) (hd : 0 < d) (hu : 0 ≤ l) (h4d : 4*d < 1+l) (hle : l < e) (hde : d + 2 * e < 1)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (W : ℝ → Mark)
    (hW : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → Valid l e (W κ))
    (hf : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ (n : ℕ) (m : Multiset ℕ),
      (∀ x ∈ m, d ≤ (x : ℝ) / n) → f κ n m = 0)
    (hb : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → Growth (f κ) (W κ)) :
    Vanish (F := F) (fun κ n s h => Hat.emp (κ ^ 512) n s h (f κ n) (Z (W κ) n)) := by
  intro ε hε
  obtain ⟨k, hk, H⟩ := uniform_peel F h2ne d l e hd hu h4d hle hde ε hε
  refine ⟨min k (1 / 100), lt_min hk (by norm_num), fun κ hκ hκk => ?_⟩
  have hsmall : κ ≤ k := hκk.trans (min_le_left _ _)
  have h100 : κ ≤ 1 / 100 := hκk.trans (min_le_right _ _)
  have h1 : κ ≤ 1 := h100.trans (by norm_num)
  have hpow : κ ^ 512 ≤ κ := pow_le_of_le_one hκ.le h1 (by decide : (512 : ℕ) ≠ 0)
  exact H (κ ^ 512) (pow_pos hκ _) (hpow.trans hsmall) (f κ) (W κ)
    (hW κ hκ h100) (hf κ hκ h100) (hb κ hκ h100)

end SmallCut
