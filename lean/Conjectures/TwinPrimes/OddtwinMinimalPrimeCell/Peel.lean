import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Subband
import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell.Bounds

namespace MinimalCell

open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open OddtwinEightTail EightSecondProof EightSecondSubband
open scoped Classical

noncomputable section

lemma good_inverse {F : Type} [Field F] {n : ℕ} (s : Fˣ) (h : Polynomial F)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X ^ n ∈ degreeLT F n) :
    -C ((s : F)⁻¹) * h ≠ 0 ∧
    -C ((s : F)⁻¹) * h - C (1 - (↑(s⁻¹) : F)) * X ^ n ∈ degreeLT F n := by
  refine ⟨mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero s.ne_zero))) hh.1, ?_⟩
  have hm := (degreeLT F n).smul_mem (-(s : F)⁻¹) hh.2
  have coeff : -(s : F)⁻¹ * (1 - (s : F)) = 1 - (↑(s⁻¹) : F) := by
    rw [neg_mul, mul_sub, mul_one, inv_mul_cancel₀ s.ne_zero, neg_sub]
    simp
  rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, coeff, map_neg] at hm
  exact hm

lemma series_inverse {F : Type} [Field F] [Fintype F] (s : Fˣ) (h : Polynomial F) :
    TubeSieve.series (-C ((s : F)⁻¹) * h) = TubeSieve.series h := by
  have hu : IsUnit (-C ((s : F)⁻¹) : Polynomial F) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero s.ne_zero))).neg
  unfold TubeSieve.series
  refine tprod_congr fun π => ?_
  simp only [hu.dvd_mul_left]

def empRaw {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) : ℝ :=
  let q : ℝ := Fintype.card F
  let y := min ⌊κ * n⌋₊ (n - 1)
  (n : ℝ) ^ 2 / (q ^ n * TubeSieve.series h) * ∑ x : Fin n → F,
    let X := TubeSieve.enc n x
    let Y := Polynomial.C (s : F) * X + h
    if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
        (∀ j ∈ TubeSieve.shape X, y < j) ∧ (∀ j ∈ TubeSieve.shape Y, y < j)
    then f (TubeSieve.shape X) * g (TubeSieve.shape Y) else 0

lemma empRaw_inverse {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X ^ n ∈ degreeLT F n) :
    empRaw κ n s h f g = empRaw κ n s⁻¹ (-C ((s : F)⁻¹) * h) g f := by
  let _ : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hv := OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh.2)
  have hv' := OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp (good_inverse s h hh).2)
  unfold empRaw
  dsimp only
  rw [series_inverse]
  congr 1
  let a := DswLeastPrime.dswG (s : F) h
  let b := DswLeastPrime.dswG (↑(s⁻¹) : F) (-C ((s : F)⁻¹) * h)
  have hi : (↑(s⁻¹) : F) = (s : F)⁻¹ := by simp
  have ba (P : Polynomial F) : b (a P) = P := by
    dsimp only [a, b, DswLeastPrime.dswG]
    rw [hi, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ s.ne_zero, map_one,
      one_mul, neg_mul, add_neg_cancel_right]
  have ab (P : Polynomial F) : a (b P) = P := by
    dsimp only [a, b, DswLeastPrime.dswG]
    rw [hi, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ s.ne_zero,
      map_one, one_mul, sub_add_cancel]
  let summand := fun (u v : Multiset ℕ → ℝ) (P Q : Polynomial F) =>
    if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
        (∀ j ∈ TubeSieve.shape P, min ⌊κ * n⌋₊ (n - 1) < j) ∧
        (∀ j ∈ TubeSieve.shape Q, min ⌊κ * n⌋₊ (n - 1) < j)
    then u (TubeSieve.shape P) * v (TubeSieve.shape Q) else 0
  refine (TubeSieve.mon_sum n (fun P => summand f g P (a P))).trans
    (Eq.trans ?_ (TubeSieve.mon_sum n (fun Q => summand g f Q (b Q))).symm)
  rw [← EightSecondProof.monics_eq_mon hp n]
  refine Finset.sum_bij' (fun P _ => a P) (fun Q _ => b Q)
    (fun _ hP => DswLeastPrime.G_mem_monics hv hP)
    (fun _ hQ => DswLeastPrime.G_mem_monics hv' hQ)
    (fun P _ => ba P) (fun Q _ => ab Q) ?_
  intro P hP
  have hm := OddGoldbach.mem_monics.mp hP
  have ha : (a P).Monic ∧ (a P).natDegree = n := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hv hP)
  rw [ba]
  dsimp only [summand]
  rw [mul_comm (a P) P, mul_comm (g (TubeSieve.shape (a P)))]
  exact if_congr
    ⟨fun t => ⟨hm.1, hm.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩,
     fun t => ⟨ha.1, ha.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩⟩ rfl rfl

def scaledA (a b c : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
    let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
    if t ∈ Set.Ico a b then
      (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card
    else 0

def scaledH (l e c : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
    let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
    if t ∈ Set.Ico l e then
      (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card
    else 0

def scaledV (l e c : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
    let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
    if l ≤ t ∧ t < e then
      (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ S.card
    else 0

def scaledPeeled (l e c : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  scaledH l e c n m - scaledV l e c n m

set_option maxHeartbeats 3000000 in
theorem emp_peeled_vanish (F : Type) [Field F] [Fintype F] (h2ne : (2 : F) ≠ 0)
    (a b l e dY d z : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hl : 0 < l) (he : e < 1/2) (hY : 1/4 < dY) (hlY : 1 < l + 2*dY)
    (hd0 : 0 < d) (hYd : dY < d) (hd4 : 4*d < 1+a) (hdU : d + 2*b < 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F),
        (h ≠ 0 ∧ h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ Polynomial.degreeLT F n) →
        |empRaw κ n s h (scaledPeeled l e z n) (scaledA a b c n)| ≤ ε := by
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
  have hbpos : 0 < b := ha.trans hab
  have ho : Odd (Fintype.card F) := TubeSieve.parity h2ne
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  have hA_eq (n : ℕ) (m : Multiset ℕ) :
      scaledA a b c n m =
      ∑ S : Finset ↥(EightSecondProof.mLabels m),
        let t := ∑ x ∈ S, EightSecondProof.mWt n m x
        if t ∈ Set.Ico a b then
          (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card
        else 0 := rfl
  have hA_bd : ∀ n m, |scaledA a b c n m| ≤ (2 : ℝ) ^ m.card := fun n m =>
    scaled_A_bound a b ha hb n c hc hc1 m
  have hP_bd : ∀ n m, |scaledPeeled l e z n m| ≤ 6 * (2 : ℝ) ^ m.card := fun n m =>
    scaled_peeled_bound l e hl he n z hz hz1 m
  obtain ⟨k_tail, hk_tail, htail_main⟩ :=
    OddtwinEightTail.high_omega_tail_vanish (F := F) ho (by norm_num : (0 : ℝ) ≤ 6)
      (f := scaledPeeled l e z) (g := scaledA a b c) hP_bd hA_bd (by positivity : 0 < ε / 2)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / 12
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ :=
    EightSecondSubband.target_real_subband_bound_96 d a b ε_b hd0 ha hab hb hd4 hdU hε_b
  let k : ℝ := min (min k_tail (k_body / 2)) (1 / 10)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_tail : κ ≤ k_tail := hκk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_body : κ < k_body := by
    have h1 : κ ≤ k_body / 2 := hκk.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hκ10 : κ ≤ 1 / 10 := hκk.trans (min_le_right _ _)
  obtain ⟨N_body, hN_body⟩ := hbody_main κ hκ0 hκ_body
  obtain ⟨N_ab, hN_ab⟩ := exists_nat_gt (2 / (b - a))
  filter_upwards [htail_main κ hκ0 hκ_tail, Filter.eventually_ge_atTop (max N_body 100),
    Filter.eventually_ge_atTop N_ab] with n htail_n hn hn_ab
  have hn_body : N_body ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_cut : min ⌊κ * (n : ℝ)⌋₊ (n - 1) = ⌊κ * (n : ℝ)⌋₊ := by
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h2 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) - 1 := by nlinarith only [h1, hκ10, hn100']
    have h3 : ⌊κ * (n : ℝ)⌋₊ ≤ n - 1 := by
      have : ⌊κ * (n : ℝ)⌋₊ + 1 ≤ n := by
        exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (n : ℝ) by linarith only [h2])
      omega
    exact min_eq_left h3
  set y0 : ℕ := ⌊κ * (n : ℝ)⌋₊
  intro s h hgood
  obtain ⟨hh0, hh_degLT⟩ := hgood
  have hsh : 0 < TubeSieve.sing h := TubeSieve.sing_pos ho hh0
  have hq_pos : 0 < FqtShort.orderF F := FqtShort.order_pos
  have hpre_nn : 0 ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) := by positivity
  have hsum_mon :
      empRaw κ n s h (scaledPeeled l e z n) (scaledA a b c n) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then scaledPeeled l e z n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)
          else 0 := by
    unfold empRaw
    dsimp only
    rw [TubeSieve.series_eq h]
    congr 1
    refine (TubeSieve.mon_sum n (fun X =>
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, min ⌊κ * n⌋₊ (n - 1) < j) ∧
          (∀ j ∈ TubeSieve.shape Y, min ⌊κ * n⌋₊ (n - 1) < j)
      then scaledPeeled l e z n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)
      else 0)).trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [hy_cut]
  rw [hsum_mon]
  let M_cut : ℝ := 6 * (κ⁻¹ ^ 12) ^ 8
  have hM_pos : 0 < M_cut := by unfold M_cut; positivity
  let f_norm : Multiset ℕ → ℝ := fun m =>
    if (2 : ℝ) ^ m.card ≤ (κ⁻¹ ^ 12) ^ 8 then scaledPeeled l e z n m / M_cut else 0
  have hf_norm : ∀ m, |f_norm m| ≤ 1 := fun m => by
    dsimp only [f_norm]
    split_ifs with hle
    · rw [abs_div, abs_of_pos hM_pos]
      refine div_le_one_of_le₀ ?_ hM_pos.le
      exact (hP_bd n m).trans (by unfold M_cut; exact mul_le_mul_of_nonneg_left hle (by norm_num))
    · norm_num
  let bodySum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
      then (M_cut * f_norm (TubeSieve.shape X)) * scaledA a b c n (TubeSieve.shape Y)
      else 0
  let tailSum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j) ∧
          (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
      then scaledPeeled l e z n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)
      else 0
  have hdecomp :
      (∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
        then scaledPeeled l e z n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)
        else 0) = bodySum + tailSum := by
    dsimp only [bodySum, tailSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hcond : (Polynomial.C (s : F) * X + h).Monic ∧
        (Polynomial.C (s : F) * X + h).natDegree = n ∧
        Squarefree (X * (Polynomial.C (s : F) * X + h)) ∧
        (∀ j ∈ TubeSieve.shape X, y0 < j) ∧
        (∀ j ∈ TubeSieve.shape (Polynomial.C (s : F) * X + h), y0 < j)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      by_cases hle : (2 : ℝ) ^ (TubeSieve.shape X).card ≤ (κ⁻¹ ^ 12) ^ 8
      · have hnot : ¬ (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card := not_lt.mpr hle
        rw [ite_eq_right (fun hc' => hnot hc'.2.2.2.2.2), add_zero]
        dsimp only [f_norm]
        rw [ite_eq_left hle, mul_div_cancel₀ _ hM_pos.ne']
      · have hgt : (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card := lt_of_not_ge hle
        rw [ite_eq_left ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hgt⟩]
        dsimp only [f_norm]
        rw [ite_eq_right hle, mul_zero, zero_mul, zero_add]
    · rw [ite_eq_right hcond, ite_eq_right hcond,
        ite_eq_right (fun hc' => hcond ⟨hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2.1, hc'.2.2.2.2.1⟩), add_zero]
  have htail_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |tailSum| ≤ ε / 2 := by
    have h1 : |tailSum| ≤ ∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, TubeSieve.cutoff κ n < j) ∧
            (∀ j ∈ TubeSieve.shape Y, TubeSieve.cutoff κ n < j) ∧
            (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
        then |scaledPeeled l e z n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)|
        else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      dsimp only
      have hcut_eq : TubeSieve.cutoff κ n = y0 := hy_cut
      rw [hcut_eq]
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left h1 hpre_nn).trans (htail_n s h hh0)
  set u₀ : ℕ := ⌈a * (n : ℝ)⌉₊
  set u₁ : ℕ := ⌈b * (n : ℝ)⌉₊ - 1
  have hu0_le_u1 : u₀ ≤ u₁ := by
    have h1 : 2 / (b - a) < (n : ℝ) := hN_ab.trans_le (Nat.cast_le.mpr hn_ab)
    have h2 := (div_lt_iff₀ (sub_pos.mpr hab)).mp h1
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * (n : ℝ))
    have h4 := Nat.le_ceil (b * (n : ℝ))
    have h5 : (u₀ : ℝ) < (⌈b * (n : ℝ)⌉₊ : ℝ) := by dsimp only [u₀]; linarith only [h2, h3, h4]
    have h6 : u₀ < ⌈b * (n : ℝ)⌉₊ := by exact_mod_cast h5
    omega
  have hu0_ge : a ≤ (u₀ : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (Nat.le_ceil _)
  have hu1_le : (u₁ : ℝ) / (n : ℝ) ≤ b := by
    rw [div_le_iff₀ hn_pos]
    have hceil : 0 < ⌈b * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ b * (n : ℝ))
    rw [show u₁ = ⌈b * (n : ℝ)⌉₊ - 1 from rfl, Nat.cast_sub hceil, Nat.cast_one]
    linarith only [h1]
  have hh_vec : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh_degLT)
  let slice : ℕ → ℝ := fun u' =>
    ∑ X ∈ OddGoldbach.monics n,
      let Y := DswLeastPrime.dswG (s : F) h X
      if DswCartierPellet.dswRough y0 (X * Y) ∧
          (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
      then f_norm (DswLeastPrime.degType X) *
            ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
              (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y / D)).card
      else 0
  have hbody_eq_abel : bodySum = M_cut * ∑ u' ∈ Finset.Icc u₀ u₁, (((u' : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * slice u' := by
    have h1 : bodySum = M_cut * ∑ X ∈ OddGoldbach.monics n,
        let Y := DswLeastPrime.dswG (s : F) h X
        if DswCartierPellet.dswRough y0 (X * Y) ∧
            (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
        then f_norm (DswLeastPrime.degType X) * scaledA a b c n (DswLeastPrime.degType Y)
        else 0 := by
      dsimp only [bodySum]
      rw [← EightSecondProof.monics_eq_mon hp n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXm : X.Monic := (OddGoldbach.mem_monics.mp hX).1
      have hXd : X.natDegree = n := (OddGoldbach.mem_monics.mp hX).2
      have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
      have hrough_iff := EightSecondProof.dswRough_iff_rough_shape hp (y := y0) (n := n) hXm hGmon.1
      dsimp only [DswLeastPrime.dswG, DswLeastPrime.degType, TubeSieve.shape] at hGmon hrough_iff ⊢
      by_cases hr : DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h))
      · trans M_cut * f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
          scaledA a b c n ((UniqueFactorizationMonoid.normalizedFactors (Polynomial.C (s : F) * X + h)).map Polynomial.natDegree)
        · apply @ite_eq_left
          exact ⟨hGmon.1, hGmon.2, hrough_iff.mp hr⟩
        by_cases hex : ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)
        · simp only [hr, hex, and_self, ↓reduceIte]
          exact mul_assoc _ _ _
        · simp only [hex, and_false, ↓reduceIte, mul_zero]
          have hno : ∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
              dY * (n : ℝ) < (j : ℝ) := by
            intro j hj
            exact (mul_lt_mul_of_pos_right hYd hn_pos).trans_le
              (le_of_not_gt (fun hlt => hex ⟨j, hj, hlt⟩))
          have hXsum : ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree).sum = n := by
            have := TubeSieve.shape_sum hXm
            simpa [TubeSieve.shape, hXd] using this
          have hp0 : scaledPeeled l e z n ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) = 0 :=
            peeled_zero_of_large l e dY hl he hY hlY hn1 hXsum z hno
          have hf0 : f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) = 0 := by
            dsimp only [f_norm]
            split
            · rw [hp0, zero_div]
            · rfl
          simp only [hf0, mul_zero, zero_mul]
      · have hncond : ¬ (DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h)) ∧
            ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)) := fun hc' => hr hc'.1
        simp only [hncond, ↓reduceIte, mul_zero]
        apply @ite_eq_right
        exact fun hc' => hr (hrough_iff.mpr hc'.2.2)
    rw [h1]
    congr 1
    have hinner : ∀ X ∈ OddGoldbach.monics n,
        (let Y := DswLeastPrime.dswG (s : F) h X
         if DswCartierPellet.dswRough y0 (X * Y) ∧
             (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
         then f_norm (DswLeastPrime.degType X) * scaledA a b c n (DswLeastPrime.degType Y)
         else 0) =
        ∑ u' ∈ Finset.Icc u₀ u₁, (((u' : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) *
          (let Y := DswLeastPrime.dswG (s : F) h X
           if DswCartierPellet.dswRough y0 (X * Y) ∧
               (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
           then f_norm (DswLeastPrime.degType X) *
                 ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
                   (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y / D)).card
           else 0) := by
      intro X hX
      dsimp only
      by_cases hcond : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s : F) h X) ∧
          (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
      · rw [ite_eq_left hcond]
        have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
        have hYsq : Squarefree (DswLeastPrime.dswG (s : F) h X) :=
          (squarefree_mul_iff.mp hcond.1.1).2.2
        have hZ_sl := sqfree_Z_eq_sum_slices_c hp (c := c) ha hb hbpos hn1 rfl rfl hGmon.1 hGmon.2 hYsq
        rw [hA_eq, hZ_sl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [ite_eq_left hcond]
        ring
      · rw [ite_eq_right hcond]
        symm
        exact Finset.sum_eq_zero fun u' _ => by rw [ite_eq_right hcond, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    dsimp only [slice]
    rw [Finset.mul_sum]
  have hprefix_eq : ∀ m ∈ Finset.Icc u₀ u₁,
      (∑ u' ∈ Finset.Icc u₀ m, slice u') =
      DswLeastPrime.targetRealSum d ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ))
        y0 n (s : F) h f_norm := by
    intro m hm
    have hm_le : (m : ℝ) ≤ b * (n : ℝ) := by
      have h1 : (m : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h2 := (div_le_iff₀ hn_pos).mp hu1_le
      linarith
    dsimp only [slice, DswLeastPrime.targetRealSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hcond : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s : F) h X) ∧
        (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
    · simp only [ite_eq_left hcond, ← Finset.mul_sum]
      congr 1
      exact (EightSecondProof.Z_real_eq_sum_slices hp hb hn1 hm_le _).symm
    · simp only [ite_eq_right hcond, Finset.sum_const_zero]
  have hprefix_bound : ∀ m ∈ Finset.Icc u₀ u₁,
      |∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
      (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
        (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h := by
    intro m hm
    rw [hprefix_eq m hm]
    have hm_U : (m : ℝ) / (n : ℝ) ≤ b :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hn_pos.le).trans hu1_le
    exact hN_body n hn_body (s : F) s.ne_zero h hh0 hh_vec f_norm hf_norm
      ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ)) hu0_ge hm_U
  set B_val : ℝ := (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
    (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h
  have hB_nn : 0 ≤ B_val := by
    have ha' := (OddGoldbach.avoid_positive y0 h).le
    unfold B_val
    positivity
  have hbody_abs : |bodySum| ≤ 2 * (M_cut * B_val) := by
    rw [hbody_eq_abel, abel_sum_Icc_c slice c n u₀ u₁ hu0_le_u1,
      abs_mul, abs_of_pos hM_pos, mul_left_comm 2 M_cut B_val]
    refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
    have htri := abs_sub ((((u₁ : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u')
      ((1 / (((1 : ℝ)) * (n : ℝ))) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u')
    have h1 : |(((u₁ : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u'| ≤ 1 * B_val := by
      rw [abs_mul]
      have hbound : |((u₁ : ℝ) / (n : ℝ) - c) / ((1 : ℝ))| ≤ 1 := by
        have hnon : 0 ≤ (u₁ : ℝ) / (n : ℝ) := by positivity
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ)),
          div_le_one (by positivity : (0 : ℝ) < (1 : ℝ)), abs_le]
        constructor <;> linarith only [hnon, hu1_le, hb, hc, hc1]
      exact mul_le_mul hbound (hprefix_bound u₁ (Finset.mem_Icc.mpr ⟨hu0_le_u1, le_rfl⟩))
        (abs_nonneg _) (by norm_num)
    have h2 : |(1 / (((1 : ℝ)) * (n : ℝ))) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
        ((u₁ - u₀ : ℕ) : ℝ) / (((1 : ℝ)) * (n : ℝ)) * B_val := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hs : |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
          ((u₁ - u₀ : ℕ) : ℝ) * B_val := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun m hm => hprefix_bound m (Finset.Ico_subset_Icc_self hm)).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      calc
        1 / (((1 : ℝ)) * (n : ℝ)) * |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'|
            ≤ 1 / (((1 : ℝ)) * (n : ℝ)) * (((u₁ - u₀ : ℕ) : ℝ) * B_val) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
        _ = ((u₁ - u₀ : ℕ) : ℝ) / (((1 : ℝ)) * (n : ℝ)) * B_val := by ring
    have hdiv : ((u₁ - u₀ : ℕ) : ℝ) / (((1 : ℝ)) * (n : ℝ)) ≤ 1 := by
      have hle' : ((u₁ - u₀ : ℕ) : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast Nat.sub_le u₁ u₀
      have hden : (n : ℝ) ≤ ((1 : ℝ)) * (n : ℝ) := by nlinarith
      calc
        ((u₁ - u₀ : ℕ) : ℝ) / (((1 : ℝ)) * (n : ℝ))
            ≤ (u₁ : ℝ) / (n : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hn_pos]
              nlinarith
        _ ≤ 1 := hu1_le.trans (by linarith)
    have h2' := h2.trans (mul_le_mul_of_nonneg_right hdiv hB_nn)
    linarith only [htri, h1, h2']
  have hbody_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum| ≤ ε / 2 := by
    have hav := EightSecondProof.avoid_le_sing_ratio hp ho hh0 y0
    have hq_eq : (OddCarrier.𝓺 : ℝ) = FqtShort.orderF F := rfl
    have hMB : 2 * (M_cut * B_val) =
        (12 * ε_b) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by
      unfold M_cut B_val
      rw [hq_eq]
      have hkinv : (κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8 = 1 := by
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hκ0.ne', one_pow, one_pow]
      calc
        2 * (6 * (κ⁻¹ ^ 12) ^ 8 * (ε_b * (κ ^ 12) ^ 8 * FqtShort.orderF F ^ n *
              (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h))
            = (12 * ε_b) * ((κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8) * FqtShort.orderF F ^ n *
                (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by ring
        _ = (12 * ε_b) * FqtShort.orderF F ^ n *
              (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by rw [hkinv, mul_one]
    calc
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum|
          ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * (2 * (M_cut * B_val)) :=
            mul_le_mul_of_nonneg_left hbody_abs hpre_nn
      _ = (12 * ε_b) * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / TubeSieve.sing h := by
            rw [hMB]
            have hqne : FqtShort.orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
            field_simp
      _ ≤ (12 * ε_b) * (TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F)) / TubeSieve.sing h := by
            gcongr
      _ = ε / 2 := by
            unfold ε_b
            field_simp
  rw [hdecomp, abs_mul, abs_of_nonneg hpre_nn]
  have htri := abs_add_le bodySum tailSum
  have hmul := mul_le_mul_of_nonneg_left htri hpre_nn
  rw [mul_add] at hmul
  linarith

end
end MinimalCell
