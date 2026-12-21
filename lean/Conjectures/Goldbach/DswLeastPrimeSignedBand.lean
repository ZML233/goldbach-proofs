import Mathlib
import Conjectures.Goldbach.DswLeastPrimeSignedBand.Setup
import Conjectures.Goldbach.DswLeastPrimeSignedBand.SingleRow
import Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswLeastPrime

noncomputable section

open OddGoldbach DswCartierPellet

set_option maxHeartbeats 1500000 in
theorem main_real_odd_carrier (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    |targetRealSum d u U y n a h f| ≤
      ε * (𝓺 : ℝ) ^ n * ((y : ℝ) + 1) ^ 2 * OddGoldbach.avoid y h / (n : ℝ) ^ 2 := by
  have hd1 : d < 1 := by linarith
  obtain ⟨k_s, hk_s, hsingle⟩ := single_row_total_bound d u U (ε / 3) hd0 hu0 huU hU h4d (by positivity)
  obtain ⟨k_d, hk_d, hdouble⟩ := double_row_total_bound d u U (ε / 3) hd0 hu0 huU hU hd2U (by positivity)
  let k : ℝ := min (min k_s k_d) (1 / 2)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_s : κ < k_s := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_d : κ < k_d := hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_half : κ < 1 / 2 := hκk.trans_le (min_le_right _ _)
  obtain ⟨N_s, hN_s⟩ := hsingle κ hκ0 hκ_s
  obtain ⟨N_d, hN_d⟩ := hdouble κ hκ0 hκ_d
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have hc_err : 0 < (ε / 3) * κ ^ 2 * ((euler 1) ^ 2 / 4) := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt ((2 : ℝ) ^ Q * 6 / ((ε / 3) * κ ^ 2 * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 4)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max (max N_s N_d) (max N_y 2), fun n hn => ?_⟩
  have hn_s : N_s ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_d : N_d ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  intro y a ha h hh0 hh_top f hf
  have hy1 : 1 ≤ y := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn_y
    have h1 : 2 / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_ge_Y : Y_err ≤ y := by
    have hc : ((Y_err : ℝ) + 1) / κ ≤ (⌈((Y_err : ℝ) + 1) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    have h1 : ((Y_err : ℝ) + 1) / κ ≤ (n : ℝ) :=
      hc.trans (by exact_mod_cast (show ⌈((Y_err : ℝ) + 1) / κ⌉₊ ≤ n by omega))
    have h2 : (Y_err : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by linarith)
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by unfold M_Q; push_cast; nlinarith
    exact_mod_cast h4
  have hQ_div : n / (y + 1) ≤ Q := floor_div_le_Q hκ0 hn1
  have hdiff := targetRealSum_sub_relaxed_le (u := u) (U := U) (by omega : 0 < n) hd0 hd1 hU
    ha hh0 hh_top hQ_div f hf
  have hsplit_rel :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, relaxedCell d y n a h f v u') =
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u U n).filter (fun u' => u' ≤ v),
        relaxedCell d y n a h f v u') +
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u U n).filter (fun u' => v < u'),
        relaxedCell d y n a h f v u') := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have heq : (degRange u U n).filter (fun u' => ¬ u' ≤ v) =
        (degRange u U n).filter (fun u' => v < u') := by
      ext u'
      simp only [mem_filter, not_le]
    rw [← heq, sum_filter_add_sum_filter_not]
  have hs := hN_s n hn_s a ha h hh0 hh_top f hf
  have hd_b := hN_d n hn_d a ha h hh0 hh_top f hf
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hdiff_le :
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y ≤
      (ε / 3) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hexp_n : ((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 ≤ (𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_err y hy_ge_Y n hn_le_MQ
    have hav := avoid_lower_n hy1 hyn h
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith
    have h2 : (2 : ℝ) ^ Q * 6 ≤ ((C_err + 1 : ℕ) : ℝ) * ((ε / 3) * κ ^ 2 * ((euler 1) ^ 2 / 4)) := by
      have hc := (div_lt_iff₀ hc_err).mp hC_err
      push_cast
      nlinarith
    have hcoef : (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y ≤
        (ε / 3) * κ ^ 2 * OddGoldbach.avoid y h := by
      rw [Pattern.Degree.tail, mul_one_div]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity))
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (4 * (n : ℝ) ^ 2)
            ≤ (n : ℝ) * (2 : ℝ) ^ Q * (6 * (n : ℝ)) * (4 * (n : ℝ) ^ 2) := by gcongr
        _ = 4 * ((2 : ℝ) ^ Q * 6) * (n : ℝ) ^ 4 := by ring
        _ ≤ 4 * (((C_err + 1 : ℕ) : ℝ) * ((ε / 3) * κ ^ 2 * ((euler 1) ^ 2 / 4))) * (n : ℝ) ^ 4 := by gcongr
        _ = (ε / 3) * κ ^ 2 * (euler 1) ^ 2 * (((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4) := by ring
        _ ≤ (ε / 3) * κ ^ 2 * (euler 1) ^ 2 * (𝓺 : ℝ) ^ y := by gcongr
    calc
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y
          = (𝓺 : ℝ) ^ n * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 3) * κ ^ 2 * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 3) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / 3) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have htri :
      |targetRealSum d u U y n a h f| ≤
      |targetRealSum d u U y n a h f -
        ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, relaxedCell d y n a h f v u'| +
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u U n).filter (fun u' => u' ≤ v),
        relaxedCell d y n a h f v u'| +
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u U n).filter (fun u' => v < u'),
        relaxedCell d y n a h f v u'| := by
    have h1 := abs_sub_le (targetRealSum d u U y n a h f)
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, relaxedCell d y n a h f v u') 0
    simp only [sub_zero] at h1
    have h2 : |∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, relaxedCell d y n a h f v u'| ≤
        |∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u U n).filter (fun u' => u' ≤ v),
          relaxedCell d y n a h f v u'| +
        |∑ v ∈ primeDegRange d y n, ∑ u' ∈ (degRange u U n).filter (fun u' => v < u'),
          relaxedCell d y n a h f v u'| := by
      rw [hsplit_rel]
      exact abs_add_le _ _
    linarith
  have htot :
      |targetRealSum d u U y n a h f| ≤
      ε * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    dsimp only [y] at htri hdiff hdiff_le ⊢
    linarith [htri, hdiff, hdiff_le, hs, hd_b]
  refine htot.trans_eq ?_
  ring

end

end DswLeastPrime

end

theorem Conjectures.Goldbach.DswLeastPrimeSignedBand : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], 3 ≤ p →
    let q : ℝ := Fintype.card K
    let V := fun d : ℕ => (Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun d : ℕ => (V d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)
    let upto := fun d : ℕ => (Finset.range (d + 1)).biUnion M
    let rough := fun (y : ℕ) (F : Polynomial K) => Squarefree F ∧
      ∀ P ∈ upto y, Irreducible P → ¬ P ∣ F
    let mu := fun F : Polynomial K => (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card
    let density := fun (y : ℕ) (h : Polynomial K) =>
      ∏ P ∈ (upto y).filter Irreducible, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    ∀ d u U : ℝ, 0 < d → 0 ≤ u → u < U → U < 1 / 2 →
    4 * d < 1 + u → d + 2 * U < 1 →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
    let Z := fun (l r : ℝ) (F : Polynomial K) =>
      ∑ D ∈ (upto n).filter (fun D => D ∣ F ∧ l * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * n),
        (if 2 * D.natDegree = n then (1 / 2 : ℂ) else 1) * mu (F / D)
    ∀ f : Multiset ℕ → ℂ, (∀ t, ‖f t‖ ≤ 1) →
    ‖∑ F ∈ M n,
      let G := Polynomial.C a * F + h
      let t := (UniqueFactorizationMonoid.normalizedFactors F).map (fun P => P.natDegree)
      if rough y (F * G) ∧ (∃ j ∈ t, (j : ℝ) < d * n) then f t * Z u U G else 0‖ ≤
      ε * q ^ n * ((y : ℝ) + 1) ^ 2 * density y h / (n : ℝ) ^ 2) := by
  classical
  intro K _ _ p _ hp
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 K p hp
  intro q V M upto rough mu density
  have hV : ∀ d : ℕ, V d = (DswCartierPellet.dswV d : Finset (Polynomial K)) := fun d => by
    ext f
    simp only [V, DswCartierPellet.dswV, Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  have hM : ∀ d : ℕ, M d = (DswCartierPellet.dswM d : Finset (Polynomial K)) := fun d => by
    ext f
    simp only [M, DswCartierPellet.dswM, hV, Finset.mem_image]
    rfl
  have hUpto : ∀ d : ℕ, upto d = (DswCartierPellet.dswUpto d : Finset (Polynomial K)) := fun d => by
    ext f
    simp only [upto, DswCartierPellet.dswUpto, hM, Finset.mem_biUnion]
  have hRough : ∀ (y : ℕ) (F : Polynomial K), rough y F ↔ DswCartierPellet.dswRough y F := fun y F => by
    simp only [rough, DswCartierPellet.dswRough, hUpto]
    rfl
  have hMu : ∀ F : Polynomial K, mu F = DswCartierPellet.dswMu F := fun _ => rfl
  have hDensity : ∀ (y : ℕ) (h : Polynomial K), density y h = OddGoldbach.avoid y h := fun y h => by
    rw [← DswCartierPellet.dswDensity_eq_avoid]
    have hfilt : (upto y).filter Irreducible =
        ((DswCartierPellet.dswUpto y : Finset (Polynomial K)).filter Irreducible) := by
      ext P
      simp only [hUpto]
    dsimp only [density, DswCartierPellet.dswDensity, q]
    refine Finset.prod_congr hfilt fun P _ => ?_
    by_cases hd : P ∣ h
    · rw [ite_eq_left hd]; rfl
    · rw [ite_eq_right hd]; rfl
  intro d u U hd0 hu0 huU hU h4d hd2U ε hε
  obtain ⟨k, hk, hmain⟩ := DswLeastPrime.main_real_odd_carrier d u U (ε / 2)
    hd0 hu0 huU hU h4d hd2U (by positivity)
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  obtain ⟨N, hN⟩ := hmain κ hκ0 hκk
  refine ⟨N, fun n hn => ?_⟩
  intro y a ha h hh0 hh_top Z f hf
  have hh_top' : h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ OddGoldbach.vectors n := by
    rw [hV n, DswCartierPellet.dswV_eq_vectors] at hh_top
    exact hh_top
  have hZ_eq : ∀ G : Polynomial K, Z u U G = (DswLeastPrime.Z_real u U n G : ℂ) := fun G => by
    dsimp only [Z]
    rw [hUpto n]
    simp_rw [hMu]
    exact DswLeastPrime.Z_complex_eq_ofReal u U n G
  have hsum_eq :
      (∑ F ∈ M n,
        let G := Polynomial.C a * F + h
        let t := (UniqueFactorizationMonoid.normalizedFactors F).map (fun P => P.natDegree)
        if rough y (F * G) ∧ (∃ j ∈ t, (j : ℝ) < d * n) then f t * Z u U G else 0) =
      ∑ F ∈ OddGoldbach.monics n,
        if DswCartierPellet.dswRough y (F * DswLeastPrime.dswG a h F) ∧
            (∃ j ∈ DswLeastPrime.degType F, (j : ℝ) < d * (n : ℝ))
        then f (DswLeastPrime.degType F) * (DswLeastPrime.Z_real u U n (DswLeastPrime.dswG a h F) : ℂ)
        else 0 := by
    rw [hM n, DswCartierPellet.dswM_eq_monics]
    refine Finset.sum_congr rfl fun F _ => ?_
    dsimp only
    rw [hZ_eq]
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 ⟨(hRough y _).mp h1.1, h1.2⟩).elim
    · exact (h1 ⟨(hRough y _).mpr h3.1, h3.2⟩).elim
    · rfl
  rw [hsum_eq, hDensity y h]
  have hsplit :
      ‖∑ F ∈ OddGoldbach.monics n,
        if DswCartierPellet.dswRough y (F * DswLeastPrime.dswG a h F) ∧
            (∃ j ∈ DswLeastPrime.degType F, (j : ℝ) < d * (n : ℝ))
        then f (DswLeastPrime.degType F) * (DswLeastPrime.Z_real u U n (DswLeastPrime.dswG a h F) : ℂ)
        else 0‖ ≤
      |DswLeastPrime.targetRealSum d u U y n a h (fun t => (f t).re)| +
      |DswLeastPrime.targetRealSum d u U y n a h (fun t => (f t).im)| := by
    set z : ℂ := ∑ F ∈ OddGoldbach.monics n,
      if DswCartierPellet.dswRough y (F * DswLeastPrime.dswG a h F) ∧
          (∃ j ∈ DswLeastPrime.degType F, (j : ℝ) < d * (n : ℝ))
      then f (DswLeastPrime.degType F) * (DswLeastPrime.Z_real u U n (DswLeastPrime.dswG a h F) : ℂ)
      else 0
    have hre_z : z.re = DswLeastPrime.targetRealSum d u U y n a h (fun t => (f t).re) := by
      dsimp only [z, DswLeastPrime.targetRealSum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun F _ => ?_
      split_ifs <;> simp
    have him_z : z.im = DswLeastPrime.targetRealSum d u U y n a h (fun t => (f t).im) := by
      dsimp only [z, DswLeastPrime.targetRealSum]
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun F _ => ?_
      split_ifs <;> simp
    rw [← hre_z, ← him_z]
    exact Complex.norm_le_abs_re_add_abs_im z
  have hre_le : ∀ t, |(f t).re| ≤ 1 := fun t => (Complex.abs_re_le_norm (f t)).trans (hf t)
  have him_le : ∀ t, |(f t).im| ≤ 1 := fun t => (Complex.abs_im_le_norm (f t)).trans (hf t)
  have hre := hN n hn a ha h hh0 hh_top' (fun t => (f t).re) hre_le
  have him := hN n hn a ha h hh0 hh_top' (fun t => (f t).im) him_le
  have hq_eq : q = (OddCarrier.𝓺 : ℝ) := rfl
  rw [hq_eq]
  refine hsplit.trans ((add_le_add hre him).trans_eq ?_)
  ring
