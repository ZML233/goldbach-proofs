import Conjectures.TwinPrimes.OddtwinBoxMinimumAbove.FarBound

namespace AboveFar

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma singleton_degrees {t n : ℕ} (hn : 0 < (n : ℝ)) (ht : t ∈ range (n + 1)) :
    degRange ((t : ℝ) / n) ((t : ℝ) / n) n = {t} := by
  ext w
  simp only [degRange, mem_filter, mem_singleton, div_mul_cancel₀ _ hn.ne', Nat.cast_le]
  constructor
  · exact fun hw => le_antisymm hw.2.2 hw.2.1
  · rintro rfl
    exact ⟨ht, le_rfl, le_rfl⟩

private lemma sum_error {d u U : ℝ} {y n Q : ℕ} {a : 𝓚} {h : Poly}
    (hn : 1 ≤ n) (hd0 : 0 < d) (hd1 : d < 1) (hU : U < 1 / 2)
    (ha : a ≠ 0) (hh0 : h ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ vectors n)
    (hQ : n / (y + 1) ≤ Q) {S : Finset ℕ} (hS : S ⊆ degRange u U n)
    {f : ℕ → Multiset ℕ → ℝ} (hf : ∀ t ∈ S, ∀ m, |f t m| ≤ 1) :
    |(∑ t ∈ S, targetRealSum d ((t : ℝ) / n) ((t : ℝ) / n) y n a h (f t)) -
      ∑ t ∈ S, ∑ v ∈ primeDegRange d y n, relaxedCell d y n a h (f t) v t| ≤
    (2 * (n : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) *
      (𝓺 : ℝ) ^ n * Pattern.Degree.tail y) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcard : (S.card : ℝ) ≤ 2 * (n : ℝ) := by
    have hsub : S ⊆ range (n + 1) := fun t ht => (mem_filter.mp (hS ht)).1
    have hc : S.card ≤ n + 1 := (card_le_card hsub).trans_eq (card_range _)
    exact_mod_cast (show S.card ≤ 2 * n by omega)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ t ∈ S,
      |targetRealSum d ((t : ℝ) / n) ((t : ℝ) / n) y n a h (f t) -
        ∑ v ∈ primeDegRange d y n, relaxedCell d y n a h (f t) v t| ≤
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n *
        Pattern.Degree.tail y := by
    intro t ht
    obtain ⟨hr, _, hupper⟩ := mem_filter.mp (hS ht)
    have hlt := ((div_le_iff₀ hn_pos).mpr hupper).trans_lt hU
    have herr := targetRealSum_sub_relaxed_le (u := (t : ℝ) / n)
      (U := (t : ℝ) / n) hn hd0 hd1 hlt ha hh0 hh_top hQ (f t) (hf t ht)
    simpa only [singleton_degrees hn_pos hr, sum_singleton] using herr
  refine (sum_le_sum hpt).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by unfold Pattern.Degree.tail; positivity)

set_option maxHeartbeats 1200000 in
theorem target_bound (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 < u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ a : 𝓚, a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ S : Finset ℕ, S ⊆ degRange u U n →
    ∀ f : ℕ → Multiset ℕ → ℝ, (∀ t ∈ S, ∀ m, |f t m| ≤ 1) →
    (∀ t ∈ S, ∀ v m, f t (v ::ₘ m) ≠ 0 → t ≤ v ∧ n ≤ (v - t) ^ 2) →
    |∑ t ∈ S, targetRealSum d ((t : ℝ) / n) ((t : ℝ) / n) y n a h (f t)| ≤
      ε * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd1 : d < 1 := by linarith only [h4d, huU, hU]
  obtain ⟨k₀, hk₀, hrelaxed⟩ :=
    relaxed_bound d u U (ε / 2) hd0 hu0 huU hU h4d (by positivity)
  refine ⟨min k₀ 1, by positivity, fun κ hκ0 hκk => ?_⟩
  obtain ⟨hκ, hκ1⟩ := lt_min_iff.mp hκk
  obtain ⟨N₀, hN₀⟩ := hrelaxed κ hκ0 hκ
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have he1 := euler_pos 1
  have hc_err : 0 < (ε / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4) := by positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt
    ((2 : ℝ) ^ Q * 12 / ((ε / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 5)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max N₀ (max N_y 1), fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  intro y a ha h hh0 hh_top S hS f hf hgap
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
  have hdiff := sum_error hn1 hd0 hd1 hU ha hh0 hh_top hQ_div hS hf
  have hrel := hN₀ n hn₀ a ha h hh0 hh_top S hS f hf hgap
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hexp_n : ((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 5 ≤ (𝓺 : ℝ) ^ y := by
    exact_mod_cast hY_err y hy_ge_Y n hn_le_MQ
  have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by
    linarith only [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
  have h2 : (2 : ℝ) ^ Q * 12 ≤
      ((C_err + 1 : ℕ) : ℝ) * ((ε / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4)) := by
    have hc := (div_lt_iff₀ hc_err).mp hC_err
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hc, hc_err]
  have hcoef : (2 * (n : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1))) *
      Pattern.Degree.tail y ≤ (ε / 2) * κ ^ 2 * OddGoldbach.avoid y h := by
    have hav := avoid_lower_n hy1 hyn h
    rw [Pattern.Degree.tail, mul_one_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity))
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (2 * (n : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1))) * (4 * (n : ℝ) ^ 2)
          ≤ (2 * (n : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ Q * (6 * (n : ℝ))) * (4 * (n : ℝ) ^ 2) := by gcongr
      _ = 4 * ((2 : ℝ) ^ Q * 12) * (n : ℝ) ^ 5 := by ring
      _ ≤ 4 * (((C_err + 1 : ℕ) : ℝ) * ((ε / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4))) * (n : ℝ) ^ 5 := by gcongr
      _ = (ε / 2) * κ ^ 2 * (euler 1) ^ 2 * (((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 5) := by ring
      _ ≤ (ε / 2) * κ ^ 2 * (euler 1) ^ 2 * (𝓺 : ℝ) ^ y := by gcongr
  have hdiff_le : (2 * (n : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) *
      (𝓺 : ℝ) ^ n * Pattern.Degree.tail y) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    calc
      (2 * (n : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) *
          (𝓺 : ℝ) ^ n * Pattern.Degree.tail y)
          = (𝓺 : ℝ) ^ n * ((2 * (n : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1))) *
            Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 2) * κ ^ 2 * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 2) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have htri := abs_sub_le
    (∑ t ∈ S, targetRealSum d ((t : ℝ) / n) ((t : ℝ) / n) y n a h (f t))
    (∑ t ∈ S, ∑ v ∈ primeDegRange d y n, relaxedCell d y n a h (f t) v t) 0
  simp only [sub_zero] at htri
  dsimp only [y] at htri hdiff hdiff_le hrel ⊢
  exact htri.trans ((add_le_add (hdiff.trans hdiff_le) hrel).trans_eq (by ring))

end AboveFar
