import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Double

namespace Below

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open scoped Classical

noncomputable def dv (n v : ℕ) : ℝ := ((v : ℝ) + 1 / 2) / n

noncomputable def fv (f : Multiset ℕ → ℝ) (v : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∀ j ∈ m, v ≤ j then f m else 0

lemma lt_dv_iff {n : ℕ} (hn : 0 < n) (v j : ℕ) :
    (j : ℝ) < dv n v * (n : ℝ) ↔ j ≤ v := by
  rw [dv, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  constructor
  · intro hj
    by_contra h
    have hle : (v : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show v + 1 ≤ j by omega)
    linarith only [hj, hle]
  · intro hj
    exact (Nat.cast_le.mpr hj).trans_lt (lt_add_of_pos_right _ (by norm_num))

private lemma fv_bound {f : Multiset ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) (v : ℕ) (m : Multiset ℕ) :
    |fv f v m| ≤ 1 := by
  unfold fv
  split
  · exact hf m
  · norm_num

private lemma degree_filter {n : ℕ} (hn : 0 < n) (v m : ℕ) :
    degRange ((v : ℝ) / n) ((m : ℝ) / n) n =
      (degRange 0 ((m : ℝ) / n) n).filter (fun t => v ≤ t) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext t
  simp only [degRange, mem_filter, div_mul_cancel₀ _ hn', zero_mul, Nat.cast_le]
  exact ⟨fun h => ⟨⟨h.1, Nat.cast_nonneg t, h.2.2⟩, h.2.1⟩,
    fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

-- 截断使选中的次数不超过 v，权重又要求所有次数至少为 v。
private lemma collapse_row {y n v : ℕ} (hn : 0 < n) (hv : v ∈ Ioo y n)
    (m : ℕ) (a : 𝓚) (h : Poly) (f : Multiset ℕ → ℝ) :
    (∑ w ∈ primeDegRange (dv n v) y n,
      ∑ t ∈ degRange ((v : ℝ) / n) ((m : ℝ) / n) n,
        relaxedCell (dv n v) y n a h (fv f v) w t) =
    ∑ t ∈ (degRange 0 ((m : ℝ) / n) n).filter (fun t => v ≤ t),
      relaxedCell (dv n v) y n a h (fv f v) v t := by
  have hv' : v ∈ primeDegRange (dv n v) y n :=
    mem_filter.mpr ⟨hv, (lt_dv_iff hn v v).mpr le_rfl⟩
  rw [degree_filter hn v m]
  refine sum_eq_single_of_mem v hv' ?_
  intro w hw hne
  have hwle := (lt_dv_iff hn v w).mp (mem_filter.mp hw).2
  have hwlt : w < v := lt_of_le_of_ne hwle hne
  have hfv (m' : Multiset ℕ) : fv f v (w ::ₘ m') = 0 := by
    unfold fv
    exact if_neg fun hmin => (not_le_of_gt hwlt) (hmin w (Multiset.mem_cons_self w m'))
  have hshare (P : Poly) : shareW (dv n v) n (fv f v) w P = 0 := by
    simp only [shareW, hfv, zero_div, ite_self]
  simp only [relaxedCell, hshare, zero_mul, ite_self, sum_const_zero]

private lemma sum_error {d : ℝ} {y n m Q : ℕ} {a : 𝓚} {h : Poly}
    (hn : 0 < n) (hm : (m : ℝ) / n < 1 / 2)
    (ha : a ≠ 0) (hh0 : h ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ vectors n)
    (hQ : n / (y + 1) ≤ Q) {f : Multiset ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) :
    |(∑ v ∈ primeDegRange d y n,
        targetRealSum (dv n v) ((v : ℝ) / n) ((m : ℝ) / n) y n a h (fv f v)) -
      ∑ v ∈ primeDegRange d y n,
        ∑ t ∈ (degRange 0 ((m : ℝ) / n) n).filter (fun t => v ≤ t),
          relaxedCell (dv n v) y n a h (fv f v) v t| ≤
    (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) *
      (𝓺 : ℝ) ^ n * Pattern.Degree.tail y) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : ((primeDegRange d y n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : primeDegRange d y n ⊆ range n := fun v hv =>
      mem_range.mpr (mem_Ioo.mp (mem_filter.mp hv).1).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range n)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ v ∈ primeDegRange d y n,
      |targetRealSum (dv n v) ((v : ℝ) / n) ((m : ℝ) / n) y n a h (fv f v) -
        ∑ t ∈ (degRange 0 ((m : ℝ) / n) n).filter (fun t => v ≤ t),
          relaxedCell (dv n v) y n a h (fv f v) v t| ≤
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n *
        Pattern.Degree.tail y := by
    intro v hv
    have hvI := (mem_filter.mp hv).1
    have hvlt := (mem_Ioo.mp hvI).2
    have hd0 : 0 < dv n v := by unfold dv; positivity
    have hd1 : dv n v < 1 := by
      have hle : (v : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show v + 1 ≤ n from hvlt)
      rw [dv, div_lt_iff₀ hn', one_mul]
      linarith only [hle]
    have herr := targetRealSum_sub_relaxed_le (u := (v : ℝ) / n)
      (U := (m : ℝ) / n) hn hd0 hd1 hm ha hh0 hh_top hQ (fv f v) (fv_bound hf v)
    rw [collapse_row hn hvI m a h f] at herr
    exact herr
  refine (sum_le_sum hpt).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by unfold Pattern.Degree.tail; positivity)

set_option maxHeartbeats 1400000 in
theorem target_bound (d U ε : ℝ)
    (hd0 : 0 < d) (hU0 : 0 < U) (hU : U < 1 / 2)
    (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ a : 𝓚, a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    ∀ m : ℕ, (m : ℝ) ≤ U * (n : ℝ) →
    |∑ v ∈ primeDegRange d y n,
      targetRealSum (dv n v) ((v : ℝ) / n) ((m : ℝ) / n) y n a h (fv f v)| ≤
      (ε * (κ ^ 12) ^ 8) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  obtain ⟨k₀, hk₀, hrelaxed⟩ :=
    double_bound 101 (by decide) d 0 U (ε / 2) hd0 le_rfl hU0 hU hd2U (by positivity)
  refine ⟨min k₀ 1, by positivity, fun κ hκ0 hκk => ?_⟩
  obtain ⟨hκ, hκ1⟩ := lt_min_iff.mp hκk
  obtain ⟨N₀, hN₀⟩ := hrelaxed κ hκ0 hκ
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have he1 := euler_pos 1
  let η : ℝ := (ε / 2) * (κ ^ 12) ^ 8
  have hη : 0 < η := by unfold η; positivity
  have hc_err : 0 < η * κ ^ 2 * ((euler 1) ^ 2 / 4) := by positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt
    ((2 : ℝ) ^ Q * 6 / (η * κ ^ 2 * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 5)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max N₀ (max N_y 1), fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  intro y a ha h hh0 hh_top f hf m hm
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
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmU := (div_le_iff₀ hn').mpr hm
  have hdiff := sum_error (d := d) hn1 (hmU.trans_lt hU) ha hh0 hh_top hQ_div hf
  have hsub : degRange 0 ((m : ℝ) / n) n ⊆ degRange 0 U n := by
    intro t ht
    obtain ⟨hr, hl, hr'⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hr, hl, hr'.trans (mul_le_mul_of_nonneg_right hmU hn'.le)⟩
  have hrel := hN₀ n hn₀ a ha h hh0 hh_top (dv n) (fv f) (fv_bound hf) _ hsub
  have hκ96 : κ ^ (101 - 5) = (κ ^ 12) ^ 8 := by rw [← pow_mul]
  rw [hκ96] at hrel
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hexp_n : ((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 5 ≤ (𝓺 : ℝ) ^ y := by
    exact_mod_cast hY_err y hy_ge_Y n hn_le_MQ
  have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by
    linarith only [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
  have h2 : (2 : ℝ) ^ Q * 6 ≤
      ((C_err + 1 : ℕ) : ℝ) * (η * κ ^ 2 * ((euler 1) ^ 2 / 4)) := by
    have hc := (div_lt_iff₀ hc_err).mp hC_err
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hc, hc_err]
  have hcoef : (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1))) *
      Pattern.Degree.tail y ≤ η * κ ^ 2 * OddGoldbach.avoid y h := by
    have hav := avoid_lower_n hy1 hyn h
    rw [Pattern.Degree.tail, mul_one_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity))
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1))) * (4 * (n : ℝ) ^ 2)
          ≤ (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ Q * (6 * (n : ℝ))) * (4 * (n : ℝ) ^ 2) := by gcongr
      _ = 4 * ((2 : ℝ) ^ Q * 6) * (n : ℝ) ^ 5 := by ring
      _ ≤ 4 * (((C_err + 1 : ℕ) : ℝ) * (η * κ ^ 2 * ((euler 1) ^ 2 / 4))) * (n : ℝ) ^ 5 := by gcongr
      _ = η * κ ^ 2 * (euler 1) ^ 2 * (((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 5) := by ring
      _ ≤ η * κ ^ 2 * (euler 1) ^ 2 * (𝓺 : ℝ) ^ y := by gcongr
  have hdiff_le : (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) *
      (𝓺 : ℝ) ^ n * Pattern.Degree.tail y) ≤
      η * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    calc
      (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) *
          (𝓺 : ℝ) ^ n * Pattern.Degree.tail y)
          = (𝓺 : ℝ) ^ n * ((n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1))) *
            Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * (η * κ ^ 2 * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ ≤ (𝓺 : ℝ) ^ n * (η * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = η * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have htri := abs_sub_le
    (∑ v ∈ primeDegRange d y n,
      targetRealSum (dv n v) ((v : ℝ) / n) ((m : ℝ) / n) y n a h (fv f v))
    (∑ v ∈ primeDegRange d y n,
      ∑ t ∈ (degRange 0 ((m : ℝ) / n) n).filter (fun t => v ≤ t),
        relaxedCell (dv n v) y n a h (fv f v) v t) 0
  simp only [sub_zero] at htri
  dsimp only [y, η] at htri hdiff hdiff_le hrel ⊢
  exact htri.trans ((add_le_add (hdiff.trans hdiff_le) hrel).trans_eq (by ring))

end Below
