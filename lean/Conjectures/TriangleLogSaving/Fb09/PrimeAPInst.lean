import Conjectures.TriangleLogSaving.Fb09.Defs
import Conjectures.TriangleLogSaving.Fb09.PrimeCountAP

noncomputable section

namespace Fb09

private lemma filter_mod_eq_filter_modEq (S : Finset ℕ) {q r : ℕ} (hr : r < q) :
    (S.filter fun x => Nat.Prime x ∧ x % q = r) =
      (S.filter fun x => Nat.Prime x ∧ x ≡ r [MOD q]) := by
  ext x
  simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hr]

private lemma abs_sub_le_of_rel_approx {x m t ε δ : ℝ}
    (hε : 0 < ε) (ht : 0 ≤ t) (hδ1 : δ ≤ ε / 3) (hδ2 : δ ≤ 1)
    (hxm : |x - m| ≤ (ε / 3) * m) (hmt : |m - t| ≤ δ * t) :
    |x - t| ≤ ε * t := by
  have hm_le : m ≤ 2 * t := by
    have h1 := (abs_le.mp hmt).2
    nlinarith only [h1, hδ2, ht]
  have htri : |x - t| ≤ |x - m| + |m - t| := by
    simpa [sub_add_sub_cancel] using abs_add_le (x - m) (m - t)
  nlinarith only [htri, hxm, hmt, hm_le, hε, hδ1, ht]

private lemma abs_mul_sub_one_le {u v η δ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηδ : 3 * η ≤ δ)
    (hu : |u - 1| ≤ η) (hv : |v - 1| ≤ η) :
    |u * v - 1| ≤ δ := by
  have hident : u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) := by ring
  rw [hident]
  have h1 : |(u - 1) * (v - 1) + (u - 1) + (v - 1)| ≤
      |(u - 1) * (v - 1)| + |u - 1| + |v - 1| := by
    calc
      |(u - 1) * (v - 1) + (u - 1) + (v - 1)|
          ≤ |(u - 1) * (v - 1) + (u - 1)| + |v - 1| := abs_add_le _ _
      _ ≤ |(u - 1) * (v - 1)| + |u - 1| + |v - 1| := by
          linarith only [abs_add_le ((u - 1) * (v - 1)) (u - 1)]
  rw [abs_mul] at h1
  have hmul : |u - 1| * |v - 1| ≤ η * η :=
    mul_le_mul hu hv (abs_nonneg _) hη0
  nlinarith only [h1, hmul, hu, hv, hη0, hη1, hηδ]

private lemma div_sub_one_bounds {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n : ℝ) / (m : ℝ) - 1 ≤ (((n - 1) / m : ℕ) : ℝ) ∧
    (((n - 1) / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlo_nat : n ≤ m * ((n - 1) / m + 1) := by
    have hdiv := Nat.div_add_mod (n - 1) m
    have hmod := Nat.mod_lt (n - 1) (show 0 < m by omega)
    have hmul : m * ((n - 1) / m + 1) = m * ((n - 1) / m) + m := by ring
    omega
  have hhi_nat : m * ((n - 1) / m) ≤ n :=
    (Nat.mul_div_le (n - 1) m).trans (Nat.sub_le n 1)
  have hlo_real : (n : ℝ) ≤ (m : ℝ) * ((((n - 1) / m : ℕ) : ℝ) + 1) := by
    exact_mod_cast hlo_nat
  have hhi_real : (m : ℝ) * (((n - 1) / m : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hhi_nat
  constructor
  · have h1 : (n : ℝ) / (m : ℝ) ≤ (((n - 1) / m : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hm_pos, mul_comm]
      exact hlo_real
    linarith only [h1]
  · rw [le_div_iff₀ hm_pos, mul_comm]
    exact hhi_real

private lemma eventually_le_sqrt_nat (C : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ Real.sqrt (n : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (⌈max C 0 ^ 2⌉₊)] with n hn
  have h1 : max C 0 ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : max C 0 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (le_max_right C 0)]
    exact Real.sqrt_le_sqrt h1
  exact (le_max_left C 0).trans h2

private lemma semiprime_threshold (A : ℝ) (M : ℕ) (η : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      8 ≤ n ∧
      (8 : ℝ) ≤ Real.sqrt (n : ℝ) ∧
      8 * (M : ℝ) ≤ Real.sqrt (n : ℝ) ∧
      4 / η ≤ Real.sqrt (n : ℝ) ∧
      6 * Real.log 8 ≤ Real.log (n : ℝ) ∧
      (3 : ℝ) ^ (A + 1) ≤ Real.log (n : ℝ) ∧
      3 * Real.log 4 / η ≤ Real.log (n : ℝ) := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 8,
    eventually_le_sqrt_nat 8,
    eventually_le_sqrt_nat (8 * (M : ℝ)),
    eventually_le_sqrt_nat (4 / η),
    hlog.eventually (Filter.eventually_ge_atTop (6 * Real.log 8)),
    hlog.eventually (Filter.eventually_ge_atTop ((3 : ℝ) ^ (A + 1))),
    hlog.eventually (Filter.eventually_ge_atTop (3 * Real.log 4 / η))] with
      n h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma semiprime_interval_params {A : ℝ} {M n p₁ q : ℕ}
    (hA : 0 ≤ A) (hM1 : 1 ≤ M) (hn8 : 8 ≤ n)
    (hp₁_lo : 1 ≤ p₁) (hp₁_hi : (p₁ : ℝ) ≤ Real.sqrt (n : ℝ))
    (hqA : (q : ℝ) ≤ (Real.log (n : ℝ)) ^ A)
    (hsqrt8 : (8 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hsqrtM : 8 * (M : ℝ) ≤ Real.sqrt (n : ℝ))
    (hlog8 : 6 * Real.log 8 ≤ Real.log (n : ℝ))
    (hlog3A : (3 : ℝ) ^ (A + 1) ≤ Real.log (n : ℝ)) :
    let a := (n - 1) / (4 * p₁)
    let b := (n - 1) / (2 * p₁)
    let D := (n : ℝ) / (p₁ : ℝ)
    Real.sqrt (n : ℝ) ≤ D ∧
    (D / 4 - 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ D / 4) ∧
    (D / 2 - 1 ≤ (b : ℝ) ∧ (b : ℝ) ≤ D / 2) ∧
    (M ≤ a ∧ 2 * a ≤ b ∧ b ≤ 3 * a) ∧
    Real.log (n : ℝ) / 3 ≤ Real.log (a : ℝ) ∧
    (q : ℝ) ≤ (Real.log (a : ℝ)) ^ (A + 1) := by
  intro a b D
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (show 0 < p₁ by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hD_ge : Real.sqrt (n : ℝ) ≤ D := by
    rw [show D = (n : ℝ) / (p₁ : ℝ) from rfl, le_div_iff₀ hp₁_pos]
    calc
      Real.sqrt (n : ℝ) * (p₁ : ℝ)
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left hp₁_hi (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have ha_bounds : D / 4 - 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ D / 4 := by
    have h := div_sub_one_bounds (show 1 ≤ n by omega) (show 1 ≤ 4 * p₁ by omega)
    have hcast : (n : ℝ) / ((4 * p₁ : ℕ) : ℝ) = D / 4 := by
      simp only [D, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hcast] at h
    exact h
  have hb_bounds : D / 2 - 1 ≤ (b : ℝ) ∧ (b : ℝ) ≤ D / 2 := by
    have h := div_sub_one_bounds (show 1 ≤ n by omega) (show 1 ≤ 2 * p₁ by omega)
    have hcast : (n : ℝ) / ((2 * p₁ : ℕ) : ℝ) = D / 2 := by
      simp only [D, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hcast] at h
    exact h
  have ha_ge_sqrt8 : Real.sqrt (n : ℝ) / 8 ≤ (a : ℝ) := by
    linarith only [ha_bounds.1, hD_ge, hsqrt8]
  have ha_ge_M : M ≤ a := by
    have hM_real : (M : ℝ) ≤ (a : ℝ) := by linarith only [ha_ge_sqrt8, hsqrtM]
    exact_mod_cast hM_real
  have hab_div : a = b / 2 := by
    change (n - 1) / (4 * p₁) = ((n - 1) / (2 * p₁)) / 2
    rw [Nat.div_div_eq_div_mul, show 2 * p₁ * 2 = 4 * p₁ by ring]
  have hab2 : 2 * a ≤ b := by omega
  have hab3 : b ≤ 3 * a := by omega
  have hloga_ge : Real.log (n : ℝ) / 3 ≤ Real.log (a : ℝ) := by
    have hpos8 : (0 : ℝ) < Real.sqrt (n : ℝ) / 8 := by linarith only [hsqrt8]
    have h1 : Real.log (Real.sqrt (n : ℝ) / 8) ≤ Real.log (a : ℝ) :=
      Real.log_le_log hpos8 ha_ge_sqrt8
    rw [Real.log_div (Real.sqrt_pos.mpr hn_pos).ne' (by norm_num),
      Real.log_sqrt (Nat.cast_nonneg n)] at h1
    linarith only [h1, hlog8]
  have hqA1 : (q : ℝ) ≤ (Real.log (a : ℝ)) ^ (A + 1) := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (A + 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hstep1 : (Real.log (n : ℝ)) ^ A ≤ (Real.log (n : ℝ) / 3) ^ (A + 1) := by
      rw [Real.div_rpow hlogn_pos.le (by norm_num), Real.rpow_add_one hlogn_pos.ne' A]
      rw [le_div_iff₀ h3pos]
      have hpow_nonneg : 0 ≤ (Real.log (n : ℝ)) ^ A :=
        Real.rpow_nonneg hlogn_pos.le A
      nlinarith only [hlog3A, hpow_nonneg]
    have hstep2 : (Real.log (n : ℝ) / 3) ^ (A + 1) ≤ (Real.log (a : ℝ)) ^ (A + 1) :=
      Real.rpow_le_rpow (by linarith only [hlogn_pos]) hloga_ge (by linarith only [hA])
    exact hqA.trans (hstep1.trans hstep2)
  exact ⟨hD_ge, ha_bounds, hb_bounds, ⟨ha_ge_M, hab2, hab3⟩, hloga_ge, hqA1⟩

private lemma semiprime_main_term_approx {n p₁ q a b : ℕ} {η δ : ℝ}
    (hp₁_lo : 1 ≤ p₁) (hq : 1 ≤ q)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hηδ : 3 * η ≤ δ)
    (hsqrt8 : (8 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hsqrtη : 4 / η ≤ Real.sqrt (n : ℝ))
    (hD_ge : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (p₁ : ℝ))
    (hlogn_pos : 0 < Real.log (n : ℝ))
    (hlog4 : 3 * Real.log 4 / η ≤ Real.log (n : ℝ))
    (hloga_ge : Real.log (n : ℝ) / 3 ≤ Real.log (a : ℝ))
    (ha1 : 1 ≤ a) (hab2 : 2 * a ≤ b)
    (ha_lo : (n : ℝ) / (p₁ : ℝ) / 4 - 1 ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ (n : ℝ) / (p₁ : ℝ) / 4)
    (hb_lo : (n : ℝ) / (p₁ : ℝ) / 2 - 1 ≤ (b : ℝ))
    (hb_hi : (b : ℝ) ≤ (n : ℝ) / (p₁ : ℝ) / 2) :
    |((b - a : ℕ) : ℝ) / ((q.totient : ℝ) * Real.log (b : ℝ)) -
        (n : ℝ) / (4 * (p₁ : ℝ) * (q.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ)))| ≤
      δ * ((n : ℝ) / (4 * (p₁ : ℝ) * (q.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ)))) := by
  set D : ℝ := (n : ℝ) / (p₁ : ℝ)
  set T : ℝ := D / 4
  set target : ℝ := (n : ℝ) / (4 * (p₁ : ℝ) * (q.totient : ℝ) * Real.log D)
  set u : ℝ := ((b - a : ℕ) : ℝ) / T
  set v : ℝ := Real.log D / Real.log (b : ℝ)
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (show 0 < p₁ by omega)
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hD8 : (8 : ℝ) ≤ D := hsqrt8.trans hD_ge
  have hD_pos : 0 < D := by linarith only [hD8]
  have hT_pos : 0 < T := by
    change 0 < D / 4
    linarith only [hD8]
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by linarith only [hD8])
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hlogb_ge : Real.log (n : ℝ) / 3 ≤ Real.log (b : ℝ) := by
    have hab_real : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show a ≤ b by omega)
    exact hloga_ge.trans (Real.log_le_log ha_pos hab_real)
  have hlogb_pos : 0 < Real.log (b : ℝ) := by linarith only [hlogb_ge, hlogn_pos]
  have htarget_nonneg : 0 ≤ target := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    positivity
  have htarget_eq : target = T / ((q.totient : ℝ) * Real.log D) := by
    simp only [target, T, D]
    ring
  have hmain_eq :
      ((b - a : ℕ) : ℝ) / ((q.totient : ℝ) * Real.log (b : ℝ)) = target * (u * v) := by
    rw [htarget_eq]
    simp only [u, v]
    field_simp [hT_pos.ne', hphi_pos.ne', hlogD_pos.ne', hlogb_pos.ne']
  have hu : |u - 1| ≤ η := by
    have hba_eq : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    have hba_abs : |((b - a : ℕ) : ℝ) - T| ≤ 1 := by
      have hT_def : T = D / 4 := rfl
      rw [hba_eq, abs_le]
      constructor <;> linarith only [ha_lo, ha_hi, hb_lo, hb_hi, hT_def]
    have hu_sub : u - 1 = (((b - a : ℕ) : ℝ) - T) / T := by
      simp only [u]
      field_simp [hT_pos.ne']
    rw [hu_sub, abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos]
    have hTη : 1 ≤ η * T := by
      have h1 : 4 / η ≤ D := hsqrtη.trans hD_ge
      have h2 : 4 ≤ D * η := (div_le_iff₀ hη0).mp h1
      change 1 ≤ η * (D / 4)
      linarith only [h2]
    linarith only [hba_abs, hTη]
  have hv : |v - 1| ≤ η := by
    have hb_ge_D4 : D / 4 ≤ (b : ℝ) := by linarith only [hb_lo, hD8]
    have hb_le_D : (b : ℝ) ≤ D := by linarith only [hb_hi, hD8]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb_ge_D4, hD8]
    have hlogb_le : Real.log (b : ℝ) ≤ Real.log D := Real.log_le_log hb_pos hb_le_D
    have hlogb_lo : Real.log D - Real.log 4 ≤ Real.log (b : ℝ) := by
      have hD4_pos : 0 < D / 4 := by linarith only [hD8]
      have h1 := Real.log_le_log hD4_pos hb_ge_D4
      rw [Real.log_div hD_pos.ne' (by norm_num)] at h1
      exact h1
    have hdiff_le : Real.log D - Real.log (b : ℝ) ≤ η * Real.log (b : ℝ) := by
      have h1 : 3 * Real.log 4 ≤ Real.log (n : ℝ) * η := (div_le_iff₀ hη0).mp hlog4
      have h2 : Real.log 4 ≤ η * (Real.log (n : ℝ) / 3) := by linarith only [h1]
      have h3 : η * (Real.log (n : ℝ) / 3) ≤ η * Real.log (b : ℝ) :=
        mul_le_mul_of_nonneg_left hlogb_ge hη0.le
      linarith only [hlogb_lo, h2, h3]
    have hv_sub : v - 1 = (Real.log D - Real.log (b : ℝ)) / Real.log (b : ℝ) := by
      simp only [v]
      field_simp [hlogb_pos.ne']
    rw [hv_sub, abs_of_nonneg (div_nonneg (by linarith only [hlogb_le]) hlogb_pos.le),
      div_le_iff₀ hlogb_pos]
    exact hdiff_le
  have huv : |u * v - 1| ≤ δ := abs_mul_sub_one_le hη0.le hη1 hηδ hu hv
  rw [hmain_eq, show target * (u * v) - target = target * (u * v - 1) by ring,
    abs_mul, abs_of_nonneg htarget_nonneg, mul_comm δ target]
  exact mul_le_mul_of_nonneg_left huv htarget_nonneg

private lemma semiprime_fiber_aux (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (n p₁ q r : ℕ),
      N ≤ n → 1 ≤ p₁ → (p₁ : ℝ) ≤ Real.sqrt (n : ℝ) →
      1 ≤ q → (q : ℝ) ≤ (Real.log n) ^ A → r < q → Nat.Coprime r q →
      |(((Finset.Ioc ((n - 1) / (4 * p₁)) ((n - 1) / (2 * p₁))).filter fun p₂ =>
          Nat.Prime p₂ ∧ p₂ % q = r).card : ℝ) -
          (n : ℝ) / (4 * (p₁ : ℝ) * (q.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ)))| ≤
        ε * (n : ℝ) / (4 * (p₁ : ℝ) * (q.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ))) := by
  have hε3 : 0 < ε / 3 := by linarith only [hε]
  have hA1 : 0 ≤ A + 1 := by linarith only [hA]
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp (prime_count_dyadic_AP (ε / 3) hε3 (A + 1) hA1)
  set M : ℕ := max M0 1
  set δ : ℝ := min (ε / 3) 1
  set η : ℝ := min (δ / 3) 1
  have hδ_pos : 0 < δ := lt_min hε3 zero_lt_one
  have hδ1 : δ ≤ ε / 3 := min_le_left _ _
  have hδ2 : δ ≤ 1 := min_le_right _ _
  have hη_pos : 0 < η := lt_min (by linarith only [hδ_pos]) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηδ : 3 * η ≤ δ := by
    have h : η ≤ δ / 3 := min_le_left _ _
    linarith only [h]
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (semiprime_threshold A M η)
  filter_upwards [Filter.eventually_ge_atTop N0] with N hN
  intro n p₁ q r hnN hp₁_lo hp₁_hi hq hqA hr hcop
  obtain ⟨hn8, hsqrt8, hsqrtM, hsqrtη, hlog8, hlog3A, hlog4⟩ := hN0 n (hN.trans hnN)
  set a : ℕ := (n - 1) / (4 * p₁)
  set b : ℕ := (n - 1) / (2 * p₁)
  obtain ⟨hD_ge, ⟨ha_lo, ha_hi⟩, ⟨hb_lo, hb_hi⟩, ⟨ha_ge_M, hab2, hab3⟩, hloga_ge, hqA1⟩ :=
    semiprime_interval_params hA (le_max_right M0 1) hn8 hp₁_lo hp₁_hi hqA
      hsqrt8 hsqrtM hlog8 hlog3A
  have ha_ge_M0 : M0 ≤ a := (le_max_left M0 1).trans ha_ge_M
  have ha1 : 1 ≤ a := (le_max_right M0 1).trans ha_ge_M
  have hdyad := hM0 M0 le_rfl a b q r ha_ge_M0 hab2 hab3 hq hqA1 hcop
  rw [← filter_mod_eq_filter_modEq (Finset.Ioc a b) hr] at hdyad
  rw [mul_div_assoc] at hdyad
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hmain := semiprime_main_term_approx hp₁_lo hq hη_pos hη1 hηδ hsqrt8 hsqrtη hD_ge
    hlogn_pos hlog4 hloga_ge ha1 hab2 ha_lo ha_hi hb_lo hb_hi
  have htarget_nonneg :
      0 ≤ (n : ℝ) / (4 * (p₁ : ℝ) * (q.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ))) := by
    have hD8 : (8 : ℝ) ≤ (n : ℝ) / (p₁ : ℝ) := hsqrt8.trans hD_ge
    have hlogD_pos : 0 < Real.log ((n : ℝ) / (p₁ : ℝ)) := Real.log_pos (by linarith only [hD8])
    positivity
  rw [mul_div_assoc]
  exact abs_sub_le_of_rel_approx hε htarget_nonneg hδ1 hδ2 hdyad hmain

lemma Ico_quarter_half_eq_Ioc {n : ℕ} (hn : 8 ≤ n) (heven : Even n) :
    Finset.Ico ((n + 3) / 4) (n / 2) = Finset.Ioc ((n - 1) / 4) (n / 2 - 1) := by
  rcases heven with ⟨m, rfl⟩
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Ioc]
  omega

theorem prime_count_quarter_half_AP (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (n q r : ℕ), N ≤ n → Even n → 1 ≤ q →
      (q : ℝ) ≤ (Real.log n) ^ A → r < q → Nat.Coprime r q →
      |(((Finset.Ico ((n + 3) / 4) (n / 2)).filter fun x => Nat.Prime x ∧ x % q = r).card : ℝ) -
          (n : ℝ) / (4 * (q.totient : ℝ) * Real.log n)| ≤
        ε * (n : ℝ) / (4 * (q.totient : ℝ) * Real.log n) := by
  filter_upwards [semiprime_fiber_aux ε hε A hA, Filter.eventually_ge_atTop 8] with N hN hN8
  intro n q r hnN heven hq hqA hr hcop
  have hn8 : 8 ≤ n := hN8.trans hnN
  have h1_le_sqrt : ((1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Nat.cast_one, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
  have hspec := hN n 1 q r hnN le_rfl h1_le_sqrt hq hqA hr hcop
  have hIoc_eq :
      Finset.Ico ((n + 3) / 4) (n / 2) =
        Finset.Ioc ((n - 1) / (4 * 1)) ((n - 1) / (2 * 1)) := by
    rw [Ico_quarter_half_eq_Ioc hn8 heven]
    congr 1
    rcases heven with ⟨m, rfl⟩
    omega
  rw [hIoc_eq]
  simpa only [Nat.cast_one, mul_one, div_one] using hspec

theorem prime_count_semiprime_fiber_AP (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (n p₁ q r : ℕ), N ≤ n → Even n → 1 ≤ p₁ →
      (p₁ : ℝ) ≤ Real.sqrt (n : ℝ) → 1 ≤ q → (q : ℝ) ≤ (Real.log n) ^ A → r < q →
      Nat.Coprime r q →
      |(((Finset.Ioc ((n - 1) / (4 * p₁)) ((n - 1) / (2 * p₁))).filter fun p₂ =>
          Nat.Prime p₂ ∧ p₂ % q = r).card : ℝ) -
          (n : ℝ) / (4 * (p₁ : ℝ) * (q.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ)))| ≤
        ε * (n : ℝ) / (4 * (p₁ : ℝ) * (q.totient : ℝ) * Real.log ((n : ℝ) / (p₁ : ℝ))) := by
  filter_upwards [semiprime_fiber_aux ε hε A hA] with N hN
  intro n p₁ q r hnN heven hp₁_lo hp₁_hi hq hqA hr hcop
  have _ := heven
  exact hN n p₁ q r hnN hp₁_lo hp₁_hi hq hqA hr hcop

lemma exists_coprime_mod_inv {p q r : ℕ} (hq : 1 ≤ q) (hpq : Nat.Coprime p q)
    (hrq : Nat.Coprime r q) :
    ∃ s < q, Nat.Coprime s q ∧ ∀ x : ℕ, (p * x) % q = r % q ↔ x % q = s := by
  have hq_pos : 0 < q := by omega
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    have h := Nat.gcd_eq_gcd_ab p q
    rw [hpq.gcd_eq_one] at h
    exact_mod_cast h
  set u : ℕ := (Nat.gcdA p q % (q : ℤ)).toNat
  have huZ : (u : ℤ) = Nat.gcdA p q % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ_pos.ne')
  have hpu : p * u ≡ 1 [MOD q] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    refine ⟨(p : ℤ) * (Nat.gcdA p q / (q : ℤ)) + Nat.gcdB p q, ?_⟩
    have hdiv : (q : ℤ) * (Nat.gcdA p q / (q : ℤ)) + (u : ℤ) = Nat.gcdA p q := by
      rw [huZ]
      exact Int.mul_ediv_add_emod (Nat.gcdA p q) (q : ℤ)
    calc
      (1 : ℤ) - ((p * u : ℕ) : ℤ)
          = (p : ℤ) * ((q : ℤ) * (Nat.gcdA p q / (q : ℤ)) + (u : ℤ)) +
              (q : ℤ) * Nat.gcdB p q - (p : ℤ) * (u : ℤ) := by
            rw [hdiv, ← hbez]
            push_cast
            ring
      _ = (q : ℤ) * ((p : ℤ) * (Nat.gcdA p q / (q : ℤ)) + Nat.gcdB p q) := by ring
  have hu_cop : Nat.Coprime u q := by
    have hpu_cop : Nat.Coprime (p * u) q := by
      rw [Nat.Coprime, hpu.gcd_eq, Nat.gcd_one_left]
    exact (Nat.coprime_mul_iff_left.mp hpu_cop).2
  set s : ℕ := (u * r) % q
  refine ⟨s, Nat.mod_lt _ hq_pos, ?_, ?_⟩
  · have hmod : s ≡ u * r [MOD q] := Nat.mod_modEq (u * r) q
    rw [Nat.Coprime, hmod.gcd_eq]
    exact (hu_cop.mul_left hrq).gcd_eq_one
  · intro x
    change p * x ≡ r [MOD q] ↔ x ≡ u * r [MOD q]
    constructor
    · intro hx
      have h1 : u * (p * x) ≡ u * r [MOD q] := hx.mul_left u
      have h2 : u * (p * x) ≡ x [MOD q] := by
        rw [show u * (p * x) = (p * u) * x by ring]
        simpa using hpu.mul_right x
      exact h2.symm.trans h1
    · intro hx
      have h1 : p * x ≡ p * (u * r) [MOD q] := hx.mul_left p
      have h2 : p * (u * r) ≡ r [MOD q] := by
        rw [show p * (u * r) = (p * u) * r by ring]
        simpa using hpu.mul_right r
      exact h1.trans h2

end Fb09
