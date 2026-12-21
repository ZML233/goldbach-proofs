import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis.AxisDefs

namespace AxisProof

open OddCarrier Polynomial Finset Filter
open OddGoldbach OddGoldbach.Pattern OddGoldbach.Pattern.Degree
open OddGoldbach.Pattern.Degree.Assembly DswLeastPrime
open scoped Classical
noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private def innerRow (n y v : ℕ) (a : 𝓚) (h E : Poly) : ℝ :=
  ∑ A ∈ rawSet y (n-v), OddGoldbach.μ A * response y a h (E*A)

private lemma row_valid (n y : ℕ) (c : ℝ) (a : 𝓚) (h : Poly) (v : ℕ) :
    row n y c a h v =
      φ c ((v : ℝ) / n) * ∑ E ∈ validSet y v h, innerRow n y v a h E := by
  have hz : ∀ E ∈ rawSet y v, E ∉ validSet y v h →
      ∑ A ∈ rawSet y (n-v), kernel n c h E A * response y a h (E*A) = 0 := by
    intro E he hn
    refine sum_eq_zero fun A _ => ?_
    rw [kernel, twist_sep, sep_zero he hn, zero_mul]
  rw [row, ← sum_subset (valid_sub y v h) hz, mul_sum]
  refine sum_congr rfl fun E he => ?_
  unfold innerRow
  rw [mul_sum]
  refine sum_congr rfl fun A _ => ?_
  have hm : E ∈ modelSet y v := (mem_filter.mp he).1
  rw [kernel, twist_sep, sep_valid he, Assembly.coeff, scalar, mass_sample _ hm,
    ← mul_assoc (Pattern.sign _) (Pattern.sign _) _, sign_sq, one_mul, mul_assoc]

-- For the mark of degree zero the second polynomial in the row is 1.
private lemma inner_row_coordinates (n y v : ℕ) (a : 𝓚) (h E : Poly) :
    innerRow n y v a h E =
      ∑ x ∈ vectors (n-v),
        let A := X^(n-v) + (1 : Poly) * x
        let G := dswG a h (E * X^(n-v)) + C a * E * x
        if OddGoldbach.rough y A ∧ OddGoldbach.rough y G
        then OddGoldbach.μ A * OddGoldbach.μ G else 0 := by
  rw [innerRow, rawSet, sum_filter, ← DswCartierPellet.dswM_eq_monics,
    DswCartierPellet.dswM, DswCartierPellet.dswV_eq_vectors, sum_image]
  · refine sum_congr rfl fun x _ => ?_
    have heq : dswG a h (E * X^(n-v)) + C a * E * x =
        dswG a h (E * (X^(n-v) + x)) := by
      unfold dswG
      ring
    simp only [one_mul, heq, response]
    by_cases hA : OddGoldbach.rough y (X^(n-v) + x)
    · simp only [hA, ite_true, true_and, mul_ite, mul_zero]
    · simp only [hA, ite_false, false_and]
  · intro x _ z _ hx
    exact add_left_cancel hx

private lemma row_floor_bounds {κ : ℝ} (hk : 0 < κ) {n : ℕ}
    (h1 : ⌈2 / κ⌉₊ ≤ n) (h2 : ⌈4 / κ^2⌉₊ ≤ n) :
    0 < ⌊κ * (n : ℝ)⌋₊ ∧ n ≤ ⌊κ * (n : ℝ)⌋₊ ^ 2 := by
  have hn : (2 : ℝ) / κ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hn' : (4 : ℝ) / κ^2 ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr h2)
  rw [div_le_iff₀ hk, mul_comm] at hn
  rw [div_le_iff₀ (by positivity : 0 < κ^2), mul_comm] at hn'
  have hf : κ / 2 * n ≤ (⌊κ * (n : ℝ)⌋₊ : ℝ) := by
    linarith only [hn, Nat.sub_one_lt_floor (κ * (n : ℝ))]
  have hs : (n : ℝ) ≤ (κ / 2 * n)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) n)]
  constructor
  · exact Nat.le_floor (by push_cast; linarith only [hn])
  · exact_mod_cast hs.trans (pow_le_pow_left₀ (by positivity) hf 2)

set_option maxHeartbeats 1400000 in
theorem row_bound (c : ℝ) (hc : 0 < c) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
      ∀ᶠ n : ℕ in atTop,
        let y := ⌊κ * (n : ℝ)⌋₊
        ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
        h - C (1-a) * X^n ∈ vectors n →
        ∀ v ∈ range (n+1), |row n y c a h v| ≤ rowCap n y κ h := by
  obtain ⟨k, hk, hrow⟩ := dsw_realRow_all_odd (1/25) (by norm_num) 5
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N, hN⟩ := hrow κ hκ hκk
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (⌈2 / κ⌉₊),
    eventually_ge_atTop (⌈4 / κ^2⌉₊), eventually_ge_atTop (1 : ℕ)] with n hn hn₁ hn₂ hn₃
  intro y a ha h hh htop v hv
  obtain ⟨hy, hysq⟩ := row_floor_bounds hκ hn₁ hn₂
  have hav : 0 < OddGoldbach.avoid y h := avoid_positive y h
  have hcap : 0 ≤ rowCap n y κ h := by
    have hq : (0 : ℝ) < 𝓺 := by exact_mod_cast Fintype.card_pos (α := 𝓚)
    unfold rowCap
    exact add_nonneg
      (div_nonneg (mul_nonneg (by positivity) hav.le) (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg hq.le _) (Real.rpow_nonneg hq.le _))
  rw [row_valid]
  by_cases hw : (v : ℝ) / n ∈ Set.Ioo 0 (6/25 : ℝ)
  · rcases (validSet y v h).eq_empty_or_nonempty with he | ⟨E, hE⟩
    · rw [he, sum_empty, mul_zero, abs_zero]
      exact hcap
    have hvpos : 0 < v := by
      by_contra! hz
      have : v = 0 := by omega
      simp [this] at hw
    have hvn : v ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hv)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn₃
    have hvsmall := (div_lt_iff₀ hnpos).mp hw.2
    have htwice : 2 * v ≤ n := by
      exact_mod_cast (show (2 : ℝ) * v ≤ n by linarith only [hvsmall, hnpos])
    have hsquare : n ≤ (v-0)^2 := by
      rw [Nat.sub_zero]
      exact hysq.trans (Nat.pow_le_pow_left (valid_min hE hvpos).le 2)
    have hmargin : 4 * (v : ℝ) + 1/25 * (n : ℝ) ≤ (n : ℝ) + ((0 : ℕ) : ℝ) := by
      push_cast
      linarith only [hvsmall]
    let R : Finset (Poly × Poly) := (validSet y v h) ×ˢ ({1} : Finset Poly)
    let A₀ : Poly × Poly → Poly := fun _ => X^(n-v)
    let C₀ : Poly × Poly → Poly := fun r => dswG a h (r.1 * X^(n-v))
    have hr : ∀ r ∈ R, r.1 ∈ monics v ∧ r.2 ∈ monics 0 ∧
        Squarefree r.1 ∧ Squarefree r.2 ∧ OddGoldbach.rough y r.1 ∧ OddGoldbach.rough y r.2 ∧
        IsCoprime r.1 h ∧ IsCoprime r.2 h ∧ IsCoprime r.1 r.2 := by
      rintro ⟨P, J⟩ hr
      obtain ⟨hP, hJ⟩ := mem_product.mp hr
      change J ∈ ({1} : Finset Poly) at hJ
      obtain rfl := mem_singleton.mp hJ
      obtain ⟨hPm, hPr, hPs, hPc⟩ := mem_valid.mp hP
      have hone : (1 : Poly) ∈ validSet y 0 h := by rw [valid_null]; simp
      obtain ⟨hm, hx, hs, hc'⟩ := mem_valid.mp hone
      exact ⟨mem_monics.mpr hPm, mem_monics.mpr hm, hPs, hs, hPr, hx, hPc, hc',
        isCoprime_one_right⟩
    have hcoord : ∀ r ∈ R, A₀ r ∈ monics (n-v) ∧ C₀ r ∈ monics (n-0) ∧
        r.2 * C₀ r = C a * r.1 * A₀ r + h := by
      rintro ⟨P, J⟩ hr
      obtain ⟨hP, hJ⟩ := mem_product.mp hr
      change J ∈ ({1} : Finset Poly) at hJ
      obtain rfl := mem_singleton.mp hJ
      have hm := monicAt_mul (mem_valid.mp hP).1 (monicAt_x (n-v))
      rw [Nat.add_sub_of_le hvn] at hm
      refine ⟨mem_monics.mpr (monicAt_x (n-v)), G_mem_monics htop (mem_monics.mpr hm), ?_⟩
      simp only [C₀, A₀, dswG, one_mul, mul_assoc]
    have hraw := hN n hn a ha h hh htop 0 v (Nat.zero_le v) htwice hsquare
      hmargin R hr A₀ C₀ hcoord OddGoldbach.μ Degree.μ_le
    have hcard : ((validSet y v h).card : ℝ) ≤ (𝓺:ℝ)^v / (y:ℝ) :=
      Critical.Slice.marks_size h hy hvpos
    simp only [R, sum_product, sum_singleton, card_product, card_singleton, mul_one,
      Nat.sub_zero, A₀, C₀] at hraw
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (φ_bound c hc _)).trans ?_
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [inner_row_coordinates]
    refine hraw.trans ?_
    unfold rowCap
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ (2:ℝ)^5 * κ^5 * ((𝓺:ℝ)^v / (y:ℝ)) * (𝓺:ℝ)^(n-v) * OddGoldbach.avoid y h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)) hav.le
      _ = (2:ℝ)^5 * κ^5 * (𝓺:ℝ)^n * OddGoldbach.avoid y h / (y:ℝ) := by
        have hp : (𝓺:ℝ)^v * (𝓺:ℝ)^(n-v) = (𝓺:ℝ)^n := by
          rw [← pow_add, Nat.add_sub_of_le hvn]
        calc
          _ = (2:ℝ)^5 * κ^5 * ((𝓺:ℝ)^v * (𝓺:ℝ)^(n-v)) * OddGoldbach.avoid y h / (y:ℝ) := by ring
          _ = _ := by rw [hp]
  · rw [φ, ite_eq_right hw, zero_mul, abs_zero]
    exact hcap

end
end AxisProof
