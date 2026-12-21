import Conjectures.TriangleLogSaving.By22.Kernel

namespace Conjectures.TriangleLogSaving.By22

open MeasureTheory Set Filter Finset AM110Seed
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

def window (u : ℝ) : Finset ℕ :=
  (Finset.range (⌈2 * Real.exp u⌉₊ + 1)).filter fun p =>
    Nat.Prime p ∧ Real.exp u < 2 * (p : ℝ) ∧ (p : ℝ) < 2 * Real.exp u

def mangWave (u s : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ((Λ n * g (Real.log (n : ℝ) - u) / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
    Complex.exp ((s : ℂ) * Complex.I * ((Real.log (n : ℝ) - u : ℝ) : ℂ))

def primeWave (u s : ℝ) (p : ℕ) : ℂ :=
  ((Real.log (p : ℝ) * g (Real.log (p : ℝ) - u) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
    Complex.exp ((s : ℂ) * Complex.I * ((Real.log (p : ℝ) - u : ℝ) : ℂ))

def ppWave (u s : ℝ) (n : ℕ) : ℂ :=
  if Nat.Prime n then 0 else mangWave u s n

def ppSum (u s : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌈2 * Real.exp u⌉₊ + 1), ppWave u s n

lemma log_sub_abs_lt_b_iff {n : ℕ} (hn : n ≠ 0) (u : ℝ) :
    |Real.log (n : ℝ) - u| < b ↔ Real.exp u < 2 * (n : ℝ) ∧ (n : ℝ) < 2 * Real.exp u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [abs_lt]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : Real.exp (u - b) < Real.exp (Real.log (n : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (Real.log (n : ℝ)) < Real.exp (u + b) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_log hn_pos, sub_eq_add_neg, Real.exp_add, exp_neg_b] at h1
    rw [Real.exp_log hn_pos, Real.exp_add, exp_b] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    have h1 : Real.log ((1 / 2 : ℝ) * Real.exp u) < Real.log (n : ℝ) :=
      Real.log_lt_log (by positivity) (by linarith)
    have h2 : Real.log (n : ℝ) < Real.log (2 * Real.exp u) :=
      Real.log_lt_log hn_pos hhi
    rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp,
        show Real.log (1 / 2 : ℝ) = -b by unfold b; rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]; ring] at h1
    rw [Real.log_mul two_ne_zero (Real.exp_pos u).ne', Real.log_exp,
        show Real.log 2 = b from rfl] at h2
    exact ⟨by linarith, by linarith⟩

lemma mangWave_eq_zero_of_out {u s : ℝ} {n : ℕ}
    (hn : n ∉ Finset.range (⌈2 * Real.exp u⌉₊ + 1)) :
    mangWave u s n = 0 := by
  by_cases h0 : n = 0
  · simp [mangWave, h0]
  have hge : ⌈2 * Real.exp u⌉₊ + 1 ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
  have hgt : 2 * Real.exp u < (n : ℝ) := by
    have h1 : 2 * Real.exp u ≤ (⌈2 * Real.exp u⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * Real.exp u⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
    linarith
  have habs : b ≤ |Real.log (n : ℝ) - u| := by
    by_contra hlt
    push Not at hlt
    have := (log_sub_abs_lt_b_iff h0 u).mp hlt
    linarith
  simp [mangWave, h0, g_out habs]

lemma tsum_mangWave_eq (u s : ℝ) :
    (∑' n : ℕ, mangWave u s n) =
      (∑ p ∈ window u, primeWave u s p) + ppSum u s := by
  rw [tsum_eq_sum (s := Finset.range (⌈2 * Real.exp u⌉₊ + 1)) (fun n hn => mangWave_eq_zero_of_out hn)]
  let R := Finset.range (⌈2 * Real.exp u⌉₊ + 1)
  have hsplit : ∀ n ∈ R, mangWave u s n =
      (if Nat.Prime n then mangWave u s n else 0) + ppWave u s n := by
    intro n _
    unfold ppWave
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  have hsub : window u ⊆ R.filter Nat.Prime := by
    intro p hp
    obtain ⟨hR, hpP, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hR, hpP⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
    unfold mangWave primeWave
    rw [ite_eq_right hpP.ne_zero, ArithmeticFunction.vonMangoldt_apply_prime hpP]
  · intro p hp hnot
    obtain ⟨hR, hpP⟩ := Finset.mem_filter.mp hp
    have habs : b ≤ |Real.log (p : ℝ) - u| := by
      by_contra hlt
      push Not at hlt
      have hbd := (log_sub_abs_lt_b_iff hpP.ne_zero u).mp hlt
      exact hnot (Finset.mem_filter.mpr ⟨hR, hpP, hbd.1, hbd.2⟩)
    simp [mangWave, hpP.ne_zero, g_out habs]

/-! ### Prime-power fiber decomposition -/

def maxExp (u : ℝ) : ℕ := ⌊2 * u⌋₊ + 2

def maxBase (u : ℝ) : ℕ := ⌊2 * Real.exp (u / 2)⌋₊

def primesBase (u : ℝ) : Finset ℕ :=
  (Finset.Icc 2 (maxBase u)).filter Nat.Prime

lemma prime_pow_inj {p₁ m₁ p₂ m₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hm₁ : 1 ≤ m₁) (_hm₂ : 1 ≤ m₂) (heq : p₁ ^ m₁ = p₂ ^ m₂) :
    m₁ = m₂ ∧ p₁ = p₂ := by
  have hdvd : p₁ ∣ p₂ ^ m₂ := heq ▸ dvd_pow_self p₁ (by omega)
  have hp : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
  subst hp
  exact ⟨Nat.pow_right_injective hp₁.two_le heq, rfl⟩

lemma not_prime_pow_of_two_le {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    ¬ Nat.Prime (p ^ m) := by
  intro hpm
  have hdvd : p ∣ p ^ m := dvd_pow_self p (by omega)
  have heq : p = p ^ m := ((hpm.dvd_iff_eq hp.ne_one).mp hdvd).symm
  have hlt : p ^ 1 < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
  rw [pow_one] at hlt
  omega

lemma ppSum_eq_fiber_sum {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    ppSum u s =
      ∑ m ∈ Finset.Icc 2 (maxExp u), ∑ p ∈ primesBase u, mangWave u s (p ^ m) := by
  let S : Finset (ℕ × ℕ) := Finset.Icc 2 (maxExp u) ×ˢ primesBase u
  rw [← Finset.sum_product']
  change ppSum u s = ∑ q ∈ S, mangWave u s (q.2 ^ q.1)
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.2 ^ q.1) (S : Set (ℕ × ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨hm₁, hp₁⟩ := Finset.mem_product.mp hq₁
    obtain ⟨hm₂, hp₂⟩ := Finset.mem_product.mp hq₂
    have h1 := (Finset.mem_Icc.mp hm₁).1
    have h2 := (Finset.mem_Icc.mp hm₂).1
    have hP₁ := (Finset.mem_filter.mp hp₁).2
    have hP₂ := (Finset.mem_filter.mp hp₂).2
    obtain ⟨em, ep⟩ := prime_pow_inj hP₁ hP₂ (by omega) (by omega) heq
    exact Prod.ext em ep
  rw [← Finset.sum_image (f := fun n => mangWave u s n) (fun a ha b hb h => hinj ha hb h)]
  let Img := S.image (fun q : ℕ × ℕ => q.2 ^ q.1)
  have h_on_img : ∀ n ∈ Img, mangWave u s n = ppWave u s n := by
    intro n hn
    obtain ⟨⟨m, p⟩, hmp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hm, hp⟩ := Finset.mem_product.mp hmp
    have hnp : ¬ Nat.Prime (p ^ m) :=
      not_prime_pow_of_two_le (Finset.mem_filter.mp hp).2 (Finset.mem_Icc.mp hm).1
    unfold ppWave
    rw [ite_eq_right hnp]
  rw [Finset.sum_congr rfl h_on_img]
  let R := Finset.range (⌈2 * Real.exp u⌉₊ + 1)
  let U := R ∪ Img
  have hR_eq : ppSum u s = ∑ n ∈ U, ppWave u s n := by
    unfold ppSum
    refine Finset.sum_subset Finset.subset_union_left fun n hnU hnR => ?_
    unfold ppWave
    split_ifs with hP
    · rfl
    · exact mangWave_eq_zero_of_out hnR
  rw [hR_eq]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun n hnU hnImg => ?_
  by_cases hP : Nat.Prime n
  · simp [ppWave, hP]
  unfold ppWave
  rw [ite_eq_right hP]
  by_cases hn0 : n = 0
  · simp [mangWave, hn0]
  by_cases hL : Λ n = 0
  · simp [mangWave, hn0, hL]
  by_cases hg : g (Real.log (n : ℝ) - u) = 0
  · simp [mangWave, hn0, hg]
  exfalso
  apply hnImg
  have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hL
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, m, hp_prime, hm_pos, hpm_eq⟩ := hpp
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    rw [pow_one] at hpm_eq
    exact hP (hpm_eq ▸ hp_prime)
  have habs : |Real.log (n : ℝ) - u| < b := g_ne_zero_iff.mp hg
  have hn_lt : (n : ℝ) < 2 * Real.exp u := ((log_sub_abs_lt_b_iff hn0 u).mp habs).2
  have hm_le : m ≤ maxExp u := by
    have h2m : (2 : ℝ) ^ m ≤ (n : ℝ) := by
      rw [← hpm_eq]
      exact_mod_cast Nat.pow_le_pow_left hp_prime.two_le m
    have hlt2 : (2 : ℝ) ^ m < 2 * Real.exp u := h2m.trans_lt hn_lt
    have hlog := Real.log_lt_log (by positivity) hlt2
    rw [Real.log_pow, Real.log_mul two_ne_zero (Real.exp_pos u).ne', Real.log_exp,
        show Real.log 2 = b from rfl] at hlog
    have hb_half : (1 / 2 : ℝ) < b := b_gt_half
    have hm_lt : (m : ℝ) < 2 * u + 2 := by nlinarith
    have hm_fl : m - 2 ≤ ⌊2 * u⌋₊ := by
      by_cases hm2' : m ≤ 2
      · omega
      · refine Nat.le_floor ?_
        have : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        linarith
    unfold maxExp
    omega
  have hp_le : p ≤ maxBase u := by
    have hp2 : (p : ℝ) ^ 2 ≤ (n : ℝ) := by
      rw [← hpm_eq]
      exact_mod_cast Nat.pow_le_pow_right hp_prime.pos hm2
    have h4 : 2 * Real.exp u < (2 * Real.exp (u / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have heq : (2 : ℕ) * (u / 2) = u := by push_cast; ring
      rw [heq]
      linarith [Real.exp_pos u]
    have hsq_lt : (p : ℝ) ^ 2 < (2 * Real.exp (u / 2)) ^ 2 := hp2.trans_lt (hn_lt.trans h4)
    have hp_lt : (p : ℝ) < 2 * Real.exp (u / 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) p, Real.exp_pos (u / 2)]
    exact Nat.le_floor hp_lt.le
  refine Finset.mem_image.mpr ⟨(m, p), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm2, hm_le⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le⟩, hp_prime⟩⟩, hpm_eq⟩

/-! ### Coefficient and oscillatory Dirichlet kernel bounds on a single fiber -/

def fiberCoeff (u : ℝ) (m p : ℕ) : ℝ :=
  if p ∈ primesBase u then
    Λ (p ^ m) * g (Real.log (((p ^ m : ℕ) : ℝ)) - u) / Real.sqrt (((p ^ m : ℕ) : ℝ))
  else 0

lemma fiberCoeff_nonneg (u : ℝ) (m p : ℕ) : 0 ≤ fiberCoeff u m p := by
  unfold fiberCoeff
  split_ifs
  · exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (g_nonneg _))
      (Real.sqrt_nonneg _)
  · exact le_rfl

lemma fiberCoeff_le {u : ℝ} (hu : 1 ≤ u) (m p : ℕ) :
    fiberCoeff u m p ≤ 3 * u * Real.exp (-u / 2) := by
  by_cases h0 : fiberCoeff u m p = 0
  · rw [h0]; positivity
  have hp : p ∈ primesBase u := by
    by_contra hnp
    apply h0
    unfold fiberCoeff
    exact ite_eq_right hnp
  unfold fiberCoeff at h0 ⊢
  rw [ite_eq_left hp] at h0 ⊢
  have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hpm_ne : p ^ m ≠ 0 := pow_ne_zero m hpP.ne_zero
  have hg_ne : g (Real.log (((p ^ m : ℕ) : ℝ)) - u) ≠ 0 := by
    intro hg0; apply h0; rw [hg0, mul_zero, zero_div]
  have habs : |Real.log (((p ^ m : ℕ) : ℝ)) - u| < b := g_ne_zero_iff.mp hg_ne
  obtain ⟨hlo, hhi⟩ := (log_sub_abs_lt_b_iff hpm_ne u).mp habs
  have hlog_le : Real.log (((p ^ m : ℕ) : ℝ)) ≤ 2 * u := by
    have h1 : Real.log (((p ^ m : ℕ) : ℝ)) < u + b := by linarith [(abs_lt.mp habs).2]
    linarith [b_lt_one]
  have hL_le : Λ (p ^ m) ≤ 2 * u :=
    ArithmeticFunction.vonMangoldt_le_log.trans hlog_le
  have hsqrt_ge : (1 / 2 : ℝ) * Real.exp (u / 2) ≤ Real.sqrt (((p ^ m : ℕ) : ℝ)) := by
    have hsq : ((1 / 2 : ℝ) * Real.exp (u / 2)) ^ 2 ≤ ((p ^ m : ℕ) : ℝ) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by push_cast; ring]
      linarith [Real.exp_pos u]
    have hnn : 0 ≤ (1 / 2 : ℝ) * Real.exp (u / 2) := by positivity
    calc
      (1 / 2 : ℝ) * Real.exp (u / 2)
        = Real.sqrt (((1 / 2 : ℝ) * Real.exp (u / 2)) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (((p ^ m : ℕ) : ℝ)) := Real.sqrt_le_sqrt hsq
  calc
    Λ (p ^ m) * g (Real.log (((p ^ m : ℕ) : ℝ)) - u) / Real.sqrt (((p ^ m : ℕ) : ℝ))
      ≤ (2 * u * (3 / 4 : ℝ)) / ((1 / 2 : ℝ) * Real.exp (u / 2)) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul hL_le (g_le _) (g_nonneg _) (by positivity))
          (by positivity) hsqrt_ge
    _ = 3 * u * Real.exp (-u / 2) := by
        rw [show -u / 2 = -(u / 2) by ring, Real.exp_neg]
        field_simp [(Real.exp_pos (u / 2)).ne']
        ring

lemma fiberCoeff_support {u : ℝ} {m p : ℕ} (hne : fiberCoeff u m p ≠ 0) :
    |(m : ℝ) * Real.log (p : ℝ) - u| < b := by
  have hp : p ∈ primesBase u := by
    by_contra hnp
    apply hne
    unfold fiberCoeff
    exact ite_eq_right hnp
  unfold fiberCoeff at hne
  rw [ite_eq_left hp] at hne
  have hg_ne : g (Real.log (((p ^ m : ℕ) : ℝ)) - u) ≠ 0 := by
    intro hg0; apply hne; rw [hg0, mul_zero, zero_div]
  have habs := g_ne_zero_iff.mp hg_ne
  rwa [Nat.cast_pow, Real.log_pow] at habs

lemma maxExp_le {u : ℝ} (hu : 1 ≤ u) : (maxExp u : ℝ) ≤ 4 * u := by
  unfold maxExp
  push_cast
  have hfl : (⌊2 * u⌋₊ : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  linarith

lemma maxBase_le (u : ℝ) : (maxBase u : ℝ) ≤ 2 * Real.exp (u / 2) := by
  unfold maxBase
  exact Nat.floor_le (by positivity)

lemma maxBase_pos {u : ℝ} (hu : 0 ≤ u) : 1 ≤ maxBase u := by
  unfold maxBase
  have h1 : (1 : ℝ) ≤ 2 * Real.exp (u / 2) := by
    have : (1 : ℝ) ≤ Real.exp (u / 2) := Real.one_le_exp_iff.mpr (by positivity)
    linarith
  exact Nat.le_floor h1

lemma ppSum_zero_norm_le {u : ℝ} (hu : 1 ≤ u) :
    ‖ppSum u 0‖ ≤ 24 * u ^ 2 := by
  rw [ppSum_eq_fiber_sum (by linarith)]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ Finset.Icc 2 (maxExp u),
      ‖∑ p ∈ primesBase u, mangWave u 0 (p ^ m)‖ ≤ 6 * u := by
    intro m _
    refine (norm_sum_le _ _).trans ?_
    have hp_sub : primesBase u ⊆ Finset.Icc 1 (maxBase u) := by
      intro p hp
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, h2.2⟩
    calc
      ∑ p ∈ primesBase u, ‖mangWave u 0 (p ^ m)‖
        ≤ ∑ p ∈ primesBase u, (3 * u * Real.exp (-u / 2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP := (Finset.mem_filter.mp hp).2
          have hpm0 : p ^ m ≠ 0 := pow_ne_zero m hpP.ne_zero
          have hc_eq : ‖mangWave u 0 (p ^ m)‖ = fiberCoeff u m p := by
            unfold mangWave fiberCoeff
            rw [ite_eq_right hpm0, ite_eq_left hp]
            simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
            exact abs_of_nonneg (div_nonneg
              (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (g_nonneg _))
              (Real.sqrt_nonneg _))
          rw [hc_eq]
          exact fiberCoeff_le hu m p
      _ = ((primesBase u).card : ℝ) * (3 * u * Real.exp (-u / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (maxBase u : ℝ) * (3 * u * Real.exp (-u / 2)) := by
          have hc : (primesBase u).card ≤ maxBase u := by
            have := Finset.card_le_card hp_sub
            simpa using this
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ ≤ (2 * Real.exp (u / 2)) * (3 * u * Real.exp (-u / 2)) :=
          mul_le_mul_of_nonneg_right (maxBase_le u) (by positivity)
      _ = 6 * u := by
          have he : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
            rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
          calc
            (2 * Real.exp (u / 2)) * (3 * u * Real.exp (-u / 2))
              = 6 * u * (Real.exp (u / 2) * Real.exp (-u / 2)) := by ring
            _ = 6 * u := by rw [he, mul_one]
  calc
    ∑ m ∈ Finset.Icc 2 (maxExp u), ‖∑ p ∈ primesBase u, mangWave u 0 (p ^ m)‖
      ≤ ∑ _m ∈ Finset.Icc 2 (maxExp u), (6 * u) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 (maxExp u)).card : ℝ) * (6 * u) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (maxExp u : ℝ) * (6 * u) := by
        have hcard : (Finset.Icc 2 (maxExp u)).card ≤ maxExp u := by simp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ (4 * u) * (6 * u) :=
        mul_le_mul_of_nonneg_right (maxExp_le hu) (by positivity)
    _ = 24 * u ^ 2 := by ring

/-! ### Oscillatory L2 bound over `k ∈ Icc 1 N` -/

lemma sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (a : α → ℝ) :
    (∑ x ∈ S, a x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (a x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (a x - a y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have h1 : (∑ x ∈ S, ∑ y ∈ S, (a x) ^ 2) = (S.card : ℝ) * ∑ x ∈ S, (a x) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : (∑ x ∈ S, ∑ y ∈ S, (a y) ^ 2) = (S.card : ℝ) * ∑ x ∈ S, (a x) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h3 : (∑ x ∈ S, ∑ y ∈ S, 2 * a x * a y) = 2 * (∑ x ∈ S, a x) ^ 2 := by
    rw [sq, Finset.sum_mul]
    calc
      ∑ x ∈ S, ∑ y ∈ S, 2 * a x * a y
        = ∑ x ∈ S, (2 * a x) * (∑ y ∈ S, a y) :=
            Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ x ∈ S, a x * ∑ y ∈ S, a y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
  have hexp : (∑ x ∈ S, ∑ y ∈ S, (a x - a y) ^ 2) =
      (∑ x ∈ S, ∑ y ∈ S, (a x) ^ 2) - (∑ x ∈ S, ∑ y ∈ S, 2 * a x * a y) +
      (∑ x ∈ S, ∑ y ∈ S, (a y) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

lemma normSq_sum_le_card_mul {α : Type*} (S : Finset α) (f : α → ℂ) :
    Complex.normSq (∑ x ∈ S, f x) ≤ (S.card : ℝ) * ∑ x ∈ S, Complex.normSq (f x) := by
  simp_rw [Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ x ∈ S, f x‖ ^ 2 ≤ (∑ x ∈ S, ‖f x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2
  exact h1.trans (sq_sum_le_card_mul_sum_sq S (fun x => ‖f x‖))

lemma dirichlet_cos_telescope (δ : ℝ) (N : ℕ) :
    2 * Real.sin (δ / 2) * (∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * δ)) =
      Real.sin (((N : ℝ) + 1 / 2) * δ) - Real.sin ((1 / 2) * δ) := by
  have hrew : (∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * δ)) =
      ∑ j ∈ Finset.range N, Real.cos ((((j + 1 : ℕ) : ℝ)) * δ) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := (Finset.mem_Icc.mp hk₁).1
      have h2 := (Finset.mem_Icc.mp hk₂).1
      omega
    · intro j hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
    · intro k hk
      have h1 := (Finset.mem_Icc.mp hk).1
      rw [Nat.sub_add_cancel h1]
  rw [hrew]
  clear hrew
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep : 2 * Real.sin (δ / 2) * Real.cos ((((N + 1 : ℕ) : ℝ)) * δ) =
        Real.sin (((((N + 1 : ℕ) : ℝ)) + 1 / 2) * δ) - Real.sin (((N : ℝ) + 1 / 2) * δ) := by
      have ha : ((((N + 1 : ℕ) : ℝ)) + 1 / 2) * δ = ((((N + 1 : ℕ) : ℝ)) * δ) + δ / 2 := by
        push_cast; ring
      have hb : ((N : ℝ) + 1 / 2) * δ = ((((N + 1 : ℕ) : ℝ)) * δ) - δ / 2 := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

lemma abs_sum_cos_le_four_div {δ : ℝ} (h0 : δ ≠ 0) (hlt : |δ| < 2) (N : ℕ) :
    |∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * δ)| ≤ 4 / |δ| := by
  have hd_pos : 0 < |δ| := abs_pos.mpr h0
  have hhalf : |δ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [Real.pi_gt_three]
  have hsin_ge : |δ| / 4 ≤ |Real.sin (δ / 2)| := by
    have hj := Real.mul_abs_le_abs_sin hhalf
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at hj
    have hpi : (1 / 4 : ℝ) ≤ (2 / Real.pi) * (1 / 2 : ℝ) := by
      have hp_pos : 0 < Real.pi := Real.pi_pos
      rw [show (2 / Real.pi) * (1 / 2 : ℝ) = 1 / Real.pi by ring]
      exact one_div_le_one_div_of_le hp_pos Real.pi_lt_four.le
    calc
      |δ| / 4 = (1 / 4 : ℝ) * |δ| := by ring
      _ ≤ ((2 / Real.pi) * (1 / 2 : ℝ)) * |δ| := mul_le_mul_of_nonneg_right hpi hd_pos.le
      _ = 2 / Real.pi * (|δ| / 2) := by ring
      _ ≤ |Real.sin (δ / 2)| := hj
  have hsin_pos : 0 < |Real.sin (δ / 2)| := lt_of_lt_of_le (by positivity) hsin_ge
  have htel := congrArg abs (dirichlet_cos_telescope δ N)
  rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at htel
  have hrhs : |Real.sin (((N : ℝ) + 1 / 2) * δ) - Real.sin ((1 / 2) * δ)| ≤ 2 := by
    have h1 := abs_sub (Real.sin (((N : ℝ) + 1 / 2) * δ)) (Real.sin ((1 / 2) * δ))
    linarith [Real.abs_sin_le_one (((N : ℝ) + 1 / 2) * δ), Real.abs_sin_le_one ((1 / 2) * δ)]
  have hprod : 2 * (|δ| / 4) * |∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * δ)| ≤ 2 := by
    calc
      2 * (|δ| / 4) * |∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * δ)|
        ≤ 2 * |Real.sin (δ / 2)| * |∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * δ)| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_ge zero_le_two) (abs_nonneg _)
      _ ≤ 2 := htel.trans_le hrhs
  rw [le_div_iff₀ hd_pos]
  linarith

lemma log_sep_bounded {p₁ p₂ P : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hP₁ : p₁ ≤ P) (hP₂ : p₂ ≤ P) :
    |(p₁ : ℝ) - (p₂ : ℝ)| / (P : ℝ) ≤ |Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ)| := by
  have haux : ∀ {a c : ℕ}, 1 ≤ a → a ≤ c → c ≤ P →
      ((c : ℝ) - (a : ℝ)) / (P : ℝ) ≤ Real.log (c : ℝ) - Real.log (a : ℝ) := by
    intro a c ha hac hcP
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hc_pos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le ha_pos (by exact_mod_cast hac)
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le hc_pos (by exact_mod_cast hcP)
    have hl := Real.log_le_sub_one_of_pos (div_pos ha_pos hc_pos)
    rw [Real.log_div ha_pos.ne' hc_pos.ne'] at hl
    have halg : (a : ℝ) / (c : ℝ) - 1 = -(((c : ℝ) - (a : ℝ)) / (c : ℝ)) := by
      field_simp [hc_pos.ne']; ring
    rw [halg] at hl
    have h1 : ((c : ℝ) - (a : ℝ)) / (c : ℝ) ≤ Real.log (c : ℝ) - Real.log (a : ℝ) := by linarith
    have h2 : ((c : ℝ) - (a : ℝ)) / (P : ℝ) ≤ ((c : ℝ) - (a : ℝ)) / (c : ℝ) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hac)) hc_pos (by exact_mod_cast hcP)
    exact h2.trans h1
  rcases le_total p₁ p₂ with hle | hle
  · have hle_r : (p₁ : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle_r),
        abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by exact_mod_cast hp₁) hle_r))]
    simpa only [neg_sub] using haux hp₁ hle hP₂
  · have hle_r : (p₂ : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle_r),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hp₂) hle_r))]
    exact haux hp₂ hle hP₁

lemma harmonic_sum_le {P : ℕ} (hP : 1 ≤ P) :
    ∑ d ∈ Finset.Icc 1 P, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (P : ℝ) := by
  obtain ⟨K, rfl⟩ : ∃ K, P = K + 1 := ⟨P - 1, by omega⟩
  clear hP
  have hsplit : ∑ d ∈ Finset.Icc 1 (K + 1), (1 : ℝ) / (d : ℝ) =
      1 + ∑ j ∈ Finset.range K, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      have hIcc : Finset.Icc 1 (K + 2) = insert (K + 2) (Finset.Icc 1 (K + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
      push_cast; ring
  rw [hsplit]
  have htel : ∑ j ∈ Finset.range K, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ≤
      Real.log (((K + 1 : ℕ) : ℝ)) := by
    let f : ℕ → ℝ := fun j => Real.log (((j + 1 : ℕ) : ℝ))
    calc
      ∑ j ∈ Finset.range K, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1)
        ≤ ∑ j ∈ Finset.range K, (f (j + 1) - f j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hs := AM110Seed.log_step (j + 1) (Nat.succ_pos j)
          dsimp only [f]
          convert hs using 2
          push_cast; ring
      _ = f K - f 0 := Finset.sum_range_sub f K
      _ = Real.log (((K + 1 : ℕ) : ℝ)) := by
          dsimp only [f]
          simp
  linarith

lemma offdiag_inv_dist_sum_le {P p₁ : ℕ} (hP : 1 ≤ P) (hp₁ : p₁ ∈ Finset.Icc 1 P) :
    ∑ p₂ ∈ Finset.Icc 1 P,
      (if p₁ = p₂ then (0 : ℝ) else (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) ≤
      2 * (1 + Real.log (P : ℝ)) := by
  obtain ⟨hp₁_lo, hp₁_hi⟩ := Finset.mem_Icc.mp hp₁
  let S := Finset.Icc 1 P
  let Slt := S.filter (fun p₂ => p₂ < p₁)
  let Sgt := S.filter (fun p₂ => p₁ < p₂)
  have hpart : ∑ p₂ ∈ S, (if p₁ = p₂ then (0 : ℝ) else (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) =
      (∑ p₂ ∈ Slt, (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) +
      (∑ p₂ ∈ Sgt, (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) := by
    have hdisj : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hite : ∀ p₂ ∈ S,
        (if p₁ = p₂ then (0 : ℝ) else (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) =
        (if p₁ ≠ p₂ then (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)| else 0) := by
      intro p₂ _; split_ifs <;> first | rfl | contradiction
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, ← Finset.sum_union hdisj]
    congr 1
    ext x
    simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hpart]
  have hlt_le : ∑ p₂ ∈ Slt, (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)| ≤ ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
    have hinj : Set.InjOn (fun p₂ : ℕ => p₁ - p₂) (Slt : Set ℕ) := by
      intro a ha b hb h
      dsimp only at h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega
    have hsub : Slt.image (fun p₂ : ℕ => p₁ - p₂) ⊆ S := by
      intro d hd
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hp₂S, hp₂_lt⟩ := Finset.mem_filter.mp hp₂
      have := (Finset.mem_Icc.mp hp₂S).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc
      ∑ p₂ ∈ Slt, (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|
        = ∑ p₂ ∈ Slt, (1 : ℝ) / (((p₁ - p₂ : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
          have hp₂_lt : p₂ < p₁ := (Finset.mem_filter.mp hp₂).2
          rw [Nat.cast_sub hp₂_lt.le, abs_of_pos (sub_pos.mpr (by exact_mod_cast hp₂_lt))]
      _ = ∑ d ∈ Slt.image (fun p₂ : ℕ => p₁ - p₂), (1 : ℝ) / (d : ℝ) :=
          (Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ d ∈ S, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hgt_le : ∑ p₂ ∈ Sgt, (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)| ≤ ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
    have hinj : Set.InjOn (fun p₂ : ℕ => p₂ - p₁) (Sgt : Set ℕ) := by
      intro a ha b hb h
      dsimp only at h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega
    have hsub : Sgt.image (fun p₂ : ℕ => p₂ - p₁) ⊆ S := by
      intro d hd
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hp₂S, hp₂_gt⟩ := Finset.mem_filter.mp hp₂
      have := (Finset.mem_Icc.mp hp₂S).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc
      ∑ p₂ ∈ Sgt, (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|
        = ∑ p₂ ∈ Sgt, (1 : ℝ) / (((p₂ - p₁ : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
          have hp₂_gt : p₁ < p₂ := (Finset.mem_filter.mp hp₂).2
          rw [Nat.cast_sub hp₂_gt.le, abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast hp₂_gt))]
      _ = ∑ d ∈ Sgt.image (fun p₂ : ℕ => p₂ - p₁), (1 : ℝ) / (d : ℝ) :=
          (Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ d ∈ S, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith [harmonic_sum_le hP]

lemma normSq_real_phase_sum {α : Type*} (S : Finset α) (c θ : α → ℝ) :
    Complex.normSq (∑ x ∈ S, (c x : ℂ) * Complex.exp (((θ x : ℝ) : ℂ) * Complex.I)) =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * Real.cos (θ x - θ y) := by
  have hterm : ∀ x : α, (c x : ℂ) * Complex.exp (((θ x : ℝ) : ℂ) * Complex.I) =
      ((c x * Real.cos (θ x) : ℝ) : ℂ) + ((c x * Real.sin (θ x) : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [Complex.exp_ofReal_mul_I]
    push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hre : (∑ x ∈ S, ((c x * Real.cos (θ x) : ℝ) : ℂ)) =
      (((∑ x ∈ S, c x * Real.cos (θ x)) : ℝ) : ℂ) := by push_cast; rfl
  have him : (∑ x ∈ S, ((c x * Real.sin (θ x) : ℝ) : ℂ)) =
      (((∑ x ∈ S, c x * Real.sin (θ x)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hre, him, Complex.normSq_add_mul_I]
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Real.cos_sub]
  ring

lemma fiber_l2_sum_le {u : ℝ} (hu : 1 ≤ u) {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N,
      Complex.normSq (∑ p ∈ primesBase u, mangWave u (-(k : ℝ)) (p ^ m)) ≤
      18 * (N : ℝ) * u ^ 2 * Real.exp (-u / 2) + 432 * u ^ 3 := by
  let P := maxBase u
  have hP1 : 1 ≤ P := by
    unfold P maxBase
    have : (1 : ℝ) ≤ 2 * Real.exp (u / 2) := by
      linarith [Real.one_le_exp_iff.mpr (show (0 : ℝ) ≤ u / 2 by positivity)]
    exact Nat.le_floor this
  let S := Finset.Icc 1 P
  let c : ℕ → ℝ := fiberCoeff u m
  let x : ℕ → ℝ := fun p => (m : ℝ) * Real.log (p : ℝ)
  have hsum_eq : ∀ k : ℕ,
      (∑ p ∈ primesBase u, mangWave u (-(k : ℝ)) (p ^ m)) =
      ∑ p ∈ S, (c p : ℂ) * Complex.exp (((-(k : ℝ) * (x p - u) : ℝ) : ℂ) * Complex.I) := by
    intro k
    have hsub : primesBase u ⊆ S := by
      intro p hp
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, h2.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.mp hp).2
      have hpm0 : p ^ m ≠ 0 := pow_ne_zero m hpP.ne_zero
      dsimp only [c, x]
      unfold mangWave fiberCoeff
      rw [ite_eq_right hpm0, ite_eq_left hp, Nat.cast_pow, Real.log_pow]
      congr 2
      push_cast; ring
    · intro p _ hnot
      dsimp only [c, fiberCoeff]
      rw [ite_eq_right hnot, Complex.ofReal_zero, zero_mul]
  simp_rw [hsum_eq, normSq_real_phase_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ p₁ ∈ S, ∑ k ∈ Finset.Icc 1 N, ∑ p₂ ∈ S,
      c p₁ * c p₂ * Real.cos (-(k : ℝ) * (x p₁ - u) - -(k : ℝ) * (x p₂ - u))) =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S, c p₁ * c p₂ *
        (∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * (x p₁ - x p₂))) := by
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : -(k : ℝ) * (x p₁ - u) - -(k : ℝ) * (x p₂ - u) = -((k : ℝ) * (x p₁ - x p₂)) := by ring
    rw [harg, Real.cos_neg]
  rw [hswap]
  let Bc : ℝ := 3 * u * Real.exp (-u / 2)
  have hBc_nn : 0 ≤ Bc := by unfold Bc; positivity
  have hpair : ∀ p₁ ∈ S, ∀ p₂ ∈ S,
      c p₁ * c p₂ * (∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * (x p₁ - x p₂))) ≤
      Bc ^ 2 * (if p₁ = p₂ then (N : ℝ) else 2 * (P : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) := by
    intro p₁ hp₁ p₂ hp₂
    by_cases heq : p₁ = p₂
    · subst heq
      rw [ite_eq_left rfl, sub_self]
      simp only [mul_zero, Real.cos_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by simp
      rw [hcard]
      have hc : c p₁ ≤ Bc := fiberCoeff_le hu m p₁
      have hcn : 0 ≤ c p₁ := fiberCoeff_nonneg u m p₁
      exact mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_mul hc hc hcn hBc_nn) (Nat.cast_nonneg N)
    · rw [ite_eq_right heq]
      by_cases hc0 : c p₁ = 0 ∨ c p₂ = 0
      · rcases hc0 with h1 | h2
        · rw [h1, zero_mul, zero_mul]; positivity
        · rw [h2, mul_zero, zero_mul]; positivity
      push Not at hc0
      obtain ⟨hc1_ne, hc2_ne⟩ := hc0
      have hb1 : |x p₁ - u| < b := fiberCoeff_support hc1_ne
      have hb2 : |x p₂ - u| < b := fiberCoeff_support hc2_ne
      have hδ_lt : |x p₁ - x p₂| < 2 := by
        have h1 : x p₁ - x p₂ = (x p₁ - u) - (x p₂ - u) := by ring
        rw [h1]
        have h2 := abs_sub (x p₁ - u) (x p₂ - u)
        linarith [b_lt_one]
      obtain ⟨hp₁_lo, hp₁_hi⟩ := Finset.mem_Icc.mp hp₁
      obtain ⟨hp₂_lo, hp₂_hi⟩ := Finset.mem_Icc.mp hp₂
      have hp_ne_r : (p₁ : ℝ) - (p₂ : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast heq)
      have hδ_ge : 2 * (|(p₁ : ℝ) - (p₂ : ℝ)| / (P : ℝ)) ≤ |x p₁ - x p₂| := by
        have hsep := log_sep_bounded hp₁_lo hp₂_lo hp₁_hi hp₂_hi
        have hx_sub : |x p₁ - x p₂| = (m : ℝ) * |Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ)| := by
          dsimp only [x]
          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        rw [hx_sub]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc
          2 * (|(p₁ : ℝ) - (p₂ : ℝ)| / (P : ℝ))
            ≤ (m : ℝ) * (|(p₁ : ℝ) - (p₂ : ℝ)| / (P : ℝ)) :=
              mul_le_mul_of_nonneg_right hm2 (by positivity)
          _ ≤ (m : ℝ) * |Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ)| :=
              mul_le_mul_of_nonneg_left hsep (Nat.cast_nonneg m)
      have hδ_pos : 0 < |x p₁ - x p₂| :=
        lt_of_lt_of_le (by have := abs_pos.mpr hp_ne_r; positivity) hδ_ge
      have hδ_ne : x p₁ - x p₂ ≠ 0 := abs_pos.mp hδ_pos
      have hcos_bd : ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * (x p₁ - x p₂)) ≤
          2 * (P : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)| := by
        refine (le_abs_self _).trans ((abs_sum_cos_le_four_div hδ_ne hδ_lt N).trans ?_)
        have h4 : (4 : ℝ) / |x p₁ - x p₂| ≤ 4 / (2 * (|(p₁ : ℝ) - (p₂ : ℝ)| / (P : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num)
            (by have := abs_pos.mpr hp_ne_r; positivity) hδ_ge
        refine h4.trans_eq ?_
        have hne_abs : |(p₁ : ℝ) - (p₂ : ℝ)| ≠ 0 := (abs_pos.mpr hp_ne_r).ne'
        have hP_ne : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP1).ne'
        field_simp [hne_abs, hP_ne]
        ring
      have hcc_nn : 0 ≤ c p₁ * c p₂ :=
        mul_nonneg (fiberCoeff_nonneg u m p₁) (fiberCoeff_nonneg u m p₂)
      have hcc_le : c p₁ * c p₂ ≤ Bc ^ 2 := by
        rw [sq]
        exact mul_le_mul (fiberCoeff_le hu m p₁) (fiberCoeff_le hu m p₂)
          (fiberCoeff_nonneg u m p₂) hBc_nn
      calc
        c p₁ * c p₂ * (∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * (x p₁ - x p₂)))
          ≤ c p₁ * c p₂ * (2 * (P : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) :=
            mul_le_mul_of_nonneg_left hcos_bd hcc_nn
        _ ≤ Bc ^ 2 * (2 * (P : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) :=
            mul_le_mul_of_nonneg_right hcc_le (by positivity)
  have hlogP : 1 + Real.log (P : ℝ) ≤ 3 * u := by
    have hPle : (P : ℝ) ≤ Real.exp (2 * u) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      calc
        (P : ℝ) ≤ 2 * Real.exp (u / 2) := maxBase_le u
        _ ≤ Real.exp 1 * Real.exp (u / 2) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = Real.exp (1 + u / 2) := (Real.exp_add 1 (u / 2)).symm
        _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
    have hl := Real.log_le_log (Nat.cast_pos.mpr hP1) hPle
    rw [Real.log_exp] at hl
    linarith
  have hrow : ∀ p₁ ∈ S,
      ∑ p₂ ∈ S, Bc ^ 2 * (if p₁ = p₂ then (N : ℝ) else 2 * (P : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) ≤
      Bc ^ 2 * ((N : ℝ) + 12 * (P : ℝ) * u) := by
    intro p₁ hp₁
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Bc)
    have hsplit_row : (∑ p₂ ∈ S, (if p₁ = p₂ then (N : ℝ) else 2 * (P : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|)) =
        (N : ℝ) + (2 * (P : ℝ)) * ∑ p₂ ∈ S, (if p₁ = p₂ then (0 : ℝ) else (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) := by
      have h1 : ∀ p₂ ∈ S, (if p₁ = p₂ then (N : ℝ) else 2 * (P : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) =
          (if p₁ = p₂ then (N : ℝ) else 0) +
          (2 * (P : ℝ)) * (if p₁ = p₂ then (0 : ℝ) else (1 : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) := by
        intro p₂ _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [hp₁]
    rw [hsplit_row]
    have hoff := offdiag_inv_dist_sum_le hP1 hp₁
    nlinarith [Nat.cast_nonneg (α := ℝ) P]
  calc
    ∑ p₁ ∈ S, ∑ p₂ ∈ S, c p₁ * c p₂ *
        (∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * (x p₁ - x p₂)))
      ≤ ∑ p₁ ∈ S, ∑ p₂ ∈ S,
          Bc ^ 2 * (if p₁ = p₂ then (N : ℝ) else 2 * (P : ℝ) / |(p₁ : ℝ) - (p₂ : ℝ)|) :=
        Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hpair p₁ hp₁ p₂ hp₂
    _ ≤ ∑ _p₁ ∈ S, Bc ^ 2 * ((N : ℝ) + 12 * (P : ℝ) * u) := Finset.sum_le_sum hrow
    _ = (P : ℝ) * (Bc ^ 2 * ((N : ℝ) + 12 * (P : ℝ) * u)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hScard : (S.card : ℝ) = (P : ℝ) := by simp [S]
        rw [hScard]
    _ = (P : ℝ) * Bc ^ 2 * (N : ℝ) + 12 * u * ((P : ℝ) * Bc) ^ 2 := by ring
    _ ≤ (2 * Real.exp (u / 2)) * Bc ^ 2 * (N : ℝ) +
          12 * u * ((2 * Real.exp (u / 2)) * Bc) ^ 2 := by
        have hPL : (P : ℝ) ≤ 2 * Real.exp (u / 2) := maxBase_le u
        have h1 : (P : ℝ) * Bc ^ 2 * (N : ℝ) ≤ (2 * Real.exp (u / 2)) * Bc ^ 2 * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPL (sq_nonneg Bc)) (Nat.cast_nonneg N)
        have h2 : ((P : ℝ) * Bc) ^ 2 ≤ ((2 * Real.exp (u / 2)) * Bc) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hPL hBc_nn) 2
        linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 12 * u by positivity)]
    _ = 18 * (N : ℝ) * u ^ 2 * Real.exp (-u / 2) + 432 * u ^ 3 := by
        dsimp only [Bc]
        have he1 : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
          rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
        have he2 : Real.exp (u / 2) * (Real.exp (-u / 2)) ^ 2 = Real.exp (-u / 2) := by
          rw [sq, ← mul_assoc, he1, one_mul]
        calc
          2 * Real.exp (u / 2) * (3 * u * Real.exp (-u / 2)) ^ 2 * (N : ℝ) +
              12 * u * (2 * Real.exp (u / 2) * (3 * u * Real.exp (-u / 2))) ^ 2
            = 18 * (N : ℝ) * u ^ 2 * (Real.exp (u / 2) * (Real.exp (-u / 2)) ^ 2) +
              12 * u * (6 * u * (Real.exp (u / 2) * Real.exp (-u / 2))) ^ 2 := by ring
          _ = 18 * (N : ℝ) * u ^ 2 * Real.exp (-u / 2) + 432 * u ^ 3 := by
              rw [he1, he2]; ring

lemma ppSum_l2_le {u : ℝ} (hu : 1 ≤ u) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Complex.normSq (ppSum u (-(k : ℝ))) ≤
      288 * (N : ℝ) * u ^ 4 * Real.exp (-u / 2) + 6912 * u ^ 5 := by
  let Mset := Finset.Icc 2 (maxExp u)
  have hcardM : (Mset.card : ℝ) ≤ 4 * u := by
    have hc : Mset.card ≤ maxExp u := by simp [Mset]
    exact (by exact_mod_cast hc : (Mset.card : ℝ) ≤ (maxExp u : ℝ)).trans (maxExp_le hu)
  have hpt : ∀ k ∈ Finset.Icc 1 N,
      Complex.normSq (ppSum u (-(k : ℝ))) ≤
        (Mset.card : ℝ) * ∑ m ∈ Mset,
          Complex.normSq (∑ p ∈ primesBase u, mangWave u (-(k : ℝ)) (p ^ m)) := by
    intro k _
    rw [ppSum_eq_fiber_sum (by linarith)]
    exact normSq_sum_le_card_mul Mset _
  calc
    ∑ k ∈ Finset.Icc 1 N, Complex.normSq (ppSum u (-(k : ℝ)))
      ≤ ∑ k ∈ Finset.Icc 1 N, (Mset.card : ℝ) * ∑ m ∈ Mset,
          Complex.normSq (∑ p ∈ primesBase u, mangWave u (-(k : ℝ)) (p ^ m)) :=
        Finset.sum_le_sum hpt
    _ = (Mset.card : ℝ) * ∑ m ∈ Mset, ∑ k ∈ Finset.Icc 1 N,
          Complex.normSq (∑ p ∈ primesBase u, mangWave u (-(k : ℝ)) (p ^ m)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Mset.card : ℝ) * ∑ _m ∈ Mset,
          (18 * (N : ℝ) * u ^ 2 * Real.exp (-u / 2) + 432 * u ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun m hm => fiber_l2_sum_le hu (Finset.mem_Icc.mp hm).1 N
    _ = (Mset.card : ℝ) ^ 2 * (18 * (N : ℝ) * u ^ 2 * Real.exp (-u / 2) + 432 * u ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (4 * u) ^ 2 * (18 * (N : ℝ) * u ^ 2 * Real.exp (-u / 2) + 432 * u ^ 3) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardM 2) (by positivity)
    _ = 288 * (N : ℝ) * u ^ 4 * Real.exp (-u / 2) + 6912 * u ^ 5 := by ring

end

end Conjectures.TriangleLogSaving.By22
