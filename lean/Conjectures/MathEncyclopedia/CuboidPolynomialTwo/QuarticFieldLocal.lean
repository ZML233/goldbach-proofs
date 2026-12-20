import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.QuarticFieldSelmer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Real and 43-adic Local Obstructions on Mumford Divisors

Proves structural Mumford decompositions, embR1_mumford_pos, quadratic_newton_approx,
and v_pi43_even_mumford.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial NumberField


/-! ## Section 5: Local Obstructions on Every Mumford Divisor of `FCurve` -/

/-! ### Structural Decomposition of `Mumford FCurve` -/

noncomputable def mumfordQF (s1 s2 : ℚ) : Polynomial ℚ :=
  Polynomial.X ^ 3
    + Polynomial.C (s1 + 16) * Polynomial.X ^ 2
    + Polynomial.C (s1 ^ 2 + 16 * s1 - s2 - 48) * Polynomial.X
    + Polynomial.C (s1 ^ 3 + 16 * s1 ^ 2 - 2 * s1 * s2 - 48 * s1 - 16 * s2 + 48)

def mumfordRemA (s1 s2 : ℚ) : ℚ :=
  -s1 ^ 3 * s2 - 16 * s1 ^ 2 * s2 + 2 * s1 * s2 ^ 2 + 48 * s1 * s2 + 16 * s2 ^ 2 - 48 * s2

def mumfordRemB (s1 s2 : ℚ) : ℚ :=
  s1 ^ 4 + 16 * s1 ^ 3 - 3 * s1 ^ 2 * s2 - 48 * s1 ^ 2 - 32 * s1 * s2 + 48 * s1
    + s2 ^ 2 + 48 * s2 - 16

lemma FCurve_eq_mul_QF_add_rem (s1 s2 : ℚ) :
    FCurve = (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2) * mumfordQF s1 s2
      + (Polynomial.C (mumfordRemB s1 s2) * Polynomial.X + Polynomial.C (mumfordRemA s1 s2)) := by
  simp only [FCurve, qU, mumfordQF, mumfordRemA, mumfordRemB, map_add, map_sub, map_mul,
    map_neg, map_pow, map_ofNat]
  ring

lemma mumford_deg0_eq_one (m : Mumford FCurve) (h0 : m.U.natDegree = 0) :
    m.U = 1 := by
  have h1 := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hlc : m.U.coeff 0 = 1 := by
    have hmon := m.monic.leadingCoeff
    rw [Polynomial.leadingCoeff, h0] at hmon
    exact hmon
  rw [h1, hlc, map_one]

lemma mumford_deg1_spec (m : Mumford FCurve) (h1 : m.U.natDegree = 1) :
    ∃ u0 v0 : ℚ, m.U = Polynomial.X - Polynomial.C u0 ∧ m.V = Polynomial.C v0 ∧
      FEval u0 = v0 ^ 2 := by
  set u0 : ℚ := -m.U.coeff 0
  set v0 : ℚ := m.V.coeff 0
  have hU : m.U = Polynomial.X - Polynomial.C u0 := by
    ext n
    rcases n with _ | _ | n
    · simp [u0]
    · have hlc := m.monic.leadingCoeff
      rw [Polynomial.leadingCoeff, h1] at hlc
      simp [hlc]
    · have hgt : m.U.natDegree < n + 2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp [Polynomial.coeff_X]
  have hV : m.V = Polynomial.C v0 := by
    rcases m.degV with hV0 | hVlt
    · simp [v0, hV0]
    · exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  refine ⟨u0, v0, hU, hV, ?_⟩
  obtain ⟨Q, hQ⟩ := m.dvd
  have hev := congrArg (Polynomial.eval u0) hQ
  rw [eval_sub, eval_pow, eval_FCurve, eval_mul, hU, hV] at hev
  simp only [eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
  linarith

lemma mumford_deg2_spec (m : Mumford FCurve) (h2 : m.U.natDegree = 2) :
    ∃ s1 s2 v1 v0 : ℚ,
      m.U = Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2 ∧
      m.V = Polynomial.C v1 * Polynomial.X + Polynomial.C v0 ∧
      FCurve - m.V ^ 2 = m.U * (mumfordQF s1 s2 - Polynomial.C (v1 ^ 2)) ∧
      v0 ^ 2 - s2 * v1 ^ 2 = mumfordRemA s1 s2 ∧
      2 * v0 * v1 + s1 * v1 ^ 2 = mumfordRemB s1 s2 := by
  set s1 : ℚ := -m.U.coeff 1
  set s2 : ℚ := m.U.coeff 0
  set v1 : ℚ := m.V.coeff 1
  set v0 : ℚ := m.V.coeff 0
  have hU : m.U = Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2 := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [s2]
    · simp [s1]
    · have hlc := m.monic.leadingCoeff
      rw [Polynomial.leadingCoeff, h2] at hlc
      simp [hlc]
    · have hgt : m.U.natDegree < n + 3 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hV : m.V = Polynomial.C v1 * Polynomial.X + Polynomial.C v0 := by
    ext n
    rcases n with _ | _ | n
    · simp [v0]
    · simp [v1]
    · rcases m.degV with hV0 | hVlt
      · simp [hV0]
      · have hgt : m.V.natDegree < n + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hdiff : FCurve - m.V ^ 2 =
      m.U * (mumfordQF s1 s2 - Polynomial.C (v1 ^ 2))
        + (Polynomial.C (mumfordRemB s1 s2 - (2 * v0 * v1 + s1 * v1 ^ 2)) * Polynomial.X
          + Polynomial.C (mumfordRemA s1 s2 - (v0 ^ 2 - s2 * v1 ^ 2))) := by
    rw [hV, hU]
    conv_lhs => rw [FCurve_eq_mul_QF_add_rem s1 s2]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  set R : Polynomial ℚ :=
    Polynomial.C (mumfordRemB s1 s2 - (2 * v0 * v1 + s1 * v1 ^ 2)) * Polynomial.X
      + Polynomial.C (mumfordRemA s1 s2 - (v0 ^ 2 - s2 * v1 ^ 2))
  have hUdvdR : m.U ∣ R := by
    have hR : R = (FCurve - m.V ^ 2) - m.U * (mumfordQF s1 s2 - Polynomial.C (v1 ^ 2)) := by
      linear_combination -hdiff
    rw [hR]
    exact dvd_sub m.dvd (dvd_mul_right _ _)
  have hR0 : R = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hUdvdR hne
    have hdegR : R.natDegree ≤ 1 := by
      dsimp only [R]
      compute_degree!
    omega
  have hB : 2 * v0 * v1 + s1 * v1 ^ 2 = mumfordRemB s1 s2 := by
    have hc1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hR0
    simp only [R, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero, mul_one,
      Nat.one_ne_zero, ↓reduceIte, add_zero] at hc1
    linarith
  have hA : v0 ^ 2 - s2 * v1 ^ 2 = mumfordRemA s1 s2 := by
    have hc0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hR0
    simp only [R, coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, coeff_zero, mul_zero,
      zero_add] at hc0
    linarith
  refine ⟨s1, s2, v1, v0, hU, hV, ?_, hA, hB⟩
  rw [hdiff, hR0, add_zero]

/-! ### Part 5A: Real Sign Obstruction `embR1_mumford_pos` -/

private noncomputable def a1Real : ℝ := embR1 alpha

private lemma a1Real_eq : a1Real = 2 * r1 ^ 3 := by
  simp only [a1Real, alpha, map_mul, map_pow, map_ofNat, embR1_theta]

private lemma a1Real_bounds : (-1872 / 100 : ℝ) ≤ a1Real ∧ a1Real ≤ -1868 / 100 := by
  rw [a1Real_eq]
  have hlo := r1_bounds.1
  have hhi := r1_bounds.2
  have hsq_lo : (2106 / 1000 : ℝ) ^ 2 ≤ r1 ^ 2 := by nlinarith
  have hsq_hi : r1 ^ 2 ≤ (2107 / 1000 : ℝ) ^ 2 := by nlinarith
  constructor <;> nlinarith

private lemma qU_eval_a1Real :
    a1Real ^ 4 + 16 * a1Real ^ 3 - 48 * a1Real ^ 2 + 48 * a1Real - 16 = 0 := by
  have h := congrArg embR1 qU_eval_alpha
  simp only [qU, map_add, map_mul, map_pow, aeval_X, aeval_C, map_zero,
    embR1_rat, Rat.cast_neg, Rat.cast_ofNat] at h
  change a1Real ^ 4 + 16 * a1Real ^ 3 + (-48) * a1Real ^ 2 + 48 * a1Real + (-16) = 0 at h
  linarith

private lemma FCurve_real_neg_of_lt_a1 {u : ℝ} (hu : u < a1Real) :
    u * (u ^ 4 + 16 * u ^ 3 - 48 * u ^ 2 + 48 * u - 16) < 0 := by
  set t : ℝ := a1Real - u
  have ht : 0 < t := sub_pos.mpr hu
  have hlo := a1Real_bounds.1
  have hhi := a1Real_bounds.2
  have hq : u ^ 4 + 16 * u ^ 3 - 48 * u ^ 2 + 48 * u - 16 =
      t ^ 4 + (-4 * a1Real - 16) * t ^ 3 + (6 * a1Real ^ 2 + 48 * a1Real - 48) * t ^ 2
        + (-4 * a1Real ^ 3 - 48 * a1Real ^ 2 + 96 * a1Real - 48) * t := by
    have hu_eq : u = a1Real - t := by ring
    rw [hu_eq]
    linear_combination qU_eval_a1Real
  have ha2_lo : (348 : ℝ) ≤ a1Real ^ 2 := by nlinarith
  have ha2_hi : a1Real ^ 2 ≤ 351 := by nlinarith
  have ha3_hi : a1Real ^ 3 ≤ -6500 := by nlinarith
  have hc3 : (0 : ℝ) < -4 * a1Real - 16 := by linarith
  have hc2 : (0 : ℝ) < 6 * a1Real ^ 2 + 48 * a1Real - 48 := by nlinarith
  have hc1 : (0 : ℝ) < -4 * a1Real ^ 3 - 48 * a1Real ^ 2 + 96 * a1Real - 48 := by nlinarith
  have hq_pos : 0 < u ^ 4 + 16 * u ^ 3 - 48 * u ^ 2 + 48 * u - 16 := by
    rw [hq]
    positivity
  have hu_neg : u < 0 := by linarith
  exact mul_neg_of_neg_of_pos hu_neg hq_pos

private lemma eval_FCurve_map_real (u : ℝ) :
    (FCurve.map (algebraMap ℚ ℝ)).eval u =
      u * (u ^ 4 + 16 * u ^ 3 - 48 * u ^ 2 + 48 * u - 16) := by
  simp only [FCurve, qU, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, map_X, map_C,
    eval_mul, eval_add, eval_pow, eval_X, eval_C, eq_ratCast, Rat.cast_neg, Rat.cast_ofNat]
  ring

/-- Real sign obstruction at `embR1`: for any Mumford divisor `m` of `FCurve` with `U(α) ≠ 0`,
    `(-1) ^ deg U * embR1 (U(α)) > 0`. -/
theorem embR1_mumford_pos (m : Mumford FCurve) (hU : Polynomial.aeval alpha m.U ≠ 0) :
    0 < (-1 : ℝ) ^ m.U.natDegree * embR1 (Polynomial.aeval alpha m.U) := by
  have hdeg := m.degU
  interval_cases hd : m.U.natDegree
  · rw [mumford_deg0_eq_one m hd]
    simp
  · obtain ⟨u0, v0, hUeq, _, hFeq⟩ := mumford_deg1_spec m hd
    rw [hUeq, map_sub, aeval_X, aeval_C, map_sub, embR1_rat]
    change 0 < (-1 : ℝ) ^ (1 : ℕ) * (a1Real - (u0 : ℝ))
    have hFnonneg : 0 ≤ (u0 : ℝ) * ((u0 : ℝ) ^ 4 + 16 * (u0 : ℝ) ^ 3 - 48 * (u0 : ℝ) ^ 2
        + 48 * (u0 : ℝ) - 16) := by
      have hcast := congrArg (Rat.cast (K := ℝ)) hFeq
      simp only [FEval, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat] at hcast
      rw [hcast]
      positivity
    have hge : a1Real ≤ (u0 : ℝ) := by
      by_contra hlt
      push Not at hlt
      linarith [FCurve_real_neg_of_lt_a1 hlt]
    have hne : a1Real - (u0 : ℝ) ≠ 0 := by
      have h1 : embR1 (Polynomial.aeval alpha m.U) ≠ 0 := (map_ne_zero embR1).mpr hU
      rw [hUeq, map_sub, aeval_X, aeval_C, map_sub, embR1_rat] at h1
      exact h1
    have hlt : a1Real < (u0 : ℝ) := lt_of_le_of_ne hge (fun h => hne (by linarith))
    norm_num
    linarith
  · obtain ⟨s1, s2, _, _, hUeq, _, _, _, _⟩ := mumford_deg2_spec m hd
    have hev : embR1 (Polynomial.aeval alpha m.U) =
        a1Real ^ 2 - (s1 : ℝ) * a1Real + (s2 : ℝ) := by
      rw [hUeq, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C,
        map_add, map_sub, map_mul, map_pow, embR1_rat, embR1_rat]
      rfl
    have hne : a1Real ^ 2 - (s1 : ℝ) * a1Real + (s2 : ℝ) ≠ 0 := by
      rw [← hev]
      exact (map_ne_zero embR1).mpr hU
    rw [hev]
    norm_num
    set Δ : ℝ := (s1 : ℝ) ^ 2 - 4 * (s2 : ℝ)
    by_cases hΔ : Δ < 0
    · have hsq : a1Real ^ 2 - (s1 : ℝ) * a1Real + (s2 : ℝ) =
          (a1Real - (s1 : ℝ) / 2) ^ 2 + (-Δ) / 4 := by dsimp only [Δ]; ring
      rw [hsq]
      have h1 : 0 ≤ (a1Real - (s1 : ℝ) / 2) ^ 2 := sq_nonneg _
      linarith
    · push Not at hΔ
      set u1 : ℝ := ((s1 : ℝ) - Real.sqrt Δ) / 2
      set u2 : ℝ := ((s1 : ℝ) + Real.sqrt Δ) / 2
      have hfac : ∀ t : ℝ, t ^ 2 - (s1 : ℝ) * t + (s2 : ℝ) = (t - u1) * (t - u2) := by
        intro t
        have hsq := Real.sq_sqrt hΔ
        dsimp only [u1, u2]
        linear_combination (1 / 4 : ℝ) * hsq
      have hroot_ge : ∀ u : ℝ, u ^ 2 - (s1 : ℝ) * u + (s2 : ℝ) = 0 → a1Real ≤ u := by
        intro u hu0
        obtain ⟨Q, hQ⟩ := m.dvd
        have hQm := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hQ
        have hQe := congrArg (Polynomial.eval u) hQm
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, eval_sub,
          eval_pow, eval_mul, eval_FCurve_map_real] at hQe
        have hUreal : (m.U.map (algebraMap ℚ ℝ)).eval u = u ^ 2 - (s1 : ℝ) * u + (s2 : ℝ) := by
          rw [hUeq]
          simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, map_X, map_C, eval_add, eval_sub, eval_mul, eval_pow,
            eval_X, eval_C, eq_ratCast]
        rw [hUreal, hu0, zero_mul] at hQe
        have hFnn : 0 ≤ u * (u ^ 4 + 16 * u ^ 3 - 48 * u ^ 2 + 48 * u - 16) := by
          have hsq : 0 ≤ ((m.V.map (algebraMap ℚ ℝ)).eval u) ^ 2 := sq_nonneg _
          linarith
        by_contra hlt
        push Not at hlt
        linarith [FCurve_real_neg_of_lt_a1 hlt]
      have hu1_ge : a1Real ≤ u1 := hroot_ge u1 (by rw [hfac u1]; ring)
      have hu2_ge : a1Real ≤ u2 := hroot_ge u2 (by rw [hfac u2]; ring)
      rw [hfac a1Real] at hne ⊢
      have hne1 : a1Real - u1 ≠ 0 := left_ne_zero_of_mul hne
      have hne2 : a1Real - u2 ≠ 0 := right_ne_zero_of_mul hne
      have hlt1 : a1Real - u1 < 0 := lt_of_le_of_ne (sub_nonpos.mpr hu1_ge) hne1
      have hlt2 : a1Real - u2 < 0 := lt_of_le_of_ne (sub_nonpos.mpr hu2_ge) hne2
      exact mul_pos_of_neg_of_neg hlt1 hlt2

theorem embR1_mumford_pos_of_deg_two (m : Mumford FCurve) (hd : m.U.natDegree = 2)
    (hU : Polynomial.aeval alpha m.U ≠ 0) :
    0 < embR1 (Polynomial.aeval alpha m.U) := by
  have h := embR1_mumford_pos m hU
  rw [hd] at h
  simpa using h

/-! ### Part 5B: Unified `padicValRat` Helpers and Quadratic Newton Approximation -/

lemma algMap_ne_zero {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ K q ≠ 0 := by
  intro h0
  exact hq ((algebraMap ℚ K).injective (by simpa using h0))

lemma padicValRat_add_eq_left {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : x ≠ 0) (_hy : y ≠ 0) (hlt : padicValRat p x < padicValRat p y) :
    x + y ≠ 0 ∧ padicValRat p (x + y) = padicValRat p x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := by linear_combination h0
    rw [hyx, padicValRat.neg] at hlt
    omega
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hge := padicValRat.min_le_padicValRat_add (p := p) (q := x + y) (r := -y)
      (by rwa [show x + y + -y = x by ring])
    rw [show x + y + -y = x by ring, padicValRat.neg] at hge
    omega
  · have hge := padicValRat.min_le_padicValRat_add (p := p) hxy
    omega

lemma padicValRat_sub_eq_left {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : padicValRat p x < padicValRat p y) :
    x - y ≠ 0 ∧ padicValRat p (x - y) = padicValRat p x := by
  rw [sub_eq_add_neg]
  exact padicValRat_add_eq_left hx (neg_ne_zero.mpr hy) (by rwa [padicValRat.neg])

lemma padicValRat_sq_even {p : ℕ} [Fact p.Prime] {x : ℚ} (_hx : x ≠ 0) :
    Even (padicValRat p (x ^ 2)) := by
  rw [padicValRat.pow x]
  exact ⟨padicValRat p x, by ring⟩

lemma padicValRat_two_nonneg (p : ℕ) [Fact p.Prime] : 0 ≤ padicValRat p 2 := by
  have h := padicValRat.of_int (p := p) (z := 2)
  rw [Int.cast_ofNat] at h
  rw [h]
  exact Int.natCast_nonneg _

lemma padicValRat_poly_lower_bound (p : ℕ) [Fact p.Prime] (Q : Polynomial ℚ) (M : ℤ) :
    ∃ B : ℤ, ∀ t : ℚ, (t = 0 ∨ M ≤ padicValRat p t) →
      Q.eval t = 0 ∨ B ≤ padicValRat p (Q.eval t) := by
  induction Q using Polynomial.induction_on' with
  | add f g ihf ihg =>
    obtain ⟨Bf, hBf⟩ := ihf
    obtain ⟨Bg, hBg⟩ := ihg
    refine ⟨min Bf Bg, fun t ht => ?_⟩
    rw [eval_add]
    by_cases hfg : f.eval t + g.eval t = 0
    · exact Or.inl hfg
    · right
      rcases hBf t ht with hf0 | hfle
      · rcases hBg t ht with hg0 | hgle
        · exfalso; exact hfg (by simp [hf0, hg0])
        · rw [hf0, zero_add]; exact le_trans (min_le_right _ _) hgle
      · rcases hBg t ht with hg0 | hgle
        · rw [hg0, add_zero]; exact le_trans (min_le_left _ _) hfle
        · exact le_trans (min_le_min hfle hgle) (padicValRat.min_le_padicValRat_add hfg)
  | monomial n a =>
    by_cases ha : a = 0
    · exact ⟨0, fun t _ => Or.inl (by simp [ha])⟩
    · refine ⟨padicValRat p a + (n : ℤ) * min M 0, fun t ht => ?_⟩
      rw [eval_monomial]
      rcases n with _ | n
      · right
        simp
      · by_cases ht0 : t = 0
        · exact Or.inl (by simp [ht0])
        · right
          rw [padicValRat.mul ha (pow_ne_zero (n + 1) ht0), padicValRat.pow t]
          rcases ht with rfl | hle
          · exact (ht0 rfl).elim
          · have hmin : min M 0 ≤ padicValRat p t := le_trans (min_le_left _ _) hle
            have hmul : ((n + 1 : ℕ) : ℤ) * min M 0 ≤ ((n + 1 : ℕ) : ℤ) * padicValRat p t :=
              mul_le_mul_of_nonneg_left hmin (Int.natCast_nonneg (n + 1))
            linarith

/-- Elementary Newton iteration in `ℚ` for monic quadratics `P(t) = t^2 + c1 t + c2`. -/
lemma quadratic_newton_approx (p : ℕ) [Fact p.Prime] (c1 c2 t0 : ℚ)
    (hd0 : 2 * t0 + c1 ≠ 0)
    (hinit : t0 ^ 2 + c1 * t0 + c2 = 0 ∨
      2 * padicValRat p (2 * t0 + c1) + 1 ≤ padicValRat p (t0 ^ 2 + c1 * t0 + c2))
    (m : ℤ)
    (hm_le : padicValRat p (2 * t0 + c1) + 1 ≤ m)
    (hm_init : t0 ^ 2 + c1 * t0 + c2 = 0 ∨
      m + padicValRat p (2 * t0 + c1) ≤ padicValRat p (t0 ^ 2 + c1 * t0 + c2))
    (N : ℤ) :
    ∃ t : ℚ, (t = t0 ∨ m ≤ padicValRat p (t - t0)) ∧
      (t ^ 2 + c1 * t + c2 = 0 ∨ N ≤ padicValRat p (t ^ 2 + c1 * t + c2)) := by
  set k := padicValRat p (2 * t0 + c1)
  have hstep : ∀ n : ℕ, ∃ t : ℚ,
      (t = t0 ∨ m ≤ padicValRat p (t - t0)) ∧
      (t ^ 2 + c1 * t + c2 = 0 ∨
        (max (2 * k + 1 + (n : ℤ)) (m + k) ≤ padicValRat p (t ^ 2 + c1 * t + c2))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨t0, Or.inl rfl, ?_⟩
      rcases hinit with h0 | h1
      · exact Or.inl h0
      · rcases hm_init with h0 | h2
        · exact Or.inl h0
        · right
          simp only [Nat.cast_zero, add_zero, max_le_iff]
          exact ⟨h1, h2⟩
    | succ n ih =>
      obtain ⟨t, ht_close, ht_val⟩ := ih
      rcases ht_val with hP0 | hPle
      · exact ⟨t, ht_close, Or.inl hP0⟩
      · set P := t ^ 2 + c1 * t + c2
        set d := 2 * t + c1
        by_cases hPzero : P = 0
        · exact ⟨t, ht_close, Or.inl hPzero⟩
        · have hd_eq : d ≠ 0 ∧ padicValRat p d = k := by
            rcases ht_close with rfl | hge
            · exact ⟨hd0, rfl⟩
            · have hdiff : d = (2 * t0 + c1) + 2 * (t - t0) := by dsimp only [d]; ring
              by_cases htt0 : t - t0 = 0
              · have hteq : t = t0 := sub_eq_zero.mp htt0
                dsimp only [d]; rw [hteq]; exact ⟨hd0, rfl⟩
              · have h2t : 2 * (t - t0) ≠ 0 := mul_ne_zero (by norm_num) htt0
                have hlt : padicValRat p (2 * t0 + c1) < padicValRat p (2 * (t - t0)) := by
                  rw [padicValRat.mul (by norm_num) htt0]
                  have h2nn := padicValRat_two_nonneg p
                  linarith
                rw [hdiff]
                exact padicValRat_add_eq_left hd0 h2t hlt
          set t' : ℚ := t - P / d
          have ht'_close : t' = t0 ∨ m ≤ padicValRat p (t' - t0) := by
            by_cases h0 : t' - t0 = 0
            · exact Or.inl (sub_eq_zero.mp h0)
            · right
              have hstep_v : m ≤ padicValRat p (-(P / d)) := by
                rw [padicValRat.neg, padicValRat.div hPzero hd_eq.1, hd_eq.2]
                have hmk : m + k ≤ padicValRat p P := le_trans (le_max_right _ _) hPle
                linarith
              rcases ht_close with rfl | hge
              · have heq : t' - t = -(P / d) := by dsimp only [t']; ring
                rwa [heq]
              · have heq : t' - t0 = (t - t0) + (-(P / d)) := by dsimp only [t']; ring
                rw [heq]
                exact le_trans (le_min hge hstep_v)
                  (padicValRat.min_le_padicValRat_add (by rwa [← heq]))
          have hP'_eq : t' ^ 2 + c1 * t' + c2 = (P / d) ^ 2 := by
            have h1 : t' ^ 2 + c1 * t' + c2 = P - d * (P / d) + (P / d) ^ 2 := by
              dsimp only [t', P, d]
              ring
            rw [h1, mul_div_cancel₀ P hd_eq.1]
            ring
          refine ⟨t', ht'_close, Or.inr ?_⟩
          rw [hP'_eq, padicValRat.pow (P / d),
            padicValRat.div hPzero hd_eq.1, hd_eq.2]
          have h1 : 2 * k + 1 + (n : ℤ) ≤ padicValRat p P := le_trans (le_max_left _ _) hPle
          have h2 : m + k ≤ padicValRat p P := le_trans (le_max_right _ _) hPle
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, max_le_iff]
          constructor <;> linarith
  set n : ℕ := (max 0 (N - (2 * k + 1))).toNat
  obtain ⟨t, ht1, ht2⟩ := hstep n
  refine ⟨t, ht1, ?_⟩
  rcases ht2 with h0 | hle
  · exact Or.inl h0
  · right
    have h1 : 2 * k + 1 + (n : ℤ) ≤ padicValRat p (t ^ 2 + c1 * t + c2) :=
      le_trans (le_max_left _ _) hle
    have hn : N - (2 * k + 1) ≤ (n : ℤ) := by
      dsimp only [n]
      omega
    linarith

/-! ### Part 5C: 43-adic Obstruction `v_pi43_even_mumford` -/

private lemma FEval_four_add (t : ℚ) :
    FEval (4 + t) = 2752 + 3440 * t + 1648 * t ^ 2 + 368 * t ^ 3 + 36 * t ^ 4 + t ^ 5 := by
  unfold FEval
  ring

private lemma padicValRat_43_FEval_four_add {t : ℚ}
    (ht : t = 0 ∨ 1 ≤ padicValRat 43 t) :
    FEval (4 + t) ≠ 0 ∧ padicValRat 43 (FEval (4 + t)) = 1 := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have h2752 : padicValRat 43 (2752 : ℚ) = 1 := by
    rw [show (2752 : ℚ) = ((43 : ℕ) : ℚ) * 64 by norm_num,
      padicValRat.mul (by norm_num) (by norm_num),
      padicValRat.self (by decide)]
    have h64 : padicValRat 43 (64 : ℚ) = 0 := by
      have h := padicValRat.of_int (p := 43) (z := 64)
      rw [Int.cast_ofNat] at h
      rw [h]
      have h0 : padicValInt 43 64 = 0 := by
        by_contra hne
        have hge : 1 ≤ padicValInt 43 64 := by omega
        have hdvd : (43 : ℤ) ^ 1 ∣ 64 := (padicValInt_dvd_iff (p := 43) 1 64).mpr (Or.inr hge)
        revert hdvd
        decide
      simp [h0]
    linarith
  rw [FEval_four_add]
  rcases ht with rfl | hge
  · refine ⟨by norm_num, ?_⟩
    simpa using h2752
  · have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, padicValRat.zero] at hge
      omega
    have hterm : ∀ (c : ℤ) (k : ℕ), 1 ≤ k →
        (c : ℚ) * t ^ k = 0 ∨ (if (43 : ℤ) ∣ c then 2 else 1 + (k : ℤ) - 1) ≤ padicValRat 43 ((c : ℚ) * t ^ k) := by
      intro c k hk
      by_cases hc : (c : ℚ) = 0
      · exact Or.inl (by simp [hc])
      · right
        rw [padicValRat.mul hc (pow_ne_zero k ht0), padicValRat.pow t, padicValRat.of_int]
        split_ifs with hdvd
        · have hc_ge : 1 ≤ padicValInt 43 c := by
            have hcZ : c ≠ 0 := fun h0 => hc (by simp [h0])
            have h1 := ((padicValInt_dvd_iff (p := 43) 1 c).mp (by simpa using hdvd)).resolve_left hcZ
            omega
          have htk : (1 : ℤ) ≤ (k : ℤ) * padicValRat 43 t := by nlinarith
          linarith
        · have hc_nn : (0 : ℤ) ≤ (padicValInt 43 c : ℤ) := Int.natCast_nonneg _
          have htk : (k : ℤ) ≤ (k : ℤ) * padicValRat 43 t := by nlinarith
          linarith
    have hge2 : ∀ a b : ℚ, (a = 0 ∨ 2 ≤ padicValRat 43 a) → (b = 0 ∨ 2 ≤ padicValRat 43 b) →
        a + b = 0 ∨ 2 ≤ padicValRat 43 (a + b) := by
      intro a b ha hb
      by_cases hab : a + b = 0
      · exact Or.inl hab
      · right
        rcases ha with rfl | ha2
        · rcases hb with rfl | hb2
          · exact (hab (by ring)).elim
          · simpa using hb2
        · rcases hb with rfl | hb2
          · simpa using ha2
          · exact le_trans (le_min ha2 hb2) (padicValRat.min_le_padicValRat_add hab)
    have h1 : 3440 * t = 0 ∨ 2 ≤ padicValRat 43 (3440 * t) := by
      have h := hterm 3440 1 (by decide)
      have hdvd : (43 : ℤ) ∣ 3440 := by decide
      simpa [hdvd] using h
    have h2 : 1648 * t ^ 2 = 0 ∨ 2 ≤ padicValRat 43 (1648 * t ^ 2) := by
      have h := hterm 1648 2 (by decide)
      have hndvd : ¬ (43 : ℤ) ∣ 1648 := by decide
      simpa [hndvd] using h
    have h3 : 368 * t ^ 3 = 0 ∨ 2 ≤ padicValRat 43 (368 * t ^ 3) := by
      have h := hterm 368 3 (by decide)
      have hndvd : ¬ (43 : ℤ) ∣ 368 := by decide
      have h' : 368 * t ^ 3 = 0 ∨ 3 ≤ padicValRat 43 (368 * t ^ 3) := by simpa [hndvd] using h
      exact h'.imp_right (by omega)
    have h4 : 36 * t ^ 4 = 0 ∨ 2 ≤ padicValRat 43 (36 * t ^ 4) := by
      have h := hterm 36 4 (by decide)
      have hndvd : ¬ (43 : ℤ) ∣ 36 := by decide
      have h' : 36 * t ^ 4 = 0 ∨ 4 ≤ padicValRat 43 (36 * t ^ 4) := by simpa [hndvd] using h
      exact h'.imp_right (by omega)
    have h5 : t ^ 5 = 0 ∨ 2 ≤ padicValRat 43 (t ^ 5) := by
      right
      rw [padicValRat.pow t]
      omega
    set tail : ℚ := 3440 * t + 1648 * t ^ 2 + 368 * t ^ 3 + 36 * t ^ 4 + t ^ 5
    have htail : tail = 0 ∨ 2 ≤ padicValRat 43 tail :=
      hge2 _ _ (hge2 _ _ (hge2 _ _ (hge2 _ _ h1 h2) h3) h4) h5
    have hsum : 2752 + 3440 * t + 1648 * t ^ 2 + 368 * t ^ 3 + 36 * t ^ 4 + t ^ 5 = 2752 + tail := by
      dsimp only [tail]; ring
    rw [hsum]
    rcases htail with htail0 | htail2
    · rw [htail0, add_zero]
      exact ⟨by norm_num, h2752⟩
    · have htail_ne : tail ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at htail2; omega
      have hlt : padicValRat 43 (2752 : ℚ) < padicValRat 43 tail := by linarith
      have hres := padicValRat_add_eq_left (by norm_num) htail_ne hlt
      exact ⟨hres.1, by rw [hres.2, h2752]⟩

/-- 43-adic ramified valuation parity obstruction: for any Mumford divisor `m` of `FCurve`
    with `U(α) ≠ 0`, `v_{π₄₃}(U(α))` is even. -/
theorem v_pi43_even_mumford (m : Mumford FCurve) (hU : Polynomial.aeval alpha m.U ≠ 0) :
    v_pi43_even (Polynomial.aeval alpha m.U) := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hdeg := m.degU
  interval_cases hd : m.U.natDegree
  · rw [mumford_deg0_eq_one m hd, map_one]
    exact ⟨0, by simp [vPi43, vPi_one prime_pi43O]⟩
  · obtain ⟨u0, v0, hUeq, _, hFeq⟩ := mumford_deg1_spec m hd
    have hnot_ge : ¬ (u0 - 4 = 0 ∨ 1 ≤ padicValRat 43 (u0 - 4)) := by
      intro h
      have hF := padicValRat_43_FEval_four_add h
      rw [show 4 + (u0 - 4) = u0 by ring] at hF
      rw [hFeq] at hF
      have hv0 : v0 ≠ 0 := by rintro rfl; simp at hF
      have hev := padicValRat_sq_even (p := 43) hv0
      rw [hF.2] at hev
      obtain ⟨k, hk⟩ := hev
      omega
    push Not at hnot_ge
    obtain ⟨hne4, hle0⟩ := hnot_ge
    have hle0' : padicValRat 43 (u0 - 4) ≤ 0 := by omega
    have hUval : Polynomial.aeval alpha m.U = (alpha - 4) + (-(algebraMap ℚ K (u0 - 4))) := by
      rw [hUeq, map_sub, aeval_X, aeval_C, map_sub, map_ofNat]
      ring
    have hz0 : alpha - 4 ≠ 0 := by
      intro h0
      have hv := vPi43_alpha_sub_four
      rw [h0] at hv
      simp [vPi43, vPi] at hv
    have h4u0 : -(algebraMap ℚ K (u0 - 4)) ≠ 0 :=
      neg_ne_zero.mpr (algMap_ne_zero hne4)
    have hlt : vPi43 (-(algebraMap ℚ K (u0 - 4))) < vPi43 (alpha - 4) := by
      rw [vPi43, vPi_neg prime_pi43O]
      change vPi43 (algebraMap ℚ K (u0 - 4)) < vPi43 (alpha - 4)
      rw [vPi43_rat hne4, vPi43_alpha_sub_four]
      omega
    have hv := vPi_add_eq_left prime_pi43O h4u0 hz0 hlt
    rw [add_comm] at hv
    rw [v_pi43_even, hUval, vPi43, hv.2, vPi_neg prime_pi43O]
    change Even (vPi43 (algebraMap ℚ K (u0 - 4)))
    rw [vPi43_rat hne4]
    exact ⟨padicValRat 43 (u0 - 4), by ring⟩
  · obtain ⟨s1, s2, v1, v0, hUeq, hVeq, hFdiv, _, _⟩ := mumford_deg2_spec m hd
    set p1 : ℚ := 8 - s1
    set p2 : ℚ := 16 - 4 * s1 + s2
    set z : K := alpha - 4
    have hz0 : z ≠ 0 := by
      intro h0
      have hv := vPi43_alpha_sub_four
      rw [show alpha - 4 = z from rfl, h0] at hv
      simp [vPi43, vPi] at hv
    have hvz : vPi43 z = 1 := vPi43_alpha_sub_four
    have hUalpha : Polynomial.aeval alpha m.U =
        z ^ 2 + algebraMap ℚ K p1 * z + algebraMap ℚ K p2 := by
      rw [hUeq, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C]
      dsimp only [z, p1, p2]
      simp only [map_add, map_sub, map_mul, map_ofNat]
      ring
    -- Split into the 3 exhaustive cases on (v_43(p1), v_43(p2))
    by_cases hC1 : p2 ≠ 0 ∧ padicValRat 43 p2 ≤ 0 ∧ (p1 = 0 ∨ padicValRat 43 p2 ≤ padicValRat 43 p1)
    · obtain ⟨hp20, hp2le, hp1cmp⟩ := hC1
      have hp2K : algebraMap ℚ K p2 ≠ 0 := algMap_ne_zero hp20
      have hvp2 : vPi43 (algebraMap ℚ K p2) = 2 * padicValRat 43 p2 := vPi43_rat hp20
      have hvz2 : vPi43 (z ^ 2) = 2 := by
        rw [vPi43, vPi_pow prime_pi43O hz0 2]
        change 2 * vPi43 z = 2
        rw [hvz]; ring
      have hdom : (z ^ 2 + algebraMap ℚ K p1 * z ≠ 0 ∧
            vPi43 (algebraMap ℚ K p2) < vPi43 (z ^ 2 + algebraMap ℚ K p1 * z)) ∨
          z ^ 2 + algebraMap ℚ K p1 * z = 0 := by
        by_cases hsum0 : z ^ 2 + algebraMap ℚ K p1 * z = 0
        · exact Or.inr hsum0
        · left
          refine ⟨hsum0, ?_⟩
          rcases hp1cmp with hp10 | hle1
          · simp only [hp10, map_zero, zero_mul, add_zero, hvz2, hvp2]
            omega
          · by_cases hp10 : p1 = 0
            · simp only [hp10, map_zero, zero_mul, add_zero, hvz2, hvp2]
              omega
            · have hp1z0 : algebraMap ℚ K p1 * z ≠ 0 :=
                mul_ne_zero (algMap_ne_zero hp10) hz0
              have hvp1z : vPi43 (algebraMap ℚ K p1 * z) = 2 * padicValRat 43 p1 + 1 := by
                rw [vPi43, vPi_mul prime_pi43O (algMap_ne_zero hp10) hz0]
                change vPi43 (algebraMap ℚ K p1) + vPi43 z = _
                rw [vPi43_rat hp10, hvz]
              have hge := vPi_add_ge prime_pi43O (pow_ne_zero 2 hz0) hp1z0 hsum0
              change min (vPi43 (z ^ 2)) (vPi43 (algebraMap ℚ K p1 * z)) ≤
                vPi43 (z ^ 2 + algebraMap ℚ K p1 * z) at hge
              omega
      rw [v_pi43_even, hUalpha]
      rcases hdom with ⟨hsum_ne, hlt⟩ | h0
      · have hv := vPi_add_eq_left prime_pi43O hp2K hsum_ne hlt
        rw [add_comm] at hv
        rw [vPi43, hv.2]
        change Even (vPi43 (algebraMap ℚ K p2))
        rw [hvp2]
        exact ⟨padicValRat 43 p2, by ring⟩
      · rw [h0, zero_add, hvp2]
        exact ⟨padicValRat 43 p2, by ring⟩
    · by_cases hC2 : p1 ≠ 0 ∧ padicValRat 43 p1 ≤ 0 ∧
          (p2 = 0 ∨ padicValRat 43 p1 + 1 ≤ padicValRat 43 p2)
      · -- Case 2: Newton approximation produces t with v_43(t) >= 1 and U(4+t)*Q(4+t) = O(43^2)
        exfalso
        obtain ⟨hp10, hp1le, hp2cmp⟩ := hC2
        set Q : Polynomial ℚ := mumfordQF s1 s2 - Polynomial.C (v1 ^ 2)
        set Q4 : Polynomial ℚ := Q.comp (Polynomial.X + Polynomial.C 4)
        obtain ⟨B, hB⟩ := padicValRat_poly_lower_bound 43 Q4 1
        have hd0 : 2 * (0 : ℚ) + p1 ≠ 0 := by simpa using hp10
        have hinit : (0 : ℚ) ^ 2 + p1 * 0 + p2 = 0 ∨
            2 * padicValRat 43 (2 * (0 : ℚ) + p1) + 1 ≤
              padicValRat 43 ((0 : ℚ) ^ 2 + p1 * 0 + p2) := by
          simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, add_zero]
          exact hp2cmp.imp_right (by omega)
        have hm_init : (0 : ℚ) ^ 2 + p1 * 0 + p2 = 0 ∨
            1 + padicValRat 43 (2 * (0 : ℚ) + p1) ≤
              padicValRat 43 ((0 : ℚ) ^ 2 + p1 * 0 + p2) := by
          simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, add_zero]
          exact hp2cmp.imp_right (by omega)
        obtain ⟨t, ht_close, ht_U⟩ := quadratic_newton_approx 43 p1 p2 0 hd0 hinit 1
          (by simpa using (by omega : padicValRat 43 p1 + 1 ≤ 1)) hm_init (max 2 (2 - B))
        have ht1 : t = 0 ∨ 1 ≤ padicValRat 43 t := by simpa using ht_close
        have hF4 := padicValRat_43_FEval_four_add ht1
        have hev := congrArg (Polynomial.eval (4 + t)) hFdiv
        rw [eval_sub, eval_pow, eval_FCurve, eval_mul] at hev
        have hU4 : m.U.eval (4 + t) = t ^ 2 + p1 * t + p2 := by
          rw [hUeq]; simp [p1, p2]; ring
        have hQ4 : Q.eval (4 + t) = Q4.eval t := by
          dsimp only [Q4]; rw [eval_comp]; simp [add_comm]
        rw [hU4, show (mumfordQF s1 s2 - Polynomial.C (v1 ^ 2)).eval (4 + t) = Q4.eval t from hQ4] at hev
        have hUQ_ge2 : (t ^ 2 + p1 * t + p2) * Q4.eval t = 0 ∨
            2 ≤ padicValRat 43 ((t ^ 2 + p1 * t + p2) * Q4.eval t) := by
          rcases ht_U with hU0 | hUge
          · exact Or.inl (by simp [hU0])
          · rcases hB t ht1 with hQ0 | hQge
            · exact Or.inl (by simp [hQ0])
            · by_cases hP0 : t ^ 2 + p1 * t + p2 = 0
              · exact Or.inl (by simp [hP0])
              · by_cases hQ0' : Q4.eval t = 0
                · exact Or.inl (by simp [hQ0'])
                · right
                  rw [padicValRat.mul hP0 hQ0']
                  have h1 : 2 - B ≤ padicValRat 43 (t ^ 2 + p1 * t + p2) :=
                    le_trans (le_max_right _ _) hUge
                  linarith
        have hV2 : (m.V.eval (4 + t)) ^ 2 = FEval (4 + t) - (t ^ 2 + p1 * t + p2) * Q4.eval t := by
          linarith
        have hVval1 : (m.V.eval (4 + t)) ^ 2 ≠ 0 ∧ padicValRat 43 ((m.V.eval (4 + t)) ^ 2) = 1 := by
          rw [hV2]
          rcases hUQ_ge2 with h0 | hge2
          · rw [h0, sub_zero]; exact hF4
          · by_cases h0 : (t ^ 2 + p1 * t + p2) * Q4.eval t = 0
            · rw [h0, sub_zero]; exact hF4
            · have hlt : padicValRat 43 (FEval (4 + t)) <
                  padicValRat 43 ((t ^ 2 + p1 * t + p2) * Q4.eval t) := by linarith [hF4.2]
              have hres := padicValRat_sub_eq_left hF4.1 h0 hlt
              exact ⟨hres.1, by rw [hres.2, hF4.2]⟩
        have hVne : m.V.eval (4 + t) ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide)] at hVval1; exact hVval1.1 rfl
        obtain ⟨k, hk⟩ := padicValRat_sq_even (p := 43) hVne
        rw [hVval1.2] at hk
        omega
      · -- Case 3: both p1 and p2 are divisible by 43 in Z_(43)
        have hp1_ge1 : p1 = 0 ∨ 1 ≤ padicValRat 43 p1 := by
          by_cases hp10 : p1 = 0
          · exact Or.inl hp10
          · right
            by_contra hlt
            push Not at hlt
            have hp1le : padicValRat 43 p1 ≤ 0 := by omega
            have hp2_not : ¬ (p2 = 0 ∨ padicValRat 43 p1 + 1 ≤ padicValRat 43 p2) :=
              fun h => hC2 ⟨hp10, hp1le, h⟩
            push Not at hp2_not
            exact hC1 ⟨hp2_not.1, by omega, Or.inr (by omega)⟩
        have hp2_ge1 : p2 = 0 ∨ 1 ≤ padicValRat 43 p2 := by
          by_cases hp20 : p2 = 0
          · exact Or.inl hp20
          · right
            by_contra hlt
            push Not at hlt
            have hp2le : padicValRat 43 p2 ≤ 0 := by omega
            rcases hp1_ge1 with hp10 | hp1ge1
            · exact hC1 ⟨hp20, hp2le, Or.inl hp10⟩
            · exact hC1 ⟨hp20, hp2le, Or.inr (by omega)⟩
        set Q : Polynomial ℚ := mumfordQF s1 s2 - Polynomial.C (v1 ^ 2)
        set q2 : ℚ := 36 - p1
        set q1 : ℚ := 368 - 36 * p1 + p1 ^ 2 - p2
        set q0 : ℚ := Q.eval 4
        have hQalpha : Polynomial.aeval alpha Q =
            z ^ 3 + algebraMap ℚ K q2 * z ^ 2 + algebraMap ℚ K q1 * z + algebraMap ℚ K q0 := by
          have hq0_eq : q0 = s1 ^ 3 + 16 * s1 ^ 2 - 2 * s1 * s2 - 48 * s1 - 16 * s2 + 48
              + 4 * (s1 ^ 2 + 16 * s1 - s2 - 48) + 16 * (s1 + 16) + 64 - v1 ^ 2 := by
            dsimp only [q0, Q, mumfordQF]
            simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
            ring
          dsimp only [Q, mumfordQF]
          simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
          rw [hq0_eq]
          dsimp only [z, q2, q1, p1, p2]
          simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
          ring
        have hAt4 : (m.V.eval 4) ^ 2 + p2 * q0 = 2752 := by
          have hev := congrArg (Polynomial.eval 4) hFdiv
          rw [eval_sub, eval_pow, eval_FCurve, eval_mul] at hev
          have hF4 : FEval 4 = 2752 := by unfold FEval; norm_num
          have hU4 : m.U.eval 4 = p2 := by rw [hUeq]; simp [p2]; ring
          rw [hF4, hU4] at hev
          change 2752 - (m.V.eval 4) ^ 2 = p2 * q0 at hev
          linarith
        have hq0_le : q0 ≠ 0 ∧ padicValRat 43 q0 ≤ 0 := by
          by_contra hbad
          have hq0_ge1 : q0 = 0 ∨ 1 ≤ padicValRat 43 q0 := by
            by_cases h0 : q0 = 0
            · exact Or.inl h0
            · right; by_contra hlt; push Not at hlt; exact hbad ⟨h0, by omega⟩
          have hp2q0 : p2 * q0 = 0 ∨ 2 ≤ padicValRat 43 (p2 * q0) := by
            rcases hp2_ge1 with hp20 | hp2ge
            · exact Or.inl (by simp [hp20])
            · rcases hq0_ge1 with hq00 | hq0ge
              · exact Or.inl (by simp [hq00])
              · by_cases h1 : p2 = 0
                · exact Or.inl (by simp [h1])
                · by_cases h2 : q0 = 0
                  · exact Or.inl (by simp [h2])
                  · right; rw [padicValRat.mul h1 h2]; omega
          have h2752 : padicValRat 43 (2752 : ℚ) = 1 := by
            have h := (padicValRat_43_FEval_four_add (Or.inl rfl)).2
            have hF4 : FEval (4 + 0) = 2752 := by unfold FEval; norm_num
            rwa [hF4] at h
          have hVeq : (m.V.eval 4) ^ 2 = 2752 - p2 * q0 := by linarith
          have hV1 : (m.V.eval 4) ^ 2 ≠ 0 ∧ padicValRat 43 ((m.V.eval 4) ^ 2) = 1 := by
            rw [hVeq]
            rcases hp2q0 with h0 | hge2
            · rw [h0, sub_zero]; exact ⟨by norm_num, h2752⟩
            · by_cases h0 : p2 * q0 = 0
              · rw [h0, sub_zero]; exact ⟨by norm_num, h2752⟩
              · have hres := padicValRat_sub_eq_left (by norm_num : (2752 : ℚ) ≠ 0) h0 (by linarith)
                exact ⟨hres.1, by rw [hres.2, h2752]⟩
          have hVne : m.V.eval 4 ≠ 0 := by
            intro h0; rw [h0, zero_pow (by decide)] at hV1; exact hV1.1 rfl
          obtain ⟨k, hk⟩ := padicValRat_sq_even (p := 43) hVne
          rw [hV1.2] at hk
          omega
        have hq2_nn : q2 = 0 ∨ 0 ≤ padicValRat 43 q2 := by
          by_cases h0 : q2 = 0
          · exact Or.inl h0
          · right
            rcases hp1_ge1 with hp10 | hp1ge
            · have hq2eq : q2 = (36 : ℤ) := by dsimp only [q2]; rw [hp10]; norm_num
              rw [hq2eq, padicValRat.of_int]; exact Int.natCast_nonneg _
            · have h36 : (0 : ℤ) ≤ padicValRat 43 (36 : ℚ) := by
                rw [show (36 : ℚ) = ((36 : ℤ) : ℚ) by norm_num, padicValRat.of_int]
                exact Int.natCast_nonneg _
              have hge := padicValRat.min_le_padicValRat_add (p := 43) (q := (36 : ℚ)) (r := -p1)
                (by dsimp only [q2] at h0; simpa [sub_eq_add_neg] using h0)
              rw [padicValRat.neg] at hge
              have : (36 : ℚ) + -p1 = q2 := by dsimp only [q2]; ring
              rw [this] at hge
              omega
        have hq1_nn : q1 = 0 ∨ 0 ≤ padicValRat 43 q1 := by
          by_cases h0 : q1 = 0
          · exact Or.inl h0
          · right
            have hadd_nn : ∀ a b : ℚ, (a = 0 ∨ 0 ≤ padicValRat 43 a) → (b = 0 ∨ 0 ≤ padicValRat 43 b) →
                a + b = 0 ∨ 0 ≤ padicValRat 43 (a + b) := by
              intro a b ha hb
              by_cases hab : a + b = 0
              · exact Or.inl hab
              · right
                rcases ha with rfl | ha0
                · rcases hb with rfl | hb0
                  · exact (hab (by ring)).elim
                  · simpa using hb0
                · rcases hb with rfl | hb0
                  · simpa using ha0
                  · exact le_trans (le_min ha0 hb0) (padicValRat.min_le_padicValRat_add hab)
            have hmul_nn : ∀ a b : ℚ, (a = 0 ∨ 0 ≤ padicValRat 43 a) → (b = 0 ∨ 0 ≤ padicValRat 43 b) →
                a * b = 0 ∨ 0 ≤ padicValRat 43 (a * b) := by
              intro a b ha hb
              by_cases ha0 : a = 0
              · exact Or.inl (by simp [ha0])
              · by_cases hb0 : b = 0
                · exact Or.inl (by simp [hb0])
                · right; rw [padicValRat.mul ha0 hb0]
                  have := ha.resolve_left ha0; have := hb.resolve_left hb0; omega
            have hint : ∀ c : ℤ, (c : ℚ) = 0 ∨ 0 ≤ padicValRat 43 (c : ℚ) := fun c =>
              Or.inr (by rw [padicValRat.of_int]; exact Int.natCast_nonneg _)
            have hp1_0 : p1 = 0 ∨ 0 ≤ padicValRat 43 p1 := hp1_ge1.imp_right (by omega)
            have hp2_0 : p2 = 0 ∨ 0 ≤ padicValRat 43 p2 := hp2_ge1.imp_right (by omega)
            have hneg : ∀ a : ℚ, (a = 0 ∨ 0 ≤ padicValRat 43 a) → (-a = 0 ∨ 0 ≤ padicValRat 43 (-a)) := by
              intro a ha; rcases ha with rfl | h
              · exact Or.inl (by simp)
              · exact Or.inr (by simpa using h)
            have hq1_eq : q1 = ((368 : ℤ) : ℚ) + (-(36 : ℤ) : ℚ) * p1 + p1 * p1 + (-p2) := by
              dsimp only [q1]; push_cast; ring
            have hres := hadd_nn _ _ (hadd_nn _ _ (hadd_nn _ _ (hint 368)
              (hmul_nn _ _ (hneg _ (hint 36)) hp1_0)) (hmul_nn _ _ hp1_0 hp1_0)) (hneg _ hp2_0)
            rw [← hq1_eq] at hres
            exact hres.resolve_left h0
        have htail_ge1 : z ^ 3 + algebraMap ℚ K q2 * z ^ 2 + algebraMap ℚ K q1 * z = 0 ∨
            1 ≤ vPi43 (z ^ 3 + algebraMap ℚ K q2 * z ^ 2 + algebraMap ℚ K q1 * z) := by
          have hadd1 : ∀ x y : K, (x = 0 ∨ 1 ≤ vPi43 x) → (y = 0 ∨ 1 ≤ vPi43 y) →
              x + y = 0 ∨ 1 ≤ vPi43 (x + y) := by
            intro x y hx hy
            by_cases hxy : x + y = 0
            · exact Or.inl hxy
            · right
              rcases hx with rfl | hx1
              · rcases hy with rfl | hy1
                · exact (hxy (by ring)).elim
                · simpa using hy1
              · rcases hy with rfl | hy1
                · simpa using hx1
                · have hge := vPi_add_ge prime_pi43O (by intro h0; rw [h0] at hx1; simp [vPi43, vPi] at hx1)
                    (by intro h0; rw [h0] at hy1; simp [vPi43, vPi] at hy1) hxy
                  change min (vPi43 x) (vPi43 y) ≤ vPi43 (x + y) at hge
                  omega
          have ht3 : z ^ 3 = 0 ∨ 1 ≤ vPi43 (z ^ 3) := by
            right; rw [vPi43, vPi_pow prime_pi43O hz0 3]; change 3 * vPi43 z ≥ 1; rw [hvz]; omega
          have ht2 : algebraMap ℚ K q2 * z ^ 2 = 0 ∨ 1 ≤ vPi43 (algebraMap ℚ K q2 * z ^ 2) := by
            rcases hq2_nn with h0 | hnn
            · exact Or.inl (by simp [h0])
            · by_cases h0 : q2 = 0
              · exact Or.inl (by simp [h0])
              · right
                rw [vPi43, vPi_mul prime_pi43O (algMap_ne_zero h0) (pow_ne_zero 2 hz0),
                  vPi_pow prime_pi43O hz0 2]
                change 1 ≤ vPi43 (algebraMap ℚ K q2) + 2 * vPi43 z
                rw [vPi43_rat h0, hvz]; omega
          have ht1 : algebraMap ℚ K q1 * z = 0 ∨ 1 ≤ vPi43 (algebraMap ℚ K q1 * z) := by
            rcases hq1_nn with h0 | hnn
            · exact Or.inl (by simp [h0])
            · by_cases h0 : q1 = 0
              · exact Or.inl (by simp [h0])
              · right
                rw [vPi43, vPi_mul prime_pi43O (algMap_ne_zero h0) hz0]
                change 1 ≤ vPi43 (algebraMap ℚ K q1) + vPi43 z
                rw [vPi43_rat h0, hvz]; omega
          exact hadd1 _ _ (hadd1 _ _ ht3 ht2) ht1
        have hQval : Polynomial.aeval alpha Q ≠ 0 ∧
            vPi43 (Polynomial.aeval alpha Q) = 2 * padicValRat 43 q0 := by
          rw [hQalpha]
          have hq0K : algebraMap ℚ K q0 ≠ 0 := algMap_ne_zero hq0_le.1
          have hvq0 : vPi43 (algebraMap ℚ K q0) = 2 * padicValRat 43 q0 := vPi43_rat hq0_le.1
          rcases htail_ge1 with h0 | hge1
          · rw [h0, zero_add]; exact ⟨hq0K, hvq0⟩
          · have htne : z ^ 3 + algebraMap ℚ K q2 * z ^ 2 + algebraMap ℚ K q1 * z ≠ 0 := by
              intro h0; rw [h0] at hge1; simp [vPi43, vPi] at hge1
            have hlt : vPi43 (algebraMap ℚ K q0) <
                vPi43 (z ^ 3 + algebraMap ℚ K q2 * z ^ 2 + algebraMap ℚ K q1 * z) := by omega
            have hv := vPi_add_eq_left prime_pi43O hq0K htne hlt
            rw [add_comm] at hv
            exact ⟨hv.1, by rw [vPi43, hv.2]; exact hvq0⟩
        have hFalpha : Polynomial.aeval alpha FCurve = 0 := by
          rw [FCurve, map_mul, qU_eval_alpha, mul_zero]
        have hmul_eq : -(Polynomial.aeval alpha m.V) ^ 2 =
            Polynomial.aeval alpha m.U * Polynomial.aeval alpha Q := by
          have h := congrArg (Polynomial.aeval alpha) hFdiv
          simp only [map_sub, map_pow, map_mul, hFalpha, zero_sub] at h
          exact h
        have hValpha0 : Polynomial.aeval alpha m.V ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide), neg_zero] at hmul_eq
          exact (mul_ne_zero hU hQval.1) hmul_eq.symm
        have hv_eq := congrArg vPi43 hmul_eq
        simp only [vPi43] at hv_eq
        rw [vPi_neg prime_pi43O, vPi_pow prime_pi43O hValpha0 2,
          vPi_mul prime_pi43O hU hQval.1] at hv_eq
        change 2 * vPi43 (Polynomial.aeval alpha m.V) =
          vPi43 (Polynomial.aeval alpha m.U) + vPi43 (Polynomial.aeval alpha Q) at hv_eq
        rw [hQval.2] at hv_eq
        exact ⟨vPi43 (Polynomial.aeval alpha m.V) - padicValRat 43 q0, by linarith⟩

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
