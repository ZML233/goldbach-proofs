import Mathlib
import Conjectures.Erdos.P436.C01Levels
import Conjectures.Erdos.P436.C03Entropy

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Levels.Walk
/-! # The three normalized moves and the finite contradiction

At level j+1 try the downward move, then the upward move. If neither succeeds,
subtract a fraction of the raised and lowered test and renormalize on the
same level. The support radius and cost in State cover every other.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels.Scheme.Inputs

variable {T : Type*} [SMul ℝ T] [Sub T] {M : Scheme T} {p : Params}
variable (H : M.Inputs p) (h : Regular p)
include H h

theorem down {n j : ℕ} {a : T} (s : M.State p n (j+1) a)
    (hv : M.size (M.U a) ≤ p.ratio j / (1 + p.g)) :
    M.State p (n+1) j (((1 + p.g) / p.ratio j) • M.U a) := by
  have hj := Nat.le_of_succ_le s.level
  have hd := h.ratio_pos hj
  have hg : 0 < 1 + p.g := by linarith [h.g_pos]
  have ht := (div_pos hg hd).le
  have hu := H.lower s.legal
  refine ⟨hj, H.weaken (H.scale hu ht) ?_ ?_, ?_, ?_⟩
  · rw [Params.radius_succ]
    linarith [h.xi_nonneg]
  · rw [Params.cost_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.down_cost hj) (zero_le_one.trans (h.cost_ge n))
  · rw [H.size_scale hu ht]
    calc
      _ ≤ (1 + p.g) / p.ratio j * (p.ratio j / (1 + p.g)) :=
        mul_le_mul_of_nonneg_left hv ht
      _ = 1 := by field_simp
  · rw [H.pair_scale _ hu, ← H.recurrence s.legal]
    calc
      _ = (1 + p.g) / p.ratio j * (p.target n * p.D (j+1)) := by
        rw [Params.target_succ, Params.D_succ]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left s.value ht

theorem up {n j : ℕ} {a c : T} (hj : j < p.J)
    (hc : M.test (j+1) (p.radius n + 2*p.ξ) (2*p.cost n) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c)))
    (hv : p.q / 3 < M.size (M.U a))
    (val : p.target (n+1) * p.D (j+1) * (M.size (M.U a) + p.ε) ≤ M.pair (j+1) c) :
    M.State p (n+1) (j+1) ((1 / (M.size (M.U a) + p.ε)) • c) := by
  have hd : 0 < M.size (M.U a) + p.ε := by linarith [h.q_pos, h.eps_nonneg]
  have ht := (one_div_pos.mpr hd).le
  refine ⟨hj, H.weaken (H.scale hc ht) ?_ ?_, ?_, ?_⟩
  · rw [Params.radius_succ]
    linarith [h.xi_nonneg]
  · rw [Params.cost_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.up_cost hv) (zero_le_one.trans (h.cost_ge n))
  · rw [H.size_scale hc ht, one_div, ← div_eq_inv_mul]
    exact (div_le_one hd).2 (e.raised_le (H.nonneg _) h.eps_nonneg)
  · rw [H.pair_scale _ hc, one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ hd).2 val

/-- If the upward move fails, the recurrence bounds the pairing of the correction. -/
theorem correction_pair {n j : ℕ} {a c : T} (hj : j + 1 ≤ p.J)
    (hc : M.test (j+1+1) (p.radius n + 2*p.ξ) (2*p.cost n) c)
    (hv : p.q / 3 < M.size (M.U a))
    (hd : p.ratio j / (1 + p.g) < M.size (M.U a))
    (fail : M.pair (j+1+1) c <
      p.target (n+1) * p.D (j+1+1) * (M.size (M.U a) + p.ε)) :
    M.pair (j+1) (M.U c) ≤ p.target n * p.D (j+1) *
      ((1 - 3 * p.θ / 2) * M.size (M.U a) ^ 2) := by
  rw [← H.recurrence hc]
  refine le_trans fail.le ?_
  calc
    _ = p.target n * p.D (j+1) *
        ((1 + p.g) * p.ratio (j+1) * (M.size (M.U a) + p.ε)) := by
      rw [Params.target_succ, Params.D_succ p (j+1)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.adjacent_bound hv hd)
      (mul_nonneg (h.target_pos _).le (h.D_pos hj).le)

theorem stay {n j : ℕ} {a c : T} (s : M.State p n j a)
    (hc : M.test (j+1) (p.radius n + 2*p.ξ) (2*p.cost n) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c)))
    (hv : p.q / 3 < M.size (M.U a))
    (small : M.pair j (M.U c) ≤ p.target n * p.D j *
      ((1 - 3 * p.θ / 2) * M.size (M.U a) ^ 2)) :
    M.State p (n+1) j ((1 / p.divisor (M.size (M.U a))) • (a - p.θ • M.U c)) := by
  have hv₀ := H.nonneg (M.U a)
  have hv₂ : M.size (M.U a) ≤ 2 := by
    linarith [H.contraction h.eps_nonneg s.legal hc e, s.unit, h.eps_le]
  have hd : 0 < p.divisor (M.size (M.U a)) := by linarith [h.divisor_ge hv₀ hv₂]
  have ht := (one_div_pos.mpr hd).le
  have hA := H.weaken s.legal (show p.radius n ≤ p.radius (n+1) by
    rw [Params.radius_succ]; linarith [h.xi_nonneg]) le_rfl
  have hC := H.weaken (H.lower hc)
    (show p.radius n + 2 * p.ξ + p.ξ ≤ p.radius (n+1) by rw [Params.radius_succ]; linarith)
    le_rfl
  have hsub := H.sub hA (H.scale hC h.theta_pos.le)
  refine ⟨s.level, H.weaken (H.scale hsub ht) le_rfl ?_, ?_, ?_⟩
  · rw [Params.cost_succ]
    calc
      _ = 1 / p.divisor (M.size (M.U a)) * (1 + 6 * p.θ) * p.cost n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.stay_cost hv₀ hv₂)
        (zero_le_one.trans (h.cost_ge n))
  · rw [H.size_scale hsub ht, one_div, ← div_eq_inv_mul, div_le_one hd]
    have hs := h.stay_square (H.nonneg _) s.unit hv e
    rw [← H.size_sub p.θ s.legal hC] at hs
    by_contra! hbad
    have hpos := mul_pos (sub_pos.mpr hbad) (add_pos (hd.trans hbad) hd)
    nlinarith only [hs, hpos]
  · rw [H.pair_scale _ hsub, H.pair_sub p.θ s.legal hC, one_div,
      ← div_eq_inv_mul, le_div_iff₀ hd, Params.target_succ]
    have hpos := mul_pos (h.target_pos n) (h.D_pos s.level)
    calc
      _ = p.target n * p.D j * ((1 + p.g) * p.divisor (M.size (M.U a))) := by ring
      _ ≤ p.target n * p.D j * (1 - p.θ * ((1 - 3 * p.θ / 2) * M.size (M.U a) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h.stay_gain hv) hpos.le
      _ ≤ _ := by linarith only [s.value, mul_le_mul_of_nonneg_left small h.theta_pos.le]

/-- A successful adjacent move or a successful correction at the current level. -/
theorem step {n j : ℕ} {a : T} (hn : n < p.N) (s : M.State p n j a) :
    ∃ i b, M.State p (n+1) i b ∧ i ≤ j + 1 ∧ j ≤ i + 1 := by
  obtain ⟨hj₀, hj⟩ := H.interior h hn.le s
  cases j with
  | zero => omega
  | succ j =>
    by_cases hd : M.size (M.U a) ≤ p.ratio j / (1 + p.g)
    · exact ⟨j, _, H.down h s hd, by omega, le_rfl⟩
    have hv := h.large_of_not_down (Nat.le_of_succ_le s.level) (H.nonneg _) (lt_of_not_ge hd)
    have hr : p.radius n ≤ 3 := by linarith [h.radius_le hn.le]
    obtain ⟨c, hc, e⟩ := H.raise hj₀ hj (h.radius_ge _) hr (h.cost_ge _) (h.cost_le hn.le) s.legal
    by_cases hu : p.target (n+1) * p.D (j+1+1) * (M.size (M.U a) + p.ε) ≤ M.pair (j+1+1) c
    · exact ⟨j+1+1, _, H.up h hj hc e hv hu, le_rfl, by omega⟩
    have small := H.correction_pair h s.level hc hv (lt_of_not_ge hd) (lt_of_not_ge hu)
    exact ⟨j+1, _, H.stay h s hc e hv small, by omega, by omega⟩

/-- Begin at level one and iterate every move while it is needed. -/
theorem iterate {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1)
    (hv : p.δ / 8 ≤ M.pair 1 a) {n : ℕ} (hn : n ≤ p.N) :
    ∃ j b, M.State p n j b := by
  induction n with
  | zero =>
    refine ⟨1, a, Nat.le_trans (by decide : 1 ≤ 2) h.depth, ?_, hu, ?_⟩
    · simpa only [Params.radius_zero, Params.cost_zero] using ha
    · rw [Params.target_zero, Params.D_one]
      convert hv using 1
      have := h.q_pos
      field_simp
  | succ n ih =>
    obtain ⟨j,b,s⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨i,c,t,_,_⟩ := H.step h hn s
    exact ⟨i,c,t⟩

/-- Main finite contradiction for the initial unit test at level one. -/
theorem normalized {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1) :
    M.pair 1 a < p.δ / 8 := by
  by_contra! hv
  obtain ⟨j, b, s⟩ := H.iterate h ha hu hv (le_refl p.N)
  have hj := (H.interior h (le_refl p.N) s).2
  have hmax := H.interior_bound h hj (h.radius_ge _) (h.radius_le (le_refl p.N))
    (h.cost_ge _) (h.cost_descent (le_refl p.N) hj.le) s.legal s.unit
  exact (not_lt_of_ge hmax) ((h.final_target s.level).trans_le s.value)

/-- For a cost-one starting word D, apply the unit result to D/4. -/
theorem initial {d : T} (hd : M.test 1 2 1 d) (hu : M.size d ≤ 4) :
    M.pair 1 d < p.δ / 2 := by
  have ht : 0 ≤ (1:ℝ) / 4 := by norm_num
  have ha : M.test 1 2 1 ((1 / 4 : ℝ) • d) :=
    H.weaken (H.scale hd ht) le_rfl (by norm_num)
  have ha' : M.size ((1 / 4 : ℝ) • d) ≤ 1 := by rw [H.size_scale hd ht]; linarith
  have hval := H.normalized h ha ha'
  rw [H.pair_scale _ hd] at hval
  linarith

end Chowla.Levels.Scheme.Inputs
end
end

-- Chowla.Levels.Criterion
/-! # Applying the finite walk with the estimates of §§A.17–A.18

The final criterion takes the local raising error in the form exp(-z/2)
and the upper-end estimate in the form C exp(-√R). It proves the initial
bound uniformly over the choice of the test. It does not require a bound
at any intermediate level or assume that a move raises the score.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

namespace Large

variable {J : ℕ} {t : ℝ} (h : Large J t)
include h

theorem sqrt_height : Real.sqrt (t ^ 100) = t ^ 50 := by
  rw [show (100:ℕ) = 50 * 2 by decide, pow_mul, Real.sqrt_sq (pow_nonneg h.t_pos.le _)]

/-- The terminal exponential saving absorbs the implied constant and
the inverse of the smallest possible score divisor. -/
theorem terminal_le {R C : ℝ} (hR : t ^ 100 ≤ R) (hC : C ≤ t) :
    C * Real.exp (-Real.sqrt R) ≤ 10 * ((schedule J t).q / 2) ^ J := by
  have ht := h.t_pos
  have hq := h.regular.q_pos
  have hj := h.depth_pos
  have h₁ : 2 * t ≤ Real.sqrt R := by
    calc
      _ ≤ t ^ 2 := by nlinarith [h.t_bound]
      _ ≤ t ^ 50 := pow_le_pow_right₀ h.t_one (by decide)
      _ = _ := h.sqrt_height.symm
      _ ≤ _ := Real.sqrt_le_sqrt hR
  have h₂ : t / (3200 * (J : ℝ) ^ 2) ≤ t := by
    apply div_le_self ht.le
    linarith [one_le_pow₀ h.depth_one (n := 2)]
  have h₃ : (2 / (schedule J t).q) ^ J ≤ Real.exp t := by
    have hh := h.power_upper.trans_le (Real.exp_le_exp.mpr h₂)
    linarith [show 0 ≤ (2 / (schedule J t).q) ^ J by positivity]
  calc
    _ ≤ Real.exp t * Real.exp (-Real.sqrt R) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
    _ ≤ Real.exp (-t) := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    _ ≤ ((schedule J t).q / 2) ^ J := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      calc
        1 = ((schedule J t).q / 2) ^ J * (2 / (schedule J t).q) ^ J := by
          rw [← mul_pow, div_mul_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0), div_self hq.ne', one_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

end Large

namespace Scheme

variable {T : Type*} [SMul ℝ T] [Sub T] (M : Scheme T)

/-- The local hypotheses in the convention of the manuscript. In the complex
setting the absolute error of the real part in the second summand is
bounded by the absolute error of the full pairing. -/
structure Estimates (J : ℕ) (δ z R C : ℝ) : Prop extends M.Rules (δ ^ 10) where
  raise {j : ℕ} {r k : ℝ} {a : T} :
    1 ≤ j → j < J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test j r k a →
    ∃ c : T, M.test (j+1) (r + 2 * δ ^ 10) (2*k) c ∧
      |M.size c ^ 2 - M.size (M.U a) ^ 2| +
      |M.cross a (M.U c) - M.size (M.U a) ^ 2| +
      max 0 (M.size (M.U c) ^ 2 - M.size (M.U a) ^ 2) ≤ Real.exp (-z / 2)
  low {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test 0 r k a →
    M.pair 0 a ≤ 10 * M.size a
  terminal {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test J r k a →
    M.size a ≤ 1 → M.pair J a ≤ C * Real.exp (-Real.sqrt R)

namespace Estimates

variable {M : Scheme T} {J : ℕ} {δ z R C : ℝ}

/-- Translate the analytic estimates to the exact scales of the walk. -/
theorem inputs (H : M.Estimates J δ z R C) (h : Large J (1 / δ))
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ) :
    M.Inputs (schedule J (1 / δ)) := by
  let p := schedule J (1 / δ)
  have hw : p.ξ = δ ^ 10 := by simp [p, schedule]
  have hk : p.K = Real.exp (Real.sqrt z) := by rw [hz, h.sqrt_height]; rfl
  have he : Real.exp (-z / 2) = p.ε ^ 2 := by
    change Real.exp (-z / 2) = Real.exp (-((1 / δ) ^ 100 / 4)) ^ 2
    rw [← Real.exp_nat_mul, hz]
    apply congrArg Real.exp
    push_cast
    ring
  refine { toRules := ?_, raise := ?_, low := ?_, terminal := ?_ }
  · change M.Rules p.ξ
    rw [hw]
    exact H.toRules
  · intro j r k a hj hj' hr hr' hk₀ hk' ha
    obtain ⟨c,hc,e⟩ := H.raise hj hj' hr hr' hk₀ (hk'.trans_eq hk) ha
    refine ⟨c, ?_, RaiseBound.of_sum (e.trans_eq he)⟩
    change M.test (j+1) (r + 2 * p.ξ) (2*k) c
    rw [hw]
    exact hc
  · intro r k a hr hr' hk₀ hk' ha
    exact H.low hr hr' hk₀ (hk'.trans_eq hk) ha
  · intro r k a hr hr' hk₀ hk' ha hu
    exact (H.terminal hr hr' hk₀ (hk'.trans_eq hk) ha hu).trans
      (h.terminal_le (hz.symm.le.trans hR) hC)

/-- The normalized starting test of §A.18 cannot attain δ/8. -/
theorem normalized (H : M.Estimates J δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1) :
    M.pair 1 a < δ / 8 := by
  have h : Large J (1 / δ) := ⟨hJ, hδ⟩
  simpa only [schedule, one_div, inv_inv] using
    (H.inputs h hz hR hC).normalized h.regular ha hu

/-- Finite form of the contradiction at level one, before dividing D by four. -/
theorem initial (H : M.Estimates J δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : T} (hd : M.test 1 2 1 d) (hu : M.size d ≤ 4) :
    M.pair 1 d < δ / 2 := by
  have h : Large J (1 / δ) := ⟨hJ, hδ⟩
  simpa only [schedule, one_div, inv_inv] using
    (H.inputs h hz hR hC).initial h.regular hd hu

end Estimates
end Scheme
end Chowla.Levels
end
end

-- Chowla.Levels.Harmonic
noncomputable section
noncomputable section
open Function

namespace Chowla.Levels.Harmonic

def term (a b : ℕ → ℂ) (n : ℕ) : ℝ :=
  ((a n).re * (b n).re + (a n).im * (b n).im) / (n : ℝ)

def cross (a b : ℕ → ℂ) : ℝ := ∑' n, term a b n

def size (a : ℕ → ℂ) : ℝ := Real.sqrt (cross a a)

theorem size_nonneg (a : ℕ → ℂ) : 0 ≤ size a := Real.sqrt_nonneg _

theorem term_nonneg (a : ℕ → ℂ) (n : ℕ) : 0 ≤ term a a n := by
  unfold term
  exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Nat.cast_nonneg _)

theorem size_sq (a : ℕ → ℂ) : size a ^ 2 = cross a a :=
  Real.sq_sqrt (tsum_nonneg (term_nonneg a))

theorem size_scale (a : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t) : size (t • a) = t * size a := by
  have h : cross (t • a) (t • a) = t ^ 2 * cross a a := by
    rw [cross, cross, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [term, Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [size, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  rfl

theorem summable_term {a : ℕ → ℂ} (ha : HasFiniteSupport a) (b : ℕ → ℂ) :
    Summable (term a b) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [term, hz])

theorem size_sub {a b : ℕ → ℂ} (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    size (a - t • b) ^ 2 = size a ^ 2 - 2 * t * cross a b + t ^ 2 * size b ^ 2 := by
  have h₁ := summable_term ha a
  have h₂ := (summable_term ha b).mul_left (2*t)
  have h₃ := (summable_term hb b).mul_left (t^2)
  simp only [size_sq, cross]
  rw [← tsum_mul_left, ← tsum_mul_left, ← h₁.tsum_sub h₂, ← (h₁.sub h₂).tsum_add h₃]
  refine tsum_congr fun n => ?_
  simp only [term, Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

theorem pairing_scale (f : ℕ → ℂ) (a : ℕ → ℂ) (t : ℝ) :
    pairing f (t • a) = t * pairing f a := by
  rw [pairing, pairing, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem pairing_sub (f : ℕ → ℂ) {a b : ℕ → ℂ}
    (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    pairing f (a - t • b) = pairing f a - t * pairing f b := by
  have h₁ := Band.summable_pairing f ha
  have h₂ := (Band.summable_pairing f hb).mul_left t
  unfold pairing
  rw [← tsum_mul_left, ← h₁.tsum_sub h₂]
  refine tsum_congr fun n => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, map_sub, map_mul, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

abbrev Tests := ℕ → ℝ → ℝ → (ℕ → ℂ) → Prop

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

structure Closed (D : Tests) (P : Finset ℕ) (ξ : ℝ) : Prop where
  finite {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} : D j r k a → HasFiniteSupport a
  weaken {j : ℕ} {r r' k k' : ℝ} {a : ℕ → ℂ} : D j r k a → r ≤ r' → k ≤ k' → D j r' k' a
  scale {j : ℕ} {r k t : ℝ} {a : ℕ → ℂ} :
    D j r k a → 0 ≤ t → D j r (t*k) (t • a)
  sub {j : ℕ} {r k l : ℝ} {a b : ℕ → ℂ} :
    D j r k a → D j r l b → D j r (k+l) (a-b)
  lower {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} :
    D (j+1) r k a → D j (r+ξ) (3*k) (Band.U P a)

def model (D : Tests) (P Q : Finset ℕ) : Scheme (ℕ → ℂ) where
  test := D
  U := Band.U P
  size := size
  cross := cross
  pair j := pairing (Band.F P (Band.mark Q) j)

theorem Closed.rules {D : Tests} {P Q : Finset ℕ} {ξ : ℝ} (H : Closed D P ξ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q) (hact : Acts P) :
    (model D P Q).Rules ξ where
  nonneg := size_nonneg
  weaken := H.weaken
  scale := H.scale
  sub := H.sub
  size_scale _ ht := size_scale _ ht
  size_sub t ha hb := size_sub (H.finite ha) (H.finite hb) t
  pair_scale t _ := pairing_scale _ _ t
  pair_sub t ha hb := pairing_sub _ (H.finite ha) (H.finite hb) t
  lower := H.lower
  recurrence ha := Band.recurrence hact hp hq hd _ (H.finite ha)

end Chowla.Levels.Harmonic
end
end

-- Chowla.Levels.Endpoints
noncomputable section
noncomputable section
open Function

namespace Chowla.Levels

open Band

structure Window (S : Finset ℕ) (D : ℕ) : Prop where
  positive : ∀ n ∈ S, 0 < n
  ratio : ∀ n ∈ S, ∀ m ∈ S, n ≤ D * m

namespace Window
variable {S : Finset ℕ} {D : ℕ} (h : Window S D)
include h

theorem multiples {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n : ℝ) ≤ (D : ℝ) / (d : ℝ) := by
  let T := S.filter (fun n => d ∣ n)
  have heq : (∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n : ℝ)) =
      ∑ n ∈ T, 1 / (n : ℝ) := by simp [T, Finset.sum_filter, ite_div]
  rw [heq]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [T, hS]
    positivity
  let m := S.min' hS
  have hm : m ∈ S := S.min'_mem _
  have hmpos := h.positive m hm
  have hcard : T.card ≤ D * m / d := by
    have hsub : Set.MapsTo (fun n : ℕ => n / d) (T : Set ℕ)
        (Finset.Icc 1 (D * m / d)) := by
      intro n hn
      obtain ⟨hn',hdn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h.positive n hn') hdn) hd,
        Nat.div_le_div_right (h.ratio n hn' m hm)⟩
    have hinj : Set.InjOn (fun n : ℕ => n / d) (T : Set ℕ) := by
      intro n hn n' hn' he
      have hh := congrArg (fun m : ℕ => d*m) he
      change d * (n / d) = d * (n' / d) at hh
      rwa [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2,
        Nat.mul_div_cancel' (Finset.mem_filter.mp hn').2] at hh
    simpa using Finset.card_le_card_of_injOn (fun n : ℕ => n / d) hsub hinj
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmpos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ∑ _n ∈ T, 1 / (m:ℝ) := by
      refine Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le hm' ?_
      exact_mod_cast S.min'_le n (Finset.mem_filter.mp hn).1
    _ = (T.card : ℝ) / (m:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hm' hd']
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hcard

theorem harmonic : ∑ n ∈ S, 1 / (n:ℝ) ≤ (D:ℝ) := by
  simpa using h.multiples (d := 1) Nat.one_pos

private theorem pair_marks {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0) / (n:ℝ)) ≤
      (D:ℝ) * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
        (if p = q then (D:ℝ) * (1 / (p:ℝ)) else 0) := by
  by_cases hne : p = q
  · subst q
    have hpos : 0 ≤ (D:ℝ) * (1 / (p:ℝ)) * (1 / (p:ℝ)) := by positivity
    calc
      _ = ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        split <;> simp
      _ ≤ (D:ℝ) / (p:ℝ) := h.multiples hp.pos
      _ ≤ _ := by
        simp only [ite_true, mul_one_div] at hpos ⊢
        exact le_add_of_nonneg_left hpos
  · have hc := (Nat.coprime_primes hp hq).2 hne
    calc
      _ = ∑ n ∈ S, (if p*q ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun hh => ⟨(dvd_mul_right _ _).trans hh, (dvd_mul_left _ _).trans hh⟩,
            fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
        by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [hiff, hp', hq']
      _ ≤ (D:ℝ) / ((p*q:ℕ):ℝ) := h.multiples (Nat.mul_pos hp.pos hq.pos)
      _ = _ := by simp only [Nat.cast_mul, div_mul_eq_div_div, ite_eq_right hne, add_zero, mul_one_div]

theorem second_moment {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) ≤
      (mass Q)⁻¹ ^ 2 * ((D:ℝ) * mass Q * mass Q + (D:ℝ) * mass Q) := by
  let f (p n : ℕ) := if p ∣ n then (1:ℝ) else 0
  have hexp (n : ℕ) : mark Q n ^ 2 / (n:ℝ) =
      (mass Q)⁻¹ ^ 2 * (∑ p ∈ Q, ∑ q ∈ Q, f p n * f q n / (n:ℝ)) := by
    unfold mark f
    rw [mul_pow, sq (∑ p ∈ Q, _), Finset.sum_mul_sum, mul_div_assoc]
    simp only [Finset.sum_div]
  simp_rw [hexp]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ = ∑ p ∈ Q, ∑ q ∈ Q, ∑ n ∈ S, f p n * f q n / (n:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ Q, ∑ q ∈ Q, ((D:ℝ) * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
          (if p = q then (D:ℝ) * (1 / (p:ℝ)) else 0)) := by
      exact Finset.sum_le_sum fun p hp =>
        Finset.sum_le_sum fun q hq' => h.pair_marks (hq p hp) (hq q hq')
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · unfold mass
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
      · unfold mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]

theorem mark_sq_le {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) ≤ (D:ℝ) * (3/2) := by
  have hpos : 0 < mass Q := by linarith
  refine le_trans (h.second_moment hq) ?_
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (D:ℝ) * mass Q by positivity)]

end Window

namespace Harmonic

def Supported (a : ℕ → ℂ) (D : ℕ) : Prop :=
  ∃ S : Finset ℕ, Window S D ∧ ∀ n, n ∉ S → a n = 0

theorem finite_of_supported {a : ℕ → ℂ} {D : ℕ} (ha : Supported a D) :
    HasFiniteSupport a := by
  obtain ⟨S,_,hs⟩ := ha
  exact Set.Finite.subset S.finite_toSet fun n hn => by_contra fun hu => hn (hs n hu)

theorem size_eq_sum {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    size a ^ 2 = ∑ n ∈ S, term a a n := by
  rw [size_sq, cross]
  exact tsum_eq_sum fun n hn => by simp [term, ha n hn]

theorem size_le_four {a : ℕ → ℂ} (ha : Supported a 16) (hu : ∀ n, ‖a n‖ ≤ 1) :
    size a ≤ 4 := by
  obtain ⟨S,h,hs⟩ := ha
  have he : size a ^ 2 ≤ 16 := by
    rw [size_eq_sum hs]
    refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => 1 / (n:ℝ)) ?_) ?_
    · intro n _
      rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hu n)) (Nat.cast_nonneg _)
    · simpa using h.harmonic
  nlinarith

theorem pairing_sq_le (f : ℕ → ℂ) {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    pairing f a ^ 2 ≤ (∑ n ∈ S, ‖f n‖ ^ 2 / (n:ℝ)) * size a ^ 2 := by
  rw [pairing, tsum_eq_sum (s := S) (fun n hn => by simp [ha n hn]), size_eq_sum ha]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
    (fun n _ => term_nonneg _ n) ?_
  intro n _
  rw [term, div_pow, div_mul_div_comm, sq (n:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← mul_pow,
    ← Complex.norm_conj (a n), ← norm_mul, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

theorem low {P Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q)
    {a : ℕ → ℂ} (ha : Supported a 64) :
    pairing (F P (mark Q) 0) a ≤ 10 * size a := by
  obtain ⟨S,h,hs⟩ := ha
  have he : (∑ n ∈ S, ‖F P (mark Q) 0 n‖ ^ 2 / (n:ℝ)) ≤ 100 := by
    calc
      _ ≤ ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) := by
        refine Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right ?_ (by positivity)
        rw [F_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (signalAt_bound _))
      _ ≤ _ := by
        have h₂ := h.mark_sq_le hq hm
        norm_num at h₂
        linarith
  have hh := (pairing_sq_le (F P (mark Q) 0) hs).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  by_contra! hb
  have hpos : 0 ≤ 10 * size a := mul_nonneg (by norm_num) (size_nonneg _)
  nlinarith only [hh, mul_pos (sub_pos.mpr hb) (add_pos_of_pos_of_nonneg (hpos.trans_lt hb) hpos)]

end Harmonic
end Chowla.Levels
end
end

-- Chowla.Levels.Windows
noncomputable section
noncomputable section

namespace Chowla.Levels.Harmonic

def InWindow (y r : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, a n ≠ 0 → y ≤ (n:ℝ) * (2:ℝ) ^ r ∧ (n:ℝ) ≤ y * (2:ℝ) ^ r

namespace InWindow

variable {y r r' : ℝ} {a b : ℕ → ℂ}

theorem finite (h : InWindow y r a) : Function.HasFiniteSupport a := by
  refine Set.Finite.subset (Finset.Iic ⌈y * (2:ℝ) ^ r⌉₊).finite_toSet fun n hn => ?_
  apply Finset.mem_Iic.mpr
  exact_mod_cast ((h n hn).2.trans (Nat.le_ceil _))

theorem supported (h : InWindow y r a) (hy : 0 < y) {m : ℕ}
    (hm : (2:ℝ) ^ r ≤ (m:ℝ)) : Supported a (m ^ 2) := by
  classical
  let S := (show (Function.support a).Finite from h.finite).toFinset
  have hs (n : ℕ) : n ∈ S ↔ a n ≠ 0 := by simp [S]
  refine ⟨S, ⟨?_,?_⟩, ?_⟩
  · intro n hn
    have hl := (h n ((hs n).mp hn)).1
    by_contra! hzero
    have hn' : n = 0 := by omega
    simp [hn'] at hl
    exact (not_le.mpr hy) hl
  · intro n hn k hk
    have hr : (n:ℝ) ≤ (k:ℝ) * ((m:ℝ) ^ 2) := by
      calc
        _ ≤ y * (2:ℝ) ^ r := (h n ((hs n).mp hn)).2
        _ ≤ ((k:ℝ) * (2:ℝ) ^ r) * (2:ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (h k ((hs k).mp hk)).1 (by positivity)
        _ = (k:ℝ) * ((2:ℝ) ^ r) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
    rw [mul_comm]
    exact_mod_cast hr
  · intro n hn
    exact of_not_not (fun hne => hn ((hs n).mpr hne))

theorem supported16 (h : InWindow y 2 a) (hy : 0 < y) : Supported a 16 := by
  simpa using h.supported hy (m := 4) (by norm_num)

theorem supported64 (h : InWindow y r a) (hy : 0 < y) (hr : r ≤ 3) : Supported a 64 := by
  have he : (2:ℝ) ^ r ≤ (8:ℕ) := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr)
    norm_num
  simpa using h.supported hy he

theorem mono (h : InWindow y r a) (hy : 0 < y) (hr : r ≤ r') : InWindow y r' a := by
  intro n hn
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr
  exact ⟨(h n hn).1.trans (mul_le_mul_of_nonneg_left he (by positivity)),
    (h n hn).2.trans (mul_le_mul_of_nonneg_left he hy.le)⟩

theorem scale (h : InWindow y r a) (t : ℝ) : InWindow y r (t • a) := by
  intro n hn
  apply h n
  intro hz
  exact hn (by simp [hz])

theorem sub (ha : InWindow y r a) (hb : InWindow y r b) : InWindow y r (a-b) := by
  intro n hn
  by_cases h : a n = 0
  · exact hb n (fun hb => hn (by simp [h,hb]))
  · exact ha n h

theorem lower {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {P : Finset ℕ} {z ξ : ℝ} (h : InWindow z r a)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hcent : ∀ p ∈ P, z ≤ (p:ℝ) * y ∧ (p:ℝ) * y ≤ z * (2:ℝ) ^ ξ)
    (hy : 0 < y) (hξ : 0 ≤ ξ) : InWindow y (r+ξ) (Band.U P a) := by
  intro n hn
  have hhit : ∃ p ∈ P, a (p*n) ≠ 0 := by
    by_contra! hm
    apply hn
    exact Finset.sum_eq_zero fun p hmem => by rw [hm p hmem, smul_zero, smul_zero]
  obtain ⟨p,hmem,ha⟩ := hhit
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (hp p hmem).pos
  obtain ⟨hl,hu⟩ := h _ ha
  rw [Nat.cast_mul] at hl hu
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  constructor
  · apply le_of_mul_le_mul_left _ hp₀
    calc
      _ ≤ z * (2:ℝ) ^ ξ := (hcent p hmem).2
      _ ≤ ((p:ℝ) * n * (2:ℝ) ^ r) * (2:ℝ) ^ ξ :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hp₀
    calc
      _ ≤ z * (2:ℝ) ^ r := hu
      _ ≤ (p:ℝ) * y * (2:ℝ) ^ r := mul_le_mul_of_nonneg_right (hcent p hmem).1 (by positivity)
      _ ≤ (p:ℝ) * y * (2:ℝ) ^ r * (2:ℝ) ^ ξ :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hξ)
      _ = _ := by ring

end InWindow

def center (Z B : ℝ) (j : ℕ) : ℝ := Z / B * B ^ j

theorem center_pos {Z B : ℝ} (hZ : 0 < Z) (hB : 0 < B) (j : ℕ) :
    0 < center Z B j := by unfold center; positivity

theorem center_succ {Z B : ℝ} (hB : 0 < B) (j : ℕ) :
    center Z B (j+1) = Z * B ^ j := by
  rw [center, pow_succ]
  field_simp

theorem center_shift (Z B : ℝ) (j : ℕ) :
    center Z B (j+1) = B * center Z B j := by
  rw [center, center, pow_succ]
  ring

abbrev Cost := ℕ → ℝ → (ℕ → ℂ) → Prop

structure CostRules {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (cost : Cost) (P : Finset ℕ) : Prop where
  mono {j : ℕ} {k k' : ℝ} {a : ℕ → ℂ} : cost j k a → k ≤ k' → cost j k' a
  scale {j : ℕ} {k t : ℝ} {a : ℕ → ℂ} :
    cost j k a → 0 ≤ t → cost j (t*k) (t • a)
  sub {j : ℕ} {k l : ℝ} {a b : ℕ → ℂ} :
    cost j k a → cost j l b → cost j (k+l) (a-b)
  lower {j : ℕ} {k : ℝ} {a : ℕ → ℂ} : cost (j+1) k a → cost j (3*k) (Band.U P a)
  unit {a : ℕ → ℂ} : cost 1 1 a → ∀ n, ‖a n‖ ≤ 1

def tests (cost : Cost) (Z B : ℝ) : Tests :=
  fun j r k a => InWindow (center Z B j) r a ∧ cost j k a

theorem CostRules.closed {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {cost : Cost} {P : Finset ℕ} {Z B ξ : ℝ} (H : CostRules cost P)
    (hZ : 0 < Z) (hB : 0 < B) (hξ : 0 ≤ ξ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hband : ∀ p ∈ P, B ≤ (p:ℝ) ∧ (p:ℝ) ≤ B * (2:ℝ) ^ ξ) :
    Closed (tests cost Z B) P ξ where
  finite ha := ha.1.finite
  weaken ha hr hk := ⟨ha.1.mono (center_pos hZ hB _) hr, H.mono ha.2 hk⟩
  scale ha ht := ⟨ha.1.scale _, H.scale ha.2 ht⟩
  sub ha hb := ⟨ha.1.sub hb.1, H.sub ha.2 hb.2⟩
  lower := by
    intro j r k a ha
    have hc := center_pos hZ hB j
    refine ⟨ha.1.lower hp ?_ hc hξ, H.lower ha.2⟩
    intro p hmem
    rw [center_shift]
    refine ⟨mul_le_mul_of_nonneg_right (hband p hmem).1 hc.le, ?_⟩
    calc
      _ ≤ B * (2:ℝ) ^ ξ * center Z B j :=
        mul_le_mul_of_nonneg_right (hband p hmem).2 hc.le
      _ = _ := by ring

end Chowla.Levels.Harmonic
end
end

-- Chowla.CentralLift.Basic
/-! # Local comparison data for a central lift

The scalar frame supplies positions and the prime band. The additional
relation records an integral horizontal constant and central coefficients
in the variable Mt. A branch is a composed path with one extra dilation.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

abbrev Hor (ι : Type*) := ι → ℤ

structure Scheme (α ι : Type*) where
  pos : Frame α
  base : ℝ
  limit : ℝ
  grow : ℝ → ℝ
  base_ge : 1/10 ≤ base
  grows : ∀ ⦃C⦄, 0 ≤ C → C ≤ grow C
  monotone : Monotone grow
  Comp : ℝ → Pt α → Pt α → Hor ι → Coeff → Prop
  degree : ∀ ⦃C u v c D⦄, Comp C u v c D → Degree pos.d D
  location : ∀ ⦃C u v c D⦄, Comp C u v c D → |pos.loc u - pos.loc v| ≤ C*pos.Q
  extend : ∀ ⦃C R u v c D⦄, Comp C u v c D → C ≤ R → Comp R u v c D
  reverse : ∀ ⦃C u v c D⦄, Comp C u v c D → Comp C v u (-c) (-D)
  Branch : ℝ → Pt α → Pt α → ℕ → Hor ι → Prop
  palette : ℝ → Pt α → Pt α → Finset (Hor ι)
  J : ℕ
  J₀ : ℕ
  colors : ∀ ⦃C u v a c⦄, C ≤ limit → Branch C u v a c → c ∈ palette C u v
  color_cap : ∀ ⦃C⦄, C ≤ limit → ∀ u v, (palette C u v).card ≤ J
  initial_cap : ∀ u v, (palette base u v).card ≤ J₀
  two : ∀ ⦃C⦄ ⦃u v a : Pt α⦄ ⦃c e D B⦄, C ≤ limit →
    u.2 ∈ pos.P → v.2 ∈ pos.P → a.2 ∈ pos.P →
    Comp C u a c D → Comp C v a e B → Branch C u v a.2 (c-e)
  three : ∀ ⦃C x x' y y' p q r s c e f D B A⦄, C ≤ limit →
    p ∈ pos.P → q ∈ pos.P → r ∈ pos.P → s ∈ pos.P →
    Comp C (x,p) (y,q) c D → Comp C (x',p) (y',q) e B →
    Comp C (x,r) (x',s) f A → Branch C (y,r) (y',s) p (f-c+e)
  descend : ∀ ⦃C u v a b c⦄, C ≤ limit → a ∈ pos.P → b ∈ pos.P → a ≠ b →
    Branch C u v a c → Branch C u v b c → ∃ e D, Comp (grow C) u v e D

namespace Scheme

variable {α ι : Type*} (G : Scheme α ι) {C R : ℝ} {u v : Pt α}

abbrev P := G.pos.P
abbrev Q := G.pos.Q
abbrev X := G.pos.X
abbrev N := G.pos.N
abbrev loc := G.pos.loc
abbrev weak := G.pos.weak
abbrev cutoff := G.pos.cutoff
abbrev threshold := G.pos.threshold
abbrev Small (C : ℝ) := C ≤ G.limit
abbrev outer (C : ℝ) := G.grow (G.grow C)
abbrev initial := G.grow G.base
abbrev occupancy := G.J * width G.limit

def D (C : ℝ) (u v : Pt α) : Prop := ∃ c A, G.Comp C u v c A

def Cluster (C : ℝ) (S : Finset (Pt α)) : Prop :=
  (∀ z ∈ S, z.2 ∈ G.P) ∧ ∀ u ∈ S, ∀ v ∈ S, G.D C u v

def Respects (E : Edges α) : Prop :=
  G.pos.Respects E ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E x y → G.D G.base (x,p) (y,q)

lemma labelling {E : Edges α} (h : G.Respects E) : Labelling E G.P := G.pos.labelling h.1

lemma D_loc (h : G.D C u v) : |G.loc u - G.loc v| ≤ C*G.Q := by
  obtain ⟨_,_,h⟩ := h
  exact G.location h

lemma symm (h : G.D C u v) : G.D C v u := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,G.reverse h⟩

lemma D_mono (h : G.D C u v) (hle : C ≤ R) : G.D R u v := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,G.extend h hle⟩

lemma cluster_mono {S T : Finset (Pt α)} (h : G.Cluster C S) (ht : T ⊆ S) :
    G.Cluster C T := ⟨fun z hz => h.1 z (ht hz),fun _ hu _ hv => h.2 _ (ht hu) _ (ht hv)⟩

lemma thin_cluster {S : Finset (Pt α)} (hc : G.Cluster C S) : Thin S (width C) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · intro p
    simp
  exact G.pos.thin_loc S (G.loc z) hc.1 fun u hu => G.D_loc (hc.2 u hu z hz)

lemma le_grow (hC : 0 ≤ C) : C ≤ G.grow C := G.grows hC
lemma grow_nonneg (hC : 0 ≤ C) : 0 ≤ G.grow C := hC.trans (G.grows hC)
lemma le_outer (hC : 0 ≤ C) : C ≤ G.outer C := (G.grows hC).trans (G.grows (G.grow_nonneg hC))
lemma outer_mono (h : C ≤ R) : G.outer C ≤ G.outer R := G.monotone (G.monotone h)
lemma small_mono (h : C ≤ R) (hs : G.Small R) : G.Small C := h.trans hs

variable [Fintype α]
abbrev pool := G.pos.pool
abbrev window := G.pos.window

end Scheme
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Comparison
/-! # Many common neighbours and the exceptional-label bound -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι) {C : ℝ} {u v : Pt α} {p : ℕ}

def branches (C : ℝ) (u v : Pt α) := F.P.filter fun a => ∃ c, F.Branch C u v a c

/-- If descent fails, distinct dilations have disjoint sets of colours. -/
theorem branch_cap (hs : F.Small C) (h : ¬F.D (F.grow C) u v) :
    (F.branches C u v).card ≤ F.J := by
  let f (a : ℕ) := if h : ∃ c, F.Branch C u v a c then h.choose else (0 : Hor ι)
  have hf (a) (ha : a ∈ F.branches C u v) : F.Branch C u v a (f a) := by
    have hh := (mem_filter.mp ha).2
    unfold f
    rw [dite_eq_left hh]
    exact hh.choose_spec
  apply le_trans _ (F.color_cap hs u v)
  refine card_le_card_of_injOn f (fun a ha => F.colors hs (hf a ha)) ?_
  intro a ha b hb he
  by_contra hne
  have he' := hf a ha
  rw [he] at he'
  exact h (F.descend hs (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne he' (hf b hb))

/-- More than J times the local occupancy gives a descended comparison. -/
theorem common (hs : F.Small C) (hu : u.2 ∈ F.P) (hv : v.2 ∈ F.P)
    {S : Finset (Pt α)} (hsize : F.occupancy < S.card)
    (hp : ∀ a ∈ S, a.2 ∈ F.P) (ha : ∀ a ∈ S, F.D C u a) (hb : ∀ a ∈ S, F.D C v a) :
    F.D (F.grow C) u v := by
  by_contra hbad
  have hmap (a : Pt α) (h : a ∈ S) : a.2 ∈ F.branches C u v := by
    obtain ⟨c,A,hA⟩ := ha a h
    obtain ⟨e,B,hB⟩ := hb a h
    exact mem_filter.mpr ⟨hp _ h,_,F.two hs hu hv (hp _ h) hA hB⟩
  have hl := F.pos.thin_loc S (F.loc u) hp (fun a h => F.D_loc (F.symm (ha a h)))
  apply hsize.not_ge
  apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) hmap (width C)
    (fun r _ => hl r)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (F.branch_cap hs hbad) (width_mono hs)

theorem between [DecidableEq α] {S T : Finset (Pt α)} (hs : F.Small C)
    (hS : F.Cluster C S) (hT : F.Cluster C T) (h : F.occupancy < (S ∩ T).card)
    (hu : u ∈ S) (hv : v ∈ T) : F.D (F.grow C) u v :=
  F.common hs (hS.1 _ hu) (hT.1 _ hv) h
    (fun a ha => hS.1 a (mem_inter.mp ha).1)
    (fun a ha => hS.2 _ hu a (mem_inter.mp ha).1)
    (fun a ha => hT.2 _ hv a (mem_inter.mp ha).2)

/-- A square with input coordinates x,x', output positions u,v, and
three controlled sides. The transport labels are p,q on each row. -/
def Corner (C : ℝ) (p : ℕ) (u v : Pt α) : Prop :=
  p ∈ F.P ∧ u.2 ∈ F.P ∧ v.2 ∈ F.P ∧
    ∃ q ∈ F.P, ∃ x x' : α, F.D C (x,p) (u.1,q) ∧
      F.D C (x',p) (v.1,q) ∧ F.D C (x,u.2) (x',v.2)

lemma corner_loc (h : F.Corner C p u v) :
    |F.loc u - F.loc v| ≤ (6*C)*F.Q := by
  obtain ⟨hp, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  let a := F.loc (x,u.2) - F.loc (y,v.2)
  let b := F.loc (x,p) - F.loc (u.1,q)
  let c := F.loc (y,p) - F.loc (v.1,q)
  have hC : 0 ≤ C*F.Q := (abs_nonneg _).trans (F.D_loc hxu)
  have hscaled (d : ℕ) (hd : d ∈ F.P) (z : ℝ) (hz : |z| ≤ C*F.Q) :
      |d * z| ≤ 2*F.Q * (C*F.Q) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (F.pos.band d hd).2 hz (abs_nonneg _) (by have := F.pos.Qpos; positivity)
  have hid : (q : ℝ) * (F.loc u - F.loc v) = p*a - u.2*b + v.2*c := by
    unfold a b c loc Frame.loc
    dsimp only
    ring
  apply le_of_mul_le_mul_left _ F.pos.Qpos
  calc
    _ ≤ (q : ℝ) * |F.loc u - F.loc v| :=
      mul_le_mul_of_nonneg_right (F.pos.band q hq).1 (abs_nonneg _)
    _ = |(p : ℝ)*a - u.2*b + v.2*c| := by rw [← hid, abs_mul, Nat.abs_cast]
    _ ≤ |(p : ℝ)*a| + |(u.2 : ℝ)*b| + |(v.2 : ℝ)*c| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) :=
      (add_le_add) (add_le_add (hscaled p hp a (F.D_loc hxy)) (hscaled _ hu b (F.D_loc hxu)))
        (hscaled _ hv c (F.D_loc hyv))
    _ = _ := by ring

lemma corner_branch (hs : F.Small C) (h : F.Corner C p u v) :
    p ∈ F.branches C u v := by
  obtain ⟨hp,hu,hv,q,hq,x,y,⟨c,D,hD⟩,⟨e,A,hA⟩,⟨f,B,hB⟩⟩ := h
  exact mem_filter.mpr ⟨hp,_,F.three hs hp hq hu hv hD hA hB⟩

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Witness
/-! # Witnesses to failure of movement along an edge

Rows are (input vertex, output vertex, carried prime label). The two
counts are defined on the larger set of all geometrically allowed
arcs, independently of the chosen subgraph.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift

namespace Scheme

variable {α ι : Type*} (F : Scheme α ι) {C : ℝ}
variable {p q r s : ℕ} {x y x' y' : α}

def Failed (C : ℝ) (p q : ℕ) (a b : Row α) : Prop :=
  F.D C (a.1,p) (a.2.1,q) ∧ F.D C (b.1,p) (b.2.1,q) ∧
  F.D C (a.1,a.2.2) (b.1,b.2.2) ∧ ¬F.D (F.grow C) (a.2.1,a.2.2) (b.2.1,b.2.2)

lemma failed_corner (hp : p ∈ F.P) (hq : q ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (h : F.Failed C p q (x,y,r) (x',y',s)) : F.Corner C p (y,r) (y',s) :=
  ⟨hp,hr,hs,q,hq,x,x',h.1,h.2.1,h.2.2.1⟩

variable [Fintype α]

def rows := (univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P

def allowed (C : ℝ) :=
  ((univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P ×ˢ F.P).filter
    fun e => F.D C (e.1,e.2.2.1) (e.2.1,e.2.2.2)

@[simp] theorem mem_rows : (x,y,r) ∈ F.rows ↔ r ∈ F.P := by simp [rows]

@[simp] theorem mem_allowed : (x,y,p,q) ∈ F.allowed C ↔
    p ∈ F.P ∧ q ∈ F.P ∧ F.D C (x,p) (y,q) := by simp [allowed, and_assoc]

def first (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α) :=
  F.rows.filter fun a => F.Failed C e.2.2.1 e.2.2.2 (e.1,e.2.1,r) a

def second (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α × Row α) :=
  (F.rows ×ˢ F.rows).filter fun z =>
    F.D C (e.1,r) (z.1.1,z.1.2.2) ∧ F.Failed C e.2.2.1 e.2.2.2 z.1 z.2

@[simp] theorem mem_first : (x',y',s) ∈ F.first C r (x,y,p,q) ↔
    s ∈ F.P ∧ F.Failed C p q (x,y,r) (x',y',s) := by simp [first]

@[simp] theorem mem_second {x₁ y₁ x₂ y₂ : α} {s₁ s₂ : ℕ} :
    ((x₁,y₁,s₁),(x₂,y₂,s₂)) ∈ F.second C r (x,y,p,q) ↔
    s₁ ∈ F.P ∧ s₂ ∈ F.P ∧ F.D C (x,r) (x₁,s₁) ∧
      F.Failed C p q (x₁,y₁,s₁) (x₂,y₂,s₂) := by simp [second, and_assoc]

variable [DecidableEq α]

/-- Total count of incident witnesses is a sum over the first coordinate. -/
def incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :=
  (F.allowed C).biUnion fun e => {e} ×ˢ W e

@[simp] lemma mem_incidence {ι : Type*} [DecidableEq ι] {W : Arc α → Finset ι}
    {e : Arc α} {a : ι} : (e,a) ∈ F.incidence C W ↔ e ∈ F.allowed C ∧ a ∈ W e := by
  simp [incidence]

lemma card_incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :
    (F.incidence C W).card = ∑ e ∈ F.allowed C, (W e).card := by
  rw [incidence, card_biUnion]
  · simp
  · intro e _ e' _ hne
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact hne ((mem_singleton.mp (mem_product.mp hz).1).symm.trans
      (mem_singleton.mp (mem_product.mp hz').1))

end Scheme
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Retain
/-! # Movement when a bounded number of common neighbours is required -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift

variable {α ι : Type*} [DecidableEq α]

private lemma many_common {S : Finset (Pt α)} {R : Pt α → Pt α → Prop}
    {u v : Pt α} {m : ℕ} (hL : 2*m < S.card)
    (hu : u ∈ retained S R) (hv : v ∈ retained S R) :
    ∃ T ⊆ S, m < T.card ∧ (∀ a ∈ T, R u a) ∧ (∀ a ∈ T, R v a) := by
  let T := S \ (missing S R u ∪ missing S R v)
  have ht : T ⊆ S := sdiff_subset
  have hlarge : m < T.card := by
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    have h₃ := card_union_le (missing S R u) (missing S R v)
    have hsub : missing S R u ∪ missing S R v ⊆ S :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have h₄ : T.card + (missing S R u ∪ missing S R v).card = S.card :=
      card_sdiff_add_card_eq_card hsub
    omega
  refine ⟨T,ht,hlarge,?_,?_⟩
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    exact by_contra fun h => h₂ (mem_union_left _ (mem_filter.mpr ⟨h₁,h⟩))
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    exact by_contra fun h => h₂ (mem_union_right _ (mem_filter.mpr ⟨h₁,h⟩))

theorem Scheme.retain_image (F : Scheme α ι) {C : ℝ} {S : Finset (Pt α)} {z : Pt α}
    (hs : F.Small (F.grow C)) (hc : F.Cluster C S) (hz : z ∈ S)
    (hL : 2 * F.occupancy < S.card) (g : Pt α → Pt α)
    (hl : ∀ a ∈ S, (g a).2 = a.2) (hi : Set.InjOn g (S : Set (Pt α)))
    (h₁ : 4 * (missing S (fun a b => F.D (F.grow C) (g a) (g b)) z).card ≤ S.card)
    (h₂ : 8 * (missingPairs S (fun a b => F.D (F.grow C) (g a) (g b))).card ≤ S.card^2) :
    ∃ T, F.Cluster (F.outer C) T ∧ g z ∈ T ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ∃ a ∈ S, g a = v := by
  let R (a b : Pt α) := F.D (F.grow C) (g a) (g b)
  let U := retained S R
  have hsub : U ⊆ S := filter_subset _ _
  have hp (v) (hv : v ∈ S) : (g v).2 ∈ F.P := (hl v hv).symm ▸ hc.1 _ hv
  have hz' : z ∈ U := mem_filter.mpr ⟨hz,h₁⟩
  refine ⟨U.image g,⟨?_,?_⟩,mem_image_of_mem _ hz',?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact hp _ (hsub ha)
  · intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨T,ht,hlarge,ha',hb'⟩ := many_common hL ha hb
    have hmany : F.occupancy < (T.image g).card := by
      rw [card_image_of_injOn (hi.mono ht)]
      exact hlarge
    apply F.common hs (hp _ (hsub ha)) (hp _ (hsub hb)) hmany
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact hp z (ht hz)
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact ha' z hz
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact hb' z hz
  · rw [card_image_of_injOn (hi.mono hsub)]
    exact retain_half (card_pos.mpr ⟨z,hz⟩) h₂
  · intro v hv
    obtain ⟨a,ha,he⟩ := mem_image.mp hv
    exact ⟨a,hsub ha,he⟩

end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Packing
/-! # Packing with bounded intersections

Small pairwise intersections imply a stronger local estimate than the
second-moment bound. Add sets one at a time. The preceding cardinality
bound ensures that at most half the points of each new set are covered.
-/

noncomputable section
open Finset Chowla.Clusters
namespace Chowla.CentralLift
variable {α : Type*} [DecidableEq α]

def Meets (m : ℕ) (S T : Finset (Pt α)) := m < (S ∩ T).card

def Packed (m : ℕ) (G : Finset (Finset (Pt α))) : Prop :=
  ∀ ⦃S⦄, S ∈ G → ∀ ⦃T⦄, T ∈ G → S ≠ T → (S ∩ T).card ≤ m

/-- A maximal packing built in decreasing size order. -/
theorem greedy (m : ℕ) (C : Finset (Finset (Pt α))) (hC : ∀ S ∈ C, Meets m S S) :
    ∃ F ⊆ C, Packed m F ∧
      ∀ S ∈ C, ∃ T ∈ F, Meets m S T ∧ S.card ≤ T.card := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅, by simp, by simp [Packed], by simp⟩
    obtain ⟨T, hT, hmax⟩ := C.exists_max_image card h
    let R := C.filter fun S => ¬Meets m S T
    have hR : R ⊆ C := filter_subset _ _
    have hTR : T ∉ R := fun ht => (mem_filter.mp ht).2 (hC T hT)
    have hs : R ⊂ C := ⟨hR, fun h' => hTR (h' hT)⟩
    obtain ⟨G, hG, hpair, hdom⟩ := ih R hs (fun S hS => hC S (hR hS))
    refine ⟨insert T G, insert_subset hT (hG.trans hR), ?_, ?_⟩
    · intro S hS U hU hne
      rcases mem_insert.mp hS with rfl | hS' <;> rcases mem_insert.mp hU with rfl | hU'
      · exact (hne rfl).elim
      · rw [inter_comm]
        exact le_of_not_gt (mem_filter.mp (hG hU')).2
      · exact le_of_not_gt (mem_filter.mp (hG hS')).2
      · exact hpair hS' hU' hne
    · intro S hS
      by_cases hst : Meets m S T
      · exact ⟨T, mem_insert_self _ _, hst, hmax S hS⟩
      obtain ⟨U, hU, hu⟩ := hdom S (mem_filter.mpr ⟨hS, hst⟩)
      exact ⟨U, mem_insert_of_mem hU, hu⟩

variable {G : Finset (Finset (Pt α))} {m t : ℕ}

/-- Direct occupancy estimate for any one window U. -/
theorem local_pack (U : Finset (Pt α)) (ht : 0 < t) (hu : 4*m*U.card ≤ t^2)
    (hG : Packed m G) (hsub : ∀ S ∈ G, S ⊆ U) (hsize : ∀ S ∈ G, t ≤ S.card) :
    G.card*t ≤ 2*(G.biUnion id).card := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert S G hS ih =>
    have hinc : G ⊆ insert S G := subset_insert _ _
    have hpair : Packed m G :=
      fun _ ha _ hb hne => hG (hinc ha) (hinc hb) hne
    have him := ih hpair (fun A ha => hsub A (hinc ha)) (fun A ha => hsize A (hinc ha))
    have hU : G.biUnion id ⊆ U := by
      intro x hx
      obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
      exact hsub A (hinc ha) hx
    have hcnt : G.card*t ≤ 2*U.card := him.trans (Nat.mul_le_mul_left _ (card_le_card hU))
    have hbound : 2*(G.card*m) ≤ t := by
      apply le_of_mul_le_mul_right _ ht
      calc
        _ = 2*m*(G.card*t) := by ring
        _ ≤ 2*m*(2*U.card) := Nat.mul_le_mul_left _ hcnt
        _ = 4*m*U.card := by ring
        _ ≤ t*t := by simpa only [sq] using hu
    have hov : (S ∩ G.biUnion id).card ≤ G.card*m := by
      rw [inter_biUnion]
      apply card_biUnion_le_card_mul
      intro T hT
      exact hG (mem_insert_self _ _) (hinc hT) (by rintro rfl; exact hS hT)
    have hcard := card_union_add_card_inter S (G.biUnion id)
    have hs := hsize S (mem_insert_self _ _)
    rw [biUnion_insert,card_insert_of_notMem hS,Nat.add_mul,one_mul,id]
    omega

end Chowla.CentralLift
end

-- Chowla.CentralLift.Enlarge
/-! # Greedy clusters and their enlargements -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι) {C : ℝ} {t : ℕ}

variable [Fintype α]

def candidates (C : ℝ) (t : ℕ) : Finset (Finset (Pt α)) :=
  F.pool.powerset.filter fun S => F.Cluster C S ∧ t ≤ S.card

lemma mem_candidates {S : Finset (Pt α)} :
    S ∈ F.candidates C t ↔ F.Cluster C S ∧ t ≤ S.card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun z hz => F.pos.mem_pool.mpr (h.1.1 z hz)), h⟩

variable [DecidableEq α]

def enlarge (C : ℝ) (t : ℕ) (R : Finset (Pt α)) : Finset (Pt α) :=
  ((F.candidates C t).filter fun S => Meets F.occupancy S R).biUnion id

lemma mem_enlarge {R : Finset (Pt α)} {z : Pt α} :
    z ∈ F.enlarge C t R ↔ ∃ S ∈ F.candidates C t, Meets F.occupancy S R ∧ z ∈ S := by
  simp only [enlarge, mem_biUnion, mem_filter, id, and_assoc]

lemma subset_enlarge {R : Finset (Pt α)} (ht : F.occupancy < t)
    (hR : R ∈ F.candidates C t) : R ⊆ F.enlarge C t R := by
  obtain ⟨hc,hm⟩ := F.mem_candidates.mp hR
  exact fun _ h => F.mem_enlarge.mpr ⟨R, hR, (by simpa [Meets] using ht.trans_le hm), h⟩

/-- Every large candidate meeting a seed strongly can be adjoined at once. -/
theorem enlarge_cluster {R : Finset (Pt α)} (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : F.occupancy < t) (hR : R ∈ F.candidates C t) :
    F.Cluster (F.outer C) (F.enlarge C t R) := by
  obtain ⟨hr, hm⟩ := F.mem_candidates.mp hR
  have h₁ := F.small_mono (F.le_grow (F.grow_nonneg hC)) hs
  have h₀ := F.small_mono (F.le_grow hC) h₁
  constructor
  · intro z hz
    obtain ⟨S, hS, -, hz⟩ := F.mem_enlarge.mp hz
    exact (F.mem_candidates.mp hS).1.1 z hz
  · intro x hx y hy
    obtain ⟨S, hS, hSR, hx⟩ := F.mem_enlarge.mp hx
    obtain ⟨T, hT, hTR, hy⟩ := F.mem_enlarge.mp hy
    have hcS := (F.mem_candidates.mp hS).1
    have hcT := (F.mem_candidates.mp hT).1
    exact F.common h₁ (hcS.1 _ hx) (hcT.1 _ hy) (ht.trans_le hm)
      hr.1 (fun _ ha => F.between h₀ hcS hr hSR hx ha)
      (fun _ hb => F.between h₀ hcT hr hTR hy hb)

/-- A packing together with its domination property. -/
structure Seeds (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) : Prop where
  sub : G ⊆ F.candidates C t
  pair : Packed F.occupancy G
  dominates : ∀ S ∈ F.candidates C t, ∃ T ∈ G, Meets F.occupancy S T ∧ S.card ≤ T.card

lemma exists_seeds (ht : F.occupancy < t) : ∃ G, F.Seeds C t G := by
  have he : ∀ S ∈ F.candidates C t, Meets F.occupancy S S := by
    intro S hS
    obtain ⟨hc, hm⟩ := F.mem_candidates.mp hS
    exact (by simpa [Meets] using ht.trans_le hm)
  obtain ⟨G, hG, hp, hd⟩ := greedy F.occupancy _ he
  exact ⟨G, hG, hp, hd⟩

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Density
/-! # Keeping track of overlap counts

A local packing bound controls the total cost of weak intersections.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Seeds whose enlargements meet a given enlargement. -/
def touching (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) (S : Finset (Pt α)) :=
  G.filter fun T => (F.enlarge C t S ∩ F.enlarge C t T).Nonempty

def packConst (C : ℝ) := 4 * F.occupancy * width (2 * F.outer C)

def cost (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) :=
  ∑ S ∈ G, (F.touching C t G S).card * F.occupancy

lemma pack_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) {S : Finset (Pt α)} (hS : S ∈ G) :
    (F.touching C t G S).card*t ≤ 2*(width (2*F.outer C) * F.P.card) := by
  let H := F.touching C t G S
  have hHG : H ⊆ G := filter_subset _ _
  have hd : Packed F.occupancy H :=
    fun _ hu _ hv he => hG.pair (hHG hu) (hHG hv) he
  have hcard := (F.mem_candidates.mp (hG.sub hS)).2
  have ht' : 0 < t := (Nat.zero_le _).trans_lt ht
  obtain ⟨a, ha⟩ := card_pos.mp (ht'.trans_le hcard)
  let W := F.window (2*F.outer C) (F.loc a)
  have hsub (T) (hT : T ∈ H) : T ⊆ W := by
    obtain ⟨hTG, z, hz⟩ := mem_filter.mp hT
    obtain ⟨hzS,hzT⟩ := mem_inter.mp hz
    have h₁ := F.enlarge_cluster hC hs ht (hG.sub hS)
    have h₂ := F.enlarge_cluster hC hs ht (hG.sub hTG)
    have ha' := F.subset_enlarge ht (hG.sub hS) ha
    intro v hv
    have hv' := F.subset_enlarge ht (hG.sub hTG) hv
    refine F.pos.mem_window.mpr ⟨h₂.1 _ hv', ?_⟩
    apply (abs_sub_le _ (F.loc z) _).trans
    apply (add_le_add (F.D_loc (h₂.2 _ hv' _ hzT)) (F.D_loc (h₁.2 _ hzS _ ha'))).trans
    exact le_of_eq (by ring)
  have hbound : W.card ≤ width (2*F.outer C) * F.P.card := F.pos.card_window _ _
  have hw : 4 * F.occupancy * W.card ≤ t^2 := by
    apply (Nat.mul_le_mul_left _ hbound).trans
    rw [← Nat.mul_assoc]
    exact hwin
  apply (local_pack W ht' hw hd hsub
    (fun T hT => (F.mem_candidates.mp (hG.sub (hHG hT))).2)).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ hbound
  apply card_le_card
  intro v hv
  obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
  exact hsub T hT hv

lemma cost_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) :
    2 * F.cost C t G * t ≤ G.card * (F.packConst C * F.P.card) := by
  unfold cost
  rw [mul_sum, sum_mul, ← sum_const_nat (s := G)
    (f := fun _ => F.packConst C * F.P.card) (fun _ _ => rfl)]
  refine sum_le_sum fun S hS => ?_
  calc
    _ = 2 * F.occupancy * ((F.touching C t G S).card*t) := by ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left _ (F.pack_local hC hs ht hwin hG hS)).trans
      exact le_of_eq (by unfold packConst; ring)

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Counts
/-! # First and second movement counts

We charge the first failure to its two output positions and its second
transport label. Only J first transport labels can then occur. A second
failure is charged to the first failure of its two subsidiary rows.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {r : ℕ}

private def key₁ (z : Arc α × Row α) : α × Pt α × ℕ :=
  (z.1.2.1,(z.2.2.1,z.2.2.2),z.1.2.2.2)

private def keys₁ (C : ℝ) (r : ℕ) :=
  (univ : Finset α).biUnion fun y =>
    {y} ×ˢ F.window (6*C) (F.loc (y,r)) ×ˢ F.P

private lemma card_keys₁ (C : ℝ) (r : ℕ) :
    (F.keys₁ C r).card ≤ Fintype.card α * (width (6*C) * F.P.card * F.P.card) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro y _
  rw [card_product, card_singleton, one_mul, card_product]
  exact Nat.mul_le_mul_right _ (F.pos.card_window _ _)

private lemma key₁_mem (hr : r ∈ F.P) (z : Arc α × Row α)
    (hz : z ∈ F.incidence C (F.first C r)) : key₁ z ∈ F.keys₁ C r := by
  rcases z with ⟨⟨x,y,p,q⟩,x',y',s⟩
  rw [mem_incidence, mem_allowed, mem_first] at hz
  obtain ⟨⟨hp,hq,-⟩, hS, hbad⟩ := hz
  have hloc := F.corner_loc (F.failed_corner hp hq hr hS hbad)
  rw [abs_sub_comm] at hloc
  exact mem_biUnion.mpr ⟨y, mem_univ _, mem_product.mpr
    ⟨mem_singleton_self _, mem_product.mpr ⟨F.pos.mem_window.mpr ⟨hS,hloc⟩,hq⟩⟩⟩

private lemma fibre₁ (hr : r ∈ F.P) (hs : F.Small C) (k : α × Pt α × ℕ) :
    ((F.incidence C (F.first C r)).filter fun z => key₁ z = k).card ≤ (width C)^2 * F.J := by
  rcases k with ⟨y,⟨y',s⟩,q⟩
  let S := (F.incidence C (F.first C r)).filter fun z => key₁ z = (y,(y',s),q)
  rcases S.eq_empty_or_nonempty with he | ⟨⟨⟨x₀,y₀,p,q₀⟩,x₀',y₀',s₀⟩, hw⟩
  · change S.card ≤ _
    simp [he]
  simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hw
  obtain ⟨⟨⟨hp,hq,-⟩, hS, hbad⟩, ey, ⟨ey',es⟩, eq⟩ := hw
  subst y₀ y₀' s₀ q₀
  have hbadD : ¬F.D (F.grow C) (y,r) (y',s) := hbad.2.2.2
  have hpmap (z : Arc α × Row α) (hz : z ∈ S) : z.1.2.2.1 ∈ F.branches C (y,r) (y',s) := by
    rcases z with ⟨⟨x₁,y₁,p₁,q₁⟩,x₂,y₂,s₂⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁,_,_⟩, _, hbad'⟩, ey, ⟨ey',es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    exact F.corner_branch hs (F.failed_corner hp₁ hq hr hS hbad')
  apply le_trans _ (Nat.mul_le_mul_left _ (F.branch_cap hs hbadD))
  apply card_le_mul_card_image_of_maps_to (f := fun z => z.1.2.2.1) hpmap
  intro a ha
  have ha' := (mem_filter.mp ha).1
  let T := S.filter fun z => z.1.2.2.1 = a
  have hfix (z) (hz : z ∈ T) :
      z = ((z.1.1,y,a,q),(z.2.1,y',s)) ∧ F.D C (z.1.1,a) (y,q) ∧
      F.D C (z.2.1,a) (y',q) := by
    obtain ⟨hz,ep⟩ := mem_filter.mp hz
    rcases z with ⟨⟨x₁,y₁,p₁,q₁⟩,x₂,y₂,s₂⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁,_,hxy⟩, _, hbad'⟩, ey, ⟨ey',es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    change p₁ = a at ep
    subst p₁
    exact ⟨rfl,hxy,hbad'.2.1⟩
  apply F.pos.fibre_pair T (fun z => z.1.1) (fun z => z.2.1) (F.loc (y,q))
    (fun _ => F.loc (y',q)) ha' ha'
  · intro z hz
    have h := F.D_loc (hfix z hz).2.1
    exact h
  · intro z hz
    have h := F.D_loc (hfix z hz).2.2
    exact h
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- First failure count, summed over all geometrically allowed arcs. -/
theorem count_first (hr : r ∈ F.P) (hs : F.Small C) :
    (∑ e ∈ F.allowed C, (F.first C r e).card) ≤
      F.J * width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₁) (F.key₁_mem hr)
    ((width C)^2 * F.J) (fun k _ => F.fibre₁ hr hs k)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₁ C r)).trans
  exact le_of_eq (by ring)

private def key₂ (z : Arc α × Row α × Row α) : ℕ × Arc α × Row α :=
  (z.2.1.2.2,(z.2.1.1,z.2.1.2.1,z.1.2.2),z.2.2)

private def keys₂ (C : ℝ) :=
  F.P.biUnion fun s => {s} ×ˢ F.incidence C (F.first C s)

private lemma card_keys₂ (hs : F.Small C) :
    (F.keys₂ C).card ≤ F.P.card *
      (F.J * width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2) := by
  apply card_biUnion_le_card_mul
  intro s hS
  rw [card_product, card_singleton, one_mul, card_incidence]
  exact F.count_first hS hs

private lemma key₂_mem (z : Arc α × Row α × Row α)
    (hz : z ∈ F.incidence C (F.second C r)) : key₂ z ∈ F.keys₂ C := by
  rcases z with ⟨⟨x,y,p,q⟩,⟨x₁,y₁,s₁⟩,x₂,y₂,s₂⟩
  rw [mem_incidence, mem_allowed, mem_second] at hz
  obtain ⟨⟨hp,hq,-⟩, hs₁, hs₂, -, hbad⟩ := hz
  refine mem_biUnion.mpr ⟨s₁,hs₁,mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
  exact F.mem_incidence.mpr ⟨F.mem_allowed.mpr ⟨hp,hq,hbad.1⟩, F.mem_first.mpr ⟨hs₂,hbad⟩⟩

private lemma fibre₂ (hr : r ∈ F.P) (k : ℕ × Arc α × Row α) (hk : k ∈ F.keys₂ C) :
    ((F.incidence C (F.second C r)).filter fun z => key₂ z = k).card ≤ (width C)^2 := by
  rcases k with ⟨s₁,⟨x₁,y₁,p,q⟩,x₂,y₂,s₂⟩
  obtain ⟨s, _, hk⟩ := mem_biUnion.mp hk
  have hq := (F.mem_allowed.mp (F.mem_incidence.mp (mem_product.mp hk).2).1).2.1
  let S := (F.incidence C (F.second C r)).filter fun z =>
    key₂ z = (s₁,(x₁,y₁,p,q),(x₂,y₂,s₂))
  have hfix (z) (hz : z ∈ S) :
      z = ((z.1.1,z.1.2.1,p,q),(x₁,y₁,s₁),(x₂,y₂,s₂)) ∧
      F.D C (z.1.1,r) (x₁,s₁) ∧ F.D C (z.1.1,p) (z.1.2.1,q) := by
    rcases z with ⟨⟨x,y,p',q'⟩,⟨a,b,s⟩,c,d,t⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_second,key₂,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨_,_,hxy⟩,_,_,ha,-⟩,es,⟨ea,eb,ep,eq⟩,ec,ed,et⟩ := hz
    subst s a b p' q' c d t
    exact ⟨rfl,ha,hxy⟩
  apply F.pos.fibre_pair S (fun z => z.1.1) (fun z => z.1.2.1) (F.loc (x₁,s₁))
    (fun x => F.loc (x,p)) hr hq
  · intro z hz
    have h := F.D_loc (hfix z hz).2.1
    exact h
  · intro z hz
    have h := F.D_loc (F.symm (hfix z hz).2.2)
    exact h
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- Second failure count, summed over all geometrically allowed arcs. -/
theorem count_second (hr : r ∈ F.P) (hs : F.Small C) :
    (∑ e ∈ F.allowed C, (F.second C r e).card) ≤
      F.J * width (6*C) * (width C)^4 * Fintype.card α * F.P.card^3 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₂) (F.key₂_mem (r := r))
    ((width C)^2) (F.fibre₂ hr)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₂ hs)).trans
  exact le_of_eq (by ring)

def moveConst (C : ℝ) := F.J * width (6*C) * ((width C)^2 + (width C)^4)

/-- An arc meets the two movement thresholds k and Nk. -/
def Good (C : ℝ) (r k : ℕ) (e : Arc α) : Prop :=
  (F.first C r e).card ≤ k ∧ (F.second C r e).card ≤ F.P.card * k

def exceptional (C : ℝ) (r k : ℕ) :=
  (F.allowed C).filter fun e => ¬ F.Good C r k e

/-- For positive k the union of the exceptional sets has size at most
moveConst(C)|A|N²/k. -/
theorem exceptional_le (hr : r ∈ F.P) (hs : F.Small C) (k : ℕ) :
    (F.exceptional C r k).card * k ≤ F.moveConst C * Fintype.card α * F.P.card^2 := by
  have hN : 0 < F.P.card := card_pos.mpr ⟨r,hr⟩
  apply le_of_mul_le_mul_right _ hN
  let w (e : Arc α) := (F.first C r e).card * F.P.card + (F.second C r e).card
  calc
    _ = ∑ _ ∈ F.exceptional C r k, k * F.P.card := by rw [sum_const_nat (fun _ _ => rfl), mul_assoc]
    _ ≤ ∑ e ∈ F.exceptional C r k, w e := by
      apply sum_le_sum
      intro e he
      have hbad := (mem_filter.mp he).2
      by_cases h : (F.first C r e).card ≤ k
      · have h' : F.P.card * k ≤ (F.second C r e).card :=
          (lt_of_not_ge (fun h' => hbad ⟨h,h'⟩)).le
        rw [Nat.mul_comm]
        exact h'.trans (Nat.le_add_left _ _)
      exact (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans (Nat.le_add_right _ _)
    _ ≤ ∑ e ∈ F.allowed C, w e :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (∑ e ∈ F.allowed C, (F.first C r e).card) * F.P.card +
        (∑ e ∈ F.allowed C, (F.second C r e).card) := by
      simp only [w,sum_add_distrib,sum_mul]
    _ ≤ _ := by
      apply (Nat.add_le_add (Nat.mul_le_mul_right _ (F.count_first hr hs))
        (F.count_second hr hs)).trans
      exact le_of_eq (by unfold moveConst; ring)

end Chowla.CentralLift.Scheme
end
end
