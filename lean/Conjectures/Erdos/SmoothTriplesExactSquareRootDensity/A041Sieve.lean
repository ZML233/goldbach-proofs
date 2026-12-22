import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A020Law
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A026Sieve

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Sieve
/-! # An elementary prime majorant uniform in Gowers norms

For s,R > 0 take P ≥ 2^(R (26(R+1)2^s + 1)). The nonnegative
weight dominates log P at every prime above P after a polynomial
loss in R. Its centered restriction to any interval of canonical
representatives has s-th Gowers moment at most C(s) 2^(-R)
on every cyclic group of order N ≥ P.

All constants and thresholds are explicit. In applications one
squares a progression average before applying the majorant.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Sieve

def uniformityConstant (s : ℕ) : ℝ :=
  (2 : ℝ)^(2^s : ℕ) *
    (6 * (2 : ℝ)^s * (s+1) + modelConstant (2^s))

def fluctuation (s R P lo hi : ℕ) {N : ℕ} (z : ZMod N) : ℂ :=
  if z.val ∈ Ico lo hi then (weight s R P z.val : ℂ) - 1 else 0

variable {s R P N t : ℕ}

lemma fluctuation_eq (s R P lo hi : ℕ) {N : ℕ} :
    fluctuation s R P lo hi (N := N) =
    centered Subtype.val (bands R (height s R P)) (depth R (height s R P)) lo hi := by
  funext z
  simp [fluctuation, centered, weight, sieve]

lemma cubeError_le (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) (ht : t ≤ 2^s) :
    cubeError Subtype.val (bands R (height s R P)) (depth R (height s R P)) N s t ≤
    (6 * (2 : ℝ)^s * (s+1) + modelConstant (2^s)) * (2⁻¹ : ℝ)^R := by
  have hN' : 0 < N := lt_of_lt_of_le ((Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le
    hP) hN
  unfold cubeError
  rw [add_mul]
  refine add_le_add ?_ (model_bound hR ht _)
  refine (mul_le_mul_of_nonneg_left (cost_at_scale hR hP hN ht) (by positivity)).trans ?_
  field_simp
  exact le_rfl

variable [NeZero N]

/-- Gowers uniformity with all parameters displayed. -/
theorem uniformity (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2^s) ≤
      uniformityConstant s * (2⁻¹ : ℝ)^R := by
  rw [fluctuation_eq, uniformityConstant, mul_assoc]
  exact gowers_bound (fun p => (index_prime p).two_le) index_coprime _ _
    (bands_disjoint R (height s R P)) lo hi hs (fun _ ht => cubeError_le hR hP hN ht)

/-- A convenient threshold form without taking real roots. -/
theorem uniformity_le (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : uniformityConstant s ≤ (2 : ℝ)^R * ε^(2^s : ℕ)) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  refine le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) hε
    ((uniformity hs hR hP hN lo hi).trans ?_)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact herr

/-- The full comparison certificate. The degree and constants are independent
of P, the ambient finite group, and the interval endpoints. -/
theorem prime_majorant (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) :
    (∀ n, 0 ≤ weight s R P n) ∧
    (∀ n, n.Prime → P ≤ n → Real.log P ≤ loss s R * weight s R P n) ∧
    (∀ lo hi, gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2^s) ≤
      uniformityConstant s * (2⁻¹ : ℝ)^R) :=
  ⟨weight_nonneg s R P, fun _ hp hn => prime_le_weight hR hP hp hn,
    uniformity hs hR hP hN⟩

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Limit
/-! # Absorbing fixed powers of the prime majorization loss

The truncation parameter can be chosen before P, uniformly for all
larger scales, cyclic groups, and interval endpoints. -/

noncomputable section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace ArrayChowla.Sieve

def lossConstant (s : ℕ) : ℝ :=
  2 * (52 * (2 : ℝ)^s + 1) * Real.exp 10

lemma lossConstant_pos (s : ℕ) : 0 < lossConstant s := by unfold lossConstant; positivity

lemma uniformityConstant_nonneg (s : ℕ) : 0 ≤ uniformityConstant s := by
  have := localConstant_nonneg (2^s)
  unfold uniformityConstant modelConstant
  positivity

lemma loss_le (s : ℕ) {R : ℕ} (hR : 0 < R) :
    loss s R ≤ lossConstant s * (R : ℝ)^9 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl : (level s R : ℝ) ≤ (52 * (2 : ℝ)^s + 1) * R := by
    unfold level
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hR' (by positivity : 0 ≤ (2 : ℝ)^s)]
  unfold loss lossConstant
  calc
    _ ≤ 2 * ((52 * (2 : ℝ)^s + 1) * R) * (Real.exp 10 * (R : ℝ)^8) := by gcongr
    _ = _ := by ring

variable {s R P N : ℕ}

/-- An explicit estimate after multiplying by any prescribed power of the loss. -/
theorem power_uniformity [NeZero N] (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hN : P ≤ N) (a lo hi : ℕ) :
    (loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N))) ^ (2^s) ≤
      (lossConstant s ^ (a * 2^s) * uniformityConstant s) *
        ((R : ℝ) ^ (9 * (a * 2^s)) * (2⁻¹ : ℝ)^R) := by
  rw [mul_pow, ← pow_mul]
  have hn : 0 ≤ gowersNorm s (fluctuation s R P lo hi (N := N)) := by
    cases s with
    | zero => omega
    | succ s => exact gowersNorm_nonneg _ _
  have hc := lossConstant_pos s
  refine (mul_le_mul (pow_le_pow_left₀ (loss_pos s hR).le (loss_le s hR) (a * 2^s))
    (uniformity hs hR hP hN lo hi) (pow_nonneg hn _) (by positivity)).trans ?_
  rw [mul_pow, ← pow_mul]
  exact le_of_eq (by ring)

/-- Fixed-order asymptotic form, with a uniform quantifier over all scales. -/
theorem eventually_power_uniformity (hs : 0 < s) (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  let C := lossConstant s ^ (a * 2^s) * uniformityConstant s
  have hl : Tendsto (fun R : ℕ => C *
      ((R : ℝ) ^ (9 * (a * 2^s)) * (2⁻¹ : ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (9 * (a * 2^s))
        (by positivity : 0 ≤ (2⁻¹ : ℝ)) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds
    (pow_pos hε (2^s : ℕ)))] with R hR he
  intro P N _ hP hN lo hi
  exact le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) hε.le
    ((power_uniformity hs hR hP hN a lo hi).trans he.le)

theorem eventually_loss_uniformity (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  simpa only [pow_one] using eventually_power_uniformity hs 1 hε

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Quantitative
/-! # Choosing the sieve depth for exponential accuracy

A depth linear in r suffices for error at most 2⁻ʳ even after an
arbitrary fixed power of the majorization loss. The depth and the
threshold do not depend on the cyclic group or the window. -/

noncomputable section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace ArrayChowla.Sieve

private lemma split_error {R t : ℕ} (h : 2*t ≤ R) :
    (2⁻¹ : ℝ)^R ≤ (3/4:ℝ)^R * (2⁻¹:ℝ)^t := by
  calc
    _ = (3/4:ℝ)^R * (2/3:ℝ)^R := by rw [← mul_pow]; norm_num
    _ ≤ (3/4:ℝ)^R * (2/3:ℝ)^(2*t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
        (by positivity)
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity)

variable {s : ℕ}

theorem calibrate_uniformity (hs : 0 < s) (a : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ r R : ℕ, C*(r+1) ≤ R →
      ∀ {P N : ℕ} [NeZero N], threshold s R ≤ P → P ≤ N → ∀ lo hi,
        loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ (2⁻¹:ℝ)^r := by
  let A := lossConstant s ^ (a * 2^s) * uniformityConstant s
  let d := 9 * (a * 2^s)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (lossConstant_pos s).le _)
    (uniformityConstant_nonneg s)
  have hl : Tendsto (fun R : ℕ => A * ((R:ℝ)^d * (3/4:ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one d (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num)).const_mul A
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds zero_lt_one))
  let C := B + 2 * 2^s
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro r R hR P N _ hP hN lo hi
  have hCR : C ≤ R := (Nat.le_mul_of_pos_right C (Nat.succ_pos r)).trans hR
  have hR' := hC.trans_le hCR
  have hb := hB R ((Nat.le_add_right B _).trans hCR)
  have hr : 2 * (r * 2^s) ≤ R := by
    refine le_trans ?_ hR
    rw [show 2 * (r * 2^s) = (2 * 2^s) * r by ring]
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_succ _)
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) (by positivity)
  refine (power_uniformity hs hR' hP hN a lo hi).trans ?_
  calc
    _ ≤ A * ((R:ℝ)^d * ((3/4:ℝ)^R * (2⁻¹:ℝ)^(r * 2^s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (split_error hr)
        (by positivity)) hA
    _ = (A * ((R:ℝ)^d * (3/4:ℝ)^R)) * (2⁻¹:ℝ)^(r * 2^s) := by ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_of_le_one_left (by positivity) hb.le

theorem calibrate_loss (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ r R : ℕ, C*(r+1) ≤ R →
      ∀ {P N : ℕ} [NeZero N], threshold s R ≤ P → P ≤ N → ∀ lo hi,
        loss s R * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ (2⁻¹:ℝ)^r := by
  simpa only [pow_one] using calibrate_uniformity hs 1

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Polynomial
/-! # Testing the sieve discrepancy against a real polynomial phase

Every pair in a half-period window with a prescribed cyclic difference
has the same lifted difference. Taking a multiplicative derivative
therefore lowers the polynomial degree on the actual support. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Polynomial
open scoped BigOperators

namespace ArrayChowla.Sieve

/-- The standard period-one character of a real argument. -/
def ePhase (x : ℝ) : ℂ := CircleFourier.character x

@[simp] lemma ePhase_zero : ePhase 0 = 1 := by simp [ePhase]
@[simp] lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := CircleFourier.norm_character _

lemma ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * star (ePhase y) := by
  rw [ePhase, AddCircle.coe_sub, sub_eq_add_neg, CircleFourier.character_add,
    CircleFourier.character_neg]
  rfl

private lemma lower_degree {j : ℕ} {F : Polynomial ℝ} (hf : F.natDegree ≤ j+1)
    (h : ℝ) : (F - taylor h F).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  rcases (show F.natDegree ≤ k by omega).eq_or_lt with he | he
  · rw [← he, coeff_taylor_natDegree, leadingCoeff, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt he,
      coeff_eq_zero_of_natDegree_lt ((natDegree_taylor F h).trans_lt he), sub_self]

variable {N M j P R : ℕ} [NeZero N]

private lemma supported_delta (hM : 2*M ≤ N) (h : ZMod N) :
    ∃ d : ℝ, ∀ x : ZMod N, x.val < M → (x+h).val < M →
      ((x+h).val:ℝ) = (x.val:ℝ) + d := by
  by_cases he : ∃ y : ZMod N, y.val < M ∧ (y+h).val < M
  · obtain ⟨y, hy, hyh⟩ := he
    refine ⟨((y+h).val:ℝ) - y.val, ?_⟩
    intro x hx hxh
    have heq := LinearForms.window_pair_sums (a := 0) (Q := univ.filter
      (fun z : ZMod N => z.val < M)) hM
      (fun z hz => ⟨Nat.zero_le _, by simpa only [zero_add] using (mem_filter.mp hz).2⟩)
      (x+h) (mem_filter.mpr ⟨mem_univ _, hxh⟩) y (mem_filter.mpr ⟨mem_univ _, hy⟩)
      x (mem_filter.mpr ⟨mem_univ _, hx⟩) (y+h) (mem_filter.mpr ⟨mem_univ _, hyh⟩)
      (by abel)
    have hreal : ((x+h).val:ℝ) + y.val = x.val + ((y+h).val:ℝ) := by exact_mod_cast heq
    linarith only [hreal]
  · exact ⟨0, fun x hx hxh => False.elim (he ⟨x, hx, hxh⟩)⟩

theorem gowersNorm_polynomial (hM : 2*M ≤ N) (F : Polynomial ℝ)
    (hf : F.natDegree ≤ j) (f : ZMod N → ℂ) (hs : ∀ x, M ≤ x.val → f x = 0) :
    gowersNorm (j+1) (fun x => ePhase (F.eval x.val) * f x) =
      gowersNorm (j+1) f := by
  induction j generalizing F f with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)]
    simp only [eval_C, gowersNorm_const_mul, norm_ePhase, one_mul]
  | succ j ih =>
    apply (pow_left_inj₀ (gowersNorm_nonneg (j+1) _) (gowersNorm_nonneg (j+1) _)
      (pow_ne_zero (j+2) (by decide : (2:ℕ) ≠ 0))).mp
    rw [gowersNorm_derivative, gowersNorm_derivative]
    refine expect_congr rfl fun h _ => ?_
    obtain ⟨d, hd⟩ := supported_delta hM h
    have he : multiplicativeDerivative (fun x => ePhase (F.eval x.val) * f x) h =
        fun x => ePhase ((F - taylor d F).eval x.val) * multiplicativeDerivative f h x := by
      funext x
      simp only [multiplicativeDerivative, star_mul]
      rcases lt_or_ge x.val M with hx | hx
      · rcases lt_or_ge (x+h).val M with hxh | hxh
        · rw [eval_sub, taylor_eval, ← hd x hx hxh, ePhase_sub]
          ring
        · simp [hs _ hxh]
      · simp [hs _ hx]
    rw [he, ih _ (lower_degree hf d) _ (by
      intro x hx
      simp only [multiplicativeDerivative, hs x hx, zero_mul])]

/-- Exact density factor for any summand supported on an initial interval. -/
theorem prefix_sum {a b : ℕ} (hb : b ≤ N) (f : ℕ → ℂ) :
    (∑ x : ZMod N, if x.val ∈ Ico a b then f x.val else 0) = ∑ n ∈ Ico a b, f n := by
  rw [← sum_filter]
  refine sum_bij (fun x _ => x.val) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ _ _ he => ZMod.val_injective N he) ?_ (fun _ _ => rfl)
  intro n hn
  have he : (n : ZMod N).val = n := ZMod.val_natCast_of_lt ((mem_Ico.mp hn).2.trans_le hb)
  exact ⟨(n : ZMod N), mem_filter.mpr ⟨mem_univ _, he.symm ▸ hn⟩, he⟩

theorem polynomial_discrepancy {a b : ℕ} (hb : 2*b ≤ N) (F : Polynomial ℝ)
    (hf : F.natDegree ≤ j) :
    ‖∑ n ∈ Ico a b, ePhase (F.eval n) * ((weight (j+1) R P n : ℂ) - 1)‖ ≤
      (N:ℝ) * gowersNorm (j+1) (fluctuation (j+1) R P a b (N := N)) := by
  let f := fluctuation (j+1) R P a b (N := N)
  have hs (x : ZMod N) (hx : b ≤ x.val) : f x = 0 := by
    simp [f, fluctuation, Nat.not_lt.mpr hx]
  have ht := norm_expect_le_gowersNorm j (fun x => ePhase (F.eval x.val) * f x)
  rw [gowersNorm_polynomial hb F hf f hs, Fintype.expect_eq_sum_div_card,
    ZMod.card, norm_div, Complex.norm_natCast, div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos N))] at ht
  rw [← prefix_sum (N := N) (by omega : b ≤ N)]
  refine le_of_eq_of_le (congrArg norm (sum_congr rfl fun x _ => ?_)) ht
  simp [f, fluctuation, mul_ite]

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Distribution
/-! # Interval distribution of the polynomial majorant

Each interval can lose an additive P/U. In particular, any subset
carrying at least P/D mass has diameter at least P/(4D) provided
P and U both exceed 4D. -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3 Polynomial
open scoped BigOperators

namespace ArrayChowla.Sieve
open ArrayChowla.Law

structure Accurate (j P U : ℕ) (W : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ W n
  estimate : ∀ a b : ℕ, b ≤ 2*P → ∀ F : Polynomial ℝ, F.natDegree ≤ j →
    U * ‖∑ n ∈ Ico a b, ePhase (F.eval n) * ((W n : ℂ) - 1)‖ ≤ (P:ℝ)

variable {j P U R D T : ℕ} {W : ℕ → ℝ}

theorem accurate_sieve [NeZero (4*P)] (he : ∀ a b, 4 * U *
      gowersNorm (j+1) (fluctuation (j+1) R P a b (N := 4*P)) ≤ 1) :
    Accurate j P U (weight (j+1) R P) := by
  refine ⟨weight_nonneg _ _ _, fun a b hb F hf => ?_⟩
  apply (mul_le_mul_of_nonneg_left
    (polynomial_discrepancy (a := a) (N := 4*P) (R := R) (P := P) (by omega : 2*b ≤ 4*P) F hf)
      (Nat.cast_nonneg U)).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (he a b) (Nat.cast_nonneg (α := ℝ) P)]

theorem Accurate.interval (h : Accurate j P U W) (a b : ℕ) (hb : b ≤ 2*P) :
    U * (∑ n ∈ Ico a b, W n) ≤ U * ((b-a:ℕ):ℝ) + P := by
  have h0 := h.estimate a b hb 0 (by simp)
  simp only [eval_zero, ePhase_zero, one_mul, sum_sub_distrib, ← Complex.ofReal_sum,
    sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h0
  have hh := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg U)).trans h0
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re] at hh
  linarith only [hh]

theorem Accurate.initialSegment (h : Accurate j P U W) (hU : 0 < U) :
    ∑ n ∈ range (2*P), W n ≤ 3*P := by
  have ht := h.interval 0 (2*P) le_rfl
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at ht
  push_cast at ht
  have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hU : (0:ℝ) < U)).mp
  linarith only [ht, mul_le_mul_of_nonneg_right hU' (Nat.cast_nonneg (α := ℝ) P)]

theorem sieve_mass (hR : 0 < R) (hp : threshold j R ≤ P)
    (hcount : (P:ℝ) ≤ 8 * Real.log P * (primes P).card)
    (hcost : 8 * T * loss j R ≤ (D:ℝ))
    (S : Finset ℕ) (hs : S ⊆ primes P) (hm : (primes P).card ≤ T*S.card) :
    (P:ℝ) ≤ D * ∑ n ∈ S, weight j R P n := by
  have hp' := (threshold_gt j hR).le.trans hp
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ P by exact_mod_cast hp')
  have hmass : ∑ _n ∈ S, Real.log P ≤ loss j R * ∑ n ∈ S, weight j R P n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨⟨hl, _⟩, hn'⟩ := mem_primes.mp (hs hn)
    exact prime_le_weight hR hp hn' hl
  calc
    _ ≤ 8 * Real.log P * (primes P).card := hcount
    _ ≤ 8 * Real.log P * ((T:ℝ) * S.card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
    _ = (8 * T:ℝ) * ∑ _n ∈ S, Real.log P := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (8 * T:ℝ) * (loss j R * ∑ n ∈ S, weight j R P n) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcost (sum_nonneg fun _ _ => weight_nonneg _ _ _ _)

theorem Accurate.separated (h : Accurate j P U W) (hp : 0 < P) (hU : 4*D ≤ U)
    (hP : 4*D ≤ P) (S : Finset ℕ) (hs : S ⊆ range (2*P))
    (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n) :
    ∃ p ∈ S, ∃ q ∈ S, p ≤ q ∧ P ≤ 4*D*(q-p) := by
  have hp' := (Nat.cast_pos.mpr hp : (0:ℝ) < P)
  have hd : 0 < D := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, zero_mul] at hm
    exact hp'.not_ge hm
  have hne : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, mul_zero] at hm
    exact hp'.not_ge hm
  let p := S.min' hne
  let q := S.max' hne
  have hq : q ∈ S := max'_mem _ _
  have hpS : p ∈ S := min'_mem _ _
  have hpq : p ≤ q := min'_le S _ hq
  refine ⟨p, hpS, q, hq, hpq, ?_⟩
  have htop : q+1 ≤ 2*P := mem_range.mp (hs hq)
  have hsub : S ⊆ Ico p (q+1) :=
    fun n hn => mem_Ico.mpr ⟨min'_le _ _ hn, Nat.lt_succ_of_le (le_max' _ _ hn)⟩
  have hl := hm.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => h.nonneg n)) (Nat.cast_nonneg _))
  have hu := h.interval p (q+1) htop
  rw [show q+1-p = (q-p)+1 by omega, Nat.cast_add, Nat.cast_one] at hu
  have hU' : 4*(D:ℝ) ≤ U := by exact_mod_cast hU
  have hP' : 4*(D:ℝ) ≤ P := by exact_mod_cast hP
  have hpos : (0:ℝ) < U := Nat.cast_pos.mpr (by omega)
  have hh : (P:ℝ) ≤ 4*D*((q-p:ℕ):ℝ) := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [mul_le_mul_of_nonneg_left hl hpos.le,
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) D),
      mul_le_mul_of_nonneg_right hU' hp'.le,
      mul_le_mul_of_nonneg_right hP' hpos.le,
      show 0 ≤ (P:ℝ) * U by positivity]
  exact_mod_cast hh

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Fejer
/-! # Detecting a cluster of polynomial values by one positive frequency

The square of the finite character sum pays only a single diagonal.
All constants are explicit and no trigonometric approximation is
needed. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Sieve

variable {j P D K : ℕ} {α η : ℝ}

/-- Real number within η of an integer. -/
def Near (η x : ℝ) : Prop := ∃ a : ℤ, |x - a| ≤ η

lemma near_iff (η x : ℝ) : Near η x ↔ ‖(x : UnitAddCircle)‖ ≤ η := by
  rw [UnitAddCircle.norm_eq]
  exact ⟨fun ⟨a, ha⟩ => (round_le x a).trans ha, fun h => ⟨round x, h⟩⟩

private lemma large_real {x : ℝ} (hx : Near η x) (h : 16 * K * η ≤ 1)
    {k : ℕ} (hk : k < K) : 1/2 ≤ (ePhase (k*x)).re := by
  have hx' := (near_iff _ _).mp hx
  have hη : 0 ≤ η := (norm_nonneg _).trans hx'
  have hchar : ‖ePhase (k*x)-1‖ ≤ 1/2 := by
    have he : (((k:ℝ)*x:ℝ) : UnitAddCircle) = k • (x : UnitAddCircle) := by
      simpa only [nsmul_eq_mul] using
        (AddCircle.coe_nsmul (p := (1:ℝ)) (n := k) (x := x))
    apply (CircleFourier.norm_character_sub_one_le _).trans
    rw [he]
    have hpi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
    have hu : ‖k • (x : UnitAddCircle)‖ ≤ K * η :=
      norm_nsmul_le.trans (mul_le_mul (Nat.cast_le.mpr hk.le) hx' (norm_nonneg _)
        (Nat.cast_nonneg _))
    exact (mul_le_mul hpi hu (norm_nonneg _) (by norm_num)).trans (by linarith only [h])
  have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans hchar)).1
  simp only [Complex.sub_re, Complex.one_re] at hl
  linarith

def harmonicSum (W : ℕ → ℝ) (N j : ℕ) (a : ℝ) : ℂ :=
  ∑ n ∈ range N, (W n : ℂ) * ePhase (a * (n:ℝ)^j)

private lemma harmonicSum_neg (W : ℕ → ℝ) (N j : ℕ) (a : ℝ) :
    harmonicSum W N j (-a) = star (harmonicSum W N j a) := by
  unfold harmonicSum
  rw [star_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [neg_mul, ← zero_sub, ePhase_sub, ePhase_zero, one_mul, star_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

def shortKernel (K : ℕ) (x : ℝ) : ℂ := ∑ k ∈ range K, ePhase (k*x)

lemma shortKernel_large {x : ℝ} (hx : Near η x) (h : 16 * K * η ≤ 1) :
    (K:ℝ)^2/4 ≤ ‖shortKernel K x‖^2 := by
  have hr : (K:ℝ)/2 ≤ ‖shortKernel K x‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [shortKernel, Complex.re_sum]
    calc
      _ = ∑ _k ∈ range K, (1:ℝ)/2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun k hk => large_real hx h (mem_range.mp hk)
  nlinarith only [pow_le_pow_left₀ (by positivity) hr 2]

/-- Expansion of the nonnegative weighted kernel into pair correlations. -/
theorem shortKernel_energy (W : ℕ → ℝ) (N j K : ℕ) (α : ℝ) :
    ∑ n ∈ range N, W n * ‖shortKernel K (α*(n:ℝ)^j)‖^2 =
      ∑ k ∈ range K, ∑ l ∈ range K, (harmonicSum W N j (((k:ℝ)-l)*α)).re := by
  have h (n : ℕ) :
      W n * ‖shortKernel K (α*(n:ℝ)^j)‖^2 =
        ∑ k ∈ range K, ∑ l ∈ range K, ((W n : ℂ) *
          ePhase ((((k:ℝ)-l)*α)*(n:ℝ)^j)).re := by
    have hsq (z : ℂ) : (‖z‖^2:ℝ) = (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, ← Complex.re_ofReal_mul, shortKernel, star_sum, sum_mul]
    simp only [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [show (((k:ℝ)-l)*α)*(n:ℝ)^j =
      (k:ℝ)*(α*(n:ℝ)^j) - (l:ℝ)*(α*(n:ℝ)^j) by ring, ePhase_sub]
  simp only [h, harmonicSum, Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma pair_bound {N : ℕ} {W : ℕ → ℝ}
    (hW : ∑ n ∈ range N, W n ≤ 3*P)
    (hpair : ∀ m : ℕ, 0 < m → m < K →
      8 * D * ‖harmonicSum W N j (m * α)‖ ≤ (P:ℝ))
    (k : ℕ) (hk : k < K) (l : ℕ) (hl : l < K) :
    8 * D * (harmonicSum W N j (((k:ℝ)-l)*α)).re ≤
      (if k=l then 24*D*(P:ℝ) else 0) + P := by
  by_cases he : k = l
  · subst l
    simp only [sub_self, zero_mul, harmonicSum, ePhase_zero, mul_one, Complex.re_sum,
      Complex.ofReal_re, ite_true]
    linarith only [mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg D : (0:ℝ) ≤ D),
      Nat.cast_nonneg (α := ℝ) P]
  rw [ite_eq_right he, zero_add]
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity : (0:ℝ) ≤ 8*D)).trans
  rcases lt_or_gt_of_ne he with h | h
  · rw [show ((k:ℝ)-l)*α = -(((l-k:ℕ):ℝ)*α) by rw [Nat.cast_sub h.le]; ring,
      harmonicSum_neg, norm_star]
    exact hpair (l-k) (by omega) (by omega)
  · rw [← Nat.cast_sub h.le]
    exact hpair (k-l) (by omega) (by omega)

/-- A positive frequency with large weighted sum. -/
theorem harmonic_witness {N : ℕ} (hP : 0 < P) (hD : 0 < D)
    {W : ℕ → ℝ} (hw : ∀ n, 0 ≤ W n) (hW : ∑ n ∈ range N, W n ≤ 3*P)
    (S : Finset ℕ) (hS : S ⊆ range N) (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hj : ∀ n ∈ S, Near η (α*(n:ℝ)^j)) (hη : 512*D*η ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k < 32*D ∧ (P:ℝ) ≤ 8 * D * ‖harmonicSum W N j (k * α)‖ := by
  let K := 32 * D
  have hk : 16 * (K:ℝ) * η ≤ 1 := by unfold K; push_cast; linarith only [hη]
  have hlarge : 2 * (K:ℝ)^2 * P ≤ 8 * D *
      ∑ n ∈ range N, W n * ‖shortKernel K (α*(n:ℝ)^j)‖^2 := by
    calc
      _ ≤ 2 * (K:ℝ)^2 * (D * ∑ n ∈ S, W n) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 8 * D * ∑ n ∈ S, W n * ((K:ℝ)^2/4) := by rw [← sum_mul]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left (shortKernel_large (hj n hn) hk) (hw n)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))
  by_contra! h
  rw [shortKernel_energy] at hlarge
  simp only [mul_sum] at hlarge
  have hsmall (k : ℕ) (hk : k ∈ range K) :
      (∑ l ∈ range K, 8 * D * (harmonicSum W N j (((k:ℝ)-l)*α)).re) ≤
      24 * D * (P:ℝ) + K * P := by
    refine (sum_le_sum fun l hl => pair_bound hW (fun m hm hm' => (h m hm hm').le)
      k (mem_range.mp hk) l (mem_range.mp hl)).trans ?_
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hk, sum_const, card_range, nsmul_eq_mul]
  have hh := hlarge.trans (sum_le_sum hsmall)
  rw [sum_const, card_range, nsmul_eq_mul] at hh
  unfold K at hh
  push_cast at hh
  linarith only [hh, show 0 < (D:ℝ)^2 * P by positivity]

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Harmonic
/-! # From near visits of the monomial to an integer Weyl sum -/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped BigOperators

namespace ArrayChowla.Sieve
open ArrayChowla.Law

variable {j P U D A : ℕ} {W : ℕ → ℝ} {α η : ℝ}

theorem Accurate.harmonic (h : Accurate j P U W) (x : ℝ) :
    U * ‖harmonicSum W (2*P) j x - harmonicSum (fun _ => 1) (2*P) j x‖ ≤ (P:ℝ) := by
  have he := h.estimate 0 (2*P) le_rfl (C x * X^j) (natDegree_C_mul_X_pow_le _ _)
  rw [Nat.Ico_zero_eq_range] at he
  refine le_of_eq_of_le ?_ he
  unfold harmonicSum
  rw [← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, Complex.ofReal_one]
  ring

/-- Extract the harmonic with a bias in reciprocal-integer form. -/
theorem Accurate.integer_harmonic (h : Accurate j P U W) (hp : 0 < P) (hd : 0 < D)
    (hU : 16*D ≤ U) (S : Finset ℕ) (hs : S ⊆ primes P)
    (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j)) (hη : 512*D*η ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k < 32*D ∧
      ((↑(2*P:ℕ):ℝ) / (↑(32*D:ℕ):ℝ)) ≤
        ‖harmonicSum (fun _ => 1) (2*P) j (k*α)‖ := by
  have hs' : S ⊆ range (2*P) := fun n hn => mem_range.mpr (mem_primes.mp (hs hn)).1.2
  obtain ⟨k,hk,hk',hh⟩ := harmonic_witness hp hd h.nonneg (h.initialSegment (by omega)) S hs'
    hm hnear hη
  refine ⟨k, hk, hk', ?_⟩
  have hu : 16*(D:ℝ) ≤ U := by exact_mod_cast hU
  have he := (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (h.harmonic (k*α))
  have ht := norm_le_norm_sub_add (harmonicSum W (2*P) j (k*α))
    (harmonicSum (fun _ => 1) (2*P) j (k*α))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (↑(32*D:ℕ):ℝ))]
  push_cast
  linarith only [hh, he, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) D)]

/-- A finite leading-coefficient bound in exactly the form needed from
Weyl's inequality. The input coefficient is arbitrary. -/
def MonomialBound (j P D A : ℕ) : Prop :=
  ∀ x : ℝ, ((↑(2*P:ℕ):ℝ) / (↑(32*D:ℕ):ℝ)) ≤
    ‖harmonicSum (fun _ => 1) (2*P) j x‖ →
      ∃ q : ℕ, 0 < q ∧ q ≤ A ∧ ∃ a : ℤ,
        |q*x-a| * (P:ℝ)^j ≤ A

theorem Accurate.coarse (h : Accurate j P U W) (hp : 0 < P) (hd : 0 < D)
    (hU : 16*D ≤ U) (S : Finset ℕ) (hs : S ⊆ primes P)
    (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j)) (hη : 512*D*η ≤ 1)
    (hw : MonomialBound j P D A) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 32*D*A ∧ ∃ a : ℤ, |b*α-a| * (P:ℝ)^j ≤ (↑(32*D*A:ℕ):ℝ) := by
  obtain ⟨k, hk, hk', hc⟩ := h.integer_harmonic hp hd hU S hs hm hnear hη
  obtain ⟨q, hq, hq', a, ha⟩ := hw (k*α) hc
  refine ⟨k*q, Nat.mul_pos hk hq, Nat.mul_le_mul hk'.le hq', a, ?_⟩
  rw [Nat.cast_mul, mul_comm (k:ℝ), mul_assoc]
  exact ha.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Sharpen
/-! # Sharpening a coarse denominator to the original tolerance

Sort the visits according to their nearest lifted integer. One fiber
has a large diameter by interval distribution. On that fiber the
difference between two lifted phase values is at most twice the
tolerance, without an integer error. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
open ArrayChowla.Law

variable {P U D B j : ℕ} {η α : ℝ} {W : ℕ → ℝ}

lemma Near.round_bound {x : ℝ} (h : Near η x) : |x - round x| ≤ η := by
  obtain ⟨a, ha⟩ := h
  exact (round_le x a).trans ha

lemma Near.rescale (h : Near η (α*(P:ℝ)^j))
    {b : ℕ} (hb : b ≤ B) (a : ℤ) :
    Near (B*η) (((b:ℝ)*α-a)*(P:ℝ)^j) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨b*m-a*(P:ℤ)^j, ?_⟩
  push_cast
  rw [show ((b:ℝ)*α-a)*(P:ℝ)^j - (b*(m:ℝ)-a*(P:ℝ)^j) =
      b * (α*(P:ℝ)^j-m) by ring, abs_mul, Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr hb) hm (abs_nonneg _) (Nat.cast_nonneg _)

private lemma heavy_fiber {S : Finset ℕ} (T : Finset ℤ) (ht : T.Nonempty)
    (f : ℕ → ℤ) (hf : ∀ n ∈ S, f n ∈ T) (W : ℕ → ℝ) :
    ∃ r ∈ T, (∑ n ∈ S, W n) ≤ T.card * ∑ n ∈ S with f n = r, W n := by
  let g (r : ℤ) := ∑ n ∈ S with f n = r, W n
  obtain ⟨r, hr, hmax⟩ := exists_max_image T g ht
  refine ⟨r, hr, ?_⟩
  rw [← sum_fiberwise_of_maps_to hf]
  exact (sum_le_sum hmax).trans_eq (by rw [sum_const, nsmul_eq_mul])

private lemma power_gap {p q L : ℕ} (hj : 0 < j) (hp : P ≤ p) (hq : p ≤ q)
    (hgap : P ≤ L*(q-p)) : (P:ℝ)^j ≤ (L:ℝ)*((q:ℝ)^j - (p:ℝ)^j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hq' : (p:ℝ) ≤ q := Nat.cast_le.mpr hq
  have hp' : (P:ℝ) ≤ p := Nat.cast_le.mpr hp
  have hh := (Nat.cast_le.mpr hgap : (P:ℝ) ≤ (↑(L*(q-p)) : ℝ))
  rw [Nat.cast_mul, Nat.cast_sub hq] at hh
  calc
    _ = (P:ℝ)^k * P := pow_succ _ _
    _ ≤ (P:ℝ)^k * (L*(q-(p:ℝ))) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = L * ((P:ℝ)^k * (q-(p:ℝ))) := by ring
    _ ≤ L * ((p:ℝ)^k * (q-(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hp' _) (sub_nonneg.mpr hq')) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [pow_succ, pow_succ]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sub]
      exact sub_le_sub (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _) (Nat.cast_nonneg _)) le_rfl

/-- Number of possible nearest integers when the scaled leading
coefficient has magnitude at most B. -/
def slots (j B : ℕ) := 2 * (2^j*B + 1) + 1

theorem Accurate.sharpen (h : Accurate j P U W) (hp : 0 < P) (hj : 0 < j)
    (hU : 4*(D * slots j B) ≤ U) (hP : 4*(D * slots j B) ≤ P)
    (S : Finset ℕ) (hs : S ⊆ primes P) (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hη : η ≤ 1) (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j))
    (hcoarse : |α| * (P:ℝ)^j ≤ B) :
    |α| * (P:ℝ)^j ≤ 8 * (D * (slots j B : ℝ)) * η := by
  let r := 2^j * B + 1
  let T := Icc (-(r:ℤ)) (r:ℤ)
  let f (n : ℕ) := round (α*(n:ℝ)^j)
  have ht : T.Nonempty := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hc : T.card = slots j B := by
    unfold T slots r
    rw [Int.card_Icc]
    omega
  have hf (n : ℕ) (hn : n ∈ S) : f n ∈ T := by
    have hn' : (n:ℝ) ≤ 2*P := by exact_mod_cast (mem_primes.mp (hs hn)).1.2.le
    have hb : |α*(n:ℝ)^j| ≤ (2:ℝ)^j * B := by
      rw [abs_mul, abs_pow, Nat.abs_cast]
      apply (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' j) (abs_nonneg α)).trans
      rw [mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hcoarse (by positivity)
    have hn0 : |α*(n:ℝ)^j - f n| ≤ 1 := (hnear n hn).round_bound.trans hη
    have hreal : |(f n:ℝ)| ≤ (r:ℝ) := by
      unfold r
      push_cast
      rw [abs_le] at hn0 hb ⊢
      constructor <;> linarith
    have hint : |f n| ≤ (r:ℤ) := by exact_mod_cast hreal
    exact mem_Icc.mpr (abs_le.mp hint)
  obtain ⟨a, _, ha⟩ := heavy_fiber T ht f hf W
  rw [hc] at ha
  let V := S.filter fun n => f n = a
  have hvm : (P:ℝ) ≤ (↑(D * slots j B):ℝ) * ∑ n ∈ V, W n := by
    rw [Nat.cast_mul, mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg D))
  have hvs : V ⊆ range (2*P) := fun n hn => mem_range.mpr
    (mem_primes.mp (hs (mem_filter.mp hn).1)).1.2
  obtain ⟨p, hpv, q, hqv, hpq, hgap⟩ := h.separated hp hU hP V hvs hvm
  have hclose (n : ℕ) (hn : n ∈ V) : |α*(n:ℝ)^j - a| ≤ η := by
    rw [← (mem_filter.mp hn).2]
    exact (hnear n (mem_filter.mp hn).1).round_bound
  have hd : |α| * ((q:ℝ)^j - (p:ℝ)^j) ≤ 2*η := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_le.mpr hpq) j
    rw [← abs_of_nonneg (sub_nonneg.mpr hpow), ← abs_mul, mul_sub, abs_le]
    have h1 := abs_le.mp (hclose p hpv)
    have h2 := abs_le.mp (hclose q hqv)
    constructor <;> linarith
  have hpow := power_gap hj (mem_primes.mp (hs (mem_filter.mp hpv).1)).1.1 hpq hgap
  refine (mul_le_mul_of_nonneg_left hpow (abs_nonneg α)).trans ?_
  rw [mul_left_comm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Accuracy
/-! # Polynomial accuracy in the depth parameter -/

noncomputable section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace ArrayChowla.Sieve

theorem eventual_accuracy (j d : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ {P : ℕ}, threshold (j+1) R ≤ P →
      Accurate j P (R^d) (weight (j+1) R P) := by
  let C := 4^(2^(j+1)) * uniformityConstant (j+1)
  have hl : Tendsto (fun R : ℕ => C *
      ((R:ℝ)^(d * 2^(j+1)) * (2⁻¹:ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (d * 2^(j+1))
        (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds zero_lt_one)] with R hr herr
  intro P hp
  have hP : 0 < P := (Nat.zero_lt_one.trans (threshold_gt (j+1) hr)).trans_le hp
  have : NeZero (4*P) := ⟨(show 0 < 4*P by positivity).ne'⟩
  refine accurate_sieve fun a b => ?_
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^(j+1) ≠ 0) zero_le_one
  rw [one_pow, Nat.cast_pow, mul_pow, mul_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (uniformity (Nat.succ_pos j) hr hp (show P ≤ 4*P by omega) a b) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by unfold C; ring)) herr.le

/-- The price of extracting density 1/T is at most T¹² at depth T. -/
theorem eventual_mass_cost (s : ℕ) :
    ∀ᶠ T : ℕ in atTop, 8 * T * loss s T ≤ ((↑(T^12:ℕ)):ℝ) := by
  have hl : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hl.eventually (eventually_ge_atTop (8 * lossConstant s))] with T ht hc
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hc' : 8 * lossConstant s ≤ (T:ℝ)^2 :=
    hc.trans (by nlinarith only [ht'])
  rw [Nat.cast_pow]
  calc
    _ ≤ 8 * T * (lossConstant s * (T:ℝ)^9) :=
      mul_le_mul_of_nonneg_left (loss_le s ht) (by positivity)
    _ = (8 * lossConstant s) * (T:ℝ)^10 := by ring
    _ ≤ (T:ℝ)^2 * (T:ℝ)^10 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by ring

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.FiniteRecurrence
/-! # Finite polynomial recurrence with a single cost bound -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
open ArrayChowla.Law

/-- Cost of the harmonic selection and the subsequent sharpening. Here
A is the denominator budget in an ordinary integer Weyl estimate. -/
def recurrenceCost (j D A : ℕ) : ℕ :=
  let B := 32*D*A
  let F := D * slots j B
  A + 512*D + B + 4*F + 8*F*B

/-- Visits at relative density 1/T in the dyadic prime band force
a rational approximation at the scale η/P^j. -/
def Recurs (j P T U : ℕ) : Prop :=
  ∀ α η : ℝ, 0 ≤ η → (U:ℝ)*η ≤ 1 → ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
    (∀ n ∈ S, Near η (α*(n:ℝ)^j)) →
      ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*η/(P:ℝ)^j) (b*α)

variable {j P T U D A : ℕ} {W : ℕ → ℝ}

theorem Accurate.recurs (h : Accurate j P U W) (hp : 0 < P)
    (hj : 0 < j) (hd : 0 < D) (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hw : MonomialBound j P D A)
    (hm : ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
      (P:ℝ) ≤ D * ∑ n ∈ S, W n) : Recurs j P T U := by
  intro α η hη hu S hs hcount hnear
  let B := 32*D*A
  have hc' : A + 512*D + B + 4*(D*slots j B) + 8*(D*slots j B)*B ≤ U := hc
  have hb : B ≤ U := by omega
  have hf : 4*(D*slots j B) ≤ U := by omega
  have hbη := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hη).trans hu
  have hdη : 512*(D:ℝ)*η ≤ 1 := (mul_le_mul_of_nonneg_right
    (show 512*(D:ℝ) ≤ U by exact_mod_cast (show 512*D ≤ U by omega)) hη).trans hu
  obtain ⟨b, hpos, hbound, a, hcoarse⟩ :=
    h.coarse hp hd (by omega) S hs (hm S hs hcount) hnear hdη hw
  have hclose (n : ℕ) (hn : n ∈ S) : Near (B*η) ((b*α-a)*(n:ℝ)^j) :=
    (hnear n hn).rescale hbound a
  have hsharp := h.sharpen hp hj hf (hf.trans hU) S hs (hm S hs hcount)
    hbη hclose hcoarse
  refine ⟨b, hpos, hbound.trans hb, a, (le_div_iff₀ (by positivity)).mpr ?_⟩
  refine hsharp.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 8*(D*slots j B)*B ≤ U by omega)) hη

theorem sieve_recurs {R : ℕ} (hj : 0 < j) (hr : 0 < R) (hd : 0 < D)
    (hp : threshold (j+1) R ≤ P) (hP : 200^4 ≤ P)
    (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hm : 8*T*loss (j+1) R ≤ (D:ℝ))
    (h : Accurate j P U (weight (j+1) R P))
    (hw : MonomialBound j P D A) : Recurs j P T U :=
  h.recurs (by omega) hj hd hU hc hw (sieve_mass hr hp (prime_count hP) hm)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.RecurrenceCost
/-! # One polynomial bounding all recurrence costs -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3 Polynomial
open scoped BigOperators

namespace ArrayChowla.Sieve

def recurrencePolynomial (j : ℕ) : Polynomial ℕ :=
  let D : Polynomial ℕ := X^12
  let A := (weylBudgetPolynomial (j-1)).comp (C 32 * D)
  let B := C 32 * D * A
  let F := D * (C 2 * (C (2^j) * B + 1) + 1)
  let L := C 26 * (X + 1) * C (2^(j+1)) + 1
  C (200^4) + X * L + (A + C 512 * D + B + C 4 * F + C 8 * F * B)

theorem recurrencePolynomial_eval (j T : ℕ) :
    (recurrencePolynomial j).eval T =
      200^4 + T * level (j+1) T +
      recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) := by
  simp only [recurrencePolynomial, recurrenceCost, level, slots, eval_add, eval_mul, eval_pow,
    eval_C, eval_X, eval_one, eval_comp, weylBudgetPolynomial_eval]

theorem eventual_recurrence_cost (j : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop,
      200^4 + T * level (j+1) T +
        recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) ≤ T^d := by
  let B := recurrencePolynomial j
  refine ⟨B.natDegree+1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B.eval 1)] with T ht hb
  rw [← recurrencePolynomial_eval, pow_succ, mul_comm _ T]
  exact (natPolynomial_eval_le_one_mul_pow B ht).trans (Nat.mul_le_mul_right _ hb)

/-- Arbitrary inverse Weyl bounds with this cost suffice. -/
theorem recurrence_of_monomial (j : ℕ) (hj : 0 < j)
    (hweyl : ∀ {P D : ℕ}, 0 < D → 0 < P → weylBudget (j-1) (32*D) ≤ P →
      MonomialBound j P D (weylBudget (j-1) (32*D))) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ,
      2^(T^d) ≤ P → Recurs j P T (T^d) := by
  obtain ⟨d, hd, hcost⟩ := eventual_recurrence_cost j
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hcost, eventual_accuracy j d,
    eventual_mass_cost (j+1)] with T ht hc ha hm
  intro P hp
  have hu : T^d ≤ P := Nat.lt_two_pow_self.le.trans hp
  have hc' : recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) ≤ T^d := by omega
  have hbudget : weylBudget (j-1) (32*T^12) ≤ P := by
    unfold recurrenceCost at hc'
    dsimp only at hc'
    omega
  have hthr : threshold (j+1) T ≤ P :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show T * level (j+1) T ≤ T^d by omega)).trans hp
  exact sieve_recurs hj ht (by positivity : 0 < T^12) hthr (by omega) hu hc' hm
    (ha hthr) (hweyl (by positivity) (by omega) hbudget)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Weyl
/-! # OAI's inverse Weyl inequality on a monomial -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Polynomial
open scoped BigOperators

namespace ArrayChowla.Sieve

theorem monomial_identity (N j : ℕ) (x : ℝ) :
    polynomialExponentialSum (C x * X^j) N =
      harmonicSum (fun _ => 1) N j x := by
  unfold polynomialExponentialSum harmonicSum
  symm
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_range] at hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a _ b _ he
    omega
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_mul, eval_C, eval_pow, eval_X, Int.cast_natCast,
      Complex.ofReal_one, one_mul, ePhase]

theorem monomial_bound {j D P : ℕ} (hj : 0 < j) (hd : 0 < D) (hp : 0 < P)
    (hw : weylBudget (j-1) (32*D) ≤ P) :
    MonomialBound j P D (weylBudget (j-1) (32*D)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  intro x hx
  rw [← monomial_identity] at hx
  obtain ⟨q, hq, hq', a, ha⟩ := polynomial_weyl_inverse k (C x * X^(k+1))
    (show 2 ≤ 32*D by omega) (natDegree_C_mul_X_pow_le _ _) (show 0 < 2*P by positivity)
      (hw.trans (show P ≤ 2*P by omega)) hx
  refine ⟨q, hq, hq', a, ?_⟩
  rw [coeff_C_mul_X_pow, ite_eq_left rfl, le_div_iff₀ (by positivity)] at ha
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (show P ≤ 2*P by omega)) _) (abs_nonneg _)).trans ha

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Recurrence
/-! # Polynomial recurrence on a dyadic band of primes

At each fixed degree the denominator bound and the loss in the
conclusion are polynomial in reciprocal density. The original input
tolerance survives even if it is much smaller than an inverse
polynomial. The only size condition on the prime scale is stated
explicitly. -/

noncomputable section
noncomputable section
open Filter Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
open ArrayChowla.Law

variable {j P T U V : ℕ}

theorem Recurs.mono (h : Recurs j P T U) (hu : U ≤ V) :
    Recurs j P T V := by
  intro α η hη hv S hs hc hnear
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hη
  obtain ⟨b, hb, hb', a, ha⟩ := h α η hη (he.trans hv) S hs hc hnear
  exact ⟨b, hb, hb'.trans hu, a, ha.trans (div_le_div_of_nonneg_right he (by positivity))⟩

/-- Main prime recurrence theorem in the single-degree form. -/
theorem prime_recurrence (j : ℕ) (hj : 0 < j) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2^(T^d) ≤ P →
      ∀ α η : ℝ, 0 ≤ η → (T:ℝ)^d*η ≤ 1 →
        ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
          (∀ p ∈ S, Near η (α*(p:ℝ)^j)) →
            ∃ b : ℕ, 0 < b ∧ b ≤ T^d ∧ Near ((T:ℝ)^d*η/(P:ℝ)^j) (b*α) := by
  simpa only [Recurs, Nat.cast_pow] using
    recurrence_of_monomial j hj (fun hd hp hw => monomial_bound hj hd hp hw)

/-- One exponent and one density cutoff suffice for every degree
between 1 and J. -/
theorem prime_recurrence_uniform (J : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2^(T^d) ≤ P →
      ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T (T^d) := by
  induction J with
  | zero => exact ⟨1, by decide, Eventually.of_forall fun _ _ _ _ h h' => by omega⟩
  | succ J ih =>
    obtain ⟨a, ha, hold⟩ := ih
    obtain ⟨b, _, hnew⟩ := recurrence_of_monomial (J+1) (Nat.succ_pos _)
      (fun hd hp hw => monomial_bound (Nat.succ_pos _) hd hp hw)
    refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [eventually_gt_atTop 0, hold, hnew] with T ht h1 h2
    intro P hp j hj hj'
    rcases lt_or_eq_of_le hj' with he | rfl
    · have hu := Nat.pow_le_pow_right ht (le_max_left a b)
      exact (h1 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)
        j hj (by omega)).mono hu
    · have hu := Nat.pow_le_pow_right ht (le_max_right a b)
      exact (h2 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)).mono hu

/-- For one coefficient the implication fails on at most a 1/T fraction
of the band. -/
theorem Recurs.exceptional (h : Recurs j P T U) (α η : ℝ) (hη : 0 ≤ η)
    (hu : U*η ≤ 1) :
    ∃ E ⊆ primes P, T*E.card ≤ (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → Near η (α*(p:ℝ)^j) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*η/(P:ℝ)^j) (b*α) := by
  classical
  let S := (primes P).filter fun p : ℕ => Near η (α*(p:ℝ)^j)
  by_cases hc : (primes P).card ≤ T*S.card
  · refine ⟨∅, empty_subset _, by simp, fun _ _ _ _ => ?_⟩
    exact h α η hη hu S (filter_subset _ _) hc (fun _ hn => (mem_filter.mp hn).2)
  · exact ⟨S, filter_subset _ _, (lt_of_not_ge hc).le,
      fun _ hp he hh => False.elim (he (mem_filter.mpr ⟨hp,hh⟩))⟩

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Simultaneous
/-! # One exceptional set for a finite list of coefficients

The list may vary with all scales. The estimates are uniform in its
members and pay only the cardinality of the list. -/

noncomputable section
noncomputable section
open Filter Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
open ArrayChowla.Law

variable {ι : Type*} {P T U J : ℕ}

theorem recurrence_list (I : Finset ι) (j : ι → ℕ) (α η : ι → ℝ)
    (hrec : ∀ i ∈ I, Recurs (j i) P T U)
    (hη : ∀ i ∈ I, 0 ≤ η i) (hu : ∀ i ∈ I, U * η i ≤ 1) :
    ∃ E ⊆ primes P, T*E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (η i) (α i*(p:ℝ)^(j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U * η i / (P:ℝ)^(j i)) (b * α i) := by
  classical
  choose! E he hm hr using fun i hi =>
    (hrec i hi).exceptional (α i) (η i) (hη i hi) (hu i hi)
  refine ⟨I.biUnion E, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hp'⟩ := mem_biUnion.mp hp
    exact he i hi hp'
  · calc
      _ ≤ T * ∑ i ∈ I, (E i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ I, T * (E i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ I, (primes P).card := sum_le_sum hm
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  · intro p hp hbad i hi
    exact hr i hi p hp fun h => hbad (mem_biUnion.mpr ⟨i, hi, h⟩)

/-- Clearing the small scale H in each coefficient changes the final
tolerance to the corresponding power of the product PH. -/
theorem recurrence_dilated (I : Finset ι) (j : ι → ℕ) (α : ι → ℝ)
    (hrec : ∀ n : ℕ, 0 < n → n ≤ J → Recurs n P T U)
    (hj : ∀ i ∈ I, 0 < j i ∧ j i ≤ J)
    {Q H : ℝ} (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hu : U*Q ≤ H) :
    ∃ E ⊆ primes P, T*E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (Q/H^(j i)) (α i*(p:ℝ)^(j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*Q/(P*H)^(j i)) (b * α i) := by
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hsmall (i) (hi : i ∈ I) : U * (Q/H^(j i)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact hu.trans (le_self_pow₀ hH (hj i hi).1.ne')
  obtain ⟨E, hs, he, h⟩ := recurrence_list I j α (fun i => Q/H^(j i))
    (fun i hi => hrec _ (hj i hi).1 (hj i hi).2) (fun _ _ => by positivity) hsmall
  refine ⟨E, hs, he, fun p hp hp' i hi hn => ?_⟩
  obtain ⟨b,hb,hb',ht⟩ := h p hp hp' i hi hn
  refine ⟨b,hb,hb',?_⟩
  rw [mul_pow, mul_comm ((P:ℝ)^(j i)), ← div_div, mul_div_assoc]
  exact ht

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Square
/-! # Squaring before prime majorization

In the square, the two starting points differ by a new parameter d.
At fixed d both occurrences of a slope combine into a single bounded
function. Thus a k-term sample needs only the k-th Gowers norm of
the unbounded sieve discrepancy. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 ArrayChowla.LinearForms
open scoped BigOperators

namespace ArrayChowla.Sieve

section Ring
variable {K : Type*} [CommRing K] [Fintype K] {k : ℕ}

def progression (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v, ∏ i, F i (v + h i * p)

lemma progression_bound_one (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (p : K) :
    ‖progression h F p‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro v _
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hF i _

private lemma sq_complex (a : ℂ) : ((‖a‖^2 : ℝ) : ℂ) = a * star a := by
  change _ = a * starRingEnd ℂ a
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem progression_square (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) :
    ((‖progression h F p‖^2 : ℝ) : ℂ) =
    𝔼 d, progression h (fun i => multiplicativeDerivative (F i) d) p := by
  let v (x : K) := ∏ i, F i (x + h i * p)
  rw [sq_complex]
  change (𝔼 x, v x) * star (𝔼 x, v x) = _
  rw [← gowersMoment_one]
  change (𝔼 d, 𝔼 x, v x * star (v (x+d))) = _
  refine expect_congr rfl fun d _ => expect_congr rfl fun x _ => ?_
  change v x * (starRingEnd ℂ) (v (x+d)) = _
  unfold v
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [multiplicativeDerivative, starRingEnd_apply, add_right_comm x d]

theorem progression_square_test (hk : 0 < k) (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (b : K → ℂ) :
    ‖𝔼 p, b p * ((‖progression h F p‖^2 : ℝ) : ℂ)‖ ≤ gowersNorm k b := by
  simp only [progression_square, mul_expect]
  rw [expect_comm]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro d _
  simp only [progression, mul_expect]
  apply progression_bound hk
  intro i x
  rw [multiplicativeDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hF i x)).trans (hF i _)

end Ring

section Field
variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

theorem unweighted_square (h : Fin (k+1) → K) (F : Fin (k+1) → K → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    (𝔼 p, ‖progression h F p‖^2) ≤ gowersNorm (k+1) (F 0) := by
  have hb := progression_weighted_bound (h 0) (fun i : Fin k => h i.succ)
    hne (F 0) (fun p => star (progression h F p)) (fun i => F i.succ)
    (fun x => by rw [norm_star]; exact progression_bound_one h F hF x)
    (fun i => hF i.succ)
  have he (p : K) : (𝔼 v, star (progression h F p) *
      (F 0 (v + h 0 * p) * ∏ i : Fin k, F i.succ (v + h i.succ * p))) =
      ((‖progression h F p‖^2 : ℝ) : ℂ) := by
    rw [← mul_expect, sq_complex, mul_comm]
    congr 1
    unfold progression
    exact expect_congr rfl fun v _ => (Fin.prod_univ_succ (fun i => F i (v + h i * p))).symm
  simp only [he, ← complex_ofReal_expect, Complex.norm_real, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

end Field

variable {s R P N : ℕ} [Fact N.Prime]

lemma weight_square (hs : 0 < s) (h : Fin s → ZMod N) (F : Fin s → ZMod N → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (s₀ P R : ℕ) :
    (𝔼 p, weight s₀ R P p.val * ‖progression h F p‖^2) ≤
      (𝔼 p, ‖progression h F p‖^2) + gowersNorm s (fluctuation s₀ R P 0 N (N := N)) := by
  have hb := progression_square_test hs h F hF (fluctuation s₀ R P 0 N)
  have he (p : ZMod N) :
      fluctuation s₀ R P 0 N p * ((‖progression h F p‖^2 : ℝ) : ℂ) =
      ((weight s₀ R P p.val * ‖progression h F p‖^2 - ‖progression h F p‖^2 : ℝ) : ℂ) := by
    have hp : p.val ∈ Ico 0 N := mem_Ico.mpr ⟨Nat.zero_le _, p.val_lt⟩
    rw [fluctuation, ite_eq_left hp]
    push_cast
    ring
  simp only [he, ← complex_ofReal_expect, expect_sub_distrib, Complex.norm_real,
    Real.norm_eq_abs] at hb
  linarith [(le_abs_self _).trans hb]

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Sample
/-! # Arbitrary bounded prime weights in samples of linear forms -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 ArrayChowla.LinearForms
open scoped BigOperators

namespace ArrayChowla.Sieve

private lemma square_mean {ι : Type*} (T : Finset ι) (a b : ι → ℂ)
    (ha : ∀ n ∈ T, ‖a n‖ ≤ 1) :
    ‖𝔼 n ∈ T, a n * b n‖ ^ 2 ≤ 𝔼 n ∈ T, ‖b n‖^2 := by
  by_cases hT : T.Nonempty
  · have h : ‖𝔼 n ∈ T, a n * b n‖ ≤ 𝔼 n ∈ T, ‖b n‖ := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
      intro n hn
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha n hn)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    simpa only [mul_one, one_pow, expect_const hT] using
      expect_mul_sq_le_sq_mul_sq T (fun n => ‖b n‖) (fun _ => (1:ℝ))
  · simp [not_nonempty_iff_eq_empty.mp hT]

variable {N s R P k : ℕ}

/-- Remove the outer prime weight once, before the two Cauchy--Schwarz
estimates for the progression. Arbitrary subsets of primes are allowed. -/
theorem sample_majorized [NeZero N] (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1) (b : ZMod N → ℂ) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * b n‖^2 ≤
      loss s R * 𝔼 x : ZMod N, weight s R P x.val * ‖b x‖^2 := by
  let φ (n : ℕ) : ZMod N := n
  let W (z : ZMod N) := weight s R P z.val * ‖b z‖^2
  have hφ (n : ℕ) (hn : n ∈ S) : (φ n).val = n := ZMod.val_natCast_of_lt (hS n hn).2.2
  have hin : Set.InjOn φ S := by
    intro i hi j hj he
    exact (hφ i hi).symm.trans ((congrArg ZMod.val he).trans (hφ j hj))
  have hw (x : ZMod N) : 0 ≤ W x := mul_nonneg (weight_nonneg _ _ _ _) (sq_nonneg _)
  have hl := (loss_pos s hR).le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by
    exact_mod_cast ((threshold_gt s hR).le.trans hP))
  have hsum : Real.log P * (∑ n ∈ S, ‖b (φ n)‖^2) ≤ loss s R * ∑ x, W x := by
    calc
      _ ≤ loss s R * ∑ x ∈ S.image φ, W x := by
        rw [sum_image hin, mul_sum, mul_sum]
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h₁, h₂, _⟩ := hS n hn
        change _ ≤ loss s R * (weight s R P (φ n).val * ‖b (φ n)‖^2)
        rw [hφ n hn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (prime_le_weight hR hP h₁ h₂) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw x) hl
  calc
    _ ≤ Real.log P * (S.card / (N : ℝ)) * (𝔼 n ∈ S, ‖b (φ n)‖^2) :=
      mul_le_mul_of_nonneg_left (square_mean S a (fun n => b (φ n)) ha) (by positivity)
    _ = (Real.log P * ∑ n ∈ S, ‖b (φ n)‖^2) / N := by
      rw [← card_mul_expect]
      ring
    _ ≤ (loss s R * ∑ x, W x) / N := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by rw [Fintype.expect_eq_sum_div_card, ZMod.card, mul_div_assoc]

variable [Fact N.Prime]

/-- The field endpoint. The characteristic N may be any prime large
enough for the tested integers. The other slopes need only differ
from the first. -/
theorem prime_progression (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (h : Fin (k+1) → ZMod N) (F : Fin (k+1) → ZMod N → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * progression h F n‖^2 ≤
      loss s R * (gowersNorm s (F 0) +
        gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  refine (sample_majorized hR hP S hS a ha (progression h F)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((weight_square (Nat.succ_pos k) h F hF s P R).trans
      (add_le_add ((unweighted_square h F hne hF).trans
        (gowersNorm_mono (Nat.succ_pos k) hks _))
        (gowersNorm_mono (Nat.succ_pos k) hks _))) (loss_pos _ hR).le

end ArrayChowla.Sieve
end
end

-- Chowla.Transport.Grid
/-! # Exact denominator arithmetic for affine pullback

A coordinate integral after multiplication by pʲ is already integral
if its small rational approximation can be cleared by a denominator
strictly less than p. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Transport

def Whole (x : ℝ) : Prop := ∃ z : ℤ, (z:ℝ) = x

def OnGrid {ι : Type*} (q : ℕ) (x : ι → ℝ) : Prop :=
  ∀ i, Whole ((q:ℝ) * x i)

namespace Whole

variable {x y : ℝ}

protected lemma zero : Whole 0 := ⟨0, Int.cast_zero⟩
lemma of_int (m : ℤ) : Whole (m:ℝ) := ⟨m, rfl⟩
lemma of_nat (m : ℕ) : Whole (m:ℝ) := ⟨m, by simp⟩

lemma add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a+b, by push_cast; rfl⟩

lemma sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a-b, by push_cast; rfl⟩

lemma mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a*b, by push_cast; rfl⟩

lemma pow (hx : Whole x) (k : ℕ) : Whole (x^k) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a^k, by push_cast; rfl⟩

lemma sum {ι : Type*} {f : ι → ℝ} {S : Finset ι} (h : ∀ i ∈ S, Whole (f i)) :
    Whole (∑ i ∈ S, f i) := by
  classical
  choose! a ha using h
  exact ⟨∑ i ∈ S, a i, by rw [Int.cast_sum]; exact sum_congr rfl ha⟩

lemma eq_zero (hx : Whole x) (hs : |x| < 1) : x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  have ha : |a| < 1 := by exact_mod_cast hs
  rw [abs_lt] at ha
  have : a = 0 := by omega
  simp [this]

lemma coprime {m n : ℕ} (hm : Whole (m*x)) (hn : Whole (n*x)) (hc : m.Coprime n) :
    Whole x := by
  obtain ⟨a, b, h⟩ := hc.isCoprime
  have he : (a:ℝ)*m + (b:ℝ)*n = 1 := by exact_mod_cast h
  have hs := ((of_int a).mul hm).add ((of_int b).mul hn)
  rwa [← mul_assoc, ← mul_assoc, ← add_mul, he, one_mul] at hs

/-- No denominators depending on the inverse theorem survive this step. -/
theorem remove_prime {p j b : ℕ} (hp : p.Prime) (hb : 0 < b) (hbp : b < p)
    (hx : Whole ((p:ℝ)^j * x)) (a : ℤ)
    (hs : |(p:ℝ)^j * (b*x-a)| < 1) : Whole x := by
  have hi : Whole ((p:ℝ)^j * (b*x-a)) := by
    rw [mul_sub, mul_left_comm _ (b:ℝ)]
    exact ((of_nat b).mul hx).sub (((of_nat p).pow j).mul (of_int a))
  have he := (mul_eq_zero.mp (hi.eq_zero hs)).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hb' : Whole (b*x) := ⟨a, (sub_eq_zero.mp he).symm⟩
  have hcop : p.Coprime b := hp.coprime_iff_not_dvd.mpr (fun hd => hbp.not_ge
    (Nat.le_of_dvd hb hd))
  apply coprime (m := p^j) _ hb' (hcop.pow_left j)
  rwa [Nat.cast_pow]

end Whole

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Matrix
/-! # A graded triangular change of variable

A row of degree j has diagonal pʲ. Its coefficient in any column of
higher degree i is bounded by K pⁱ and has denominator dividing L.
Only the number J of degrees enters the exponent of the inverse bound. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Transport

variable {ι : Type*} [Fintype ι]

def Smooth (d : ι → ℕ) (H E : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, |x i| * H^(d i) ≤ E

def expanded (J D : ℕ) (K E : ℝ) : ℝ := E * (1 + D*K)^(J+1)

structure Triangle (d : ι → ℕ) (p L : ℕ) (K : ℝ)
    (f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop where
  row : ∀ i, ∃ c : ι → ℝ,
    (∀ k, d k ≤ d i → c k = 0) ∧
    (∀ k, Whole (L * c k)) ∧
    (∀ k, |c k| ≤ K * (p:ℝ)^(d k)) ∧
    (∀ x, f x i = (p:ℝ)^(d i) * x i + ∑ k, c k * x k)

variable {d : ι → ℕ} {p L J : ℕ} {K E H : ℝ}
  {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {x : ι → ℝ}

omit [Fintype ι] in
lemma Smooth.mono {M : ℝ} (h : Smooth d H E x) (hm : 0 ≤ M) (hm' : M ≤ H) :
    Smooth d M E x := fun i => (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm hm' _) (abs_nonneg _)).trans (h i)

omit [Fintype ι] in
lemma Smooth.abs (h : Smooth d H E x) (hh : 1 ≤ H) (i : ι) : |x i| ≤ E :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hh)).trans (h i)

lemma expanded_nonneg (J D : ℕ) (hk : 0 ≤ K) (he : 0 ≤ E) : 0 ≤ expanded J D K E := by
  unfold expanded
  positivity

theorem Triangle.smooth (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hk : 0 ≤ K) (he : 0 ≤ E) (hh : 1 ≤ H) (hf : Smooth d H E (f x)) :
    Smooth d (p*H) (expanded J (Fintype.card ι) K E) x := by
  let B := 1 + (Fintype.card ι : ℝ) * K
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hb' := zero_le_one.trans hb
  have hh' := zero_le_one.trans hh
  have descent (t : ℕ) : ∀ i, J+1 ≤ d i+t → |x i| * (p*H)^(d i) ≤ E * B^t := by
    induction t with
    | zero =>
      intro i hi
      have := hd i
      omega
    | succ t ih =>
      intro i hi
      obtain ⟨c, hz, _, hc, hout⟩ := h.row i
      have hterm (k : ι) : |c k * x k| * H^(d i) ≤ K * (E * B^t) := by
        rcases le_or_gt (d k) (d i) with hk' | hk'
        · rw [hz k hk', zero_mul, abs_zero, zero_mul]
          positivity
        · rw [abs_mul]
          calc
            _ ≤ K * (p:ℝ)^(d k) * |x k| * H^(d k) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _))
                (pow_le_pow_right₀ hh hk'.le) (by positivity) (by positivity)
            _ = K * (|x k| * (p*H)^(d k)) := by rw [mul_pow]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (ih k (by omega)) hk
      have hsum : |∑ k, c k * x k| * H^(d i) ≤
          (Fintype.card ι : ℝ) * (K * (E * B^t)) := by
        refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
          (show 0 ≤ H^(d i) by positivity)).trans ?_
        rw [sum_mul]
        exact (sum_le_sum fun k _ => hterm k).trans_eq
          (by rw [sum_const, card_univ, nsmul_eq_mul])
      have hdiag : |x i| * (p*H)^(d i) =
          |f x i - ∑ k, c k * x k| * H^(d i) := by
        rw [hout, add_sub_cancel_right, abs_mul, abs_pow, Nat.abs_cast, mul_pow]
        ring
      rw [hdiag]
      calc
        _ ≤ (|f x i| + |∑ k, c k * x k|) * H^(d i) :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
        _ ≤ E * B^t + (Fintype.card ι:ℝ) * (K * (E * B^t)) := by
          rw [add_mul]
          exact add_le_add ((hf i).trans (le_mul_of_one_le_right he (one_le_pow₀ hb))) hsum
        _ = E * B^(t+1) := by rw [pow_succ]; unfold B; ring
  exact fun i => descent (J+1) i (by omega)

theorem Triangle.injective (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hp : 0 < p) (hk : 0 ≤ K) : Function.Injective f := by
  intro u v he
  have hz : Smooth d 1 0 (f (u-v)) := by
    rw [map_sub, he, sub_self]
    intro i
    simp
  have hx := h.smooth hd hk le_rfl le_rfl hz
  have hp' : (1:ℝ) ≤ p*1 := by simpa using (show (1:ℝ) ≤ p by exact_mod_cast hp)
  apply sub_eq_zero.mp
  ext i
  have hi := hx.abs hp' i
  simpa [expanded] using hi

theorem Triangle.surjective (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hp : 0 < p) (hk : 0 ≤ K) : Function.Surjective f :=
  LinearMap.injective_iff_surjective.mp (h.injective hd hp hk)

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Scalar
/-! # Removing the prime from a single lifted coefficient

The order-zero coordinate is handled separately in the triangular step.
At positive order j the recurrence test is at precision Q/Hʲ. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Transport
open ArrayChowla.Sieve ArrayChowla.Law

def Detects (P U p j : ℕ) (Q H θ : ℝ) : Prop :=
  Near (Q/H^j) (θ * (p:ℝ)^j) →
    ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*Q/(P*H)^j) (b*θ)

variable {P U p J j : ℕ} {Q H x y : ℝ}

theorem Detects.whole (h : Detects P U p j Q H (x+y)) (hp : p ∈ primes P)
    (hj : 0 < j) (hj' : j ≤ J) (hH : 1 ≤ H)
    (hU : U < P) (hsize : ((2:ℝ)^J+1) * U * Q < H)
    (hx : |x * (p:ℝ)^j| * H^j ≤ Q) (hy : Whole ((p:ℝ)^j * y)) :
    Whole y := by
  obtain ⟨⟨hp₁,hp₂⟩,hp'⟩ := mem_primes.mp hp
  have hP : 0 < P := by omega
  have hH' := zero_lt_one.trans_le hH
  have hn : Near (Q/H^j) ((x+y) * (p:ℝ)^j) := by
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, ?_⟩
    rw [hz, add_mul, mul_comm y, add_sub_cancel_right]
    exact (le_div_iff₀ (by positivity)).mpr hx
  obtain ⟨b, hb, hbU, a, ha⟩ := h hn
  apply Whole.remove_prime hp' hb (by omega : b < p) hy a
  have ha' := (le_div_iff₀ (by positivity : 0 < (P*H)^j)).mp ha
  have hs : (p:ℝ)^j * H^j ≤ 2^J * (P*H)^j := by
    calc
      _ ≤ (2*(P:ℝ))^j * H^j :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp₂.le) _) (by positivity)
      _ = 2^j * (P*H)^j := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj') (by positivity)
  have ha'' : |(p:ℝ)^j * (b*(x+y)-a)| * H^j ≤ 2^J * (U*Q) := by
    rw [abs_mul, abs_pow, Nat.abs_cast, mul_comm ((p:ℝ)^j), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ha' (by positivity))
  have hb' : |b * (x*(p:ℝ)^j)| * H^j ≤ U*Q := by
    rw [abs_mul, Nat.abs_cast, mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hbU) hx (by positivity) (Nat.cast_nonneg _)
  have hz : |(p:ℝ)^j * (b*y-a)| * H^j ≤ ((2:ℝ)^J+1)*U*Q := by
    rw [show (p:ℝ)^j * (b*y-a) =
      (p:ℝ)^j * (b*(x+y)-a) - b*(x*(p:ℝ)^j) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : 0 ≤ H^j)).trans ?_
    rw [add_mul]
    exact (add_le_add ha'' hb').trans_eq (by ring)
  apply (mul_lt_mul_iff_left₀ (show 0 < H^j by positivity)).mp
  rw [one_mul]
  exact (hz.trans_lt hsize).trans_le (le_self_pow₀ hH hj.ne')

end ArrayChowla.Transport
end
end
