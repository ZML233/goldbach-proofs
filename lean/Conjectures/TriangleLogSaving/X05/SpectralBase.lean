import Mathlib
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.TriangleLogSaving.X05.MacroBase
import Conjectures.TriangleLogSaving.X05.PrimeBounds


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Spectral

open Finset MeasureTheory Filter
open AM110Seed AM110Tent AM110Proof
open AnalyticNumberTheory.RiemannZeta
open X05Prime
open scoped Classical Interval Topology

/-! ### 1. Harmonic Sum and Coprime Dirichlet Polynomial Mean Square -/

lemma sum_inv_le_one_add_log {B : ℕ} (hB : 1 ≤ B) :
    (∑ d ∈ Icc 1 B, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (B : ℝ) := by
  induction B with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hih := ih hk1
      have hstep := AM110Seed.log_step k hk1
      push_cast at hstep ⊢
      linarith

/-- Dirichlet polynomial over a finite set `S` with real weights `w`. -/
def dirPoly (S : Finset ℕ) (w : ℕ → ℝ) (γ : ℝ) : ℂ :=
  ∑ s ∈ S, (w s : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (Real.log (s : ℝ) : ℂ))

lemma norm_dirPoly_le (S : Finset ℕ) (w : ℕ → ℝ) (γ : ℝ) :
    ‖dirPoly S w γ‖ ≤ ∑ s ∈ S, |w s| := by
  unfold dirPoly
  refine (norm_sum_le S _).trans (sum_le_sum fun s _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : -Complex.I * (γ : ℂ) * (Real.log (s : ℝ) : ℂ) = ((-(γ * Real.log (s : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact expansion of `‖dirPoly S w γ‖ ^ 2` into diagonal and ordered pairs `s₁ < s₂`. -/
lemma norm_sq_dirPoly (S : Finset ℕ) (w : ℕ → ℝ) (γ : ℝ) (hS : ∀ s ∈ S, 1 ≤ s) :
    ‖dirPoly S w γ‖ ^ 2 =
      (∑ s ∈ S, (w s) ^ 2) +
      2 * (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
        w s₁ * w s₂ * Real.cos (γ * shift s₂ s₁)) := by
  have hsq : (‖dirPoly S w γ‖ ^ 2 : ℝ) = (dirPoly S w γ * starRingEnd ℂ (dirPoly S w γ)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsq]
  conv_lhs =>
    unfold dirPoly
    rw [map_sum, sum_mul]
    simp only [mul_sum, Complex.re_sum]
  have hterm : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      ((w s₁ : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (Real.log (s₁ : ℝ) : ℂ)) *
        starRingEnd ℂ ((w s₂ : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (Real.log (s₂ : ℝ) : ℂ)))).re =
      w s₁ * w s₂ * Real.cos (γ * (Real.log (s₂ : ℝ) - Real.log (s₁ : ℝ))) := by
    intro s₁ _ s₂ _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-Complex.I * (γ : ℂ) * (Real.log (s₂ : ℝ) : ℂ)) =
        Complex.I * (γ : ℂ) * (Real.log (s₂ : ℝ) : ℂ) := by
      rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [hconj]
    have hmul : (w s₁ : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (Real.log (s₁ : ℝ) : ℂ)) *
        ((w s₂ : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (Real.log (s₂ : ℝ) : ℂ))) =
        ((w s₁ * w s₂ : ℝ) : ℂ) * Complex.exp (((γ * (Real.log (s₂ : ℝ) - Real.log (s₁ : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      have hexp : Complex.exp (-Complex.I * (γ : ℂ) * (Real.log (s₁ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (γ : ℂ) * (Real.log (s₂ : ℝ) : ℂ)) =
          Complex.exp (((γ * (Real.log (s₂ : ℝ) - Real.log (s₁ : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hrew : (∑ s₁ ∈ S, ∑ s₂ ∈ S,
      ((w s₁ : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (Real.log (s₁ : ℝ) : ℂ)) *
        starRingEnd ℂ ((w s₂ : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (Real.log (s₂ : ℝ) : ℂ)))).re) =
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, w s₁ * w s₂ * Real.cos (γ * (Real.log (s₂ : ℝ) - Real.log (s₁ : ℝ))) :=
    sum_congr rfl fun s₁ hs₁ => sum_congr rfl fun s₂ hs₂ => hterm s₁ hs₁ s₂ hs₂
  rw [hrew]
  let f : ℕ → ℕ → ℝ := fun s₁ s₂ => w s₁ * w s₂ * Real.cos (γ * (Real.log (s₂ : ℝ) - Real.log (s₁ : ℝ)))
  have hsymm : ∀ s₁ s₂, f s₁ s₂ = f s₂ s₁ := by
    intro s₁ s₂; dsimp only [f]
    have hcos : Real.cos (γ * (Real.log (s₂ : ℝ) - Real.log (s₁ : ℝ))) =
        Real.cos (γ * (Real.log (s₁ : ℝ) - Real.log (s₂ : ℝ))) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hcos]; ring
  have hsplit : (∑ s₁ ∈ S, ∑ s₂ ∈ S, f s₁ s₂) =
      (∑ s₁ ∈ S, f s₁ s₁) +
      (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), f s₁ s₂) +
      (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₂ < s₁), f s₁ s₂) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s₁ hs₁ => ?_
    have h1 := (sum_filter_add_sum_filter_not S (fun s₂ => s₂ = s₁) (fun s₂ => f s₁ s₂)).symm
    have hdiag : (∑ s₂ ∈ S.filter (fun s₂ => s₂ = s₁), f s₁ s₂) = f s₁ s₁ := by
      have : S.filter (fun s₂ => s₂ = s₁) = {s₁} := by
        ext x; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hs₁, h⟩⟩
      rw [this, sum_singleton]
    have hne_split := (sum_filter_add_sum_filter_not (S.filter (fun s₂ => ¬ s₂ = s₁)) (fun s₂ => s₁ < s₂) (fun s₂ => f s₁ s₂)).symm
    have hlt1 : (S.filter (fun s₂ => ¬ s₂ = s₁)).filter (fun s₂ => s₁ < s₂) = S.filter (fun s₂ => s₁ < s₂) := by
      ext x; simp only [mem_filter]; constructor
      · rintro ⟨⟨hx, _⟩, hlt⟩; exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩; exact ⟨⟨hx, by omega⟩, hlt⟩
    have hlt2 : (S.filter (fun s₂ => ¬ s₂ = s₁)).filter (fun s₂ => ¬ s₁ < s₂) = S.filter (fun s₂ => s₂ < s₁) := by
      ext x; simp only [mem_filter]; constructor
      · rintro ⟨⟨hx, hne⟩, hnot⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hx, hlt⟩; exact ⟨⟨hx, by omega⟩, by omega⟩
    rw [h1, hdiag, hne_split, hlt1, hlt2]; ring
  have hswap : (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₂ < s₁), f s₁ s₂) =
      ∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), f s₁ s₂ := by
    calc
      (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₂ < s₁), f s₁ s₂)
        = ∑ s₁ ∈ S, ∑ s₂ ∈ S, if s₂ < s₁ then f s₁ s₂ else 0 := by
            refine sum_congr rfl fun _ _ => sum_filter ..
      _ = ∑ s₂ ∈ S, ∑ s₁ ∈ S, if s₂ < s₁ then f s₂ s₁ else 0 := by
            rw [sum_comm]; refine sum_congr rfl fun s₂ _ => sum_congr rfl fun s₁ _ => by rw [hsymm]
      _ = ∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), f s₁ s₂ := by
            refine sum_congr rfl fun _ _ => (sum_filter ..).symm
  have hdiag_eq : (∑ s₁ ∈ S, f s₁ s₁) = ∑ s ∈ S, (w s) ^ 2 := by
    refine sum_congr rfl fun s _ => ?_
    dsimp only [f]; simp [sq]
  have hoff_eq : (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), f s₁ s₂) =
      ∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), w s₁ * w s₂ * Real.cos (γ * shift s₂ s₁) := by
    refine sum_congr rfl fun s₁ hs₁ => sum_congr rfl fun s₂ hs₂ => ?_
    dsimp only [f, shift]
    have h1 : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast hS s₁ hs₁
    have h2 : (0 : ℝ) < (s₂ : ℝ) := by exact_mod_cast hS s₂ (mem_filter.mp hs₂).1
    rw [Real.log_div h2.ne' h1.ne']
  change (∑ s₁ ∈ S, ∑ s₂ ∈ S, f s₁ s₂) = _
  rw [hsplit, hswap, hdiag_eq, hoff_eq]
  set A := ∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), w s₁ * w s₂ * Real.cos (γ * shift s₂ s₁)
  ring

/-- **Master Coprime Dirichlet Mean-Square Theorem**:
For ANY finite set `S ⊆ Icc 2 B` of pairwise coprime integers, weights `0 ≤ w s ≤ C_w / √s`,
and `T ≥ max 20 (4 * B)`, the weighted mean square of `dirPoly S w γ_k` over all zeta zeros is
`≤ C_ms * C_w^2 * ((∑ s ∈ S, 1/s) * T * log T + S.card * (1 + log B))`. -/
theorem coprime_dirichlet_mean_square (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C_ms : ℝ, 0 < C_ms ∧
    ∀ (B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w T : ℝ),
      2 ≤ B → 0 ≤ C_w →
      (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      max 20 (4 * (B : ℝ)) ≤ T →
      Summable (fun k => W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ∧
      (∑' k, W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
        C_ms * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T +
          (S.card : ℝ) * (1 + Real.log (B : ℝ))) := by
  obtain ⟨C_W, hCW_pos, hWbd⟩ := weight_bound Z hRH
  refine ⟨C_W + 16, by positivity, fun B S w C_w T hB2 hCw hSB hcop hw hT => ?_⟩
  have hT20 : 20 ≤ T := le_trans (le_max_left _ _) hT
  have hT4B : 4 * (B : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := by linarith
  have hlogT1 : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le hTpos).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  obtain ⟨hW, hWsum⟩ := hWbd T hT20
  have hS1 : ∀ s ∈ S, 1 ≤ s := fun s hs => le_trans (by decide : 1 ≤ 2) (mem_Icc.mp (hSB s hs)).1
  -- Summability
  have hsum_ms : Summable (fun k => W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) := by
    let M := (∑ s ∈ S, |w s|) ^ 2
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (W_nonneg Z T k) (sq_nonneg _)) (fun k => ?_) (hW.mul_right M)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_dirPoly_le S w _) 2) (W_nonneg Z T k)
  refine ⟨hsum_ms, ?_⟩
  -- Expand tsum into diagonal + off-diagonal `spectrum Z T (shift s₂ s₁)`
  have hexpand : (∑' k, W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) =
      (∑ s ∈ S, (w s) ^ 2) * (∑' k, W Z T k) +
      2 * (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
        w s₁ * w s₂ * spectrum Z T (shift s₂ s₁)) := by
    have hpt : ∀ k, W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2 =
        W Z T k * (∑ s ∈ S, (w s) ^ 2) +
        2 * (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
          (w s₁ * w s₂) * wave Z T k (shift s₂ s₁)) := by
      intro k
      rw [norm_sq_dirPoly S w _ hS1, mul_add]
      congr 1
      rw [← mul_assoc, mul_comm (W Z T k) 2, mul_assoc, mul_sum]
      congr 1; refine sum_congr rfl fun s₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s₂ _ => ?_
      unfold wave; ring
    simp_rw [hpt]
    have hS_diag : Summable (fun k => W Z T k * (∑ s ∈ S, (w s) ^ 2)) := hW.mul_right _
    have hS_pair : ∀ s₁ ∈ S, ∀ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
        Summable (fun k => (w s₁ * w s₂) * wave Z T k (shift s₂ s₁)) := fun s₁ _ s₂ _ =>
      (wave_summable hW _).mul_left _
    have hS_off : Summable (fun k => 2 * (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
        (w s₁ * w s₂) * wave Z T k (shift s₂ s₁))) :=
      (summable_sum fun s₁ hs₁ => summable_sum fun s₂ hs₂ => hS_pair s₁ hs₁ s₂ hs₂).mul_left 2
    rw [Summable.tsum_add hS_diag hS_off, tsum_mul_right, mul_comm (∑' k, W Z T k), tsum_mul_left]
    congr 2
    rw [Summable.tsum_finsetSum fun s₁ hs₁ => summable_sum fun s₂ hs₂ => hS_pair s₁ hs₁ s₂ hs₂]
    refine sum_congr rfl fun s₁ hs₁ => ?_
    rw [Summable.tsum_finsetSum fun s₂ hs₂ => hS_pair s₁ hs₁ s₂ hs₂]
    refine sum_congr rfl fun s₂ _ => ?_
    rw [tsum_mul_left]; rfl
  rw [hexpand]
  -- 1. Diagonal bound
  have hdiag : (∑ s ∈ S, (w s) ^ 2) * (∑' k, W Z T k) ≤
      C_W * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T) := by
    have hws : (∑ s ∈ S, (w s) ^ 2) ≤ C_w ^ 2 * ∑ s ∈ S, (1 : ℝ) / (s : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      have h1 := pow_le_pow_left₀ (hw s hs).1 (hw s hs).2 2
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg s)] at h1
      exact h1.trans_eq (by ring)
    have h1 := mul_le_mul hws hWsum (tsum_nonneg (W_nonneg Z T)) (by positivity)
    exact h1.trans_eq (by ring)
  -- 2. Off-diagonal pointwise bound via `compare_spec` with `primeWave = 0`
  have hoff_pt : ∀ s₁ ∈ S, ∀ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
      w s₁ * w s₂ * spectrum Z T (shift s₂ s₁) ≤
      C_w ^ 2 * (4 / (s₁ : ℝ) +
        (if 2 * s₁ ≤ s₂ then 4 / (s₁ : ℝ) else 4 / ((s₂ - s₁ : ℕ) : ℝ))) := by
    intro s₁ hs₁ s₂ hs₂
    have hs₂_mem : s₂ ∈ S := (mem_filter.mp hs₂).1
    have hlt : s₁ < s₂ := (mem_filter.mp hs₂).2
    have hs₁_ge2 : 2 ≤ s₁ := (mem_Icc.mp (hSB s₁ hs₁)).1
    have hs₂_leB : s₂ ≤ B := (mem_Icc.mp (hSB s₂ hs₂_mem)).2
    have hcop' : Nat.Coprime s₂ s₁ := hcop s₂ hs₂_mem s₁ hs₁ hlt.ne'
    have hsep_T : 2 / T ≤ 1 / ((s₂ : ℝ) + 1) := by
      have hB_le : (s₂ : ℝ) + 1 ≤ 2 * (B : ℝ) := by
        have : (s₂ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hs₂_leB
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
        linarith
      rw [div_le_div_iff₀ hTpos (by positivity)]; linarith
    have hu_ge2 : 2 / T ≤ shift s₂ s₁ :=
      hsep_T.trans (AM110Seed.shift_pos (by omega) hlt)
    have hu_ge1 : 1 / T ≤ shift s₂ s₁ :=
      (div_le_div_of_nonneg_right (by norm_num) hTpos.le).trans hu_ge2
    have hu_nn : 0 ≤ shift s₂ s₁ := le_trans (by positivity) hu_ge1
    -- `primeWave T (shift s₂ s₁) = 0` by `reduced_nonintegral` + `dilation_sep`!
    have hpw0 : primeWave T (shift s₂ s₁) = 0 := by
      unfold primeWave
      have hterm0 : ∀ m : ℕ, primeTerm (tentWindow T (shift s₂ s₁)) m = 0 := by
        intro m
        have h1 := pulse_prime_eq hTpos hu_ge1 m
        rw [abs_of_nonneg hu_nn] at h1
        rw [h1]
        by_cases hm0 : m = 0
        · subst hm0; simp [pulse]
        · have hne : m * s₁ ≠ s₂ := AM110Seed.reduced_nonintegral (by omega) hcop'
          have hsep := AM110Seed.dilation_sep (by omega : 0 < s₂) (by omega : 0 < s₁) (Nat.pos_of_ne_zero hm0) hne
          have h1T : 1 / T ≤ |Real.log (m : ℝ) - shift s₂ s₁| :=
            (div_le_div_of_nonneg_right (by norm_num) hTpos.le).trans (hsep_T.trans hsep)
          have hge1 : 1 ≤ |T * (Real.log (m : ℝ) - shift s₂ s₁)| := by
            rw [abs_mul, abs_of_pos hTpos]
            have := mul_le_mul_of_nonneg_left h1T hTpos.le
            rwa [mul_one_div_cancel hTpos.ne'] at this
          simp [pulse, tent_zero hge1]
      simp [hterm0]
    have hcs := compare_spec Z hRH hTpos hu_ge1
    rw [hpw0, sub_zero] at hcs
    have hspec_le : spectrum Z T (shift s₂ s₁) ≤
        2 * (Real.exp ((shift s₂ s₁ + 1 / T) / 2) + 1 / shift s₂ s₁) := by
      rw [hcs]
      have h1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (tent_physical_one_bound hTpos hu_ge1))
      have h2 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (trivial_bound hTpos hu_ge2))
      linarith
    have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast (by omega : 0 < s₁)
    have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := by exact_mod_cast (by omega : 0 < s₂)
    -- Bound `exp((shift s₂ s₁ + 1/T)/2) ≤ 2 * √s₂ / √s₁`
    have hexp_le : Real.exp ((shift s₂ s₁ + 1 / T) / 2) ≤ 2 * Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) := by
      rw [add_div, Real.exp_add]
      have h1 : Real.exp (shift s₂ s₁ / 2) = Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) := by
        unfold shift
        rw [← Real.sqrt_div hs₂_pos.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hs₂_pos hs₁_pos)]
        congr 1; ring
      have h2 : Real.exp (1 / T / 2) ≤ 2 := by
        have hle : 1 / T / 2 ≤ 1 / 2 := by
          have : 1 / T ≤ 1 := (div_le_one hTpos).mpr (by linarith)
          linarith
        have h3 : Real.exp (1 / T / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hle
        have h4 : Real.exp (1 / 2) ≤ 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_three]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact h3.trans h4
      rw [h1]
      have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg (Real.sqrt_nonneg (s₂ : ℝ)) (Real.sqrt_nonneg (s₁ : ℝ)))
      linarith only [hmul, show Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) * 2 = 2 * Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) by ring]
    -- Bound `1 / shift s₂ s₁ ≤ s₂ / (s₂ - s₁)`
    have hshift_lo : ((s₂ - s₁ : ℕ) : ℝ) / (s₂ : ℝ) ≤ shift s₂ s₁ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hs₁_pos hs₂_pos)
      rw [Real.log_div hs₁_pos.ne' hs₂_pos.ne'] at h1
      have hsub : ((s₂ - s₁ : ℕ) : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := Nat.cast_sub hlt.le
      have h2 : (s₁ : ℝ) / (s₂ : ℝ) - 1 = -(((s₂ - s₁ : ℕ) : ℝ) / (s₂ : ℝ)) := by
        rw [hsub]; field_simp [hs₂_pos.ne']; ring
      rw [h2] at h1
      unfold shift; rw [Real.log_div hs₂_pos.ne' hs₁_pos.ne']; linarith only [h1]
    have hinv_shift : 1 / shift s₂ s₁ ≤ (s₂ : ℝ) / ((s₂ - s₁ : ℕ) : ℝ) := by
      have hdiff_pos : (0 : ℝ) < ((s₂ - s₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s₂ - s₁)
      have hsh_pos : 0 < shift s₂ s₁ := lt_of_lt_of_le (by positivity) hshift_lo
      rw [div_le_div_iff₀ hsh_pos hdiff_pos]
      have h := (div_le_iff₀ hs₂_pos).mp hshift_lo
      linarith only [h]
    have hprod_w : w s₁ * w s₂ ≤ C_w ^ 2 / (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ)) := by
      have h1 := mul_le_mul (hw s₁ hs₁).2 (hw s₂ hs₂_mem).2 (hw s₂ hs₂_mem).1 (by positivity)
      exact h1.trans_eq (by ring)
    have hspec_le' : spectrum Z T (shift s₂ s₁) ≤
        4 * Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) + 2 * (s₂ : ℝ) / ((s₂ - s₁ : ℕ) : ℝ) := by
      have hring : 2 * (2 * Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) + (s₂ : ℝ) / ((s₂ - s₁ : ℕ) : ℝ)) =
          4 * Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) + 2 * (s₂ : ℝ) / ((s₂ - s₁ : ℕ) : ℝ) := by ring
      linarith only [hspec_le, hexp_le, hinv_shift, hring]
    have hmul := mul_le_mul_of_nonneg_left hspec_le' (mul_nonneg (hw s₁ hs₁).1 (hw s₂ hs₂_mem).1)
    have hmul2 : w s₁ * w s₂ * (4 * Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) + 2 * (s₂ : ℝ) / ((s₂ - s₁ : ℕ) : ℝ)) ≤
        C_w ^ 2 / (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ)) *
          (4 * Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) + 2 * (s₂ : ℝ) / ((s₂ - s₁ : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hprod_w (by positivity)
    have hterm1 : C_w ^ 2 / (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ)) * (4 * Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ)) =
        C_w ^ 2 * (4 / (s₁ : ℝ)) := by
      have hn1 : Real.sqrt (s₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs₁_pos).ne'
      have hn2 : Real.sqrt (s₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs₂_pos).ne'
      field_simp [hn1, hn2, hs₁_pos.ne']
      rw [Real.sq_sqrt hs₁_pos.le]
    have hterm2 : C_w ^ 2 / (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ)) * (2 * (s₂ : ℝ) / ((s₂ - s₁ : ℕ) : ℝ)) ≤
        C_w ^ 2 * (if 2 * s₁ ≤ s₂ then 4 / (s₁ : ℝ) else 4 / ((s₂ - s₁ : ℕ) : ℝ)) := by
      have hdiff_pos : (0 : ℝ) < ((s₂ - s₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s₂ - s₁)
      have hn1 : Real.sqrt (s₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs₁_pos).ne'
      have hn2 : Real.sqrt (s₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs₂_pos).ne'
      have hsimp : C_w ^ 2 / (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ)) * (2 * (s₂ : ℝ) / ((s₂ - s₁ : ℕ) : ℝ)) =
          C_w ^ 2 * (2 * (Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ)) / ((s₂ - s₁ : ℕ) : ℝ)) := by
        field_simp [hn1, hn2, hdiff_pos.ne']
        rw [Real.sq_sqrt hs₂_pos.le]
      rw [hsimp]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C_w)
      split_ifs with h2s
      · have hdiff_ge : (s₂ : ℝ) / 2 ≤ ((s₂ - s₁ : ℕ) : ℝ) := by
          have hsub : ((s₂ - s₁ : ℕ) : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := Nat.cast_sub hlt.le
          have h2R : 2 * (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast h2s
          linarith only [hsub, h2R]
        have hsqrt_le : Real.sqrt (s₁ : ℝ) ≤ Real.sqrt (s₂ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hlt.le)
        rw [div_le_div_iff₀ hdiff_pos hs₁_pos]
        have hlhs : 2 * (Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ)) * (s₁ : ℝ) =
            2 * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₁ : ℝ) := by
          field_simp [hn1]; rw [Real.sq_sqrt hs₁_pos.le]
        rw [hlhs]
        have hprod_le : Real.sqrt (s₂ : ℝ) * Real.sqrt (s₁ : ℝ) ≤ (s₂ : ℝ) := by
          nlinarith only [hsqrt_le, Real.sq_sqrt hs₂_pos.le, Real.sqrt_nonneg (s₂ : ℝ)]
        linarith only [hdiff_ge, hprod_le]
      · push Not at h2s
        have hrat : Real.sqrt (s₂ : ℝ) / Real.sqrt (s₁ : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hs₁_pos)]
          have hsq : (Real.sqrt (s₂ : ℝ)) ^ 2 ≤ (2 * Real.sqrt (s₁ : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hs₂_pos.le, mul_pow, Real.sq_sqrt hs₁_pos.le]
            have h2R : (s₂ : ℝ) ≤ 2 * (s₁ : ℝ) := by exact_mod_cast h2s.le
            linarith only [h2R, hs₁_pos]
          nlinarith only [hsq, Real.sqrt_nonneg (s₂ : ℝ), Real.sqrt_nonneg (s₁ : ℝ)]
        exact div_le_div_of_nonneg_right (by linarith only [hrat]) hdiff_pos.le
    have hcomb := hmul.trans hmul2
    rw [mul_add, hterm1] at hcomb
    linarith only [hcomb, hterm2]
  -- 3. Sum off-diagonal bounds
  have hScard_le : (S.card : ℝ) ≤ T / 4 := by
    have hsub : S ⊆ Icc 1 B := fun s hs => mem_Icc.mpr ⟨hS1 s hs, (mem_Icc.mp (hSB s hs)).2⟩
    have hc : S.card ≤ B := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hcR : (S.card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hc
    linarith
  have hsum_A : (∑ s₁ ∈ S, ∑ _s₂ ∈ S.filter (fun s₂ => s₁ < s₂), (4 : ℝ) / (s₁ : ℝ)) ≤
      (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T := by
    calc
      (∑ s₁ ∈ S, ∑ _s₂ ∈ S.filter (fun s₂ => s₁ < s₂), (4 : ℝ) / (s₁ : ℝ))
        ≤ ∑ s₁ ∈ S, (S.card : ℝ) * (4 / (s₁ : ℝ)) := by
            refine sum_le_sum fun s₁ _ => ?_
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le S _) (by positivity)
      _ = 4 * (S.card : ℝ) * ∑ s ∈ S, (1 : ℝ) / (s : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun s _ => by ring
      _ ≤ T * ∑ s ∈ S, (1 : ℝ) / (s : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => by positivity)
      _ ≤ (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T := by
            have hnn : 0 ≤ (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T :=
              mul_nonneg (sum_nonneg fun _ _ => by positivity) hTpos.le
            nlinarith
  have hsum_B : (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
      if 2 * s₁ ≤ s₂ then (4 : ℝ) / (s₁ : ℝ) else 4 / ((s₂ - s₁ : ℕ) : ℝ)) ≤
      (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T + 4 * (S.card : ℝ) * (1 + Real.log (B : ℝ)) := by
    have hsplit_if : ∀ s₁ ∈ S, ∀ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
        (if 2 * s₁ ≤ s₂ then (4 : ℝ) / (s₁ : ℝ) else 4 / ((s₂ - s₁ : ℕ) : ℝ)) ≤
        4 / (s₁ : ℝ) + 4 / ((s₂ - s₁ : ℕ) : ℝ) := fun s₁ _ s₂ _ => by
      have h1 : (0 : ℝ) ≤ 4 / (s₁ : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ 4 / ((s₂ - s₁ : ℕ) : ℝ) := by positivity
      split_ifs <;> linarith
    have hsum_diff : (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), (4 : ℝ) / ((s₂ - s₁ : ℕ) : ℝ)) ≤
        4 * (S.card : ℝ) * (1 + Real.log (B : ℝ)) := by
      have hcomm : (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), (4 : ℝ) / ((s₂ - s₁ : ℕ) : ℝ)) =
          ∑ s₂ ∈ S, ∑ s₁ ∈ S.filter (fun s₁ => s₁ < s₂), (4 : ℝ) / ((s₂ - s₁ : ℕ) : ℝ) := by
        calc
          _ = ∑ s₁ ∈ S, ∑ s₂ ∈ S, if s₁ < s₂ then (4 : ℝ) / ((s₂ - s₁ : ℕ) : ℝ) else 0 :=
                sum_congr rfl fun _ _ => sum_filter ..
          _ = ∑ s₂ ∈ S, ∑ s₁ ∈ S, if s₁ < s₂ then (4 : ℝ) / ((s₂ - s₁ : ℕ) : ℝ) else 0 := sum_comm
          _ = _ := sum_congr rfl fun _ _ => (sum_filter ..).symm
      rw [hcomm]
      calc
        _ ≤ ∑ _s₂ ∈ S, 4 * (1 + Real.log (B : ℝ)) := by
            refine sum_le_sum fun s₂ hs₂ => ?_
            have hs₂B : s₂ ≤ B := (mem_Icc.mp (hSB s₂ hs₂)).2
            have hinj : (∑ s₁ ∈ S.filter (fun s₁ => s₁ < s₂), (4 : ℝ) / ((s₂ - s₁ : ℕ) : ℝ)) =
                ∑ d ∈ (S.filter (fun s₁ => s₁ < s₂)).image (fun s₁ => s₂ - s₁), 4 * ((1 : ℝ) / (d : ℝ)) := by
              rw [sum_image]
              · refine sum_congr rfl fun s₁ _ => by ring
              · intro a ha b hb heq
                have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2; dsimp only at heq; omega
            rw [hinj, ← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hsub : (S.filter (fun s₁ => s₁ < s₂)).image (fun s₁ => s₂ - s₁) ⊆ Icc 1 B := by
              intro d hd; rcases mem_image.mp hd with ⟨s₁, hs₁, rfl⟩
              have hlt := (mem_filter.mp hs₁).2; exact mem_Icc.mpr ⟨by omega, by omega⟩
            exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
              (sum_inv_le_one_add_log (by omega))
        _ = 4 * (S.card : ℝ) * (1 + Real.log (B : ℝ)) := by rw [sum_const, nsmul_eq_mul]; ring
    calc
      _ ≤ ∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), ((4 : ℝ) / (s₁ : ℝ) + 4 / ((s₂ - s₁ : ℕ) : ℝ)) :=
            sum_le_sum fun s₁ hs₁ => sum_le_sum fun s₂ hs₂ => hsplit_if s₁ hs₁ s₂ hs₂
      _ = (∑ s₁ ∈ S, ∑ _s₂ ∈ S.filter (fun s₂ => s₁ < s₂), (4 : ℝ) / (s₁ : ℝ)) +
          (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), (4 : ℝ) / ((s₂ - s₁ : ℕ) : ℝ)) := by
            simp_rw [sum_add_distrib]
      _ ≤ _ := add_le_add hsum_A hsum_diff
  have hoff : 2 * (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), w s₁ * w s₂ * spectrum Z T (shift s₂ s₁)) ≤
      16 * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T + (S.card : ℝ) * (1 + Real.log (B : ℝ))) := by
    have h1 : (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂), w s₁ * w s₂ * spectrum Z T (shift s₂ s₁)) ≤
        C_w ^ 2 * ((∑ s₁ ∈ S, ∑ _s₂ ∈ S.filter (fun s₂ => s₁ < s₂), (4 : ℝ) / (s₁ : ℝ)) +
          (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
            if 2 * s₁ ≤ s₂ then (4 : ℝ) / (s₁ : ℝ) else 4 / ((s₂ - s₁ : ℕ) : ℝ))) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun s₁ hs₁ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun s₂ hs₂ => ?_
      exact (hoff_pt s₁ hs₁ s₂ hs₂).trans_eq (by ring)
    have h2 : (∑ s₁ ∈ S, ∑ _s₂ ∈ S.filter (fun s₂ => s₁ < s₂), (4 : ℝ) / (s₁ : ℝ)) +
        (∑ s₁ ∈ S, ∑ s₂ ∈ S.filter (fun s₂ => s₁ < s₂),
          if 2 * s₁ ≤ s₂ then (4 : ℝ) / (s₁ : ℝ) else 4 / ((s₂ - s₁ : ℕ) : ℝ)) ≤
        8 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T + (S.card : ℝ) * (1 + Real.log (B : ℝ))) := by
      have hnn1 : 0 ≤ (∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T :=
        mul_nonneg (mul_nonneg (sum_nonneg fun _ _ => by positivity) hTpos.le) (by linarith)
      have hnn2 : 0 ≤ (S.card : ℝ) * (1 + Real.log (B : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B) : (1 : ℝ) ≤ (B : ℝ))])
      linarith
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C_w))
    linarith
  have hnn2 : 0 ≤ C_W * C_w ^ 2 * ((S.card : ℝ) * (1 + Real.log (B : ℝ))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B) : (1 : ℝ) ≤ (B : ℝ))]))
  linarith

/-! ### 2. Cubic B-Spline Majorant (`AM110Seed.spline`) and Unit-Shell Zero Count -/

/-- Exact value `∫ x in (-2)..2, spline x = 1`. -/
lemma integral_spline_eq_one : (∫ x in (-2 : ℝ)..2, spline x) = 1 := by
  have hev : (∫ x in (-2 : ℝ)..0, spline x) = ∫ x in (0 : ℝ)..2, spline x := by
    have h1 := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 0) spline
    simp only [neg_zero, neg_neg] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun x _ => (spline_even x).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (spline_continuous.intervalIntegrable (-2) 0) (spline_continuous.intervalIntegrable 0 2), hev]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (spline_continuous.intervalIntegrable 0 1) (spline_continuous.intervalIntegrable 1 2)]
  have h01 : (∫ x in (0 : ℝ)..1, spline x) = 11 / 24 := by
    have hcongr : (∫ x in (0 : ℝ)..1, spline x) = ∫ x in (0 : ℝ)..1, (2 / 3 - x ^ 2 + x ^ 3 / 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [spline_abs, abs_of_nonneg hx.1, ite_eq_left hx.2]
    rw [hcongr]
    have hD : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 2 / 3 * t - t ^ 3 / 3 + t ^ 4 / 8) (2 / 3 - x ^ 2 + x ^ 3 / 2) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => 2 / 3 * t) (2 / 3 * 1) x := (hasDerivAt_id x).const_mul (2 / 3 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) ((3 : ℕ) * x ^ 2 * 1 / 3) x :=
        ((hasDerivAt_id x).pow 3).div_const 3
      have h3 : HasDerivAt (fun t : ℝ => t ^ 4 / 8) ((4 : ℕ) * x ^ 3 * 1 / 8) x :=
        ((hasDerivAt_id x).pow 4).div_const 8
      convert (h1.sub h2).add h3 using 1; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      ((show Continuous (fun x : ℝ => 2 / 3 - x ^ 2 + x ^ 3 / 2) by fun_prop).intervalIntegrable _ _)]
    norm_num
  have h12 : (∫ x in (1 : ℝ)..2, spline x) = 1 / 24 := by
    have hcongr : (∫ x in (1 : ℝ)..2, spline x) = ∫ x in (1 : ℝ)..2, (2 - x) ^ 3 / 6 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
      by_cases hx1 : x = 1
      · subst hx1; rw [spline_abs]; norm_num
      · have hgt : 1 < x := lt_of_le_of_ne hx.1 (Ne.symm hx1)
        rw [spline_abs, abs_of_nonneg (by linarith), ite_eq_right (not_le_of_gt hgt), ite_eq_left hx.2]
    rw [hcongr]
    have hD : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(2 - t) ^ 4 / 24) ((2 - x) ^ 3 / 6) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => 2 - t) (0 - 1) x := (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)
      convert ((h1.pow 4).neg.div_const 24) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      ((show Continuous (fun x : ℝ => (2 - x) ^ 3 / 6) by fun_prop).intervalIntegrable _ _)]
    norm_num
  rw [h01, h12]; norm_num

/-- Fourier transform of `u ↦ spline (u / 2)` is `2 * (sincSq ω) ^ 2` (real and nonnegative!). -/
lemma spline_half_fourier (ω : ℝ) :
    (∫ u : ℝ, (spline (u / 2) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ))) =
      ((2 * (sincSq ω) ^ 2 : ℝ) : ℂ) := by
  have hch : (∫ u : ℝ, (spline (u / 2) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ))) =
      (2 : ℂ) * ∫ x : ℝ, (spline x : ℂ) * Complex.exp ((2 * Complex.I * (ω : ℂ)) * (x : ℂ)) := by
    have hrew : (fun u : ℝ => (spline (u / 2) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ))) =
        fun u => (fun x : ℝ => (spline x : ℂ) * Complex.exp ((2 * Complex.I * (ω : ℂ)) * (x : ℂ))) ((1 / 2 : ℝ) * u) := by
      ext u; congr 1
      · congr 1; ring
      · congr 1; push_cast; ring
    rw [hrew, Measure.integral_comp_mul_left (g := fun x : ℝ => (spline x : ℂ) * Complex.exp ((2 * Complex.I * (ω : ℂ)) * (x : ℂ)))]
    norm_num [Complex.real_smul]
  rw [hch]
  have hsupp : Function.support (fun x : ℝ => (spline x : ℂ) * Complex.exp ((2 * Complex.I * (ω : ℂ)) * (x : ℂ))) ⊆
      Set.Ioc (-2 : ℝ) 2 := by
    intro x hx; by_contra hnot; apply hx
    have h2 : 2 ≤ |x| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rcases hnot with h1 | h2
      · exact (show 2 ≤ -x by linarith).trans (neg_le_abs _)
      · exact h2.le.trans (le_abs_self _)
    simp [spline_zero h2]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  by_cases hω : ω = 0
  · subst hω
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, sincSq, ↓reduceIte, one_pow]
    rw [intervalIntegral.integral_ofReal, integral_spline_eq_one]
    norm_num
  · have hz : 2 * Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω)
    rw [AM110Seed.spline_exp hz]
    have hdiv : (2 * Complex.I * (ω : ℂ)) / 2 = (ω : ℂ) * Complex.I := by ring
    have hneg : -(2 * Complex.I * (ω : ℂ)) / 2 = -((ω : ℂ) * Complex.I) := by ring
    rw [hdiv, hneg, show Complex.exp ((ω : ℂ) * Complex.I) - Complex.exp (-((ω : ℂ) * Complex.I)) =
      2 * Complex.sinh ((ω : ℂ) * Complex.I) by unfold Complex.sinh; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin]
    have hfrac : (2 * (Real.sin ω : ℂ) * Complex.I) / (2 * Complex.I * (ω : ℂ)) = ((Real.sin ω / ω : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
    rw [← mul_assoc, hfrac, sincSq, ite_eq_right hω]
    push_cast; ring

lemma spline_half_lower {u : ℝ} (hu : |u| ≤ 2) : (1 / 6 : ℝ) ≤ spline (u / 2) := by
  have h1 : |u / 2| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [spline_abs, ite_eq_left h1]
  have hnn : 0 ≤ |u / 2| := abs_nonneg _
  have hcube : |u / 2| ^ 2 - |u / 2| ^ 3 / 2 ≤ 1 / 2 := by
    have h2 : (1 - |u / 2|) * (1 + |u / 2| - |u / 2| ^ 2) ≥ 0 := by
      have : 0 ≤ 1 + |u / 2| - |u / 2| ^ 2 := by nlinarith
      exact mul_nonneg (by linarith) this
    nlinarith
  linarith

/-- Difference bound on `zeroCountUpTo` for `2 ≤ A ≤ B` from `riemannVonMangoldt_asymptotic`. -/
lemma zeroCountUpTo_diff_le :
    ∃ C_rv : ℝ, 0 < C_rv ∧ ∀ A B : ℝ, 2 ≤ A → A ≤ B →
      (zeroCountUpTo B : ℝ) - (zeroCountUpTo A : ℝ) ≤ C_rv * (B - A + 1) * Real.log B := by
  obtain ⟨c, hc, hRvM⟩ := riemannVonMangoldt_asymptotic
  let R : ℝ := 2 * Real.pi * Real.exp 1
  have hR_ge : 1 ≤ R := by
    have hp := Real.pi_gt_three
    have he := Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)
    dsimp only [R]; nlinarith
  have hR_pos : 0 < R := by linarith
  refine ⟨1 / (2 * Real.pi) + 2 * c + 1 / Real.log 2, by positivity, fun A B hA hAB => ?_⟩
  have hB2 : 2 ≤ B := hA.trans hAB
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB2
  have h1 := (abs_le.mp (hRvM B hB2)).2
  have h2 := (abs_le.mp (hRvM A hA)).1
  have hdiff : (zeroCountUpTo B : ℝ) - (zeroCountUpTo A : ℝ) ≤
      (B - A) / (2 * Real.pi) * Real.log (B / R) +
      A / (2 * Real.pi) * (Real.log (B / R) - Real.log (A / R)) +
      c * (Real.log B + Real.log A) := by
    have hring : B / (2 * Real.pi) * Real.log (B / R) - A / (2 * Real.pi) * Real.log (A / R) =
        (B - A) / (2 * Real.pi) * Real.log (B / R) +
        A / (2 * Real.pi) * (Real.log (B / R) - Real.log (A / R)) := by ring
    dsimp only [R] at hring ⊢
    linarith only [h1, h2, hring]
  have hlog_BR : Real.log (B / R) ≤ Real.log B :=
    Real.log_le_log (by positivity) ((div_le_iff₀ hR_pos).mpr (by nlinarith))
  have hlog_BA : Real.log (B / R) - Real.log (A / R) ≤ (B - A) / A := by
    rw [← Real.log_div (by positivity) (by positivity), div_div_div_cancel_right₀ hR_pos.ne']
    have hsub := Real.log_le_sub_one_of_pos (div_pos hBpos hApos)
    have : B / A - 1 = (B - A) / A := by field_simp [hApos.ne']
    linarith only [hsub, this]
  have hmid : A / (2 * Real.pi) * (Real.log (B / R) - Real.log (A / R)) ≤ (B - A) / (2 * Real.pi) := by
    have hstep := mul_le_mul_of_nonneg_left hlog_BA (by positivity : 0 ≤ A / (2 * Real.pi))
    refine hstep.trans_eq ?_; field_simp [hApos.ne']
  have hmid2 : (B - A) / (2 * Real.pi) ≤ (1 / Real.log 2) * (B - A) * Real.log B := by
    have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log B := by
      rw [one_div_mul_eq_div, one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; exact hlog2_le
    have h2 : 1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
    have h3 : (B - A) / (2 * Real.pi) ≤ B - A := by
      rw [div_eq_mul_one_div]; simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hAB)
    nlinarith only [h1, h3, sub_nonneg.mpr hAB]
  have hlogA_le : Real.log A ≤ Real.log B := Real.log_le_log hApos hAB
  have hfirst : (B - A) / (2 * Real.pi) * Real.log (B / R) ≤ (1 / (2 * Real.pi)) * (B - A) * Real.log B := by
    have := mul_le_mul_of_nonneg_left hlog_BR (by positivity : 0 ≤ (B - A) / (2 * Real.pi))
    linarith only [this, show (B - A) / (2 * Real.pi) * Real.log B = (1 / (2 * Real.pi)) * (B - A) * Real.log B by ring]
  have hBA_nn : 0 ≤ B - A := sub_nonneg.mpr hAB
  have hpi_nn : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hl2_nn : 0 ≤ 1 / Real.log 2 := by positivity
  have hcoef : (1 / (2 * Real.pi)) * (B - A) + (1 / Real.log 2) * (B - A) + 2 * c ≤
      (1 / (2 * Real.pi) + 2 * c + 1 / Real.log 2) * (B - A + 1) := by
    nlinarith only [hBA_nn, hc, hpi_nn, hl2_nn]
  have hmul_B := mul_le_mul_of_nonneg_right hcoef hlogB_pos.le
  have hc_log : c * (Real.log B + Real.log A) ≤ 2 * c * Real.log B := by nlinarith only [hlogA_le, hc]
  linarith only [hdiff, hfirst, hmid, hmid2, hc_log, hmul_B]

/-- Counting zeros of `Z` in the annulus `A < |(Z.zero k).im| ≤ B` (`2 ≤ A ≤ B`). -/
lemma num_annulus_count {Z : ZetaZeroEnumeration} (_hRH : RiemannHypothesis) {A B : ℝ}
    (hA : 2 ≤ A) (hAB : A ≤ B) :
    (((finite_num_window Z B).toFinset.filter (fun k => A < |(Z.zero k).im|)).card : ℝ) ≤
      2 * ((zeroCountUpTo B : ℝ) - (zeroCountUpTo A : ℝ)) := by
  let K := (finite_num_window Z B).toFinset.filter (fun k => A < |(Z.zero k).im|)
  let W := (complexWindow B).filter (fun ρ : CriticalStripZeros => A < |(ρ : ℂ).im|)
  let g : ℂ → ℂ := fun w => if A < |w.im| ∧ |w.im| ≤ B then (1 : ℂ) else 0
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) :=
    hasSum_sum_of_ne_finset_zero (s := K) fun n hn => by
      dsimp only [g]
      refine ite_eq_right fun h => hn ?_
      exact mem_filter.mpr ⟨(finite_num_window Z B).mem_toFinset.mpr h.2, h.1⟩
  have hD := (Z.hasSum_distinct hg).tsum_eq
  rw [tsum_eq_sum (s := W) (fun ρ hρ => by
    dsimp only [g]
    have hnot : ¬ (A < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ B) := fun h =>
      hρ (mem_filter.mpr ⟨(finite_complex_window B).mem_toFinset.mpr h.2, h.1⟩)
    simp [hnot])] at hD
  have hD' : (∑ ρ ∈ W, (mult ρ : ℂ)) = (K.card : ℂ) := by
    convert hD using 1
    · refine sum_congr rfl fun ρ hρ => ?_
      have h1 : |(ρ : ℂ).im| ≤ B := (finite_complex_window B).mem_toFinset.mp (mem_filter.mp hρ).1
      have h2 : A < |(ρ : ℂ).im| := (mem_filter.mp hρ).2
      simp [g, h1, h2, mult]
    · rw [show (K.card : ℂ) = ∑ _n ∈ K, (1 : ℂ) by simp]
      refine sum_congr rfl fun n hn => ?_
      have h1 : |(Z.zero n).im| ≤ B := (finite_num_window Z B).mem_toFinset.mp (mem_filter.mp hn).1
      have h2 : A < |(Z.zero n).im| := (mem_filter.mp hn).2
      simp [g, h1, h2]
  have hc : (∑ ρ ∈ W, (mult ρ : ℝ)) = (K.card : ℝ) := by
    simpa only [Complex.re_sum, Complex.natCast_re] using congrArg Complex.re hD'
  rw [← hc]
  -- Split `W` into positive and negative imaginary parts (zero im is excluded since `2 ≤ A < |im|`)
  have hW_eq : W = (AM110Seed.posPart B \ AM110Seed.posPart A) ∪ (AM110Seed.negPart B \ AM110Seed.negPart A) := by
    ext ρ
    simp only [W, complexWindow, AM110Seed.posPart, AM110Seed.negPart, mem_filter, mem_union, Finset.mem_sdiff,
      (finite_complex_window B).mem_toFinset, (finite_complex_window A).mem_toFinset]
    change (|(ρ : ℂ).im| ≤ B ∧ A < |(ρ : ℂ).im|) ↔
      ((|(ρ : ℂ).im| ≤ B ∧ 0 < (ρ : ℂ).im) ∧ ¬(|(ρ : ℂ).im| ≤ A ∧ 0 < (ρ : ℂ).im)) ∨
      ((|(ρ : ℂ).im| ≤ B ∧ (ρ : ℂ).im < 0) ∧ ¬(|(ρ : ℂ).im| ≤ A ∧ (ρ : ℂ).im < 0))
    constructor
    · rintro ⟨hB, hA'⟩
      rcases lt_or_gt_of_ne (show (ρ : ℂ).im ≠ 0 by intro h0; rw [h0, abs_zero] at hA'; linarith) with hneg | hpos
      · right; refine ⟨⟨hB, hneg⟩, fun h => ?_⟩; linarith [h.1]
      · left; refine ⟨⟨hB, hpos⟩, fun h => ?_⟩; linarith [h.1]
    · rintro (⟨⟨hB, hpos⟩, hnot⟩ | ⟨⟨hB, hneg⟩, hnot⟩)
      · refine ⟨hB, ?_⟩; by_contra hle; push Not at hle; exact hnot ⟨hle, hpos⟩
      · refine ⟨hB, ?_⟩; by_contra hle; push Not at hle; exact hnot ⟨hle, hneg⟩
  have hdisj : Disjoint (AM110Seed.posPart B \ AM110Seed.posPart A) (AM110Seed.negPart B \ AM110Seed.negPart A) := by
    rw [disjoint_left]; intro ρ h1 h2
    have hp := (mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
    have hn := (mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
    linarith
  have hpos_sub : AM110Seed.posPart A ⊆ AM110Seed.posPart B := fun ρ hρ => by
    simp only [AM110Seed.posPart, complexWindow, mem_filter, (finite_complex_window _).mem_toFinset] at hρ ⊢
    exact ⟨le_trans hρ.1 hAB, hρ.2⟩
  have hneg_sub : AM110Seed.negPart A ⊆ AM110Seed.negPart B := fun ρ hρ => by
    simp only [AM110Seed.negPart, complexWindow, mem_filter, (finite_complex_window _).mem_toFinset] at hρ ⊢
    exact ⟨le_trans hρ.1 hAB, hρ.2⟩
  have hneg_eq : ∀ H : ℝ, (∑ ρ ∈ AM110Seed.negPart H, (mult ρ : ℝ)) = zeroCountUpTo H := fun H => by
    rw [← posPart_mass H]
    refine sum_bij (fun ρ _ => conjugateRoot ρ)
      (fun ρ hρ => conjugateRoot_mem_neg.mp (by rwa [conjugateRoot_involutive]))
      (fun _ _ _ _ h => conjugateRoot_involutive.injective h) ?_ ?_
    · intro ρ hρ; exact ⟨conjugateRoot ρ, conjugateRoot_mem_neg.mpr hρ, conjugateRoot_involutive ρ⟩
    · intro ρ _; exact_mod_cast (conjugateRoot_mult ρ).symm
  rw [hW_eq, sum_union hdisj, sum_sdiff_eq_sub hpos_sub, sum_sdiff_eq_sub hneg_sub,
    posPart_mass B, posPart_mass A, hneg_eq B, hneg_eq A]
  linarith

/-- Number of zeros `k` of `Z` with `|(Z.zero k).im - t| ≤ m + 1` is `≤ C_sh * (m + 1) * log (4 + |t| + m)`. -/
lemma zero_count_shell (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C_sh : ℝ, 0 < C_sh ∧ ∀ (K : Finset ℕ) (t : ℝ) (m : ℕ),
      ((K.filter (fun k => |(Z.zero k).im - t| ≤ (m : ℝ) + 1)).card : ℝ) ≤
        C_sh * ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ)) := by
  obtain ⟨C_rv, hCrv_pos, hRv⟩ := zeroCountUpTo_diff_le
  set M4 : ℝ := 2 * (zeroCountUpTo 4 : ℝ) + (ord 0 : ℝ)
  have hM4_nn : 0 ≤ M4 := by positivity
  refine ⟨M4 + 16 * C_rv, by positivity, fun K t m => ?_⟩
  set B : ℝ := |t| + (m : ℝ) + 4
  set A : ℝ := max 2 (|t| - (m : ℝ) - 2)
  have hsub : K.filter (fun k => |(Z.zero k).im - t| ≤ (m : ℝ) + 1) ⊆
      (finite_num_window Z 4).toFinset ∪
      ((finite_num_window Z B).toFinset.filter (fun k => A < |(Z.zero k).im|)) := by
    intro k hk
    have hdiff := (mem_filter.mp hk).2
    have hleB : |(Z.zero k).im| ≤ B := by
      have htri := abs_sub_abs_le_abs_sub (Z.zero k).im t
      dsimp only [B]; linarith
    by_cases h4 : |(Z.zero k).im| ≤ 4
    · exact mem_union_left _ ((finite_num_window Z 4).mem_toFinset.mpr h4)
    · push Not at h4
      have hgeA : A < |(Z.zero k).im| := by
        dsimp only [A]
        refine max_lt (by linarith) ?_
        have htri := abs_sub_abs_le_abs_sub t (Z.zero k).im
        rw [abs_sub_comm] at htri
        linarith
      exact mem_union_right _ (mem_filter.mpr ⟨(finite_num_window Z B).mem_toFinset.mpr hleB, hgeA⟩)
  have hcard1 : ((K.filter (fun k => |(Z.zero k).im - t| ≤ (m : ℝ) + 1)).card : ℝ) ≤
      (((finite_num_window Z 4).toFinset).card : ℝ) +
      (((finite_num_window Z B).toFinset.filter (fun k => A < |(Z.zero k).im|)).card : ℝ) := by
    have hnat := (card_le_card hsub).trans (card_union_le _ _)
    exact_mod_cast hnat
  have hpart1 : (((finite_num_window Z 4).toFinset).card : ℝ) ≤ M4 := num_window_count hRH 4
  have hA2 : 2 ≤ A := le_max_left _ _
  have hAB : A ≤ B := max_le (by dsimp only [B]; linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) m])
    (by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hpart2 : (((finite_num_window Z B).toFinset.filter (fun k => A < |(Z.zero k).im|)).card : ℝ) ≤
      2 * (C_rv * (B - A + 1) * Real.log B) :=
    (num_annulus_count hRH hA2 hAB).trans (mul_le_mul_of_nonneg_left (hRv A B hA2 hAB) (by norm_num))
  have hBA_le : B - A + 1 ≤ 8 * ((m : ℝ) + 1) := by
    by_cases hlt : |t| ≤ (m : ℝ) + 3
    · have : 2 ≤ A := hA2
      dsimp only [B]; linarith [abs_nonneg t]
    · have hAge : |t| - (m : ℝ) - 2 ≤ A := le_max_right _ _
      dsimp only [B]; linarith
  have hlogB_ge1 : 1 ≤ Real.log B := by
    apply (Real.le_log_iff_exp_le (by dsimp only [B]; linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) m])).mpr
    have : (4 : ℝ) ≤ B := by dsimp only [B]; linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) m]
    linarith [Real.exp_one_lt_three]
  have hB_eq : B = 4 + |t| + (m : ℝ) := by dsimp only [B]; ring
  rw [hB_eq] at hcard1 hpart2 hlogB_ge1 hBA_le
  have hM4_le : M4 ≤ M4 * ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ)) := by
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ)) := by
      nlinarith only [hlogB_ge1, Nat.cast_nonneg (α := ℝ) m]
    nlinarith only [h1, hM4_nn]
  have hpart2' : 2 * (C_rv * (4 + |t| + (m : ℝ) - A + 1) * Real.log (4 + |t| + (m : ℝ))) ≤
      16 * C_rv * ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBA_le hCrv_pos.le)
      (by linarith only [hlogB_ge1] : 0 ≤ Real.log (4 + |t| + (m : ℝ)))
    linarith only [h1]
  have hadd : M4 * ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ)) +
      16 * C_rv * ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ)) =
      (M4 + 16 * C_rv) * ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ)) := by ring
  linarith only [hcard1, hpart1, hpart2, hM4_le, hpart2', hadd]

/-- **Cubic B-Spline Majorant `L²` Bound for Exponential Sums over Zeta Zeros**:
For any interval `[α, β]` of length `≤ 4`, any finite set `K : Finset ℕ` of zero indices,
and any complex coefficients `c : ℕ → ℂ`:
`∫ v in α..β, ‖∑ k ∈ K, c k * e^{i γ_k v}‖^2 ≤ C_sp * ∑ j ∈ K, ‖c j‖^2 * log(4 + |γ_j|)`. -/
theorem spline_majorant_l2 (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C_sp : ℝ, 0 < C_sp ∧ ∀ (K : Finset ℕ) (c : ℕ → ℂ) (α β : ℝ),
      α ≤ β → β - α ≤ 4 →
      (∫ v in α..β, ‖∑ k ∈ K, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2) ≤
        C_sp * ∑ j ∈ K, ‖c j‖ ^ 2 * Real.log (4 + |(Z.zero j).im|) := by
  obtain ⟨C_sh, hCsh_pos, hSh⟩ := zero_count_shell Z hRH
  refine ⟨120 * C_sh, by positivity, fun K c α β hαβ hlen => ?_⟩
  set v₀ : ℝ := (α + β) / 2
  let c' : ℕ → ℂ := fun k => c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v₀ : ℂ))
  have hc'_norm : ∀ k, ‖c' k‖ = ‖c k‖ := fun k => by
    dsimp only [c']
    have h1 : Complex.I * ((Z.zero k).im : ℂ) * (v₀ : ℂ) = (((Z.zero k).im * v₀ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one]
  let P : ℝ → ℂ := fun u => ∑ k ∈ K, c' k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (u : ℂ))
  have hP_cont : Continuous P := continuous_finsetSum _ fun k _ => by fun_prop
  have hshift_eq : (∫ v in α..β, ‖∑ k ∈ K, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2) =
      ∫ u in (α - v₀)..(β - v₀), ‖P u‖ ^ 2 := by
    have h1 := intervalIntegral.integral_comp_sub_right (a := α) (b := β) (d := v₀) (fun u => ‖P u‖ ^ 2)
    rw [← h1]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hP_eq : (∑ k ∈ K, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))) = P (v - v₀) := by
      dsimp only [P, c']
      refine sum_congr rfl fun k _ => ?_
      symm; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hP_eq]
  rw [hshift_eq]
  -- Bound `∫_{α-v₀}^{β-v₀} ‖P u‖^2 ≤ 6 * ∫_{ℝ} spline(u/2) * ‖P u‖^2`
  have hInt_spl : Integrable (fun u : ℝ => spline (u / 2) * ‖P u‖ ^ 2) := by
    have hc : Continuous (fun u : ℝ => spline (u / 2) * ‖P u‖ ^ 2) :=
      (spline_continuous.comp (continuous_id.div_const 2)).mul (hP_cont.norm.pow 2)
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-4 : ℝ) 4) isCompact_Icc
    intro u hu; by_contra hnot; apply hu
    have h4 : 2 ≤ |u / 2| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rcases hnot with h1 | h2
      · have := neg_le_abs u; linarith
      · have := le_abs_self u; linarith
    simp [spline_zero h4]
  have hdom : (∫ u in (α - v₀)..(β - v₀), ‖P u‖ ^ 2) ≤ 6 * ∫ u : ℝ, spline (u / 2) * ‖P u‖ ^ 2 := by
    have h1 : (∫ u in (α - v₀)..(β - v₀), ‖P u‖ ^ 2) ≤ ∫ u in (α - v₀)..(β - v₀), 6 * (spline (u / 2) * ‖P u‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (((continuous_pow 2).comp hP_cont.norm).intervalIntegrable (α - v₀) (β - v₀))
        ((hInt_spl.const_mul 6).intervalIntegrable) fun u hu => ?_
      have habs : |u| ≤ 2 := by
        rw [abs_le]; dsimp only [v₀] at hu; constructor <;> linarith [hu.1, hu.2]
      have hsp := spline_half_lower habs
      nlinarith [sq_nonneg ‖P u‖]
    have h2 : (∫ u in (α - v₀)..(β - v₀), 6 * (spline (u / 2) * ‖P u‖ ^ 2)) ≤
        6 * ∫ u : ℝ, spline (u / 2) * ‖P u‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact setIntegral_le_integral hInt_spl (Filter.Eventually.of_forall fun u =>
        mul_nonneg (spline_bounds _).1 (sq_nonneg _))
    exact h1.trans h2
  -- Expand `∫_{ℝ} spline(u/2) * ‖P u‖^2` explicitly via `spline_half_fourier`
  have hexp_spl : (∫ u : ℝ, spline (u / 2) * ‖P u‖ ^ 2) =
      ∑ j ∈ K, ∑ k ∈ K, (c' j * starRingEnd ℂ (c' k)).re * (2 * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2) := by
    let G : ℕ → ℕ → ℝ → ℂ := fun j k u =>
      (c' j * starRingEnd ℂ (c' k)) *
      ((spline (u / 2) : ℂ) * Complex.exp (Complex.I * (((Z.zero j).im - (Z.zero k).im : ℝ) : ℂ) * (u : ℂ)))
    have hG_int : ∀ j k, Integrable (G j k) := fun j k => by
      have hc : Continuous (G j k) :=
        continuous_const.mul ((Complex.continuous_ofReal.comp (spline_continuous.comp (continuous_id.div_const 2))).mul (by fun_prop))
      apply hc.integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-4 : ℝ) 4) isCompact_Icc
      intro u hu; by_contra hnot; apply hu
      have h4 : 2 ≤ |u / 2| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rcases hnot with h1 | h2
        · have := neg_le_abs u; linarith
        · have := le_abs_self u; linarith
      simp [G, spline_zero h4]
    have hpt : ∀ u : ℝ, ((spline (u / 2) * ‖P u‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ K, ∑ k ∈ K, G j k u := by
      intro u
      have hns : ((‖P u‖ ^ 2 : ℝ) : ℂ) = P u * starRingEnd ℂ (P u) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hns]
      dsimp only [P]
      rw [map_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [G]
      rw [map_mul, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (Complex.I * ((Z.zero k).im : ℂ) * (u : ℂ)) =
          -Complex.I * ((Z.zero k).im : ℂ) * (u : ℂ) := by
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj]
      have hexp : Complex.exp (Complex.I * ((Z.zero j).im : ℂ) * (u : ℂ)) *
          Complex.exp (-Complex.I * ((Z.zero k).im : ℂ) * (u : ℂ)) =
          Complex.exp (Complex.I * (((Z.zero j).im - (Z.zero k).im : ℝ) : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    have hC : ((∫ u : ℝ, spline (u / 2) * ‖P u‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ K, ∑ k ∈ K, (c' j * starRingEnd ℂ (c' k)) * ((2 * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2 : ℝ) : ℂ) := by
      have hof : (∫ u : ℝ, ((spline (u / 2) * ‖P u‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ u : ℝ, spline (u / 2) * ‖P u‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
      rw [← hof]
      simp_rw [hpt]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hG_int j k]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => hG_int j k]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [G]; rw [integral_const_mul, spline_half_fourier]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    rw [hre]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  -- Bound the double sum by AM-GM + unit shells
  have hdouble : (∑ j ∈ K, ∑ k ∈ K, (c' j * starRingEnd ℂ (c' k)).re * (2 * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2)) ≤
      2 * ∑ j ∈ K, ‖c j‖ ^ 2 * ∑ k ∈ K, (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2 := by
    have h1 : ∀ j ∈ K, ∀ k ∈ K,
        (c' j * starRingEnd ℂ (c' k)).re * (2 * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2) ≤
        (‖c j‖ ^ 2 + ‖c k‖ ^ 2) * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2 := by
      intro j _ k _
      have hre : (c' j * starRingEnd ℂ (c' k)).re ≤ ‖c j‖ * ‖c k‖ := by
        have h := (le_abs_self _).trans (Complex.abs_re_le_norm (c' j * starRingEnd ℂ (c' k)))
        rw [norm_mul, Complex.norm_conj, hc'_norm, hc'_norm] at h; exact h
      have ham : 2 * (‖c j‖ * ‖c k‖) ≤ ‖c j‖ ^ 2 + ‖c k‖ ^ 2 := by nlinarith [sq_nonneg (‖c j‖ - ‖c k‖)]
      have hnn : 0 ≤ (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2 := sq_nonneg _
      nlinarith
    have hsymm : ∀ j k, (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2 = (sincSq ((Z.zero k).im - (Z.zero j).im)) ^ 2 := by
      intro j k
      have hneg : ∀ x : ℝ, sincSq (-x) = sincSq x := fun x => by
        unfold sincSq; by_cases hx : x = 0
        · simp [hx]
        · rw [ite_eq_right (neg_ne_zero.mpr hx), ite_eq_right hx, Real.sin_neg, neg_div_neg_eq]
      rw [← hneg]; congr 2; ring
    calc
      _ ≤ ∑ j ∈ K, ∑ k ∈ K, (‖c j‖ ^ 2 + ‖c k‖ ^ 2) * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2 :=
            sum_le_sum fun j hj => sum_le_sum fun k hk => h1 j hj k hk
      _ = (∑ j ∈ K, ∑ k ∈ K, ‖c j‖ ^ 2 * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2) +
          (∑ j ∈ K, ∑ k ∈ K, ‖c k‖ ^ 2 * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2) := by
            simp_rw [add_mul, sum_add_distrib]
      _ = 2 * ∑ j ∈ K, ‖c j‖ ^ 2 * ∑ k ∈ K, (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2 := by
            have hswap : (∑ j ∈ K, ∑ k ∈ K, ‖c k‖ ^ 2 * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2) =
                ∑ j ∈ K, ∑ k ∈ K, ‖c j‖ ^ 2 * (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2 := by
              rw [sum_comm]; refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hsymm]
            rw [hswap]; simp_rw [← mul_sum]; ring
  -- Bound `∑ k ∈ K, (sincSq (γ_j - γ_k))^2 ≤ 10 * C_sh * log (4 + |γ_j|)` via integer shells `m = ⌊|γ_k - γ_j|⌋₊`
  have hinner : ∀ j ∈ K, (∑ k ∈ K, (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2) ≤
      10 * C_sh * Real.log (4 + |(Z.zero j).im|) := by
    intro j _
    set t := (Z.zero j).im
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ k ∈ K, ⌊|(Z.zero k).im - t|⌋₊ < M := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, fun _ h => (notMem_empty _ h).elim⟩
      · obtain ⟨k₀, _, hk₀⟩ := K.exists_max_image (fun k => ⌊|(Z.zero k).im - t|⌋₊) hne
        exact ⟨⌊|(Z.zero k₀).im - t|⌋₊ + 1, fun k hk => Nat.lt_succ_of_le (hk₀ k hk)⟩
    have hfib : (∑ k ∈ K, (sincSq (t - (Z.zero k).im)) ^ 2) =
        ∑ m ∈ range M, ∑ k ∈ K.filter (fun k => ⌊|(Z.zero k).im - t|⌋₊ = m), (sincSq (t - (Z.zero k).im)) ^ 2 := by
      rw [← sum_fiberwise_of_maps_to (fun k hk => mem_range.mpr (hM k hk))]
    rw [hfib]
    have hshell : ∀ m ∈ range M,
        (∑ k ∈ K.filter (fun k => ⌊|(Z.zero k).im - t|⌋₊ = m), (sincSq (t - (Z.zero k).im)) ^ 2) ≤
        (if m = 0 then (1 : ℝ) else (1 : ℝ) / ((m : ℝ) ^ 4)) *
          (C_sh * ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ))) := by
      intro m _
      have hpt_m : ∀ k ∈ K.filter (fun k => ⌊|(Z.zero k).im - t|⌋₊ = m),
          (sincSq (t - (Z.zero k).im)) ^ 2 ≤ if m = 0 then (1 : ℝ) else 1 / ((m : ℝ) ^ 4) := by
        intro k hk
        split_ifs with hm0
        · exact (pow_le_one₀ (sincSq_nonneg _) (sincSq_le_one _))
        · have hge : (m : ℝ) ≤ |(Z.zero k).im - t| := by
            rw [← (mem_filter.mp hk).2]; exact Nat.floor_le (abs_nonneg _)
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
          have hne : t - (Z.zero k).im ≠ 0 := by
            intro h0; rw [sub_eq_zero] at h0; rw [← h0, sub_self, abs_zero] at hge; linarith
          have h1 := sincSq_le_inv_sq hne
          have h2 : ((t - (Z.zero k).im) ^ 2)⁻¹ ≤ ((m : ℝ) ^ 2)⁻¹ := by
            rw [inv_le_inv₀ (sq_pos_of_ne_zero hne) (sq_pos_of_pos hm_pos)]
            conv_rhs => rw [← sq_abs, abs_sub_comm]
            exact pow_le_pow_left₀ hm_pos.le hge 2
          have h3 := pow_le_pow_left₀ (sincSq_nonneg _) (h1.trans h2) 2
          refine h3.trans_eq ?_; rw [inv_pow, ← pow_mul, one_div]
      have hcard_le : ((K.filter (fun k => ⌊|(Z.zero k).im - t|⌋₊ = m)).card : ℝ) ≤
          C_sh * ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ)) := by
        have hsub : K.filter (fun k => ⌊|(Z.zero k).im - t|⌋₊ = m) ⊆
            K.filter (fun k => |(Z.zero k).im - t| ≤ (m : ℝ) + 1) := by
          intro k hk; simp only [mem_filter] at hk ⊢
          refine ⟨hk.1, ?_⟩
          have := Nat.lt_floor_add_one |(Z.zero k).im - t|
          rw [hk.2] at this; exact this.le
        exact (by exact_mod_cast card_le_card hsub : _ ≤ _).trans (hSh K t m)
      calc
        _ ≤ ∑ _k ∈ K.filter (fun k => ⌊|(Z.zero k).im - t|⌋₊ = m), (if m = 0 then (1 : ℝ) else 1 / (m : ℝ) ^ 4) :=
              sum_le_sum hpt_m
        _ = ((K.filter (fun k => ⌊|(Z.zero k).im - t|⌋₊ = m)).card : ℝ) * (if m = 0 then (1 : ℝ) else 1 / (m : ℝ) ^ 4) := by
              rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard_le (by split_ifs <;> positivity)
    have hlog_ge1 : 1 ≤ Real.log (4 + |t|) :=
      (Real.le_log_iff_exp_le (by linarith [abs_nonneg t])).mpr (Real.exp_one_lt_three.le.trans (by linarith [abs_nonneg t]))
    have hlog_m : ∀ m : ℕ, Real.log (4 + |t| + (m : ℝ)) ≤ ((m : ℝ) + 1) * Real.log (4 + |t|) := by
      intro m
      have h1 : 4 + |t| + (m : ℝ) ≤ (4 + |t|) * ((m : ℝ) + 1) := by nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) m]
      have h2 := Real.log_le_log (by linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) m]) h1
      rw [Real.log_mul (by linarith [abs_nonneg t]) (by positivity)] at h2
      have h3 : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1); linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    -- Elementary telescoping bound `∑_{m=1}^{M} (m + 1)^2 / m^4 ≤ 9`!
    have htele : ∀ n : ℕ, (∑ m ∈ range n, if m = 0 then (1 : ℝ) else ((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 4) ≤ 10 := by
      intro n
      have hpt_t : ∀ m ∈ range n, (if m = 0 then (1 : ℝ) else ((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 4) ≤
          if m = 0 then (1 : ℝ) else if m = 1 then 4 else 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
        intro m _
        split_ifs with hm0 hm1
        · exact le_rfl
        · subst hm1; norm_num
        · have hm2 : 2 ≤ m := by omega
          have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          have h1 : ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
          have h2 : ((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 4 ≤ 4 / (m : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hpow : (m : ℝ) ^ 4 = (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
            rw [hpow]; nlinarith [sq_nonneg ((m : ℝ) ^ 2)]
          have h3 : 4 / (m : ℝ) ^ 2 ≤ 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
            have heq : 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 4 / (((m : ℝ) - 1) * (m : ℝ)) := by
              field_simp [show (m : ℝ) - 1 ≠ 0 by linarith, show (m : ℝ) ≠ 0 by linarith]; ring
            rw [heq]; exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
          exact h2.trans h3
      have htele_sum : ∀ k : ℕ, (∑ m ∈ range k, if m = 0 then (1 : ℝ) else if m = 1 then 4 else 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ))) ≤
          if k = 0 then 0 else if k = 1 then 1 else 9 - 4 / ((k : ℝ) - 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ]
          rcases k with _ | _ | k
          · simp
          · simp; norm_num
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              show k + 1 + 1 ≠ 1 by omega, show k + 1 + 1 + 1 ≠ 1 by omega] at ih ⊢
            push_cast at ih ⊢
            have hk1 : (k : ℝ) + 1 + 1 - 1 = (k : ℝ) + 1 := by ring
            rw [hk1] at ih
            have heq : 9 - 4 / ((k : ℝ) + 1) + 4 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1)) =
                9 - 4 / ((k : ℝ) + 1 + 1 + 1 - 1) := by ring
            rw [hk1]
            linarith
      refine (sum_le_sum hpt_t).trans ((htele_sum n).trans ?_)
      split_ifs with h0 h1
      · norm_num
      · norm_num
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        have hpos : (0 : ℝ) ≤ 4 / ((n : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
        linarith
    calc
      (∑ m ∈ range M, ∑ k ∈ K.filter (fun k => ⌊|(Z.zero k).im - t|⌋₊ = m), (sincSq (t - (Z.zero k).im)) ^ 2)
        ≤ ∑ m ∈ range M, (if m = 0 then (1 : ℝ) else 1 / (m : ℝ) ^ 4) * (C_sh * ((m : ℝ) + 1) * Real.log (4 + |t| + (m : ℝ))) :=
            sum_le_sum hshell
      _ ≤ ∑ m ∈ range M, (C_sh * Real.log (4 + |t|)) * (if m = 0 then (1 : ℝ) else ((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 4) := by
            refine sum_le_sum fun m _ => ?_
            have hlm := hlog_m m
            split_ifs with hm0
            · subst hm0; simp
            · have h1 := mul_le_mul_of_nonneg_left hlm (by positivity : 0 ≤ (1 / (m : ℝ) ^ 4) * (C_sh * ((m : ℝ) + 1)))
              refine (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
      _ = (C_sh * Real.log (4 + |t|)) * ∑ m ∈ range M, (if m = 0 then (1 : ℝ) else ((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 4) :=
            (mul_sum ..).symm
      _ ≤ (C_sh * Real.log (4 + |t|)) * 10 :=
            mul_le_mul_of_nonneg_left (htele M) (by positivity)
      _ = 10 * C_sh * Real.log (4 + |t|) := by ring
  calc
    (∫ u in (α - v₀)..(β - v₀), ‖P u‖ ^ 2)
      ≤ 6 * (2 * ∑ j ∈ K, ‖c j‖ ^ 2 * ∑ k ∈ K, (sincSq ((Z.zero j).im - (Z.zero k).im)) ^ 2) := by
          linarith [hdom, hexp_spl, hdouble]
    _ ≤ 12 * ∑ j ∈ K, ‖c j‖ ^ 2 * (10 * C_sh * Real.log (4 + |(Z.zero j).im|)) := by
          have := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hinner j hj) (sq_nonneg ‖c j‖)
          linarith
    _ = 120 * C_sh * ∑ j ∈ K, ‖c j‖ ^ 2 * Real.log (4 + |(Z.zero j).im|) := by
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun j _ => by ring

/-! ### 3. Gallagher Discrete-to-Continuous Sobolev Bound -/

/-- Interval Cauchy-Schwarz: `(∫ t in a..b, f t)^2 ≤ (b - a) * ∫ t in a..b, (f t)^2`. -/
lemma intervalIntegral_sq_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    set μ := (∫ t in a..b, f t) / (b - a)
    have hnn : 0 ≤ ∫ t in a..b, (f t - μ) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hexp : (∫ t in a..b, (f t - μ) ^ 2) =
        (∫ t in a..b, (f t) ^ 2) - 2 * μ * (∫ t in a..b, f t) + μ ^ 2 * (b - a) := by
      have h1 : ∀ t, (f t - μ) ^ 2 = (f t) ^ 2 - 2 * μ * f t + μ ^ 2 := fun t => by ring
      simp_rw [h1]
      have hI1 : IntervalIntegrable (fun t => (f t) ^ 2) volume a b :=
        ((continuous_pow 2).comp hf).intervalIntegrable a b
      have hI2 : IntervalIntegrable (fun t => 2 * μ * f t) volume a b :=
        (continuous_const.mul hf).intervalIntegrable a b
      rw [intervalIntegral.integral_add (hI1.sub hI2) (continuous_const.intervalIntegrable a b),
        intervalIntegral.integral_sub hI1 hI2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hexp] at hnn
    have hmul := mul_nonneg hnn hpos.le
    have hsimp : ((∫ t in a..b, (f t) ^ 2) - 2 * μ * (∫ t in a..b, f t) + μ ^ 2 * (b - a)) * (b - a) =
        (b - a) * (∫ t in a..b, (f t) ^ 2) - (∫ t in a..b, f t) ^ 2 := by
      dsimp only [μ]; field_simp [hpos.ne']; ring
    linarith

/-- Single-interval Gallagher inequality for a `C¹` complex-valued function `G`. -/
lemma gallagher_point_le {G G' : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hG : Continuous G) (hG' : Continuous G') (hderiv : ∀ t, HasDerivAt G (G' t) t) :
    ‖G b‖ ^ 2 ≤ (2 / (b - a)) * (∫ v in a..b, ‖G v‖ ^ 2) + 2 * (b - a) * (∫ t in a..b, ‖G' t‖ ^ 2) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hpt : ∀ v ∈ Set.Icc a b,
      ‖G b‖ ^ 2 ≤ 2 * ‖G v‖ ^ 2 + 2 * (b - a) * (∫ t in a..b, ‖G' t‖ ^ 2) := by
    intro v hv
    have hftc : G b - G v = ∫ t in v..b, G' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hG'.intervalIntegrable v b)).symm
    have hGb : G b = G v + ∫ t in v..b, G' t := by rw [← hftc]; ring
    have hnorm1 : ‖G b‖ ≤ ‖G v‖ + ∫ t in v..b, ‖G' t‖ := by
      rw [hGb]; exact (norm_add_le _ _).trans (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hv.2))
    have hmono : (∫ t in v..b, ‖G' t‖) ≤ ∫ t in a..b, ‖G' t‖ := by
      rw [intervalIntegral.integral_of_le hv.2, intervalIntegral.integral_of_le hab.le]
      exact setIntegral_mono_set hG'.norm.integrableOn_Ioc (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt hv.1 ht.1, ht.2⟩)
    have hcs := intervalIntegral_sq_le hab.le hG'.norm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm1.trans (add_le_add le_rfl hmono)) 2
    nlinarith [sq_nonneg (‖G v‖ - ∫ t in a..b, ‖G' t‖)]
  have hIg : IntervalIntegrable (fun v : ℝ => 2 * ‖G v‖ ^ 2) volume a b :=
    (continuous_const.mul ((continuous_pow 2).comp hG.norm)).intervalIntegrable a b
  have hIc : IntervalIntegrable (fun _ : ℝ => 2 * (b - a) * (∫ t in a..b, ‖G' t‖ ^ 2)) volume a b :=
    continuous_const.intervalIntegrable a b
  have hint := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (continuous_const.intervalIntegrable a b) (hIg.add hIc) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hIg hIc,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hdiv := div_le_div_of_nonneg_right hint hpos.le
  have hl : (b - a) * ‖G b‖ ^ 2 / (b - a) = ‖G b‖ ^ 2 := by field_simp [hpos.ne']
  have hr : (2 * (∫ v in a..b, ‖G v‖ ^ 2) + (b - a) * (2 * (b - a) * (∫ t in a..b, ‖G' t‖ ^ 2))) / (b - a) =
      (2 / (b - a)) * (∫ v in a..b, ‖G v‖ ^ 2) + 2 * (b - a) * (∫ t in a..b, ‖G' t‖ ^ 2) := by
    field_simp [hpos.ne']
  linarith only [hdiv, hl, hr]

/-- Discrete-to-continuous Gallagher bound for `y ∈ Icc N (2 * N)`. -/
lemma gallagher_discrete_l2 {N : ℕ} (hN : 4 ≤ N) {G G' : ℝ → ℂ}
    (hG : Continuous G) (hG' : Continuous G') (hderiv : ∀ t, HasDerivAt G (G' t) t) :
    (∑ y ∈ Icc N (2 * N), ‖G (Real.log (y : ℝ))‖ ^ 2) ≤
      16 * (N : ℝ) * (∫ v in (Real.log (N : ℝ) - 1)..(Real.log (2 * (N : ℝ)) + 1), ‖G v‖ ^ 2) +
      (2 / (N : ℝ)) * (∫ v in (Real.log (N : ℝ) - 1)..(Real.log (2 * (N : ℝ)) + 1), ‖G' v‖ ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let α : ℝ := Real.log (N : ℝ) - 1
  let β : ℝ := Real.log (2 * (N : ℝ)) + 1
  have hαβ : α ≤ β := by
    dsimp only [α, β]
    have := Real.log_le_log hNpos (by linarith : (N : ℝ) ≤ 2 * (N : ℝ))
    linarith
  let a : ℕ → ℝ := fun y => Real.log ((y : ℝ) - 1 / 2)
  let b : ℕ → ℝ := fun y => Real.log (y : ℝ)
  have hlen_y : ∀ y ∈ Icc N (2 * N),
      1 / (4 * (N : ℝ)) ≤ b y - a y ∧ b y - a y ≤ 1 / (N : ℝ) ∧
      α ≤ a y ∧ b y ≤ β := by
    intro y hy
    have hy1 : (N : ℝ) ≤ (y : ℝ) := by exact_mod_cast (mem_Icc.mp hy).1
    have hy2 : (y : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (mem_Icc.mp hy).2
    have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
    have hym_pos : (0 : ℝ) < (y : ℝ) - 1 / 2 := by linarith
    have hlo : 1 / (4 * (N : ℝ)) ≤ b y - a y := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hym_pos hy_pos)
      rw [Real.log_div hym_pos.ne' hy_pos.ne'] at h1
      have h2 : ((y : ℝ) - 1 / 2) / (y : ℝ) - 1 = -(1 / (2 * (y : ℝ))) := by field_simp [hy_pos.ne']; ring
      rw [h2] at h1
      have h3 : 1 / (4 * (N : ℝ)) ≤ 1 / (2 * (y : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
      dsimp only [a, b]; linarith
    have hhi : b y - a y ≤ 1 / (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hym_pos)
      rw [Real.log_div hy_pos.ne' hym_pos.ne'] at h1
      have h2 : (y : ℝ) / ((y : ℝ) - 1 / 2) - 1 = 1 / (2 * ((y : ℝ) - 1 / 2)) := by
        rw [div_sub_one hym_pos.ne', div_eq_div_iff hym_pos.ne' (by linarith)]; ring
      rw [h2] at h1
      have h3 : 1 / (2 * ((y : ℝ) - 1 / 2)) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos (by linarith)
      dsimp only [a, b]; linarith
    have hα_le : α ≤ a y := by
      dsimp only [α, a]
      have h1 : Real.log (N : ℝ) - Real.log ((y : ℝ) - 1 / 2) ≤ 1 := by
        have h2 := Real.log_le_sub_one_of_pos (div_pos hNpos hym_pos)
        rw [Real.log_div hNpos.ne' hym_pos.ne'] at h2
        have h3 : (N : ℝ) / ((y : ℝ) - 1 / 2) - 1 ≤ 1 := by
          rw [sub_le_iff_le_add, div_le_iff₀ hym_pos]; linarith
        linarith
      linarith
    have hβ_ge : b y ≤ β := by
      dsimp only [β, b]; linarith [Real.log_le_log hy_pos hy2]
    exact ⟨hlo, hhi, hα_le, hβ_ge⟩
  -- Pointwise Gallagher bound
  have hpt : ∀ y ∈ Icc N (2 * N),
      ‖G (b y)‖ ^ 2 ≤ 8 * (N : ℝ) * (∫ v in Set.Ioc (a y) (b y), ‖G v‖ ^ 2) +
        (2 / (N : ℝ)) * (∫ v in Set.Ioc (a y) (b y), ‖G' v‖ ^ 2) := by
    intro y hy
    obtain ⟨hlo, hhi, _, _⟩ := hlen_y y hy
    have hlt : a y < b y := by linarith [show 0 < 1 / (4 * (N : ℝ)) by positivity]
    have hg := gallagher_point_le hlt hG hG' hderiv
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le] at hg
    have hinv : 2 / (b y - a y) ≤ 8 * (N : ℝ) := by
      rw [div_le_iff₀ (sub_pos.mpr hlt)]
      have := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 8 * (N : ℝ) by positivity)
      have heq : 8 * (N : ℝ) * (1 / (4 * (N : ℝ))) = 2 := by field_simp [hNpos.ne']; ring
      linarith
    have h2 : 2 * (b y - a y) ≤ 2 / (N : ℝ) := by linarith [show 2 * (1 / (N : ℝ)) = 2 / (N : ℝ) by ring]
    have hnn1 : 0 ≤ ∫ v in Set.Ioc (a y) (b y), ‖G v‖ ^ 2 := setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ v in Set.Ioc (a y) (b y), ‖G' v‖ ^ 2 := setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
    exact hg.trans (add_le_add (mul_le_mul_of_nonneg_right hinv hnn1) (mul_le_mul_of_nonneg_right h2 hnn2))
  -- Disjointness of `Set.Ioc (a y) (b y)` for `y ∈ Icc N (2 * N)`
  have hdisj : Set.PairwiseDisjoint (Icc N (2 * N) : Set ℕ) (fun y => Set.Ioc (a y) (b y)) := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, Set.disjoint_left]; intro v hv1 hv2
    have hpos1 : (0 : ℝ) < (y₁ : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hy₁).1; omega : 0 < y₁)
    have hpos2 : (0 : ℝ) < (y₂ : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hy₂).1; omega : 0 < y₂)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (y₁ : ℝ) ≤ (y₂ : ℝ) - 1 / 2 := by
        have : (y₁ : ℝ) + 1 ≤ (y₂ : ℝ) := by exact_mod_cast hlt
        linarith
      have hlog : b y₁ ≤ a y₂ := Real.log_le_log hpos1 this
      linarith [hv1.2, hv2.1]
    · have : (y₂ : ℝ) ≤ (y₁ : ℝ) - 1 / 2 := by
        have : (y₂ : ℝ) + 1 ≤ (y₁ : ℝ) := by exact_mod_cast hgt
        linarith
      have hlog : b y₂ ≤ a y₁ := Real.log_le_log hpos2 this
      linarith [hv2.2, hv1.1]
  have hsum_set : ∀ f : ℝ → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
      (∑ y ∈ Icc N (2 * N), ∫ v in Set.Ioc (a y) (b y), f v) ≤ ∫ v in α..β, f v := by
    intro f hf hnn
    rw [← integral_biUnion_finset (Icc N (2 * N)) (fun _ _ => measurableSet_Ioc) hdisj
      (fun y _ => hf.integrableOn_Ioc), intervalIntegral.integral_of_le hαβ]
    refine setIntegral_mono_set hf.integrableOn_Ioc (Filter.Eventually.of_forall hnn) ?_
    refine Filter.Eventually.of_forall fun v hv => ?_
    simp only [Set.mem_iUnion] at hv
    rcases hv with ⟨y, hy, hvy⟩
    obtain ⟨_, _, hα_le, hβ_ge⟩ := hlen_y y hy
    exact ⟨lt_of_le_of_lt hα_le hvy.1, le_trans hvy.2 hβ_ge⟩
  have hS1 := hsum_set (fun v => ‖G v‖ ^ 2) (hG.norm.pow 2) (fun _ => sq_nonneg _)
  have hS2 := hsum_set (fun v => ‖G' v‖ ^ 2) (hG'.norm.pow 2) (fun _ => sq_nonneg _)
  calc
    (∑ y ∈ Icc N (2 * N), ‖G (Real.log (y : ℝ))‖ ^ 2)
      ≤ ∑ y ∈ Icc N (2 * N), (8 * (N : ℝ) * (∫ v in Set.Ioc (a y) (b y), ‖G v‖ ^ 2) +
          (2 / (N : ℝ)) * (∫ v in Set.Ioc (a y) (b y), ‖G' v‖ ^ 2)) := sum_le_sum hpt
    _ = 8 * (N : ℝ) * (∑ y ∈ Icc N (2 * N), ∫ v in Set.Ioc (a y) (b y), ‖G v‖ ^ 2) +
        (2 / (N : ℝ)) * (∑ y ∈ Icc N (2 * N), ∫ v in Set.Ioc (a y) (b y), ‖G' v‖ ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 8 * (N : ℝ) * (∫ v in α..β, ‖G v‖ ^ 2) + (2 / (N : ℝ)) * (∫ v in α..β, ‖G' v‖ ^ 2) := add_le_add (mul_le_mul_of_nonneg_left hS1 (by positivity)) (mul_le_mul_of_nonneg_left hS2 (by positivity))
    _ ≤ 16 * (N : ℝ) * (∫ v in α..β, ‖G v‖ ^ 2) + (2 / (N : ℝ)) * (∫ v in α..β, ‖G' v‖ ^ 2) := by
          have hnn : 0 ≤ ∫ v in α..β, ‖G v‖ ^ 2 := intervalIntegral.integral_nonneg hαβ fun _ _ => sq_nonneg _
          nlinarith


end X05Spectral
