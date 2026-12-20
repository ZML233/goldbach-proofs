import Mathlib
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.TriangleLogSaving.X05.Tents
import Conjectures.TriangleLogSaving.X05.Queue
import Conjectures.TriangleLogSaving.X05.MacroBase
import Conjectures.TriangleLogSaving.X05.BandFlatten
import Conjectures.TriangleLogSaving.X05.PrimeBounds
import Conjectures.TriangleLogSaving.X05.SpectralBase
import Conjectures.TriangleLogSaving.X05.SpectralWindow
import Conjectures.TriangleLogSaving.X05.SemiprimeBase


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Semi

open Finset Filter MeasureTheory
open AM110Seed AM110Tent AM110Proof
open AnalyticNumberTheory.RiemannZeta
open X05Tents X05Queue X05Macro X05Band X05Prime X05Spectral
open scoped Classical ArithmeticFunction

/-! ### 1. Pure-Nat Prime-Power Uniqueness & Telescoping Helpers -/

lemma pow_succ_gap_ge {ℓ k : ℕ} (hk : 2 ≤ k) :
    ℓ ^ k + 2 * ℓ ^ (k - 1) ≤ (ℓ + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have : (ℓ + 1) ^ 2 = ℓ ^ 2 + 2 * ℓ ^ 1 + 1 := by ring
    change ℓ ^ 2 + 2 * ℓ ^ 1 ≤ (ℓ + 1) ^ 2
    omega
  | succ m hm ih =>
    have h1 : (ℓ + 1) ^ (m + 1) = (ℓ + 1) * (ℓ + 1) ^ m := by rw [pow_succ, mul_comm]
    have h2 : (ℓ + 1) * (ℓ ^ m + 2 * ℓ ^ (m - 1)) ≤ (ℓ + 1) * (ℓ + 1) ^ m := Nat.mul_le_mul_left _ ih
    have h3 : (ℓ + 1) * (ℓ ^ m + 2 * ℓ ^ (m - 1)) =
        ℓ ^ (m + 1) + ℓ ^ m + 2 * (ℓ * ℓ ^ (m - 1)) + 2 * ℓ ^ (m - 1) := by rw [pow_succ]; ring
    have h4 : ℓ * ℓ ^ (m - 1) = ℓ ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    rw [h4] at h3
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, h1]; omega

/-- If `a < b < 2 ^ K` and `(b - a)^2 ≤ 4 * a`, then for every exponent `k ≥ 2` there is at most
one `k`-th power in `Ioc ⌊a⌋₊ ⌊b⌋₊`; hence there are at most `K` non-prime prime powers in `Ioc ⌊a⌋₊ ⌊b⌋₊`. -/
lemma card_primePow_not_prime_Ioc_le {a b : ℝ} {K : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbK : b < (2 : ℝ) ^ K)
    (hshort : (b - a) ^ 2 ≤ 4 * a) :
    ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card ≤ K := by
  have ha0 : 0 < a := by linarith only [ha]
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  -- Extract `(ℓ, k)` with `ℓ.Prime`, `2 ≤ k`, `ℓ ^ k = q` for every `q` in the filtered set
  have hex : ∀ q, q ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime) →
      ∃ ℓ k : ℕ, ℓ.Prime ∧ 2 ≤ k ∧ ℓ ^ k = q := by
    intro q hq
    obtain ⟨_, hpp, hnp⟩ := mem_filter.mp hq
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨ℓ, k, hℓ, hk, rfl⟩
    refine ⟨ℓ, k, hℓ, ?_, rfl⟩
    by_contra hk1
    have : k = 1 := by omega
    subst this; simp at hnp; exact hnp hℓ
  let expFn : ℕ → ℕ := fun q =>
    if h : q ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)
    then (hex q h).choose_spec.choose
    else 0
  have hinj : Set.InjOn expFn ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime) : Set ℕ) := by
    intro q₁ h1 q₂ h2 heq
    have h1' : q₁ ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime) := h1
    have h2' : q₂ ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime) := h2
    dsimp only [expFn] at heq
    rw [dite_eq_left h1', dite_eq_left h2'] at heq
    set ℓ₁ := (hex q₁ h1').choose
    set k₁ := (hex q₁ h1').choose_spec.choose
    obtain ⟨hℓ₁, hk₁, hq₁⟩ := (hex q₁ h1').choose_spec.choose_spec
    set ℓ₂ := (hex q₂ h2').choose
    set k₂ := (hex q₂ h2').choose_spec.choose
    obtain ⟨hℓ₂, hk₂, hq₂⟩ := (hex q₂ h2').choose_spec.choose_spec
    have hk_eq : k₁ = k₂ := heq
    have hq₁' : ℓ₁ ^ k₁ = q₁ := hq₁
    have hq₂' : ℓ₂ ^ k₁ = q₂ := by rw [hk_eq]; exact hq₂
    have hk₁' : 2 ≤ k₁ := hk₁
    by_contra hne
    have hgap : ∀ u v : ℕ, u ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ → v ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ →
        ∀ p₁ p₂ : ℕ, 1 ≤ p₁ → p₁ < p₂ → p₁ ^ k₁ = u → p₂ ^ k₁ = v → False := by
      intro u v hu hv p₁ p₂ hp₁ hlt hu_eq hv_eq
      have hu_gt : a < (u : ℝ) := (Nat.floor_lt ha0.le).mp (mem_Ioc.mp hu).1
      have hv_le : (v : ℝ) ≤ b := (Nat.le_floor_iff hb0.le).mp (mem_Ioc.mp hv).2
      have h1 : p₁ ^ k₁ + 2 * p₁ ^ (k₁ - 1) ≤ (p₁ + 1) ^ k₁ := pow_succ_gap_ge hk₁'
      have h2 : (p₁ + 1) ^ k₁ ≤ p₂ ^ k₁ := Nat.pow_le_pow_left hlt k₁
      have hdiff_nat : 2 * p₁ ^ (k₁ - 1) ≤ v - u := by omega
      have hsq_nat : 4 * u ≤ (v - u) ^ 2 := by
        have hstep1 : (2 * p₁ ^ (k₁ - 1)) ^ 2 ≤ (v - u) ^ 2 := Nat.pow_le_pow_left hdiff_nat 2
        have hstep2 : (2 * p₁ ^ (k₁ - 1)) ^ 2 = 4 * p₁ ^ (2 * (k₁ - 1)) := by
          rw [mul_pow, ← pow_mul]; ring_nf
        have hstep3 : p₁ ^ k₁ ≤ p₁ ^ (2 * (k₁ - 1)) := Nat.pow_le_pow_right hp₁ (by omega)
        have h4 : 4 * p₁ ^ k₁ ≤ (v - u) ^ 2 := by omega
        rwa [hu_eq] at h4
      have hsq_R : 4 * (u : ℝ) ≤ ((v : ℝ) - (u : ℝ)) ^ 2 := by
        have huv : u ≤ v := by omega
        have hR : ((4 * u : ℕ) : ℝ) ≤ (((v - u) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsq_nat
        push_cast [Nat.cast_sub huv] at hR; exact hR
      have hvu_lt : (v : ℝ) - (u : ℝ) < b - a := by linarith only [hu_gt, hv_le]
      have hvu_nn : 0 ≤ (v : ℝ) - (u : ℝ) := by
        have : u ≤ v := by omega
        have : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast this
        linarith only [this]
      have hsq_lt : ((v : ℝ) - (u : ℝ)) ^ 2 < (b - a) ^ 2 := pow_lt_pow_left₀ hvu_lt hvu_nn (by decide)
      linarith only [hsq_R, hsq_lt, hshort, hu_gt]
    rcases lt_or_gt_of_ne (show ℓ₁ ≠ ℓ₂ from fun h => hne (by rw [← hq₁', ← hq₂', h])) with hlt | hgt
    · exact hgap q₁ q₂ (mem_filter.mp h1').1 (mem_filter.mp h2').1 ℓ₁ ℓ₂ hℓ₁.one_lt.le hlt hq₁' hq₂'
    · exact hgap q₂ q₁ (mem_filter.mp h2').1 (mem_filter.mp h1').1 ℓ₂ ℓ₁ hℓ₂.one_lt.le hgt hq₂' hq₁'
  have himg : ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).image expFn ⊆ range K := by
    intro k hk
    rcases mem_image.mp hk with ⟨q, hq, rfl⟩
    dsimp only [expFn]; rw [dite_eq_left hq]
    set ℓ := (hex q hq).choose
    set m := (hex q hq).choose_spec.choose
    obtain ⟨hℓ, _, hqm⟩ := (hex q hq).choose_spec.choose_spec
    have hq_le : (q : ℝ) ≤ b := (Nat.le_floor_iff hb0.le).mp (mem_Ioc.mp (mem_filter.mp hq).1).2
    have h2m : (2 : ℝ) ^ m ≤ (q : ℝ) := by
      have : 2 ^ m ≤ ℓ ^ m := Nat.pow_le_pow_left hℓ.two_le m
      rw [hqm] at this; exact_mod_cast this
    have hlt : (2 : ℝ) ^ m < (2 : ℝ) ^ K := lt_of_le_of_lt (h2m.trans hq_le) hbK
    have hnat : 2 ^ m < 2 ^ K := by exact_mod_cast hlt
    exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnat)
  calc
    ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card
      = (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).image expFn).card := (card_image_of_injOn hinj).symm
    _ ≤ (range K).card := card_le_card himg
    _ = K := card_range K

/-- Telescoping upper bound `∑ ℓ ∈ Ioc A B, 1 / ℓ^2 ≤ 1 / A` for `1 ≤ A`. -/
lemma sum_inv_sq_Ioc_le {A B : ℕ} (hA : 1 ≤ A) :
    (∑ ℓ ∈ Ioc A B, (1 : ℝ) / ((ℓ : ℝ) ^ 2)) ≤ (1 : ℝ) / (A : ℝ) := by
  by_cases hAB : B ≤ A
  · have : Ioc A B = ∅ := Ioc_eq_empty (by omega)
    rw [this, sum_empty]; positivity
  · push Not at hAB
    have hstep : ∀ ℓ ∈ Ioc A B, (1 : ℝ) / ((ℓ : ℝ) ^ 2) ≤ (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) - (1 : ℝ) / (ℓ : ℝ) := by
      intro ℓ hℓ
      have hℓ2 : 2 ≤ ℓ := by have := (mem_Ioc.mp hℓ).1; omega
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
      have hℓ1_pos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ℓ - 1)
      have hsub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
      rw [hsub, div_sub_div _ _ (by linarith only [hsub, hℓ1_pos]) hℓ_pos.ne']
      have hnum : 1 * (ℓ : ℝ) - ((ℓ : ℝ) - 1) * 1 = 1 := by ring
      rw [hnum]
      exact one_div_le_one_div_of_le (by nlinarith only [hsub, hℓ1_pos, hℓ_pos]) (by nlinarith only [hℓ_pos])
    have hrew : (∑ ℓ ∈ Ioc A B, ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) - (1 : ℝ) / (ℓ : ℝ))) =
        ∑ k ∈ range (B - A), ((1 : ℝ) / ((A + k : ℕ) : ℝ) - (1 : ℝ) / ((A + k + 1 : ℕ) : ℝ)) := by
      refine sum_bij (fun ℓ _ => ℓ - A - 1) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; simp only [mem_Ioc, mem_range] at hℓ ⊢; omega
      · intro a ha b hb heq; simp only [mem_Ioc] at ha hb; omega
      · intro k hk; refine ⟨A + k + 1, mem_Ioc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩, by omega⟩
      · intro ℓ hℓ
        have hℓA := (mem_Ioc.mp hℓ).1
        rw [show A + (ℓ - A - 1) = ℓ - 1 by omega, show ℓ - 1 + 1 = ℓ by omega]
    have htele : (∑ k ∈ range (B - A), ((1 : ℝ) / ((A + k : ℕ) : ℝ) - (1 : ℝ) / ((A + k + 1 : ℕ) : ℝ))) =
        (1 : ℝ) / (A : ℝ) - (1 : ℝ) / (B : ℝ) := by
      have hneg := sum_range_sub (fun k => -((1 : ℝ) / ((A + k : ℕ) : ℝ))) (B - A)
      have hcongr : (∑ k ∈ range (B - A), (-((1 : ℝ) / ((A + (k + 1) : ℕ) : ℝ)) - -((1 : ℝ) / ((A + k : ℕ) : ℝ)))) =
          ∑ k ∈ range (B - A), ((1 : ℝ) / ((A + k : ℕ) : ℝ) - (1 : ℝ) / ((A + k + 1 : ℕ) : ℝ)) := by
        refine sum_congr rfl fun k _ => ?_; rw [show A + (k + 1) = A + k + 1 by omega]; ring
      rw [hcongr] at hneg
      rw [hneg, show A + (B - A) = B by omega, add_zero]; ring
    calc
      (∑ ℓ ∈ Ioc A B, (1 : ℝ) / ((ℓ : ℝ) ^ 2))
        ≤ ∑ ℓ ∈ Ioc A B, ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) - (1 : ℝ) / (ℓ : ℝ)) := sum_le_sum hstep
      _ = (1 : ℝ) / (A : ℝ) - (1 : ℝ) / (B : ℝ) := by rw [hrew, htele]
      _ ≤ (1 : ℝ) / (A : ℝ) := by linarith only [show (0 : ℝ) ≤ (1 : ℝ) / (B : ℝ) by positivity]

/-! ### 2. Pointwise AM-GM Weighted Spectral Bound (for Gap Lemma) -/

/-- Pointwise bound on `|∑ s ∈ S, w s * ∫_{(α - log s)..(β - log s)} spectrum Z T u|` via
`weight_bound` + `coprime_dirichlet_mean_square` + AM-GM (no square roots needed). -/
lemma abs_weighted_spectrum_sum_le (Z : ZetaZeroEnumeration)
    {C_W C_ms : ℝ}
    (hWbd : ∀ T : ℝ, 20 ≤ T → Summable (W Z T) ∧ (∑' k, W Z T k) ≤ C_W * T * Real.log T)
    (hMS : ∀ (B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w T : ℝ),
      2 ≤ B → 0 ≤ C_w → (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      max 20 (4 * (B : ℝ)) ≤ T →
      Summable (fun k => W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ∧
      (∑' k, W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
        C_ms * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T +
          (S.card : ℝ) * (1 + Real.log (B : ℝ))))
    {B : ℕ} {S : Finset ℕ} {w : ℕ → ℝ} {C_w T α β lam : ℝ}
    (hB : 2 ≤ B) (hCw : 0 ≤ C_w) (hlam : 0 < lam)
    (hSB : ∀ s ∈ S, s ∈ Icc 2 B)
    (hcop : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂)
    (hw : ∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ))
    (hT : max 20 (4 * (B : ℝ)) ≤ T) (hαβ : α ≤ β) :
    |∑ s ∈ S, w s * (∫ u in (α - Real.log (s : ℝ))..(β - Real.log (s : ℝ)), spectrum Z T u)| ≤
      (β - α) * (lam * (C_W * T * Real.log T) +
        (1 / lam) * (C_ms * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T +
          (S.card : ℝ) * (1 + Real.log (B : ℝ))))) := by
  obtain ⟨hW, hW_le⟩ := hWbd T ((le_max_left _ _).trans hT)
  obtain ⟨hSumMS, hMS_le⟩ := hMS B S w C_w T hB hCw hSB hcop hw hT
  -- Step 1: Rewrite sum as `∑' k, W Z T k * ((∫ v in α..β, exp(i γ_k v)) * dirPoly S w γ_k).re`
  let term : ℕ → ℝ := fun k =>
    W Z T k * ((∫ v in α..β, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))) *
      dirPoly S w (Z.zero k).im).re
  have hper_s : ∀ s ∈ S,
      w s * (∫ u in (α - Real.log (s : ℝ))..(β - Real.log (s : ℝ)), spectrum Z T u) =
      ∑' k, W Z T k * (w s * ∫ v in α..β, Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ)))) := by
    intro s _
    rw [integral_spectrum_eq_tsum Z hW (by linarith only [hαβ]), ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hsh := intervalIntegral.integral_comp_sub_right (a := α) (b := β) (d := Real.log (s : ℝ))
      (fun u => Real.cos ((Z.zero k).im * u))
    rw [← hsh]; ring
  have hsum_s : ∀ s ∈ S, Summable (fun k => W Z T k * (w s * ∫ v in α..β, Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ))))) := by
    intro s _
    refine Summable.of_norm_bounded (hW.mul_right (|w s| * (β - α))) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W_nonneg Z T k), abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (W_nonneg Z T k)
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hαβ
      (f := fun v => Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ))))
    have h2 : (∫ v in α..β, |Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ)))|) ≤ ∫ _ in α..β, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (μ := volume) hαβ
        ((by fun_prop : Continuous fun v : ℝ => |Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ)))|).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun _ _ => Real.abs_cos_le_one _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
    exact h1.trans h2
  have hrew : (∑ s ∈ S, w s * (∫ u in (α - Real.log (s : ℝ))..(β - Real.log (s : ℝ)), spectrum Z T u)) =
      ∑' k, term k := by
    rw [sum_congr rfl hper_s, ← Summable.tsum_finsetSum hsum_s]
    refine tsum_congr fun k => ?_
    rw [← mul_sum]; dsimp only [term]; congr 1
    unfold dirPoly; rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun s _ => ?_
    have hmul_int : (∫ v in α..β, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))) *
        ((w s : ℂ) * Complex.exp (-Complex.I * ((Z.zero k).im : ℂ) * (Real.log (s : ℝ) : ℂ))) =
        ∫ v in α..β, ((w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ))) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hmul_int]
    have hint_c : IntervalIntegrable
        (fun v : ℝ => (w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ)))
        volume α β :=
      ((by fun_prop : Continuous fun v : ℝ =>
        (w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ)))).intervalIntegrable _ _
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint_c
    change w s * ∫ v in α..β, Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ))) =
      Complex.reCLM (∫ v in α..β, (w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ)))
    rw [← hre_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    change w s * Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ))) =
      ((w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ))).re
    have hexp : Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ) =
        (((Z.zero k).im * (v - Real.log (s : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  -- Step 2: Pointwise AM-GM bound `|term k| ≤ (β - α) * (lam * W Z T k + (1 / lam) * W Z T k * ‖dirPoly‖^2)`
  let maj : ℕ → ℝ := fun k => (β - α) * (lam * W Z T k + (1 / lam) * (W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2))
  have hmaj_sum : Summable maj := ((hW.mul_left lam).add (hSumMS.mul_left (1 / lam))).mul_left (β - α)
  have hpt : ∀ k, |term k| ≤ maj k := by
    intro k
    dsimp only [term, maj]
    rw [abs_mul, abs_of_nonneg (W_nonneg Z T k)]
    have h1 : |((∫ v in α..β, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))) *
        dirPoly S w (Z.zero k).im).re| ≤
        ‖∫ v in α..β, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ * ‖dirPoly S w (Z.zero k).im‖ :=
      (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
    have hint : ‖∫ v in α..β, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ≤ β - α := by
      have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hαβ
        (f := fun v : ℝ => Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ)))
      have heq : (∫ v in α..β, ‖Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖) = β - α := by
        have h1 : ∀ v : ℝ, ‖Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ = 1 := fun v => by
          have : Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ) = (((Z.zero k).im * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        simp_rw [h1]; rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith only [hn, heq]
    have h2 : W Z T k * |((∫ v in α..β, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))) *
        dirPoly S w (Z.zero k).im).re| ≤ (β - α) * (W Z T k * ‖dirPoly S w (Z.zero k).im‖) := by
      have hmul := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hint (norm_nonneg _))) (W_nonneg Z T k)
      linarith only [hmul]
    have hamgm : ‖dirPoly S w (Z.zero k).im‖ ≤ lam + (1 / lam) * ‖dirPoly S w (Z.zero k).im‖ ^ 2 := by
      have hsq : 0 ≤ (lam - ‖dirPoly S w (Z.zero k).im‖) ^ 2 := sq_nonneg _
      have hmul : lam * ‖dirPoly S w (Z.zero k).im‖ ≤ lam ^ 2 + ‖dirPoly S w (Z.zero k).im‖ ^ 2 := by
        nlinarith only [hsq, hlam, norm_nonneg (dirPoly S w (Z.zero k).im)]
      have hdiv := (div_le_div_iff_of_pos_right hlam).mpr hmul
      have hL : lam * ‖dirPoly S w (Z.zero k).im‖ / lam = ‖dirPoly S w (Z.zero k).im‖ := by field_simp [hlam.ne']
      have hR : (lam ^ 2 + ‖dirPoly S w (Z.zero k).im‖ ^ 2) / lam =
          lam + (1 / lam) * ‖dirPoly S w (Z.zero k).im‖ ^ 2 := by field_simp [hlam.ne']
      linarith only [hdiv, hL, hR]
    have h3 : W Z T k * ‖dirPoly S w (Z.zero k).im‖ ≤
        lam * W Z T k + (1 / lam) * (W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hamgm (W_nonneg Z T k)
      linarith only [this]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hαβ))
  have hterm_sum : Summable term := Summable.of_norm_bounded hmaj_sum fun k => by rw [Real.norm_eq_abs]; exact hpt k
  have habs_le : |∑' k, term k| ≤ ∑' k, maj k := by
    have h1 : ‖∑' k, term k‖ ≤ ∑' k, ‖term k‖ := norm_tsum_le_tsum_norm hterm_sum.norm
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hpt k) hterm_sum.norm hmaj_sum)
  rw [hrew]
  refine habs_le.trans ?_
  dsimp only [maj]
  rw [tsum_mul_left, Summable.tsum_add (hW.mul_left lam) (hSumMS.mul_left (1 / lam)),
    tsum_mul_left, tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hαβ)
  exact add_le_add (mul_le_mul_of_nonneg_left hW_le hlam.le)
    (mul_le_mul_of_nonneg_left hMS_le (by positivity))

/-! ### 3. Semiprime Interval Gap Bound (`semiSet_gap`) -/

private lemma semiSet_gap_pp {n r₀ u : ℕ} {C_g : ℝ}
    (hn100 : 100 ≤ n) (hCg1 : 1 ≤ C_g) (hCg1000 : 1000 ≤ C_g)
    (hCg2n : 10 ^ 6 * C_g ≤ (2 : ℝ) ^ n)
    (hr0_ge : C_g * (2 : ℝ) ^ (10 * n) * L05 n ≤ (r₀ : ℝ))
    (hr0_le2 : (r₀ : ℝ) ≤ 2 * C_g * (2 : ℝ) ^ (10 * n) * L05 n)
    (hru : r₀ ≤ u) (huN : u ≤ N05 n) :
    (∑ p ∈ pBand n, (((Ioc ⌊((N05 n + u - r₀ : ℕ) : ℝ) / (p : ℝ)⌋₊
        ⌊((N05 n + u : ℕ) : ℝ) / (p : ℝ)⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ)) ≤
      (1 / 1000 : ℝ) / L05 n * (r₀ : ℝ) := by
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hL100 : (1000 : ℝ) ≤ L05 n := by linarith only [hLlo, hnR]
  have hL1 : (1 : ℝ) ≤ L05 n := by linarith only [hL100]
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  obtain ⟨hP1_lo, _, _, _, _⟩ := P1_bounds hn10
  obtain ⟨_, _, hP2_hi, _, _⟩ := P2_bounds hn20
  set Nu := ((N05 n + u : ℕ) : ℝ)
  set Nur := ((N05 n + u - r₀ : ℕ) : ℝ)
  have hNu_hi : Nu ≤ 2 * (N05 n : ℝ) := by
    dsimp only [Nu]
    calc ((N05 n + u : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + u ≤ 2 * N05 n)
      _ = 2 * (N05 n : ℝ) := by push_cast; rfl
  have hNur_lo : (N05 n : ℝ) ≤ Nur := by dsimp only [Nur]; exact_mod_cast (by omega : N05 n ≤ N05 n + u - r₀)
  have hNur_diff : Nu - Nur = (r₀ : ℝ) := by
    have : N05 n + u - r₀ + r₀ = N05 n + u := by omega
    have hR : Nur + (r₀ : ℝ) = Nu := by dsimp only [Nur, Nu]; exact_mod_cast this
    linarith only [hR]
  have hNur_le : Nur ≤ Nu := by linarith only [hNur_diff, Nat.cast_nonneg (α := ℝ) r₀]
  have hNu_pos : 0 < Nu := lt_of_lt_of_le hNpos (hNur_lo.trans hNur_le)
  have hper_pp : ∀ p ∈ pBand n,
      (((Ioc ⌊Nur / (p : ℝ)⌋₊ ⌊Nu / (p : ℝ)⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ) ≤
        (20 * n + 1 : ℕ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have hp_gt : P1 n < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hP1_R : (2 : ℝ) ^ (6 * n) ≤ (p : ℝ) := by exact_mod_cast (le_trans hP1_lo hp_gt.le)
    have hP2_R : (p : ℝ) ≤ (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3 := le_trans (by exact_mod_cast hp_le) hP2_hi
    have hap_ge : (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3 ≤ Nur / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      have hm := mul_le_mul_of_nonneg_left hP2_R (by positivity : 0 ≤ (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3)
      have heq : (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3 * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) = (N05 n : ℝ) := by
        unfold N05; push_cast; field_simp [hLpos.ne']; rw [← pow_mul, show 10 * n * 2 = 20 * n by omega]
      linarith only [hm, heq, hNur_lo]
    have hap1 : 1 ≤ Nur / (p : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hL1)
      linarith only [this, hap_ge]
    have hbp_lt : Nu / (p : ℝ) < (2 : ℝ) ^ (20 * n + 1) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have h3 : Nu / (p : ℝ) ≤ (N05 n : ℝ) := by rw [div_le_iff₀ hp_pos]; nlinarith only [hNu_hi, hp2, hNpos]
      have h4 : (N05 n : ℝ) < (2 : ℝ) ^ (20 * n + 1) := by unfold N05; push_cast; rw [pow_succ]; linarith only [show (0 : ℝ) < (2 : ℝ) ^ (20 * n) by positivity]
      exact lt_of_le_of_lt h3 h4
    have hshort : (Nu / (p : ℝ) - Nur / (p : ℝ)) ^ 2 ≤ 4 * (Nur / (p : ℝ)) := by
      rw [← sub_div, hNur_diff]
      have h1 : (r₀ : ℝ) / (p : ℝ) ≤ (2 : ℝ) ^ (5 * n) * L05 n := by
        have hle1 := div_le_div₀ (by positivity) hr0_le2 (by positivity) hP1_R
        have heq : 2 * C_g * (2 : ℝ) ^ (10 * n) * L05 n / (2 : ℝ) ^ (6 * n) =
            (2 * C_g) * (2 : ℝ) ^ (4 * n) * L05 n := by
          have hpow : (2 : ℝ) ^ (10 * n) = (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (6 * n) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; field_simp [show (2 : ℝ) ^ (6 * n) ≠ 0 by positivity]
        rw [heq] at hle1
        have h2C : 2 * C_g ≤ (2 : ℝ) ^ n := by linarith only [hCg2n, hCg1]
        have hm := mul_le_mul_of_nonneg_right h2C (by positivity : 0 ≤ (2 : ℝ) ^ (4 * n) * L05 n)
        have hpow5 : (2 : ℝ) ^ n * ((2 : ℝ) ^ (4 * n) * L05 n) = (2 : ℝ) ^ (5 * n) * L05 n := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
        linarith only [hle1, hm, hpow5]
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, ← pow_mul, show 5 * n * 2 = 10 * n by omega] at hsq
      have hL23 : (L05 n) ^ 2 ≤ (L05 n) ^ 3 := by nlinarith only [hL1, sq_nonneg (L05 n)]
      have hstep : (2 : ℝ) ^ (10 * n) * (L05 n) ^ 2 ≤ (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3 :=
        mul_le_mul_of_nonneg_left hL23 (by positivity)
      linarith only [hsq, hstep, hap_ge, show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) * (L05 n) ^ 3 by positivity]
    exact_mod_cast card_primePow_not_prime_Ioc_le hap1 (div_le_div_of_nonneg_right hNur_le hp_pos.le) hbp_lt hshort
  have hcard_pBand : ((pBand n).card : ℝ) ≤ (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3 := by
    have hsub : pBand n ⊆ Icc 1 (P2 n) := fun p hp => by
      have := mem_Ioc.mp (mem_filter.mp hp).1; exact mem_Icc.mpr ⟨by omega, this.2⟩
    have h1 : ((pBand n).card : ℝ) ≤ (P2 n : ℝ) := by
      have := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega : (Icc 1 (P2 n)).card ≤ P2 n)
      exact_mod_cast this
    exact h1.trans hP2_hi
  have h20n : ((20 * n + 1 : ℕ) : ℝ) ≤ 3 * L05 n := by
    push_cast; linarith only [hLlo, hnR]
  calc
    _ ≤ ∑ _p ∈ pBand n, ((20 * n + 1 : ℕ) : ℝ) := sum_le_sum hper_pp
    _ = ((pBand n).card : ℝ) * ((20 * n + 1 : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) * (3 * L05 n) :=
        mul_le_mul hcard_pBand h20n (Nat.cast_nonneg _) (by positivity)
    _ = 3 * (2 : ℝ) ^ (10 * n) / (L05 n) ^ 2 := by field_simp [hLpos.ne']
    _ ≤ (1 / 1000 : ℝ) / L05 n * (r₀ : ℝ) := by
        have h1 : (1 / 1000 : ℝ) / L05 n * (C_g * (2 : ℝ) ^ (10 * n) * L05 n) =
            (C_g / 1000) * (2 : ℝ) ^ (10 * n) := by field_simp [hLpos.ne']
        have h2 := mul_le_mul_of_nonneg_left hr0_ge (by positivity : 0 ≤ (1 / 1000 : ℝ) / L05 n)
        rw [h1] at h2
        have h3 : 3 / (L05 n) ^ 2 ≤ C_g / 1000 := by
          have hL2 : (1000 : ℝ) ≤ (L05 n) ^ 2 := by nlinarith only [hL100]
          have h31 : 3 / (L05 n) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hL2]
          linarith only [h31, hCg1000]
        have hm := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
        linarith only [h2, hm, show 3 / (L05 n) ^ 2 * (2 : ℝ) ^ (10 * n) = 3 * (2 : ℝ) ^ (10 * n) / (L05 n) ^ 2 by ring]

private lemma semiSet_gap_spec (Z : ZetaZeroEnumeration)
    {C_W C_ms C_g : ℝ} (hCW_pos : 0 < C_W) (hCms_pos : 0 < C_ms)
    (hCg_spec : 10 ^ 6 * (C_W + 8 * C_ms) + 1 ≤ C_g)
    (hWbd : ∀ T : ℝ, 20 ≤ T → Summable (W Z T) ∧ (∑' k, W Z T k) ≤ C_W * T * Real.log T)
    (hMS : ∀ (B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w T : ℝ),
      2 ≤ B → 0 ≤ C_w → (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      max 20 (4 * (B : ℝ)) ≤ T →
      Summable (fun k => W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ∧
      (∑' k, W Z T k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
        C_ms * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * T * Real.log T +
          (S.card : ℝ) * (1 + Real.log (B : ℝ))))
    {n r₀ u : ℕ} {w : ℕ → ℝ} {T α β : ℝ}
    (hn100 : 100 ≤ n) (hr0_pos : 0 < r₀)
    (hSum_hi : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤ 1)
    (hr0_ge : C_g * (2 : ℝ) ^ (10 * n) * L05 n ≤ (r₀ : ℝ))
    (hru : r₀ ≤ u) (huN : u ≤ N05 n)
    (hT_def : T = 100 * ((N05 n + u : ℕ) : ℝ) / (r₀ : ℝ))
    (hT_ge_100000 : (100000 : ℝ) ≤ T) (hT_ge_4P2 : 4 * (P2 n : ℝ) ≤ T)
    (hα_def : α = Real.log ((N05 n + u - r₀ : ℕ) : ℝ) + 1 / T)
    (hβ_def : β = Real.log ((N05 n + u : ℕ) : ℝ) - 1 / T)
    (hlog_ratio_hi : Real.log ((N05 n + u : ℕ) : ℝ) - Real.log ((N05 n + u - r₀ : ℕ) : ℝ) ≤
      (r₀ : ℝ) / ((N05 n + u - r₀ : ℕ) : ℝ))
    (hαβ : α ≤ β)
    (hw : ∀ p ∈ pBand n, 0 ≤ w p ∧ w p ≤ (2 / L05 n) / Real.sqrt (p : ℝ)) :
    Real.sqrt ((N05 n + u - r₀ : ℕ) : ℝ) *
      (∑ p ∈ pBand n, w p * ∫ u_1 in (α - Real.log (p : ℝ))..(β - Real.log (p : ℝ)), spectrum Z T u_1) ≤
      (1 / 100 : ℝ) / L05 n * (r₀ : ℝ) := by
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  have hr0_posR : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr0_pos
  have hT_pos : 0 < T := by linarith only [hT_ge_100000]
  have hT_max : max 20 (4 * (P2 n : ℝ)) ≤ T := max_le (by linarith only [hT_ge_100000]) hT_ge_4P2
  set Nu := ((N05 n + u : ℕ) : ℝ)
  set Nur := ((N05 n + u - r₀ : ℕ) : ℝ)
  have hNu_hi : Nu ≤ 2 * (N05 n : ℝ) := by
    dsimp only [Nu]
    calc ((N05 n + u : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + u ≤ 2 * N05 n)
      _ = 2 * (N05 n : ℝ) := by push_cast; rfl
  have hNur_lo : (N05 n : ℝ) ≤ Nur := by dsimp only [Nur]; exact_mod_cast (by omega : N05 n ≤ N05 n + u - r₀)
  have hNur_le : Nur ≤ Nu := by dsimp only [Nur, Nu]; exact_mod_cast (by omega : N05 n + u - r₀ ≤ N05 n + u)
  have hNur_pos : 0 < Nur := lt_of_lt_of_le hNpos hNur_lo
  have hB2 : 2 ≤ P2 n := by have := (P2_bounds hn20).1; have : 2 ≤ 2 ^ (8 * n) := Nat.le_self_pow (by omega) 2; omega
  have hSB : ∀ p ∈ pBand n, p ∈ Icc 2 (P2 n) := fun p hp =>
    mem_Icc.mpr ⟨(mem_filter.mp hp).2.two_le, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have habs := abs_weighted_spectrum_sum_le Z hWbd hMS hB2 (by positivity : 0 ≤ 2 / L05 n)
    (by positivity : 0 < 1 / L05 n) hSB (pBand_coprime n) hw hT_max hαβ
  have hle_abs := le_abs_self (∑ p ∈ pBand n, w p * ∫ u_1 in (α - Real.log (p : ℝ))..(β - Real.log (p : ℝ)), spectrum Z T u_1)
  have hlogT_le : Real.log T ≤ 2 * L05 n := by
    have hT_le : T ≤ (N05 n : ℝ) ^ 2 := by
      rw [hT_def]
      have h1 : 100 * Nu / (r₀ : ℝ) ≤ 200 * (N05 n : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr0_pos
        exact (div_le_self (by positivity) hr1).trans (by linarith only [hNu_hi])
      have hN200 : (200 : ℝ) ≤ (N05 n : ℝ) := by
        unfold N05; have : 2 ^ 8 ≤ 2 ^ (20 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hR : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (20 * n) := by exact_mod_cast this
        push_cast; linarith only [hR, show (200 : ℝ) ≤ (2 : ℝ) ^ 8 by norm_num]
      nlinarith only [h1, hN200, hNpos]
    have h := Real.log_le_log hT_pos hT_le
    rwa [Real.log_pow] at h
  have hlogT_ge1 : 1 ≤ Real.log T := by
    apply (Real.le_log_iff_exp_le hT_pos).mpr; linarith only [Real.exp_one_lt_three, hT_ge_100000]
  have hcard_log : ((pBand n).card : ℝ) * (1 + Real.log (P2 n : ℝ)) ≤ T * Real.log T := by
    have hsub : pBand n ⊆ Icc 1 (P2 n) := fun p hp => by
      have := mem_Ioc.mp (mem_filter.mp hp).1; exact mem_Icc.mpr ⟨by omega, this.2⟩
    have hc : ((pBand n).card : ℝ) ≤ (P2 n : ℝ) := by
      have := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega : (Icc 1 (P2 n)).card ≤ P2 n)
      exact_mod_cast this
    have hP2_le_T : (P2 n : ℝ) ≤ T / 4 := by linarith only [hT_ge_4P2]
    have hlogP2 : 1 + Real.log (P2 n : ℝ) ≤ 2 * Real.log T := by
      have h1 : Real.log (P2 n : ℝ) ≤ Real.log T :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < P2 n)) (by linarith only [hT_ge_4P2, hT_pos])
      linarith only [h1, hlogT_ge1]
    have hm := mul_le_mul (hc.trans hP2_le_T) hlogP2
      (by linarith only [hlogT_ge1, Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P2 n) : (1 : ℝ) ≤ (P2 n : ℝ))]) (by positivity)
    linarith only [hm, show T / 4 * (2 * Real.log T) = (1 / 2 : ℝ) * (T * Real.log T) by ring,
      show 0 ≤ T * Real.log T by positivity]
  have hinner_le : (1 / L05 n) * (C_W * T * Real.log T) +
      (1 / (1 / L05 n)) * (C_ms * (2 / L05 n) ^ 2 * ((∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) * T * Real.log T +
        ((pBand n).card : ℝ) * (1 + Real.log (P2 n : ℝ)))) ≤
      ((C_W + 8 * C_ms) / L05 n) * (T * Real.log T) := by
    have hSumT : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) * T * Real.log T +
        ((pBand n).card : ℝ) * (1 + Real.log (P2 n : ℝ)) ≤ 2 * (T * Real.log T) := by
      have h1 : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) * T * Real.log T ≤ 1 * (T * Real.log T) := by
        have := mul_le_mul_of_nonneg_right hSum_hi (show 0 ≤ T * Real.log T by positivity)
        linarith only [this]
      linarith only [h1, hcard_log]
    have h2 := mul_le_mul_of_nonneg_left hSumT (by positivity : 0 ≤ (1 / (1 / L05 n)) * (C_ms * (2 / L05 n) ^ 2))
    have heq1 : (1 / (1 / L05 n)) * (C_ms * (2 / L05 n) ^ 2) * (2 * (T * Real.log T)) =
        (8 * C_ms / L05 n) * (T * Real.log T) := by field_simp [hLpos.ne']; ring
    have heq2 : (1 / L05 n) * (C_W * T * Real.log T) = (C_W / L05 n) * (T * Real.log T) := by ring
    have heq3 : (C_W / L05 n) * (T * Real.log T) + (8 * C_ms / L05 n) * (T * Real.log T) =
        ((C_W + 8 * C_ms) / L05 n) * (T * Real.log T) := by ring
    linarith only [h2, heq1, heq2, heq3]
  have hlen_T : (β - α) * (T * Real.log T) ≤ 400 * L05 n := by
    have hlen : β - α ≤ (r₀ : ℝ) / Nur := by
      rw [hα_def, hβ_def]; linarith only [hlog_ratio_hi, show (0 : ℝ) < 1 / T by positivity]
    have hNu_2Nur : Nu ≤ 2 * Nur := by linarith only [hNu_hi, hNur_lo]
    have hlenT : (β - α) * T ≤ 200 := by
      have hm := mul_le_mul_of_nonneg_right hlen hT_pos.le
      have heq : (r₀ : ℝ) / Nur * T = 100 * (Nu / Nur) := by
        rw [hT_def]; field_simp [hNur_pos.ne', hr0_posR.ne']
      have hdiv : Nu / Nur ≤ 2 := (div_le_iff₀ hNur_pos).mpr hNu_2Nur
      linarith only [hm, heq, hdiv]
    have hm := mul_le_mul hlenT hlogT_le (by linarith only [hlogT_ge1]) (by norm_num)
    linarith only [hm]
  have hsqrt_Nur : Real.sqrt Nur ≤ 2 * (2 : ℝ) ^ (10 * n) := by
    have hsq : (Real.sqrt Nur) ^ 2 ≤ (2 * (2 : ℝ) ^ (10 * n)) ^ 2 := by
      rw [Real.sq_sqrt hNur_pos.le, mul_pow, ← pow_mul, show 10 * n * 2 = 20 * n by omega]
      have : Nur ≤ 2 * (2 : ℝ) ^ (20 * n) := by
        have := hNur_le.trans hNu_hi; unfold N05 at this; push_cast at this; exact this
      linarith only [this, show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * n) by positivity]
    nlinarith only [hsq, Real.sqrt_nonneg Nur, show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity]
  have htot : Real.sqrt Nur *
      (∑ p ∈ pBand n, w p * ∫ u_1 in (α - Real.log (p : ℝ))..(β - Real.log (p : ℝ)), spectrum Z T u_1) ≤
      800 * (C_W + 8 * C_ms) * (2 : ℝ) ^ (10 * n) := by
    have h1 := (hle_abs.trans habs).trans (mul_le_mul_of_nonneg_left hinner_le (sub_nonneg.mpr hαβ))
    have h2 : (β - α) * (((C_W + 8 * C_ms) / L05 n) * (T * Real.log T)) =
        ((C_W + 8 * C_ms) / L05 n) * ((β - α) * (T * Real.log T)) := by ring
    rw [h2] at h1
    have h3 := h1.trans (mul_le_mul_of_nonneg_left hlen_T (by positivity))
    have heq : (C_W + 8 * C_ms) / L05 n * (400 * L05 n) = 400 * (C_W + 8 * C_ms) := by
      field_simp [hLpos.ne']
    rw [heq] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg Nur)
    have h5 := mul_le_mul_of_nonneg_right hsqrt_Nur (by positivity : 0 ≤ 400 * (C_W + 8 * C_ms))
    linarith only [h4, h5]
  have hCg_bd : 800 * (C_W + 8 * C_ms) ≤ (1 / 100 : ℝ) * C_g := by
    linarith only [hCg_spec, hCW_pos, hCms_pos]
  have hfinal1 := mul_le_mul_of_nonneg_right hCg_bd (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
  have hfinal2 : (1 / 100 : ℝ) * C_g * (2 : ℝ) ^ (10 * n) ≤ (1 / 100 : ℝ) / L05 n * (r₀ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hr0_ge (by positivity : 0 ≤ (1 / 100 : ℝ) / L05 n)
    have heq : (1 / 100 : ℝ) / L05 n * (C_g * (2 : ℝ) ^ (10 * n) * L05 n) =
        (1 / 100 : ℝ) * C_g * (2 : ℝ) ^ (10 * n) := by field_simp [hLpos.ne']
    linarith only [h1, heq]
  linarith only [htot, hfinal1, hfinal2]

/-- For sufficiently large `n`, `semiSet n` has density at least `(1/2) / L05 n` on every
interval `Ioc (u - r) u ⊆ Icc 1 (N05 n)` of length `r ≥ r_base := 200 * ⌈C_g * 2^(10*n) * L05 n⌉₊`. -/
theorem semiSet_gap (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C_g : ℝ, 1 ≤ C_g ∧ ∃ n₀ : ℕ, 20 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n →
      let r_base := 200 * ⌈C_g * (2 : ℝ) ^ (10 * n) * L05 n⌉₊
      (40 : ℝ) * L05 n ≤ (r_base : ℝ) ∧
      ∀ u r : ℕ, r_base ≤ r → r ≤ u → u ≤ N05 n →
        (1 / 2 : ℝ) / L05 n * (r : ℝ) ≤ ((semiSet n ∩ Ioc (u - r) u).card : ℝ) := by
  obtain ⟨C_W, hCW_pos, hWbd⟩ := weight_bound Z hRH
  obtain ⟨C_ms, hCms_pos, hMS⟩ := coprime_dirichlet_mean_square Z hRH
  obtain ⟨n_M, hn_M, hMertens⟩ := pBand_mertens Z hRH
  -- Choose `C_g` large enough that spectral error `≤ (1/100) * r₀ / L`
  let C_g : ℝ := max 1000 (10 ^ 6 * (C_W + 8 * C_ms) + 1)
  have hCg1 : 1 ≤ C_g := le_trans (by norm_num) (le_max_left _ _)
  have hCg1000 : 1000 ≤ C_g := le_max_left _ _
  -- Choose `n₀ ≥ max n_M 100` large enough for all asymptotic inequalities
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (10 ^ 6 * C_g) (by norm_num : (1 : ℝ) < 2)
  let n₀ : ℕ := max (max n_M (max n₁ 100)) (⌈C_g⌉₊ + 100)
  refine ⟨C_g, hCg1, n₀, le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _)), fun n hn => ?_⟩
  have hnM : n_M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn100 : 100 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
  have hnCg : (C_g : ℝ) ≤ (n : ℝ) := by
    have h1 : ⌈C_g⌉₊ ≤ n := le_trans (by omega : ⌈C_g⌉₊ ≤ ⌈C_g⌉₊ + 100) (le_trans (le_max_right _ _) hn)
    exact (Nat.le_ceil C_g).trans (by exact_mod_cast h1)
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hLhi := (L05_bounds hn10).2
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hL100 : (1000 : ℝ) ≤ L05 n := by linarith only [hLlo, hnR]
  have hL1 : (1 : ℝ) ≤ L05 n := by linarith only [hL100]
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  obtain ⟨hSum_lo, hSum_hi, hμlo, _⟩ := hMertens n hnM
  obtain ⟨hP1_lo, hP1_hi, _, _, _⟩ := P1_bounds hn10
  obtain ⟨hP2_lo, hP2_half, hP2_hi, hP1_lt_P2, hP2_sq⟩ := P2_bounds hn20
  set r₀ := ⌈C_g * (2 : ℝ) ^ (10 * n) * L05 n⌉₊
  have hr0_ge : C_g * (2 : ℝ) ^ (10 * n) * L05 n ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr0_lt : (r₀ : ℝ) < C_g * (2 : ℝ) ^ (10 * n) * L05 n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr0_le2 : (r₀ : ℝ) ≤ 2 * C_g * (2 : ℝ) ^ (10 * n) * L05 n := by
    have h1 : (1 : ℝ) ≤ C_g * (2 : ℝ) ^ (10 * n) * L05 n :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCg1 (one_le_pow₀ (by norm_num))) hL1
    linarith only [hr0_lt, h1]
  have hr0_pos : 0 < r₀ := by
    have : (0 : ℝ) < (r₀ : ℝ) := lt_of_lt_of_le (by positivity) hr0_ge
    exact_mod_cast this
  have hr0_posR : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr0_pos
  have h40L : (40 : ℝ) * L05 n ≤ ((200 * r₀ : ℕ) : ℝ) := by
    push_cast
    have h1 : (1 : ℝ) ≤ C_g * (2 : ℝ) ^ (10 * n) :=
      one_le_mul_of_one_le_of_one_le hCg1 (one_le_pow₀ (by norm_num))
    nlinarith only [hr0_ge, h1, hLpos]
  refine ⟨h40L, ?_⟩
  -- Key smallness bounds: `r₀ ≤ N / 1000`, `4 * P2 ≤ 50 * N / r₀`
  have hCg2n : 10 ^ 6 * C_g ≤ (2 : ℝ) ^ n := by
    have : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hn1
    linarith only [hn₁, this]
  have hL_le_2n : L05 n ≤ (2 : ℝ) ^ n := by
    have h20n : (20 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : (20 : ℝ) * (n : ℝ) ≤ 20 * (2 : ℝ) ^ (n - 5) := by
        have hlin : ∀ m : ℕ, 10 ≤ m → (m : ℝ) ≤ (2 : ℝ) ^ (m - 5) := by
          intro m hm; induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have hpow : (2 : ℝ) ^ (k + 1 - 5) = 2 * (2 : ℝ) ^ (k - 5) := by
              rw [show k + 1 - 5 = (k - 5) + 1 by omega, pow_succ]; ring
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
            rw [hpow]; push_cast; linarith only [ih, hk1]
        have := hlin n (by omega); linarith only [this]
      have h2 : (20 : ℝ) * (2 : ℝ) ^ (n - 5) ≤ (2 : ℝ) ^ n := by
        have hpow : (2 : ℝ) ^ n = 32 * (2 : ℝ) ^ (n - 5) := by
          rw [show n = (n - 5) + 5 by omega, pow_add]; norm_num; ring
        rw [hpow]; linarith only [show (0 : ℝ) ≤ (2 : ℝ) ^ (n - 5) by positivity]
      linarith only [h1, h2]
    linarith only [hLhi, h20n]
  have hr0_small : 1000 * (r₀ : ℝ) ≤ (N05 n : ℝ) := by
    have hpow : (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (10 * n) ≤ (N05 n : ℝ) := by
      unfold N05; push_cast; rw [← pow_add]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * n + 10 * n ≤ 20 * n)
    have hprod : 2000 * C_g * L05 n ≤ (2 : ℝ) ^ (2 * n) := by
      have h1 : 2000 * C_g ≤ (2 : ℝ) ^ n := by linarith only [hCg2n, hCg1]
      have h2 := mul_le_mul h1 hL_le_2n hLpos.le (by positivity)
      rw [← pow_add, show n + n = 2 * n by omega] at h2; exact h2
    have h3 := mul_le_mul_of_nonneg_right hprod (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
    linarith only [hr0_le2, h3, hpow]
  -- Base-scale lemma at `r = r₀`: `(505/1000)/L * r₀ ≤ |(semiSet n ∩ Ioc (u - r₀) u)|`
  have hbase : ∀ u : ℕ, r₀ ≤ u → u ≤ N05 n →
      ((505 / 1000 : ℝ) / L05 n) * (r₀ : ℝ) ≤ ((semiSet n ∩ Ioc (u - r₀) u).card : ℝ) := by
    intro u hru huN
    rw [semiSet_inter_card_eq hn20 hru huN]
    set Nu := ((N05 n + u : ℕ) : ℝ)
    set Nur := ((N05 n + u - r₀ : ℕ) : ℝ)
    have hNu_lo : (N05 n : ℝ) ≤ Nu := by dsimp only [Nu]; exact_mod_cast (by omega : N05 n ≤ N05 n + u)
    have hNu_hi : Nu ≤ 2 * (N05 n : ℝ) := by
      dsimp only [Nu]
      calc ((N05 n + u : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + u ≤ 2 * N05 n)
        _ = 2 * (N05 n : ℝ) := by push_cast; rfl
    have hNur_lo : (N05 n : ℝ) ≤ Nur := by dsimp only [Nur]; exact_mod_cast (by omega : N05 n ≤ N05 n + u - r₀)
    have hNur_diff : Nu - Nur = (r₀ : ℝ) := by
      have : N05 n + u - r₀ + r₀ = N05 n + u := by omega
      have hR : Nur + (r₀ : ℝ) = Nu := by dsimp only [Nur, Nu]; exact_mod_cast this
      linarith only [hR]
    have hNur_le : Nur ≤ Nu := by linarith only [hNur_diff, hr0_posR]
    have hNu_pos : 0 < Nu := lt_of_lt_of_le hNpos hNu_lo
    have hNur_pos : 0 < Nur := lt_of_lt_of_le hNpos hNur_lo
    -- Common explicit-formula bandwidth `T = 100 * Nu / r₀`
    set T := 100 * Nu / (r₀ : ℝ)
    have hT_ge_100000 : (100000 : ℝ) ≤ T := by
      dsimp only [T]; rw [le_div_iff₀ hr0_posR]; linarith only [hr0_small, hNu_lo]
    have hT_pos : 0 < T := by linarith only [hT_ge_100000]
    have hT_ge_4P2 : 4 * (P2 n : ℝ) ≤ T := by
      have hT_lo : (50 / C_g) * ((2 : ℝ) ^ (10 * n) / L05 n) ≤ T := by
        dsimp only [T]
        have h1 : (50 / C_g) * ((2 : ℝ) ^ (10 * n) / L05 n) * (r₀ : ℝ) ≤ 100 * (N05 n : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_left hr0_le2 (by positivity : 0 ≤ (50 / C_g) * ((2 : ℝ) ^ (10 * n) / L05 n))
          have heq : (50 / C_g) * ((2 : ℝ) ^ (10 * n) / L05 n) * (2 * C_g * (2 : ℝ) ^ (10 * n) * L05 n) =
              100 * (N05 n : ℝ) := by
            unfold N05; push_cast
            have hpow : (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (10 * n) = (2 : ℝ) ^ (20 * n) := by
              rw [← pow_add]; congr 1; omega
            field_simp [(by linarith only [hCg1] : C_g ≠ 0), hLpos.ne']
            linarith only [hpow]
          linarith only [h2, heq]
        rw [le_div_iff₀ hr0_posR]; linarith only [h1, hNu_lo]
      have h4P2_le : 4 * (P2 n : ℝ) ≤ (50 / C_g) * ((2 : ℝ) ^ (10 * n) / L05 n) := by
        have hL2 : 4 * C_g ≤ 50 * (L05 n) ^ 2 := by
          have hL10 : 10 * (n : ℝ) ≤ L05 n := hLlo
          have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
          nlinarith only [hnCg, hL10, hnR]
        have hdiv : 4 / (L05 n) ^ 3 ≤ (50 / C_g) / L05 n := by
          rw [div_le_div_iff₀ (by positivity) hLpos]
          have h1 : 4 * L05 n ≤ 50 / C_g * (L05 n) ^ 3 ↔ 4 * C_g ≤ 50 * (L05 n) ^ 2 := by
            have hCg_pos : 0 < C_g := by linarith only [hCg1]
            constructor <;> intro h
            · have h' := mul_le_mul_of_nonneg_right h hCg_pos.le
              have heq1 : 50 / C_g * (L05 n) ^ 3 * C_g = 50 * (L05 n) ^ 2 * L05 n := by field_simp [hCg_pos.ne']
              rw [heq1] at h'; nlinarith only [h', hLpos]
            · have h' := mul_le_mul_of_nonneg_right h hLpos.le
              have h'' := div_le_div_of_nonneg_right h' hCg_pos.le
              have heq1 : 4 * C_g * L05 n / C_g = 4 * L05 n := by field_simp [hCg_pos.ne']
              have heq2 : 50 * (L05 n) ^ 2 * L05 n / C_g = 50 / C_g * (L05 n) ^ 3 := by ring
              linarith only [h'', heq1, heq2]
          exact h1.mpr hL2
        have hm := mul_le_mul_of_nonneg_right hdiv (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
        have hP := mul_le_mul_of_nonneg_left hP2_hi (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [hP, hm, show 4 / (L05 n) ^ 3 * (2 : ℝ) ^ (10 * n) = 4 * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) by ring,
          show (50 / C_g) / L05 n * (2 : ℝ) ^ (10 * n) = (50 / C_g) * ((2 : ℝ) ^ (10 * n) / L05 n) by ring]
      exact h4P2_le.trans hT_lo
    have hT_max : max 20 (4 * (P2 n : ℝ)) ≤ T := max_le (by linarith only [hT_ge_100000]) hT_ge_4P2
    have hW := (hWbd T (by linarith only [hT_ge_100000])).1
    -- Common `α, β` and weights `w p = 1 / (√p * log(2*N / p))`
    set α := Real.log Nur + 1 / T
    set β := Real.log Nu - 1 / T
    have hlog_ratio_lo : (r₀ : ℝ) / Nu ≤ Real.log Nu - Real.log Nur := by
      have h := Real.log_le_sub_one_of_pos (div_pos hNur_pos hNu_pos)
      rw [Real.log_div hNur_pos.ne' hNu_pos.ne'] at h
      have h1 : 1 - Nur / Nu = (r₀ : ℝ) / Nu := by rw [one_sub_div hNu_pos.ne', hNur_diff]
      linarith only [h, h1]
    have hlog_ratio_hi : Real.log Nu - Real.log Nur ≤ (r₀ : ℝ) / Nur := by
      have h := Real.log_le_sub_one_of_pos (div_pos hNu_pos hNur_pos)
      rw [Real.log_div hNu_pos.ne' hNur_pos.ne'] at h
      have h1 : Nu / Nur - 1 = (r₀ : ℝ) / Nur := by rw [div_sub_one hNur_pos.ne', hNur_diff]
      linarith only [h, h1]
    have hαβ : α ≤ β := by
      have h2T : 2 / T ≤ (r₀ : ℝ) / Nu := by
        dsimp only [T]
        have : 2 / (100 * Nu / (r₀ : ℝ)) = (1 / 50 : ℝ) * ((r₀ : ℝ) / Nu) := by field_simp [hNu_pos.ne', hr0_posR.ne']; ring
        rw [this]; linarith only [div_nonneg hr0_posR.le hNu_pos.le]
      have h2Teq : 2 / T = 1 / T + 1 / T := by ring
      dsimp only [α, β]; linarith only [h2T, h2Teq, hlog_ratio_lo]
    let w : ℕ → ℝ := fun p => (1 : ℝ) / (Real.sqrt (p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ)))
    -- Verify weight bounds `0 ≤ w p ≤ (2 / L05 n) / √p`
    have hw : ∀ p ∈ pBand n, 0 ≤ w p ∧ w p ≤ (2 / L05 n) / Real.sqrt (p : ℝ) := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
      have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hp2 : (p : ℝ) ^ 2 ≤ (N05 n : ℝ) := by
        have : p ^ 2 ≤ (P2 n) ^ 2 := Nat.pow_le_pow_left hp_le 2
        exact_mod_cast (this.trans hP2_sq.le)
      have hlog_ge : (1 / 2 : ℝ) * L05 n ≤ Real.log (2 * (N05 n : ℝ) / (p : ℝ)) := by
        have h1 : (N05 n : ℝ) / (p : ℝ) ≤ 2 * (N05 n : ℝ) / (p : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hNpos]) hp_pos.le
        have h2 : (1 / 2 : ℝ) * L05 n ≤ Real.log ((N05 n : ℝ) / (p : ℝ)) := by
          rw [Real.log_div hNpos.ne' hp_pos.ne']
          have h := Real.log_le_log (by positivity) hp2
          rw [Real.log_pow] at h; push_cast at h; unfold L05; linarith only [h]
        exact h2.trans (Real.log_le_log (by positivity) h1)
      have hlog_pos : 0 < Real.log (2 * (N05 n : ℝ) / (p : ℝ)) := by linarith only [hlog_ge, hLpos]
      refine ⟨by dsimp only [w]; positivity, ?_⟩
      dsimp only [w]
      have h1 : 1 / (Real.sqrt (p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ))) ≤
          1 / (Real.sqrt (p : ℝ) * ((1 / 2 : ℝ) * L05 n)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (Real.sqrt_nonneg _))
      exact h1.trans_eq (by field_simp [(Real.sqrt_pos.mpr hp_pos).ne', hLpos.ne'])
    -- Per-`p` explicit formula lower bound, multiplied by `√Nur * w p`
    have hper_p : ∀ p ∈ pBand n,
        (2 * (Real.sqrt Nu * Real.exp (-1 / T) - Real.sqrt Nur) * Real.sqrt Nur) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ)))) -
          Real.sqrt Nur * (w p * (2 * ((Real.log Nu - Real.log Nur) / ((1 / 2 : ℝ) * L05 n)))) -
          Real.sqrt Nur * (w p * ∫ u in (α - Real.log (p : ℝ))..(β - Real.log (p : ℝ)), spectrum Z T u) -
          (((Ioc ⌊Nur / (p : ℝ)⌋₊ ⌊Nu / (p : ℝ)⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ) ≤
        (((Ioc ⌊Nur / (p : ℝ)⌋₊ ⌊Nu / (p : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
      intro p hp
      have hp_pr : p.Prime := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hp_leR : (p : ℝ) ≤ (P2 n : ℝ) := by exact_mod_cast hp_le
      set ap := Nur / (p : ℝ)
      set bp := Nu / (p : ℝ)
      have hap_ge : (2 : ℝ) ^ (10 * n) ≤ ap := by
        have h1 : (N05 n : ℝ) / (P2 n : ℝ) ≤ ap :=
          div_le_div₀ hNur_pos.le hNur_lo hp_pos hp_leR
        have h2 : (2 : ℝ) ^ (10 * n) ≤ (N05 n : ℝ) / (P2 n : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by have := (P2_bounds hn20).1; omega : 0 < P2 n))]
          have hP2_leN : (P2 n : ℝ) ≤ (2 : ℝ) ^ (10 * n) := by
            have hL3 : (1 : ℝ) ≤ (L05 n) ^ 3 := one_le_pow₀ hL1
            exact hP2_hi.trans (div_le_self (by positivity) hL3)
          have hpow : (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (10 * n) = (N05 n : ℝ) := by
            unfold N05; push_cast; rw [← pow_add]; congr 1; omega
          exact (mul_le_mul_of_nonneg_left hP2_leN (by positivity)).trans_eq hpow
        exact h2.trans h1
      have hap1 : 1 ≤ ap := (one_le_pow₀ (by norm_num)).trans hap_ge
      have hapbp : ap ≤ bp := div_le_div_of_nonneg_right hNur_le hp_pos.le
      have hlogap_ge : (1 / 2 : ℝ) * L05 n ≤ Real.log ap := by
        have h1 := Real.log_le_log (by positivity) hap_ge
        rw [Real.log_pow] at h1
        have h10n : ((10 * n : ℕ) : ℝ) * Real.log 2 = (1 / 2 : ℝ) * L05 n := by
          rw [L05_eq]; push_cast; ring
        push_cast at h1 h10n; linarith only [h1, h10n]
      have hα_p : 2 / T ≤ Real.log ap + 1 / T := by
        have h2T : 2 / T ≤ 1 := by rw [div_le_one hT_pos]; linarith only [hT_ge_100000]
        linarith only [h2T, hL100, hlogap_ge, show (0 : ℝ) < 1 / T by positivity]
      have hlog_ap : Real.log ap = Real.log Nur - Real.log (p : ℝ) := Real.log_div hNur_pos.ne' hp_pos.ne'
      have hlog_bp : Real.log bp = Real.log Nu - Real.log (p : ℝ) := Real.log_div hNu_pos.ne' hp_pos.ne'
      have hαβ_p : Real.log ap + 1 / T ≤ Real.log bp - 1 / T := by
        rw [hlog_ap, hlog_bp]; dsimp only [α, β] at hαβ; linarith only [hαβ]
      have hexp := integrated_explicit_lower Z hRH hT_pos hW hap1 hapbp hα_p hαβ_p
      have hα_eq : Real.log ap + 1 / T = α - Real.log (p : ℝ) := by rw [hlog_ap]; dsimp only [α]; ring
      have hβ_eq : Real.log bp - 1 / T = β - Real.log (p : ℝ) := by rw [hlog_bp]; dsimp only [β]; ring
      rw [hα_eq, hβ_eq] at hexp
      have htriv_p : (Real.log bp - Real.log ap) / (Real.log ap + 1 / T) ≤
          (Real.log Nu - Real.log Nur) / ((1 / 2 : ℝ) * L05 n) := by
        rw [hlog_bp, hlog_ap, show Real.log Nu - Real.log (p : ℝ) - (Real.log Nur - Real.log (p : ℝ)) =
            Real.log Nu - Real.log Nur by ring]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.log_le_log hNur_pos hNur_le))
          (by positivity) (by linarith only [hlogap_ge, hlog_ap, show (0 : ℝ) < 1 / T by positivity])
      -- Multiply `hexp` by `√Nur * w p ≥ 0`
      have hfac_nn : 0 ≤ Real.sqrt Nur * w p := mul_nonneg (Real.sqrt_nonneg _) (hw p hp).1
      have hmul := mul_le_mul_of_nonneg_left hexp hfac_nn
      -- Simplify main term: `√Nur * w p * (2 * (√bp * exp(-1/T) - √ap))`
      have hmain_eq : Real.sqrt Nur * w p * (2 * (Real.sqrt bp * Real.exp (-1 / T) - Real.sqrt ap)) =
          (2 * (Real.sqrt Nu * Real.exp (-1 / T) - Real.sqrt Nur) * Real.sqrt Nur) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ)))) := by
        dsimp only [w, ap, bp]
        rw [Real.sqrt_div hNu_pos.le, Real.sqrt_div hNur_pos.le]
        have hsp_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
        have hlog_pos : 0 < Real.log (2 * (N05 n : ℝ) / (p : ℝ)) := by
          have h1 : (1 : ℝ) < 2 * (N05 n : ℝ) / (p : ℝ) := by
            rw [one_lt_div hp_pos]
            have : P2 n ≤ (P2 n) ^ 2 := Nat.le_self_pow (by decide) _
            have hPN : (P2 n : ℝ) ≤ (N05 n : ℝ) := by exact_mod_cast (this.trans hP2_sq.le)
            linarith only [hp_leR, hPN, hNpos]
          exact Real.log_pos h1
        field_simp [hsp_ne, hp_pos.ne', hlog_pos.ne']
        rw [show Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) from Real.sq_sqrt hp_pos.le]
      -- Bound RHS `√Nur * w p * ∑_{q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊} Λ q / √q` by `prime count + prime-power count`
      have hrhs_le : Real.sqrt Nur * w p * (∑ q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊, Λ q / Real.sqrt (q : ℝ)) ≤
          (((Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter Nat.Prime).card : ℝ) +
          (((Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ) := by
        have hterm_le : ∀ q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊,
            Real.sqrt Nur * w p * (Λ q / Real.sqrt (q : ℝ)) ≤
            if q.Prime then (1 : ℝ) else if IsPrimePow q then (1 : ℝ) else 0 := by
          intro q hq
          have hq_gt : ap < (q : ℝ) := (Nat.floor_lt (by linarith only [hap1])).mp (mem_Ioc.mp hq).1
          have hq_le : (q : ℝ) ≤ bp := (Nat.le_floor_iff (by linarith only [hap1, hapbp])).mp (mem_Ioc.mp hq).2
          have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (by linarith only [hap1]) hq_gt
          have hbp_le : bp ≤ 2 * (N05 n : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hNu_hi hp_pos.le
          have hsqrt_le : Real.sqrt Nur / (Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity), ← Real.sqrt_mul hp_pos.le]
            apply Real.sqrt_le_sqrt
            have : ap * (p : ℝ) = Nur := div_mul_cancel₀ Nur hp_pos.ne'
            nlinarith only [hq_gt, hp_pos, this]
          have hΛ_le : Λ q ≤ Real.log (2 * (N05 n : ℝ) / (p : ℝ)) := by
            have h1 : Λ q ≤ Real.log (q : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            exact h1.trans (Real.log_le_log hq_pos (hq_le.trans hbp_le))
          have hlog_pos : 0 < Real.log (2 * (N05 n : ℝ) / (p : ℝ)) := by
            apply Real.log_pos; rw [one_lt_div hp_pos]
            have : P2 n ≤ (P2 n) ^ 2 := Nat.le_self_pow (by decide) _
            have hPN : (P2 n : ℝ) ≤ (N05 n : ℝ) := by exact_mod_cast (this.trans hP2_sq.le)
            linarith only [hp_leR, hPN, hNpos]
          have hle1 : Real.sqrt Nur * w p * (Λ q / Real.sqrt (q : ℝ)) ≤ 1 := by
            have heq : Real.sqrt Nur * w p * (Λ q / Real.sqrt (q : ℝ)) =
                (Real.sqrt Nur / (Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ))) *
                  (Λ q / Real.log (2 * (N05 n : ℝ) / (p : ℝ))) := by
              dsimp only [w]; field_simp [(Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne', hlog_pos.ne']
            rw [heq]
            have hdiv1 : Λ q / Real.log (2 * (N05 n : ℝ) / (p : ℝ)) ≤ 1 := (div_le_one hlog_pos).mpr hΛ_le
            exact (mul_le_of_le_one_left (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le) hsqrt_le).trans hdiv1
          by_cases hqp : q.Prime
          · rw [ite_eq_left hqp]; exact hle1
          · rw [ite_eq_right hqp]
            by_cases hqpp : IsPrimePow q
            · rw [ite_eq_left hqpp]; exact hle1
            · rw [ite_eq_right hqpp]
              have hΛ0 : Λ q = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hqpp
              rw [hΛ0, zero_div, mul_zero]
        rw [mul_sum]
        calc
          _ ≤ ∑ q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊, (if q.Prime then (1 : ℝ) else if IsPrimePow q then (1 : ℝ) else 0) :=
              sum_le_sum hterm_le
          _ = ∑ q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊, ((if q.Prime then (1 : ℝ) else 0) +
                (if IsPrimePow q ∧ ¬ q.Prime then (1 : ℝ) else 0)) := by
              refine sum_congr rfl fun q _ => ?_
              by_cases hqp : q.Prime <;> by_cases hqpp : IsPrimePow q <;> simp [hqp, hqpp]
          _ = (((Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter Nat.Prime).card : ℝ) +
              (((Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ) := by
              rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
      have htriv_mul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htriv_p (by norm_num : (0 : ℝ) ≤ 2)) hfac_nn
      rw [mul_sub, mul_sub, hmain_eq] at hmul
      simp_rw [mul_assoc (Real.sqrt Nur) (w p)] at hmul htriv_mul hrhs_le
      rw [hα_eq] at htriv_mul
      linarith only [hmul, hrhs_le, htriv_mul]
    -- Sum `hper_p` over `p ∈ pBand n`
    have hsum_all := sum_le_sum hper_p
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum_all
    -- Bound each of the 4 terms:
    -- (A) Main term: `(978 / 1000) * r₀ * μQ_lo n ≥ (537 / 1000) / L * r₀`
    have hMain : (537 / 1000 : ℝ) / L05 n * (r₀ : ℝ) ≤
        (2 * (Real.sqrt Nu * Real.exp (-1 / T) - Real.sqrt Nur) * Real.sqrt Nur) * μQ_lo n := by
      have hexp_ge : 1 - 1 / T ≤ Real.exp (-1 / T) := by
        linarith only [Real.add_one_le_exp (-1 / T), show -1 / T = -(1 / T) by ring]
      have hsq_diff : (r₀ : ℝ) / (2 * Real.sqrt Nu) ≤ Real.sqrt Nu - Real.sqrt Nur := by
        have hprod : (Real.sqrt Nu - Real.sqrt Nur) * (Real.sqrt Nu + Real.sqrt Nur) = (r₀ : ℝ) := by
          nlinarith only [Real.sq_sqrt hNu_pos.le, Real.sq_sqrt hNur_pos.le, hNur_diff]
        have hsum_le : Real.sqrt Nu + Real.sqrt Nur ≤ 2 * Real.sqrt Nu := by
          linarith only [Real.sqrt_le_sqrt hNur_le]
        rw [div_le_iff₀ (by positivity)]
        have hnn : 0 ≤ Real.sqrt Nu - Real.sqrt Nur := sub_nonneg.mpr (Real.sqrt_le_sqrt hNur_le)
        nlinarith only [hprod, hsum_le, hnn]
      have hratio_sq : (999 / 1000 : ℝ) * Real.sqrt Nu ≤ Real.sqrt Nur := by
        have h1 : (999 / 1000 : ℝ) ^ 2 * Nu ≤ Nur := by linarith only [hNur_diff, hr0_small, hNu_lo]
        have hsq : ((999 / 1000 : ℝ) * Real.sqrt Nu) ^ 2 ≤ (Real.sqrt Nur) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hNu_pos.le, Real.sq_sqrt hNur_pos.le]; exact h1
        nlinarith only [hsq, Real.sqrt_nonneg Nu, Real.sqrt_nonneg Nur]
      have hmain_fac : (978 / 1000 : ℝ) * (r₀ : ℝ) ≤
          2 * (Real.sqrt Nu * Real.exp (-1 / T) - Real.sqrt Nur) * Real.sqrt Nur := by
        have h1 : (999 / 1000 : ℝ) * (r₀ : ℝ) ≤ 2 * (Real.sqrt Nu - Real.sqrt Nur) * Real.sqrt Nur := by
          have hm1 := mul_le_mul hsq_diff hratio_sq (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt hNur_le))
          have heq : (r₀ : ℝ) / (2 * Real.sqrt Nu) * ((999 / 1000 : ℝ) * Real.sqrt Nu) = (999 / 2000 : ℝ) * (r₀ : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hNu_pos).ne']; ring
          linarith only [hm1, heq]
        have h2 : 2 * Real.sqrt Nu * (1 / T) * Real.sqrt Nur ≤ (2 / 100 : ℝ) * (r₀ : ℝ) := by
          have hss : Real.sqrt Nu * Real.sqrt Nur ≤ Nu := by
            have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNur_le) (Real.sqrt_nonneg Nu)
            rwa [Real.mul_self_sqrt hNu_pos.le] at this
          have heq : 2 * Nu * (1 / T) = (2 / 100 : ℝ) * (r₀ : ℝ) := by
            dsimp only [T]; field_simp [hNu_pos.ne', hr0_posR.ne']
          have hm := mul_le_mul_of_nonneg_right hss (by positivity : 0 ≤ 2 * (1 / T))
          linarith only [hm, heq]
        have h3 : 2 * (Real.sqrt Nu * (1 - 1 / T) - Real.sqrt Nur) * Real.sqrt Nur ≤
            2 * (Real.sqrt Nu * Real.exp (-1 / T) - Real.sqrt Nur) * Real.sqrt Nur := by
          have := mul_le_mul_of_nonneg_left hexp_ge (Real.sqrt_nonneg Nu)
          nlinarith only [this, Real.sqrt_nonneg Nur]
        linarith only [h1, h2, h3, hr0_posR]
      have hμ_nn : 0 ≤ μQ_lo n := le_trans (by positivity) hμlo
      have hstep := mul_le_mul hmain_fac hμlo (by positivity) (le_trans (by positivity) hmain_fac)
      have heq1 : (978 / 1000 : ℝ) * (r₀ : ℝ) * ((55 / 100 : ℝ) / L05 n) =
          (978 * 55 / 100000 : ℝ) / L05 n * (r₀ : ℝ) := by ring
      have hnum : (537 / 1000 : ℝ) / L05 n * (r₀ : ℝ) ≤ (978 * 55 / 100000 : ℝ) / L05 n * (r₀ : ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hLpos.le) hr0_posR.le
      linarith only [hstep, heq1, hnum]
    -- (B) Trivial error `≤ (1 / 1000) / L * r₀`
    have hTriv : Real.sqrt Nur * (∑ p ∈ pBand n, w p * (2 * ((Real.log Nu - Real.log Nur) / ((1 / 2 : ℝ) * L05 n)))) ≤
        (1 / 1000 : ℝ) / L05 n * (r₀ : ℝ) := by
      have hw_sum : (∑ p ∈ pBand n, w p) ≤ (2 / L05 n) * Real.sqrt (P2 n : ℝ) := by
        have hpt : ∀ p ∈ pBand n, w p ≤ (2 / L05 n) * Real.sqrt (P2 n : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
          intro p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
          have hp_le : (p : ℝ) ≤ (P2 n : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
          have h1 := (hw p hp).2
          have h2 : (1 : ℝ) / Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div, div_eq_div_iff (Real.sqrt_pos.mpr hp_pos).ne' hp_pos.ne', one_mul, Real.mul_self_sqrt hp_pos.le]
          have h3 : Real.sqrt (p : ℝ) ≤ Real.sqrt (P2 n : ℝ) := Real.sqrt_le_sqrt hp_le
          have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ))
          have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 / L05 n)
          rw [← h2, ← mul_assoc] at h5
          linarith only [h1, h5, show (2 / L05 n) / Real.sqrt (p : ℝ) = (2 / L05 n) * (1 / Real.sqrt (p : ℝ)) by ring]
        calc
          (∑ p ∈ pBand n, w p) ≤ ∑ p ∈ pBand n, (2 / L05 n) * Real.sqrt (P2 n : ℝ) * ((1 : ℝ) / (p : ℝ)) := sum_le_sum hpt
          _ = (2 / L05 n) * Real.sqrt (P2 n : ℝ) * ∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ) := (mul_sum ..).symm
          _ ≤ (2 / L05 n) * Real.sqrt (P2 n : ℝ) * 1 := mul_le_mul_of_nonneg_left hSum_hi (by positivity)
          _ = (2 / L05 n) * Real.sqrt (P2 n : ℝ) := mul_one _
      have hsqrt_P2 : Real.sqrt (P2 n : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
        have hsq : (Real.sqrt (P2 n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (5 * n)) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, show 5 * n * 2 = 10 * n by omega]
          exact hP2_hi.trans (div_le_self (by positivity) (one_le_pow₀ hL1))
        nlinarith only [hsq, Real.sqrt_nonneg (P2 n : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ (5 * n) by positivity]
      have hsqrt_Nur : Real.sqrt Nur ≤ 2 * (2 : ℝ) ^ (10 * n) := by
        have hsq : (Real.sqrt Nur) ^ 2 ≤ (2 * (2 : ℝ) ^ (10 * n)) ^ 2 := by
          rw [Real.sq_sqrt hNur_pos.le, mul_pow, ← pow_mul, show 10 * n * 2 = 20 * n by omega]
          have : Nur ≤ 2 * (2 : ℝ) ^ (20 * n) := by
            have := hNur_le.trans hNu_hi; unfold N05 at this; push_cast at this; exact this
          linarith only [this, show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * n) by positivity]
        nlinarith only [hsq, Real.sqrt_nonneg Nur, show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity]
      rw [← sum_mul]
      have htriv_fac : 2 * ((Real.log Nu - Real.log Nur) / ((1 / 2 : ℝ) * L05 n)) ≤ 4 * (r₀ : ℝ) / (L05 n * (N05 n : ℝ)) := by
        have h1 : Real.log Nu - Real.log Nur ≤ (r₀ : ℝ) / (N05 n : ℝ) :=
          hlog_ratio_hi.trans (div_le_div_of_nonneg_left hr0_posR.le hNpos hNur_lo)
        have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ (1 / 2 : ℝ) * L05 n by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
        exact h3.trans_eq (by field_simp [hLpos.ne', hNpos.ne']; ring)
      have hprod1 : Real.sqrt Nur * ((∑ p ∈ pBand n, w p) * (2 * ((Real.log Nu - Real.log Nur) / ((1 / 2 : ℝ) * L05 n)))) ≤
          (2 * (2 : ℝ) ^ (10 * n)) * (((2 / L05 n) * (2 : ℝ) ^ (5 * n)) * (4 * (r₀ : ℝ) / (L05 n * (N05 n : ℝ)))) := by
        refine mul_le_mul hsqrt_Nur (mul_le_mul (hw_sum.trans (mul_le_mul_of_nonneg_left hsqrt_P2 (by positivity))) htriv_fac
          (div_nonneg (sub_nonneg.mpr (Real.log_le_log hNur_pos hNur_le)) (by positivity) |> fun h => mul_nonneg (by norm_num) h)
          (by positivity)) (mul_nonneg (sum_nonneg fun p hp => (hw p hp).1)
            (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (Real.log_le_log hNur_pos hNur_le)) (by positivity)))) (by positivity)
      have hsimp : (2 * (2 : ℝ) ^ (10 * n)) * (((2 / L05 n) * (2 : ℝ) ^ (5 * n)) * (4 * (r₀ : ℝ) / (L05 n * (N05 n : ℝ)))) =
          (16 / ((2 : ℝ) ^ (5 * n) * L05 n)) * ((1 / L05 n) * (r₀ : ℝ)) := by
        have hN_eq : (N05 n : ℝ) = (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (5 * n) := by
          unfold N05; push_cast; rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hN_eq]; field_simp [hLpos.ne', show (2 : ℝ) ^ (10 * n) ≠ 0 by positivity, show (2 : ℝ) ^ (5 * n) ≠ 0 by positivity]; ring
      rw [hsimp] at hprod1
      have hsmall : 16 / ((2 : ℝ) ^ (5 * n) * L05 n) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h25 : (16000 : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
          have : 2 ^ 14 ≤ 2 ^ (5 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hR : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ (5 * n) := by exact_mod_cast this
          linarith only [hR, show (16000 : ℝ) ≤ (2 : ℝ) ^ 14 by norm_num]
        nlinarith only [h25, hL1]
      have hfin := hprod1.trans (mul_le_mul_of_nonneg_right hsmall (by positivity))
      linarith only [hfin, show (1 / 1000 : ℝ) * (1 / L05 n * (r₀ : ℝ)) = (1 / 1000 : ℝ) / L05 n * (r₀ : ℝ) by ring]
    -- (C) Prime-power error `≤ (1 / 1000) / L * r₀`
    have hPP : (∑ p ∈ pBand n, (((Ioc ⌊Nur / (p : ℝ)⌋₊ ⌊Nu / (p : ℝ)⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ)) ≤
        (1 / 1000 : ℝ) / L05 n * (r₀ : ℝ) :=
      semiSet_gap_pp hn100 hCg1 hCg1000 hCg2n hr0_ge hr0_le2 hru huN
    -- (D) Spectral error `≤ (1 / 100) / L * r₀`
    have hSpec : Real.sqrt Nur *
        (∑ p ∈ pBand n, w p * ∫ u in (α - Real.log (p : ℝ))..(β - Real.log (p : ℝ)), spectrum Z T u) ≤
        (1 / 100 : ℝ) / L05 n * (r₀ : ℝ) :=
      semiSet_gap_spec Z hCW_pos hCms_pos (le_max_right _ _) hWbd hMS hn100 hr0_pos hSum_hi hr0_ge hru huN
        rfl hT_ge_100000 hT_ge_4P2 rfl rfl hlog_ratio_hi hαβ hw
    -- Combine `(A) - (B) - (D) - (C)`!
    have hcomb : (505 / 1000 : ℝ) / L05 n * (r₀ : ℝ) ≤
        (537 / 1000 : ℝ) / L05 n * (r₀ : ℝ) - (1 / 1000 : ℝ) / L05 n * (r₀ : ℝ) -
        (1 / 100 : ℝ) / L05 n * (r₀ : ℝ) - (1 / 1000 : ℝ) / L05 n * (r₀ : ℝ) := by
      have hnn : 0 ≤ (r₀ : ℝ) / L05 n := div_nonneg hr0_posR.le hLpos.le
      have heq : ∀ c : ℝ, c / L05 n * (r₀ : ℝ) = c * ((r₀ : ℝ) / L05 n) := fun c => by ring
      simp_rw [heq]; linarith only [hnn]
    unfold μQ_lo at hMain
    linarith only [hsum_all, hMain, hTriv, hPP, hSpec, hcomb]
  -- Apply `gap_from_base_scale` with `k₀ = 200`
  intro u r hr hru huN
  have hg := gap_from_base_scale (k₀ := 200) hr0_pos (by decide) (by positivity) hbase u r hr hru huN
  refine le_trans ?_ hg
  have hconst : (1 / 2 : ℝ) ≤ ((200 : ℝ) / ((200 : ℝ) + 1)) * (505 / 1000 : ℝ) := by norm_num
  have h1 := mul_le_mul_of_nonneg_right hconst (div_nonneg (Nat.cast_nonneg r) hLpos.le)
  have heq1 : (1 / 2 : ℝ) / L05 n * (r : ℝ) = (1 / 2 : ℝ) * ((r : ℝ) / L05 n) := by ring
  have heq2 : ((200 : ℝ) / ((200 : ℝ) + 1)) * ((505 / 1000 : ℝ) / L05 n) * (r : ℝ) =
      (((200 : ℝ) / ((200 : ℝ) + 1)) * (505 / 1000 : ℝ)) * ((r : ℝ) / L05 n) := by ring
  linarith only [h1, heq1, heq2]


end X05Semi
