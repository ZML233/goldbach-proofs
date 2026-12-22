import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A043Affine
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A050Affine

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- AffineElliott.Windows
/-! # Growing thresholds in the uniform twisted-mean test -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {α c A : ℝ}

theorem loglog_power (n : ℕ) (hα : 0 < α) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop, B*(log (log X))^n ≤ (log X)^α := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) hα).def (inv_pos.mpr hB)
  filter_upwards [tendsto_log_atTop.eventually h,tendsto_log_atTop.eventually_gt_atTop 0]
    with X he h
  change ‖log (log X) ^ (n : ℝ)‖ ≤ B⁻¹*‖(log X)^α‖ at he
  rw [rpow_natCast,norm_of_nonneg (rpow_nonneg h.le _),← div_eq_inv_mul] at he
  exact (mul_comm _ _).le.trans ((le_div_iff₀ hB).mp ((Real.le_norm_self _).trans he))

/-- Normalizing a real endpoint by its integer floor costs at most one
additional unit on the logarithmic scale. -/
theorem log_floor_lower {u : ℝ} (hu : 1 ≤ u) :
    0 < ⌊u⌋₊ ∧ log u - 1 ≤ log ⌊u⌋₊ := by
  have e : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr hu
  have g : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast e
  have h := log_le_log (zero_lt_one.trans_le hu) (show u ≤ 2*⌊u⌋₊ by linarith [Nat.lt_floor_add_one u])
  rw [log_mul (by norm_num) (by positivity)] at h
  exact ⟨e,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem wide_endpoints (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, 0 < u → |log u-log X| ≤ A*(log (log X))^2 →
      0 < ⌊u⌋₊ ∧ log X/2 ≤ log ⌊u⌋₊ ∧ log ⌊u⌋₊ ≤ 2*log X := by
  filter_upwards [loglog_power 2 (show (0:ℝ)<1 by norm_num) (4*A) (by linarith),
    tendsto_log_atTop.eventually_ge_atTop 4] with X h hx
  rw [rpow_one] at h
  intro u hu hux
  rw [abs_le] at hux
  have hg := (log_nonneg_iff hu).mp (by linarith)
  have he := log_floor_lower hg
  exact ⟨he.1,by linarith [he.2],(log_le_log (Nat.cast_pos.mpr he.1)
    (Nat.floor_le hu.le)).trans (by linarith)⟩

theorem endpoint_growth :
    ∀ᶠ X : ℝ in atTop, (2*log X)^8 ≤ X := by
  have h := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ) < 1)).def
    (show (0:ℝ) < (2^8)⁻¹ by positivity)
  filter_upwards [h,eventually_gt_atTop 1] with X hh hx
  change ‖log X ^ (8:ℝ)‖ ≤ (2^8:ℝ)⁻¹ * ‖X ^ (1:ℝ)‖ at hh
  rw [rpow_one,norm_of_nonneg (zero_le_one.trans hx.le),← div_eq_inv_mul,
    show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,rpow_natCast] at hh
  rw [mul_pow,mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ)<2^8)).mp ((Real.le_norm_self _).trans hh)

/-- A failure of the test yields a fit to the conjugate of its own character.
No primitivity is needed, and the height correction is explicit. -/
theorem twist_witness (hA : 1 ≤ A) (hc : 0 < c) (hα : 8*c ≤ α) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s u : ℝ),
    0 < u → |log u-log X| ≤ A*(log (log X))^2 →
    264*u/(log X)^c < ‖∑ n ∈ Ioc 0 ⌊u⌋₊, marked y f B n * twist χ s n‖ →
    ∃ t : ℝ, |t| ≤ (2*log X)^8 ∧
      distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤ 7*c*log (log X) := by
  filter_upwards [wide_endpoints hA,(log_power_grows hc).eventually single_inverse,
    (log_power_grows hc).eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1]
    with X he hi hU hL
  intro y hy hyX f B hf hB q χ s u hu hus hl
  obtain ⟨hN,hℓ,hr⟩ := he u hu hus
  have hxp := zero_lt_one.trans_le hL
  have hy₁ : 1 ≤ y := (one_le_exp_iff.mpr (rpow_nonneg hxp.le _)).trans hy
  have hh : ((log X)^c)^8 ≤ log y := by
    have hw := log_le_log (exp_pos _) hy
    rw [log_exp] at hw
    rw [← rpow_mul_natCast hxp.le]
    exact (rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)).trans hw
  have hg : log y / (log X)^c ≤ log ⌊u⌋₊ :=
    (div_le_div₀ hxp.le (log_le_log (zero_lt_one.trans_le hy₁) hyX) (by norm_num : (0:ℝ)<2) hU).trans hℓ
  have ht : 264/(log X)^c * ⌊u⌋₊ < ‖∑ n ∈ Ioc 0 ⌊u⌋₊, marked y f B n * twist χ s n‖ := by
    rw [div_mul_eq_mul_div]
    exact lt_of_le_of_lt (by gcongr; exact Nat.floor_le hu.le) hl
  obtain ⟨t,ht',hd⟩ := hi y _ hy₁ hh hN hg f B hf hB q χ s ht
  rw [log_rpow hxp] at hd
  exact ⟨t,ht'.trans (pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hN)) hr 8),by linarith⟩

theorem missing_estimate (hA : 1 ≤ A) (hc : 0 < c) (hα : 8*c ≤ α) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    ¬HasFit f X y (A+A) (9*c) →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ (log X)^A → ∀ χ : DirichletCharacter ℂ q,
    ∀ s : ℝ, |s| ≤ X^A → ∀ u : ℝ, 0 < u → |log u-log X| ≤ A*(log (log X))^2 →
    ‖∑ n ∈ Ioc 0 ⌊u⌋₊, marked y f B n * twist χ s n‖ ≤ 264*u/(log X)^c := by
  filter_upwards [twist_witness hA hc hα,low_cost (show 0 < A+A by linarith) hc,
    endpoint_growth,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1]
    with X hw hh he hx hl
  intro y hy hyX f B hf hB hm q hq hq' χ s hs u hu hus
  by_contra! h
  obtain ⟨t,ht,hd⟩ := hw y hy hyX f B hf hB q χ s u hu hus h
  have ht' : |t| ≤ X^A := (ht.trans he).trans (self_le_rpow_of_one_le (by linarith) hA)
  exact hm (primitive_fit hf (χ.ringHomComp (starRingEnd ℂ))
    (hq'.trans (rpow_le_rpow_of_exponent_le hl (by linarith : A ≤ A+A)))
    (difference_box hx hA ht' hs) (by linarith))

end
end ShiftAffine
end

-- AffineElliott.CofactorWindow
/-! # A common rough-divisor window for nearby real endpoints -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {x x' y t K U : ℝ} {B : ℕ → ℂ} {d : ℕ}

def observe (y : ℝ) (B : ℕ → ℂ) (n : ℕ) := B (rough y n)

theorem observe_mean (B : ℕ → ℂ) (t y : ℝ) (hx : 0 < x) :
    tmean t x (observe y B) =
      ∑ d ∈ largeParts y ⌊x⌋₊, outerTerm B (smoothTest y) t x d := by
  have e : tmean t x (observe y B) = tmean t x (marked y (fun _ => 1) B) :=
    tmean_congr t x fun n hn => by simp [observe,marked,positivePart,hn.ne']
  exact e.trans (marked_tmean _ hx _ _ _)

theorem observe_bound (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (t y : ℝ) (hx : 0 < x) (hd : 0 < d) :
    ‖outerTerm B (smoothTest y) t x d‖ ≤
      ((smallParts y (⌊x⌋₊/d)).card:ℝ)/x := by
  rw [outer_norm _ _ _ _ hd]
  have hd' := show (0:ℝ) < d by positivity
  refine (mul_le_mul (div_le_div_of_nonneg_right (hB d hd) hd'.le)
    (smooth_size _ _ _ (show 0 < x/d by positivity)) (norm_nonneg _)
    (by positivity : (0:ℝ) ≤ 1/d)).trans_eq ?_
  rw [Nat.floor_div_natCast]
  field_simp

def commonWindow (x' y K U : ℝ) : Finset ℕ :=
  (largeParts y ⌊x'⌋₊).filter fun d : ℕ =>
    3*K ≤ log x' - log d ∧ log x' - log d ≤ 2*U*log y

theorem window_sub (hx : 0 < x) (hK : 1 ≤ K) (he : |log x - log x'| ≤ K) :
    commonWindow x' y K U ⊆ largeParts y ⌊x⌋₊ := by
  intro d hd
  obtain ⟨e,l,_⟩ := mem_filter.mp hd
  obtain ⟨⟨h,_⟩,r⟩ := mem_large.mp e
  exact mem_large.mpr ⟨⟨h,(log_floor_iff h hx).mpr (by linarith [(abs_le.mp he).1])⟩,r⟩

theorem window_weight (hy : 1 ≤ y) (hly : 1 ≤ log y) (hU : 2 ≤ U)
    (hx' : 1 ≤ x') (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (K : ℝ) :
    ∑ d ∈ commonWindow x' y K U, ‖B d‖/d ≤ 200*U := by
  have hx := Nat.floor_pos.mpr hx'
  have h₀ := zero_lt_one.trans_le hly
  have h₁ : 0 < U := by linarith
  have h : ∑ d ∈ commonWindow x' y K U, 1/(d:ℝ) ≤ 1 + 64*(1+2*U*log y)/log y := by
    refine rough_window hy hly hx (by positivity) fun d hd => ?_
    obtain ⟨e,_,k⟩ := mem_filter.mp hd
    exact ⟨e,by linarith [log_le_log (Nat.cast_pos.mpr hx) (Nat.floor_le (zero_le_one.trans hx'))]⟩
  refine le_trans (sum_le_sum ?_) (h.trans ?_)
  · intro d hd
    exact div_le_div_of_nonneg_right (hB d (mem_large.mp (mem_filter.mp hd).1).1.1) (by positivity)
  field_simp
  nlinarith

theorem window_missed (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 1 ≤ x) (hx' : 1 ≤ x') (he : |log x-log x'| ≤ K)
    (h : d ∈ largeParts y ⌊x⌋₊ \ commonWindow x' y K U) :
    log x - log d < 4*K ∨ U*log y ≤ log ⌊x⌋₊ - log d := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  obtain ⟨⟨hd,_⟩,l⟩ := mem_large.mp h
  rw [abs_le] at he
  by_contra! e
  have hm := (log_floor_lower hx).2
  have hg : K + 1 ≤ U * log y := by nlinarith only [hk,hly,hU]
  exact h' (mem_filter.mpr ⟨mem_large.mpr ⟨⟨hd,
    (log_floor_iff hd (zero_lt_one.trans_le hx')).mpr (by linarith)⟩,l⟩,by
    exact ⟨by linarith,by linarith⟩⟩)

theorem window_restrict (hy : 1 ≤ y) (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 0 < x) (hx' : 0 < x') (hxx : 4*K ≤ log x)
    (he : |log x-log x'| ≤ K) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (t : ℝ) :
    ‖tmean t x (observe y B) -
      ∑ d ∈ commonWindow x' y K U, outerTerm B (smoothTest y) t x d‖ ≤
        320*K/log y + 6/U := by
  let T := largeParts y ⌊x⌋₊ \ commonWindow x' y K U
  let f (d : ℕ) := outerTerm B (smoothTest y) t x d
  have h₁ := (log_nonneg_iff hx).mp (by linarith)
  have h₂ := (log_nonneg_iff hx').mp (by linarith [(abs_le.mp he).2])
  have hu : 0 < U := by linarith
  rw [observe_mean _ _ _ hx]
  apply (sum_restrict (f:=f) (window_sub hx hK he)).trans
  rw [← sum_filter_add_sum_filter_not T (fun d : ℕ => log x - log d < 4*K)]
  apply add_le_add
  · let S := T.filter fun d : ℕ => log x - log d < 4*K
    have hb : ∑ d ∈ S, 1/(d:ℝ) ≤ 64*(1+4*K)/log y := by
      refine sum_rough_late hy hly h₁ (by linarith) fun d hd => ?_
      obtain ⟨e,r⟩ := mem_filter.mp hd
      refine ⟨(mem_sdiff.mp e).1,?_,r.le⟩
      rintro rfl
      rw [Nat.cast_one,log_one,sub_zero] at r
      exact r.not_ge hxx
    refine le_trans (sum_le_sum ?_) (hb.trans (div_le_div_of_nonneg_right (by linarith)
      (by linarith)))
    intro d hd
    have hp := (mem_large.mp (mem_sdiff.mp (mem_filter.mp hd).1).1).1.1
    refine (outer_bound (g:=B) (h:=smoothTest y) t hx hp (fun n _ => ?_)).trans
      (div_le_div_of_nonneg_right (hB d hp) (by positivity))
    unfold smoothTest
    split <;> simp
  · let S := T.filter fun d : ℕ => ¬ log x - log d < 4*K
    have hb : ∑ d ∈ S, ((smallParts y (⌊x⌋₊/d)).card:ℝ) ≤ 6/U*⌊x⌋₊ := by
      refine long_tail (Nat.floor_pos.mpr h₁) hy hly hu fun d hd => ?_
      obtain ⟨e,r⟩ := mem_filter.mp hd
      exact ⟨(mem_sdiff.mp e).1,
        (window_missed hly hK hk hU h₁ h₂ he e).resolve_left r⟩
    have hh := hb.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by positivity))
    rw [← div_le_iff₀ hx,sum_div] at hh
    exact le_trans (sum_le_sum fun d hd => observe_bound hB t y hx
      (mem_large.mp (mem_sdiff.mp (mem_filter.mp hd).1).1).1.1) hh

end
end ShiftAffine
end

-- AffineElliott.CofactorDrift
/-! # A joint scale and frequency estimate for any rough-cofactor test -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {x x' y t K U : ℝ} {B : ℕ → ℂ}

/-- Only the logarithm at the inner smooth endpoint matters. The second
choice uses the upper end of the common rough-divisor window. -/
def CofactorRoom (t x y K U : ℝ) :=
  (3+|t| * log x)*log y ≤ exp K ∨ (3+|t| * (K+2*U*log y))*log y ≤ exp K

theorem CofactorRoom.shrink {v : ℝ} (ht : CofactorRoom t x y K U) (hy : 1 ≤ y)
    (hv : 0 < v) (he : v ≤ x) : CofactorRoom t v y K U := by
  apply Or.imp_left _ ht
  intro h
  have hn := log_nonneg hy
  apply le_trans _ h
  gcongr

/-- Both scale changes and twists can be treated before introducing
the arithmetic convolution. This avoids a separate short-height Halász input. -/
theorem cofactor_drift_room (hy : 1 ≤ y) (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 0 < x) (hx' : 0 < x') (hxx : 4*K ≤ log x) (hxx' : 4*K ≤ log x')
    (he : |log x-log x'| ≤ K) (ht : CofactorRoom t x y K U)
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      81000*U*K/log y + 12/U := by
  have ha := window_restrict hy hly hK hk hU hx hx' hxx he hB t
  have hb := window_restrict hy hly hK hk hU hx' hx' hxx' (by simp; linarith) hB 0
  let T := commonWindow x' y K U
  have h₁ : ∀ d ∈ T, 0 < d ∧ ‖tmean t (x/d) (smoothTest y) -
      waveAverage t (x/d) * tmean 0 (x'/d) (smoothTest y)‖ ≤ 400*K/log y := by
    intro d hd
    obtain ⟨hd,h,h'⟩ := mem_filter.mp hd
    have hd' := (mem_large.mp hd).1.1
    have h₀ : (0:ℝ) < d := by positivity
    refine ⟨hd',smooth_drift hy hly hK (by positivity) (by positivity) ?_ ?_ ?_⟩
    · rw [log_div hx'.ne' h₀.ne']; linarith
    · rwa [log_div hx'.ne' h₀.ne',log_div hx.ne' h₀.ne',sub_sub_sub_cancel_right]
    · have hy' : 0 ≤ log y := by linarith
      rcases ht with ht | ht
      · refine le_trans ?_ ht
        gcongr
        exact div_le_self hx.le (by exact_mod_cast hd')
      refine le_trans ?_ ht
      have hs : log (x/d) ≤ K+2*U*log y := by
        rw [log_div hx.ne' h₀.ne']
        linarith [(abs_le.mp he).2]
      gcongr
  have hh := compare_main (g:=B) hx h₁
  have h₂ := window_weight hy hly hU ((log_nonneg_iff hx').mp (by linarith)) hB K
  have h₃ := zero_lt_one.trans_le hly
  have h₄ : 0 ≤ K := by linarith
  have hw := hh.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  refine (compare_three (wave_average_bound _ hx) ha hw hb).trans ?_
  have hc : 640*K/log y ≤ 1000*U*K/log y := div_le_div_of_nonneg_right (by nlinarith) h₃.le
  convert add_le_add_left hc (80000*U*K/log y + 12/U) using 1 <;> ring

theorem cofactor_drift (hy : 1 ≤ y) (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 0 < x) (hx' : 0 < x') (hxx : 4*K ≤ log x) (hxx' : 4*K ≤ log x')
    (he : |log x-log x'| ≤ K) (ht : (3+|t| * log x)*log y ≤ exp K)
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      81000*U*K/log y + 12/U :=
  cofactor_drift_room hy hly hK hk hU hx hx' hxx hxx' he (Or.inl ht) hB

/-- Power-sized parameter form. The small-prime cutoff will have logarithm
at least V^120. V^60 is available for shifts of log x and V^25 for truncation. -/
theorem cofactor_rate_room {V : ℝ} (hv : 2 ≤ V) (hy : 1 ≤ y) (hly : V^120 ≤ log y)
    (hx : 0 < x) (hx' : 0 < x') (hxx : 4*V^60 ≤ log x) (hxx' : 4*V^60 ≤ log x')
    (he : |log x-log x'| ≤ V^60) (ht : CofactorRoom t x y (V^60) (V^25))
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      82000/V^25 := by
  have hv₁ : 1 ≤ V := by linarith
  have hk := one_le_pow₀ hv₁ (n:=60)
  have hk' := (pow_le_pow_right₀ hv₁ (show 60 ≤ 120 by decide)).trans hly
  have hU : 2 ≤ V^25 := hv.trans (le_self_pow₀ hv₁ (by decide))
  have ha := cofactor_drift_room hy (hk.trans hk') hk hk' hU hx hx' hxx hxx' he ht hB
  have hv₀ := zero_lt_one.trans_le hv₁
  have hu : 0 < log y := by linarith
  have hc : 81000*V^25*V^60/log y ≤ 81000/V^25 := by
    rw [div_le_div_iff₀ hu (by positivity)]
    calc
      _ = 81000*V^110 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hv₁ (by decide : 110 ≤ 120)).trans hly) (by norm_num)
  refine ha.trans ((add_le_add_left hc _).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem cofactor_rate {V : ℝ} (hv : 2 ≤ V) (hy : 1 ≤ y) (hly : V^120 ≤ log y)
    (hx : 0 < x) (hx' : 0 < x') (hxx : 4*V^60 ≤ log x) (hxx' : 4*V^60 ≤ log x')
    (he : |log x-log x'| ≤ V^60) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      82000/V^25 :=
  cofactor_rate_room hv hy hly hx hx' hxx hxx' he (Or.inl ht) hB

end
end ShiftAffine
end

-- AffineElliott.MiddleDrift
/-! # Transferring cofactor stability through the middle primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {x X y V t : ℝ} {B f g : ℕ → ℂ}

/-- Cut at a common location so both inner means have the required length. -/
def coreDivisors (X V : ℝ) : Finset ℕ := Ioc 0 ⌊exp (log X-6*V^60)⌋₊

theorem mem_core {d : ℕ} :
    d ∈ coreDivisors X V ↔ 0 < d ∧ log d ≤ log X - 6*V^60 := by
  rw [coreDivisors,mem_Ioc]
  exact and_congr_right fun hd => by rw [log_floor_iff hd (exp_pos _),log_exp]

theorem core_sub (hx : 0 < x) (he : |log x - log X| ≤ V^60) :
    coreDivisors X V ⊆ Ioc 0 ⌊x⌋₊ := by
  intro d hd
  obtain ⟨a,b⟩ := mem_core.mp hd
  have h₁ : 0 ≤ V^60 := by positivity
  exact mem_Ioc.mpr ⟨a,(log_floor_iff a hx).mpr (by linarith [(abs_le.mp he).1])⟩

theorem log_margin (hv : 2 ≤ V) (hX : V^120 ≤ log X) :
    12*V^60 ≤ log X := by
  have he : 12 ≤ V^60 := le_trans (by norm_num : (12:ℝ) ≤ 2^60)
    (pow_le_pow_left₀ (by norm_num) hv 60)
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ V^60)).trans
    ((by ring : V^60*V^60 = V^120).le.trans hX)

set_option maxRecDepth 4096 in
theorem core_restrict (t : ℝ) (hv : 2 ≤ V) (hX : V^120 ≤ log X)
    (hx : 0 < x) (he : |log x-log X| ≤ V^60) (hf : Phase f) (hm : MassBound f V)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) :
    ‖(∑ d ∈ Ioc 0 ⌊x⌋₊, outerTerm (diffCoeff f) g t x d) -
      ∑ d ∈ coreDivisors X V, outerTerm (diffCoeff f) g t x d‖ ≤ 512/V^24 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  have h₁ := log_margin hv hX
  have h₂ := one_le_pow₀ hv₁ (n:=60)
  have h₃ : 0 < log X := by linarith
  have h₄ : 1 ≤ x := (log_nonneg_iff hx).mp (by linarith [(abs_le.mp he).1])
  have hN := Nat.floor_pos.mpr h₄
  have hl := log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx.le)
  apply (sum_restrict (core_sub hx he)).trans
  refine (sum_le_sum (fun d hd => outer_bound t hx
    (mem_Ioc.mp (mem_sdiff.mp hd).1).1 hg)).trans ?_
  refine (diff_band hf hm hv₀.le h₃ (show 0 ≤ 7*V^60 by positivity) hN ?_).trans ?_
  · intro d hd
    obtain ⟨a,b⟩ := mem_sdiff.mp hd
    have hk := lt_of_not_ge fun k => b (mem_core.mpr ⟨(mem_Ioc.mp a).1,k⟩)
    exact ⟨a,by linarith,by linarith [(abs_le.mp he).2]⟩
  rw [le_div_iff₀ (by positivity : 0 < V^24)]
  calc
    _ ≤ 2 * (32*V/log X) * (8*V^60) * V^24 := by gcongr; linarith
    _ = 512 * V^85 / log X := by ring
    _ ≤ _ := (div_le_iff₀ h₃).mpr (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hv₁ (by decide : 85 ≤ 120)).trans hX) (by norm_num))

set_option maxRecDepth 4096 in
theorem middle_drift_room (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : CofactorRoom t x y (V^60) (V^25))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x g - waveAverage t x * tmean 0 X g‖ ≤ 84000/V^24 := by
  have hv₀ : 0 < V := by linarith
  have h₀' : 0 ≤ V^60 := by positivity
  have hog (n : ℕ) (hn : 0 < n) : ‖observe y B n‖ ≤ 1 := hB _ (parts_pos y hn).2
  have ha := core_restrict t hv hL hx he hf hm hog
  have hb := core_restrict 0 hv hL hX (by simp; positivity) hf hm hog
  have h₁ : ∀ d ∈ coreDivisors X V, 0 < d ∧
      ‖tmean t (x/d) (observe y B) - waveAverage t (x/d) * tmean 0 (X/d) (observe y B)‖ ≤
        82000/V^25 := by
    intro d hd
    obtain ⟨hd,hl⟩ := mem_core.mp hd
    have h₀ : (0:ℝ) < d := by positivity
    refine ⟨hd,cofactor_rate_room hv hy hly (by positivity) (by positivity) ?_ ?_ ?_ ?_ hB⟩
    · rw [log_div hx.ne' h₀.ne']; linarith [(abs_le.mp he).1]
    · rw [log_div hX.ne' h₀.ne']; linarith
    · rwa [log_div hx.ne' h₀.ne',log_div hX.ne' h₀.ne',sub_sub_sub_cancel_right]
    · exact ht.shrink hy (by positivity) (div_le_self hx.le (by exact_mod_cast hd))
  have hh := compare_main (g:=diffCoeff f) hx h₁
  have h₂ : (∑ d ∈ coreDivisors X V, ‖diffCoeff f d‖/d) ≤ V := hm _
  have hw := hh.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [tmean_convolution t hx hc,tmean_convolution 0 hX hc]
  refine (compare_three (wave_average_bound _ hx) ha hw hb).trans ?_
  rw [show V*(82000/V^25) = 82000/V^24 by field_simp,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem middle_drift (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x g - waveAverage t x * tmean 0 X g‖ ≤ 84000/V^24 :=
  middle_drift_room hv hX hL hy hly hx he (Or.inl ht) hf hm hB hc

end
end ShiftAffine
end

-- AffineElliott.Center
/-! # Centering at the original untwisted mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {x X y V t : ℝ} {B f g : ℕ → ℂ}

def center (X : ℝ) (g : ℕ → ℂ) (n : ℕ) := g n - tmean 0 X g * 1

theorem mean_center (X x t : ℝ) (g : ℕ → ℂ) :
    tmean t x (center X g) = tmean t x g - tmean 0 X g * tmean t x (fun _ => 1) :=
  tmean_sub t x _ g (fun _ => 1)

theorem center_bound (t : ℝ) (hx : 0 < x) (hX : 0 < X)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) : ‖tmean t x (center X g)‖ ≤ 2 := by
  rw [mean_center]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (tmean_bound _ hx hg) ((mul_le_of_le_one_left (norm_nonneg _)
    (tmean_bound _ hX hg)).trans (tmean_bound _ hx (fun _ _ => norm_one.le)))).trans_eq (by norm_num)

theorem wave_approx (hv : 2 ≤ V) (hx : 0 < x) (hL : 2*V^60 ≤ log x)
    (hly : V^120 ≤ log y) (ht : (3+|t| * log x)*log y ≤ exp (V^60)) :
    ‖tmean t x (fun _ => 1) - waveAverage t x‖ ≤ 1/V^24 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  have h₁ := one_le_pow₀ hv₁ (n:=60)
  have h₂ := (one_le_pow₀ hv₁ (n:=120)).trans hly
  have hx' : 0 ≤ log x := by linarith
  have h₃ : 3+|t| * log x ≤ exp (V^60) :=
    (le_mul_of_one_le_right (by positivity) h₂).trans ht
  have h₄ : V^24 ≤ exp (V^60) := (pow_le_pow_right₀ hv₁ (by decide : 24 ≤ 60)).trans
    (by linarith [add_one_le_exp (V^60)])
  apply (tmean_one _ ((log_nonneg_iff hx).mp hx')).trans
  rw [div_le_div_iff₀ hx (by positivity),one_mul]
  refine (mul_le_mul h₃ h₄ (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← le_log_iff_exp_le hx]
  linarith

theorem wave_approx_room (hv : 2 ≤ V) (hx : 0 < x) (hL : 4*V^60 ≤ log x)
    (hly : V^120 ≤ log y) (ht : CofactorRoom t x y (V^60) (V^25)) :
    ‖tmean t x (fun _ => 1) - waveAverage t x‖ ≤ 1/V^24 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  have h₁ := one_le_pow₀ hv₁ (n:=60)
  have h₂ := (one_le_pow₀ hv₁ (n:=120)).trans hly
  have hx' : 1 ≤ log x := by linarith
  rcases ht with ht | ht
  · exact wave_approx hv hx (by linarith) hly ht
  have he : 1 ≤ V^60 + 2*V^25*log y := h₁.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith)))
  have h₃ : 3+|t| ≤ exp (V^60) :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 3+|t|) h₂).trans (le_trans
      (mul_le_mul_of_nonneg_right (add_le_add_right
        (le_mul_of_one_le_right (abs_nonneg t) he) _) (by linarith)) ht)
  have h₄ : V^24 ≤ exp (V^60) := (pow_le_pow_right₀ hv₁ (by decide : 24 ≤ 60)).trans
    (by linarith [add_one_le_exp (V^60)])
  have h₅ : log x ≤ exp (log x/2) := by
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ log x/4+1) (add_one_le_exp _) 2
    rw [sq (exp _),← exp_add,show log x/4+log x/4 = log x/2 by ring] at hh
    nlinarith [sq_nonneg (log x/4-1)]
  apply (tmean_one _ ((log_nonneg_iff hx).mp (by linarith))).trans
  rw [div_le_div_iff₀ hx (by positivity),one_mul]
  have h : 3+|t| *  log x ≤ exp (V^60)*exp (log x/2) :=
    (show 3+|t| * log x ≤ (3+|t|)*log x by linarith).trans
    (mul_le_mul h₃ h₅ (by linarith) (exp_pos _).le)
  refine (mul_le_mul h h₄ (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,← le_log_iff_exp_le hx]
  linarith

theorem center_drift_room (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : CofactorRoom t x y (V^60) (V^25))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x (center X g)‖ ≤ 85000/V^24 := by
  have hv₀ : 0 < V := by linarith
  have ha := middle_drift_room hv hX hL hy hly hx he ht hf hm hB hc
  have hb := wave_approx_room hv hx (by linarith [log_margin hv hL,(abs_le.mp he).1,pow_nonneg hv₀.le 60]) hly ht
  rw [mean_center,mul_comm (tmean 0 X g)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (waveAverage t x * tmean 0 X g) _).trans ?_
  rw [← sub_mul,norm_mul,norm_sub_rev (waveAverage t x)]
  have he' := (mul_le_of_le_one_right (norm_nonneg _) (tmean_bound 0 hX hg)).trans hb
  refine (add_le_add ha he').trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem center_drift (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x (center X g)‖ ≤ 85000/V^24 :=
  center_drift_room hv hX hL hy hly hx he (Or.inl ht) hf hm hB hg hc

end
end ShiftAffine
end

-- AffineElliott.LowDrift
/-! # Reinserting the small primes in the centered mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {x X y z V t : ℝ} {B f g h w : ℕ → ℂ}

theorem low_transfer (hv : 2 ≤ V) (hx : 0 < x) (hX : 0 < X) (hz : 1 ≤ z) (hz' : log z ≤ V^40)
    (hf : Phase f) (hm : MassBound f V) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff f) (center X g) w)
    (he : ∀ d : ℕ, 0 < d → log d ≤ V^60/2 →
      ‖tmean t (x/d) (center X g)‖ ≤ 85000/V^24) :
    ‖tmean t x w‖ ≤ 86000/V^19 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  let S := Ioc 0 ⌊x⌋₊
  let T := S.filter (fun d : ℕ => log d ≤ V^60/2)
  let F := outerTerm (diffCoeff f) (center X g) t x
  have a : ∑ d ∈ T, ‖F d‖ ≤ 85000/V^19 := by
    have h₁ : ∑ d ∈ T, ‖diffCoeff f d‖/d ≤ V :=
      (sum_le_sum_of_subset_of_nonneg (show T ⊆ S from filter_subset _ _)
        (fun d _ _ => by positivity)).trans (hm _)
    calc
      _ ≤ (∑ d ∈ T, ‖diffCoeff f d‖/d) * (85000/V^24) := by
        rw [sum_mul]
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd,hl⟩ := mem_filter.mp hd
        have hp := (mem_Ioc.mp hd).1
        unfold F
        rw [outer_norm _ _ _ _ hp]
        exact mul_le_mul_of_nonneg_left (he d hp hl) (by positivity)
      _ ≤ V * (85000 / V^24) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = 85000/V^23 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hv₁ (by decide))
  have b : ∑ d ∈ S \ T, ‖F d‖ ≤ 32/V^19 := by
    have h₁ : ∀ d ∈ S \ T, d ∈ Ioc 0 ⌊x⌋₊ ∧ V^60/2 ≤ log d := by
      intro d hd
      obtain ⟨hd,ht⟩ := mem_sdiff.mp hd
      exact ⟨hd,le_of_not_gt fun h => ht (mem_filter.mpr ⟨hd,h.le⟩)⟩
    have h₂ := diff_tail hf hm hz hs (by positivity) h₁
    calc
      _ ≤ (∑ d ∈ S \ T, ‖diffCoeff f d‖/d) * 2 := by
        rw [sum_mul]
        refine sum_le_sum fun d hd => ?_
        have hp := (mem_Ioc.mp (h₁ d hd).1).1
        unfold F
        rw [outer_norm _ _ _ _ hp]
        exact mul_le_mul_of_nonneg_left (center_bound t (by positivity) hX hg) (by positivity)
      _ ≤ V * (8 * V^40) / (V^60/2) * 2 := by
        apply le_trans (mul_le_mul_of_nonneg_right h₂ (by norm_num))
        gcongr
      _ = _ := by field_simp; ring
  rw [tmean_convolution t hx hc]
  apply (norm_sum_le _ _).trans
  change (∑ d ∈ S, ‖F d‖) ≤ _
  rw [sum_sdiff_eq_sub (show T ⊆ S from filter_subset _ _)] at b
  apply ((sub_le_iff_le_add.mp b).trans (add_le_add_right a _)).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- A uniform estimate for every eligible frequency. The mean used in the
subtraction depends on X and the input, never on x or the twist. -/
theorem residual_drift_room (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X) (hz : 1 ≤ z)
    (hz' : log z ≤ V^40) (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60/2) (ht : CofactorRoom t x y (V^60) (V^25))
    (hf : Phase f) (hm : MassBound f V) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hh : Phase h) (hhm : MassBound h V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff h) (observe y B) g)
    (hw : Convolves (diffCoeff f) (center X g) w) :
    ‖tmean t x w‖ ≤ 86000/V^19 := by
  apply low_transfer hv hx hX hz hz' hf hm hs hg hw
  intro d hd hl
  have hp : (0:ℝ) < d := by positivity
  refine center_drift_room hv hX hL hy hly (by positivity) ?_ ?_ hh hhm hB hg hc
  · rw [log_div hx.ne' hp.ne',abs_le]
    rw [abs_le] at he
    have hd' : 0 ≤ log d := log_nonneg (by exact_mod_cast hd)
    constructor <;> linarith
  · exact ht.shrink hy (by positivity) (div_le_self hx.le (by exact_mod_cast hd))

theorem residual_drift (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X) (hz : 1 ≤ z)
    (hz' : log z ≤ V^40) (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60/2) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hm : MassBound f V) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hh : Phase h) (hhm : MassBound h V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff h) (observe y B) g)
    (hw : Convolves (diffCoeff f) (center X g) w) :
    ‖tmean t x w‖ ≤ 86000/V^19 :=
  residual_drift_room hv hX hL hz hz' hy hly hx he (Or.inl ht) hf hm hs hh hhm hB hg hc hw

end
end ShiftAffine
end

-- AffineElliott.UnitMask
/-! # Restricting a twisted mean to units modulo a small integer -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {b : ℕ} {x X y V t z : ℝ} {f w : ℕ → ℂ}

def unitsOnly (b : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ := if n.Coprime b then w n else 0

def maskCoeff (b : ℕ) (f : ℕ → ℂ) (d : ℕ) : ℂ := if d ∣ b then muC d * f d else 0

theorem mask_convolution (b : ℕ) (hw : ∀ d, d ∣ b → 0 < d →
    ∀ m, 0 < m → w (d*m) = f d * w m) :
    Convolves (maskCoeff b f) w (unitsOnly b w) := by
  intro n hn
  have e : n.divisors.filter (fun d => d ∣ b) = (n.gcd b).divisors := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hn.ne',(Nat.gcd_pos_of_pos_left b hn).ne']
  simp only [unitsOnly,Nat.Coprime]
  conv => lhs; rw [← one_mul (w n),← zero_mul (w n),← ite_mul,← mu_sum,← e,sum_mul,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.pos_of_mem_divisors hd
  have hr := (Nat.mem_divisors.mp hd).1
  have h' := Nat.div_pos (Nat.le_of_dvd hn hr) h
  by_cases he : d ∣ b
  · have hs := hw d he h _ h'
    rw [Nat.mul_div_cancel' hr] at hs
    simp only [maskCoeff,he,ite_true,mul_assoc,← hs]
  simp [maskCoeff,he]

theorem mask_bound {ε : ℝ} (hb : 0 < b) (hx : 0 < x) (hε : 0 ≤ ε)
    (hf : ∀ d, 0 < d → ‖f d‖ ≤ 1)
    (hw : ∀ d, d ∣ b → 0 < d → ∀ m, 0 < m → w (d*m) = f d * w m)
    (ht : ∀ d : ℕ, 0 < d → d ≤ b → ‖tmean t (x/d) w‖ ≤ ε) :
    ‖tmean t x (unitsOnly b w)‖ ≤ (1+log b)*ε := by
  rw [tmean_convolution t hx (mask_convolution b hw)]
  apply (norm_sum_le _ _).trans
  change ∑ d ∈ Ioc 0 ⌊x⌋₊, ‖outerTerm (maskCoeff b f) w t x d‖ ≤ _
  let S := (Ioc 0 ⌊x⌋₊).filter fun d => d ≤ b
  calc
    _ ≤ ∑ d ∈ S, 1/(d:ℝ)*ε := by
      unfold S
      rw [sum_filter]
      refine sum_le_sum fun d hd => ?_
      have h := (mem_Ioc.mp hd).1
      rw [outer_norm _ _ _ _ h]
      by_cases he : d ∣ b
      · have e := Nat.le_of_dvd hb he
        rw [ite_eq_left e,maskCoeff,ite_eq_left he,norm_mul]
        exact mul_le_mul (div_le_div_of_nonneg_right
          ((mul_le_of_le_one_right (norm_nonneg _) (hf d h)).trans (mu_norm _))
          (by positivity)) (ht d h e) (norm_nonneg _) (by positivity)
      simp only [maskCoeff,ite_eq_right he,norm_zero,zero_div,zero_mul]
      split <;> positivity
    _ ≤ (∑ d ∈ Ioc 0 b, 1/(d:ℝ)) * ε := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => by positivity)) hε
      intro d hd
      obtain ⟨a,e⟩ := mem_filter.mp hd
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp a).1,e⟩
    _ ≤ _ := by rw [harmonic_prefix]; exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log _) hε

set_option maxRecDepth 4096 in
theorem mask_drift (hb : 0 < b) (hv : 2 ≤ V) (hb' : 1+log b ≤ V)
    (hx : 0 < x) (he : |log x-log X| ≤ V^60/4) (hy : 1 ≤ y)
    (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hw : ∀ d, d ∣ b → 0 < d → ∀ m, 0 < m → w (d*m) = f d * w m)
    (h : ∀ u, 0 < u → |log u-log X| ≤ V^60/2 → (3+|t| * log u)*log y ≤ exp (V^60) →
      ‖tmean t u w‖ ≤ 86000/V^19) :
    ‖tmean t x (unitsOnly b w)‖ ≤ 86000/V^18 := by
  have hv₀ : 0 < V := by linarith
  refine (mask_bound hb hx (show 0 ≤ 86000/V^19 by positivity) hf.1.2.1 hw ?_).trans ?_
  · intro d hd hd'
    have hp : (0:ℝ) < d := by positivity
    refine h _ (by positivity) ?_ ?_
    · have h₁ := log_le_log hp (Nat.cast_le.mpr hd')
      have h₂ : 0 ≤ log d := log_nonneg (by exact_mod_cast hd)
      have h₃ : 4*V ≤ V^60 := by
        have hv₁ : 1 ≤ V := by linarith
        refine le_trans ?_ (pow_le_pow_right₀ hv₁ (show 3 ≤ 60 by decide))
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (by nlinarith) hv₀.le
      rw [log_div hx.ne' hp.ne',abs_le]
      rw [abs_le] at he
      constructor <;> linarith
    · have hy' := log_nonneg hy
      apply le_trans _ ht
      gcongr
      exact div_le_self hx.le (by exact_mod_cast hd)
  exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans_eq (by field_simp)

end
end ShiftAffine
end

-- AffineElliott.FitMass
/-! # A divisor budget from the original pretentious distance -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {q p : ℕ} {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {X y t κ : ℝ}

def ratio (f g : ℕ → ℂ) (n : ℕ) : ℂ := f n * conj (g n)

theorem ratio_phase (hf : Phase f) (hg : Phase g) : Phase (ratio f g) := hf.mul hg.bar

theorem ratio_mul (f : ℕ → ℂ) (hg : Phase g) {n : ℕ} (hn : 0 < n) :
    g n * ratio f g n = f n := by
  rw [ratio,mul_left_comm,hg.cancel hn,mul_one]

theorem unit_diff {w : ℂ} (h : ‖w‖ = 1) : ‖w-1‖^2 = 2*(1-w.re) := by
  have e := Complex.sq_norm w
  rw [h,Complex.normSq_apply] at e
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  linarith

/-- Even where the twist is zero the discrepancy is exactly one, which
pays for the worst possible squared distance to a unit. -/
theorem ratio_charge [NeZero q] (hf : Phase f) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (hp : 0 < p) :
    ‖ratio f (fullTwist χ t) p - 1‖^2 ≤ 4*(1 - (f p * conj (twist χ t p)).re) := by
  have h := (ratio_phase hf (fullTwist_phase χ t)).2 _ hp
  by_cases e : p.Coprime q
  · have he := unit_diff h
    unfold ratio at he
    rw [fullTwist_unit _ _ hp e] at he
    unfold ratio
    rw [fullTwist_unit _ _ hp e]
    linarith [sq_nonneg ‖f p * conj (twist χ t p) - 1‖]
  have hz := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime p q).mp e)
  have hu := norm_sub_le (ratio f (fullTwist χ t) p) 1
  rw [h,norm_one] at hu
  simp only [twist,hz,zero_mul,map_zero,mul_zero,Complex.zero_re,sub_zero,mul_one]
  nlinarith [norm_nonneg (ratio f (fullTwist χ t) p - 1)]

theorem fit_exponent [NeZero q] (hf : Phase f) (hκ : 0 < κ)
    (hs : ∀ p : ℕ, p.Prime → g p = 1 ∨ g p = ratio f (fullTwist χ t) p)
    (hM : ∑ p ∈ primes y, 1/(p:ℝ) ≤ 2*log (log X))
    (hd : distSq f (twist χ t) y ≤ κ^2 * log (log X)) :
    ∑ p ∈ primes y, 2*‖g p - 1‖/p ≤ 6*κ*log (log X) := by
  apply le_of_mul_le_mul_left _ hκ
  calc
    _ ≤ κ^2 * (∑ p ∈ primes y, 1/(p:ℝ)) + 4*distSq f (twist χ t) y := by
      rw [distSq,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      have pr := (mem_filter.mp hp).2
      have hu := ratio_charge hf χ t pr.pos
      have hl : ‖g p-1‖^2 ≤ ‖ratio f (fullTwist χ t) p - 1‖^2 := by
        rcases hs p pr with he|he
        · rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
          positivity
        rw [he]
      rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [hu,hl,sq_nonneg (κ-‖g p-1‖)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg κ),hd]

theorem mertens_twice :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, y ≤ X → ∑ p ∈ primes y, 1/(p:ℝ) ≤ 2*log (log X) := by
  obtain ⟨C,h⟩ := prefix_mertens
  filter_upwards [eventually_ge_atTop 2,loglog_grows.eventually_ge_atTop C] with X hx hl
  intro y hy
  refine (sum_le_sum_of_subset_of_nonneg (primes_mono hy) (fun _ _ _ => by positivity)).trans ?_
  linarith [(abs_le.mp (h X hx)).2]

theorem fit_mass [NeZero q] (hf : Phase f) (hg : Phase g) (hκ : 0 < κ)
    (hs : ∀ p : ℕ, p.Prime → g p = 1 ∨ g p = ratio f (fullTwist χ t) p)
    (hz : ∀ p : ℕ, p.Prime → y < p → g p = 1)
    (hM : ∑ p ∈ primes y, 1/(p:ℝ) ≤ 2*log (log X))
    (hd : distSq f (twist χ t) y ≤ κ^2 * log (log X))
    {V : ℝ} (hv : exp (6*κ*log (log X)) ≤ V) : MassBound g V := by
  intro N
  exact (diff_mass hg hz N).trans ((exp_le_exp.mpr (fit_exponent hf hκ hs hM hd)).trans hv)

end
end ShiftAffine
end

-- AffineElliott.TruncatedPhase
/-! # Exact threshold factorizations of a phase -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {n p d : ℕ} {f g : ℕ → ℂ} {y z : ℝ}

def lowPart (z : ℝ) (f : ℕ → ℂ) (n : ℕ) := f (smooth z n)

def middlePart (z y : ℝ) (f : ℕ → ℂ) (n : ℕ) := f (smooth y (rough z n))

theorem smooth_one (y : ℝ) : smooth y 1 = 1 := by simp [smooth]

theorem rough_one (y : ℝ) : rough y 1 = 1 := by simp [rough]

theorem smooth_prime (y : ℝ) (hp : p.Prime) : smooth y p = if (p:ℝ) ≤ y then p else 1 := by
  by_cases h : (p:ℝ) ≤ y
  · rw [ite_eq_left h,smooth_of_le hp.pos h]
  simp [smooth,hp.primeFactors,h]

theorem rough_prime (y : ℝ) (hp : p.Prime) : rough y p = if y < (p:ℝ) then p else 1 := by
  by_cases h : y < (p:ℝ)
  · rw [ite_eq_left h,rough_of_large hp.pos (by rw [smooth_prime _ hp,ite_eq_right (not_le.mpr h)])]
  rw [ite_eq_right h,rough_of_small hp.pos (smooth_of_le hp.pos (le_of_not_gt h))]

theorem low_phase (z : ℝ) (hf : Phase f) : Phase (lowPart z f) := by
  have he (n : ℕ) (hn : 0 < n) : ‖lowPart z f n‖ = 1 := hf.2 _ (parts_pos z hn).1
  refine ⟨⟨by rw [lowPart,smooth_one,hf.1.1],fun n hn => (he n hn).le,?_⟩,he⟩
  intro n m hn hm
  simp only [lowPart,smooth_mul z hn hm,hf.1.2.2 _ _ (parts_pos z hn).1 (parts_pos z hm).1]

theorem middle_phase (z y : ℝ) (hf : Phase f) : Phase (middlePart z y f) := by
  have hg := low_phase y hf
  have he (n : ℕ) (hn : 0 < n) : ‖middlePart z y f n‖ = 1 := hg.2 _ (parts_pos z hn).2
  refine ⟨⟨by rw [middlePart,rough_one,smooth_one,hf.1.1],fun n hn => (he n hn).le,?_⟩,he⟩
  intro n m hn hm
  change lowPart y f (rough z (n*m)) = lowPart y f (rough z n) * lowPart y f (rough z m)
  rw [rough_mul z hn hm,hg.1.2.2 _ _ (parts_pos z hn).2 (parts_pos z hm).2]

theorem low_prime (hf : Phase f) (z : ℝ) (hp : p.Prime) :
    lowPart z f p = if (p:ℝ) ≤ z then f p else 1 := by
  rw [lowPart,smooth_prime _ hp]
  split <;> simp [hf.1.1]

theorem middle_prime (hf : Phase f) (z y : ℝ) (hp : p.Prime) :
    middlePart z y f p = if z < p ∧ (p:ℝ) ≤ y then f p else 1 := by
  rw [middlePart,rough_prime _ hp]
  split
  · rw [smooth_prime _ hp]
    split_ifs <;> first | rfl | exact hf.1.1 | tauto
  · rw [smooth_one,hf.1.1]
    split <;> tauto

theorem low_split (hf : Phase f) (hzy : z ≤ y) (hn : 0 < n) :
    f (smooth y n) = lowPart z f n * middlePart z y f n := by
  have h := (low_phase y hf).1.2.2 _ _ (parts_pos z hn).1 (parts_pos z hn).2
  rw [parts_mul _ hn] at h
  simp only [lowPart,smooth_smooth y z hn,min_eq_right hzy] at h
  exact h

/-- Insensitivity to all smooth factors, with no restriction on the cofactor. -/
def FlatOn (y : ℝ) (g : ℕ → ℂ) : Prop :=
  ∀ d, 0 < d → smooth y d = d → ∀ n, 0 < n → g (d*n) = g n

theorem observe_flat (hzy : z ≤ y) (g : ℕ → ℂ) : FlatOn z (observe y g) := by
  intro d hd he n hn
  have h : smooth y d = d := by
    have e := smooth_smooth y z hd
    rw [min_eq_right hzy,he] at e
    exact e
  simp [observe,rough_mul _ hd hn,rough_of_small hd h]

theorem middle_flat (f : ℕ → ℂ) (z y : ℝ) : FlatOn z (middlePart z y f) := by
  intro d hd he n hn
  simp [middlePart,rough_mul z hd hn,rough_of_small hd he]

theorem smooth_of_support (hd : 0 < d) (hs : ∀ p ∈ d.primeFactors, (p:ℝ) ≤ y) :
    smooth y d = d := by
  unfold smooth
  rw [filter_eq_self.mpr hs]
  exact (Nat.prod_primeFactors_pow_factorization hd.ne').symm

theorem flat_convolution (hf : Phase f) (hs : ∀ p : ℕ, p.Prime → y < p → f p = 1)
    (hg : FlatOn y g) : Convolves (diffCoeff f) g (fun n => f n * g n) := by
  intro n hn
  change f n * g n = _
  rw [← diff_sum f hn,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  by_cases he : diffCoeff f d = 0
  · rw [he,zero_mul,zero_mul]
  have h := Nat.pos_of_mem_divisors hd
  have hr := (Nat.mem_divisors.mp hd).1
  have hd' : smooth y d = d := smooth_of_support h fun p hp =>
    le_of_not_gt fun hl => diff_support hf h he hp (hs p (Nat.mem_primeFactors.mp hp).1 hl)
  have k := hg d h hd' (n/d) (Nat.div_pos (Nat.le_of_dvd hn hr) h)
  rw [Nat.mul_div_cancel' hr] at k
  rw [k]

end
end ShiftAffine
end

-- AffineElliott.CutoffInverse
/-! # An inverse estimate with the twisting height controlled by the smooth cutoff alone -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {y U δ : ℝ} {v : ℕ} {f w : ℕ → ℂ}

theorem smooth_height (hv : 0 < v) (hy : 1 ≤ y) (hl : 1 ≤ log y) (hu : 0 < U)
    (hf : CompleteDisk f) (hw : CompleteDisk w)
    (h : (v:ℝ)/U^2 < ‖∑ n ∈ smallParts y v, f n*w n‖) :
    log v < 6*U^2 * log y := by
  by_contra! he
  have h₁ := long_tail (T:={1}) hv hy hl (by positivity : 0 < 6*U^2) (by
    intro d hd
    obtain rfl := mem_singleton.mp hd
    exact ⟨mem_large.mpr ⟨⟨one_pos,hv⟩,smooth_one y⟩,by simpa⟩)
  rw [sum_singleton,Nat.div_one] at h₁
  apply h.not_ge
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · rw [nsmul_eq_mul,mul_one]
    exact h₁.trans_eq (by field_simp)
  intro n hn
  have h₀ := (mem_small.mp hn).1.1
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hw.2.1 n h₀)).trans (hf.2.1 n h₀)

/-- Only the cutoff y must be large. There is no upper bound on N.
The factor (log N)^8 in the original inverse estimate can be replaced
by (6 U² log y)^8. -/
theorem cutoff_inverse : ∀ᶠ U : ℝ in atTop, ∀ (y : ℝ) (N : ℕ), 1 ≤ y → U^8 ≤ log y →
    0 < N → log y / U ≤ log N → ∀ f B : ℕ → ℂ, CompleteDisk f →
    (∀ n, 0 < n → ‖B n‖ ≤ 1) → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ),
    264 / U * N < ‖∑ n ∈ Ioc 0 N, marked y f B n * twist χ s n‖ →
    ∃ t : ℝ, |t| ≤ (6*U^2*log y)^8 ∧
      distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤ 7*log U := by
  obtain ⟨C,_,hc⟩ := truncate_cost
  filter_upwards [large_smooth_inverse,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop C]
    with U he hu hC
  intro y N hy hs hN hL f B hf hB q χ s h
  obtain ⟨h₁,h₂⟩ := inverse_window hu hs
  obtain ⟨v,hv,_,hv₁,hv₂⟩ := central_smooth hN hy hu (by linarith) hL
    hf.2.1 hB (twist_disk χ s) h
  have hh := smooth_height hv hy (by linarith) (by linarith) hf (twist_disk χ s) hv₂
  have hg : (v:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 v, truncateAt y f n * twist χ s n‖ := by
    rw [sum_truncate]
    exact hv₂
  obtain ⟨t,ht,hd⟩ := he v (h₂.trans hv₁) _ ((complete_truncate y hf).mul (twist_disk χ s)) hg
  exact ⟨t,ht.trans (pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hv)) hh.le _),
    (hc U y hu hy h₁ v hv₁ f hf q χ s t).trans (by linarith)⟩

theorem cutoff_polylog (U : ℝ) : ∀ᶠ y : ℝ in atTop, (6*U^2*log y)^8 ≤ y := by
  have h := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ)<1)).def
    (by positivity : 0 < 1/((6*U^2)^8+1))
  filter_upwards [h,eventually_ge_atTop 0,tendsto_log_atTop.eventually_ge_atTop 0] with y he hy hl
  change ‖log y ^ (8:ℝ)‖ ≤ 1/((6*U^2)^8+1) * ‖y^(1:ℝ)‖ at he
  rw [rpow_one,norm_of_nonneg hy,show (8:ℝ) = ↑(8:ℕ) by norm_num,rpow_natCast,
    norm_of_nonneg (by positivity),one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at he
  rw [mul_pow]
  linarith [show 0 ≤ log y ^ 8 by positivity]

end
end ShiftAffine
end
