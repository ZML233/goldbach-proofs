import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Base

noncomputable section
open Finset Filter
open scoped Classical
namespace QMix


open Real
open SelTr (S Z)
variable {N M d : ℕ}

private theorem approx_floor {x : ℝ} (hx : 0 < x) :
    |log (⌊x⌋₊ : ℝ) - max (log x) 0| ≤ 1 := by
  by_cases h : 1 ≤ x
  · rw [max_eq_left (log_nonneg h)]
    have ha : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr h)
    have hh := log_le_log (zero_lt_one.trans_le ha) (Nat.floor_le hx.le)
    have he : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have h' := log_le_log hx he
    rw [log_mul (by norm_num) (by positivity)] at h'
    exact abs_le.mpr ⟨by linarith [log_two_lt_d9],by linarith⟩
  · have hf := Nat.floor_eq_zero.mpr (not_le.mp h)
    simp [hf,max_eq_right (log_nonpos hx.le (not_le.mp h).le)]

private theorem approx_rad (g : Good N) (s : ℝ) (hd : 0 < d) :
    |log ((rad N s/d:ℕ):ℝ) - max (s * L N - log d) 0| ≤ 13 * A N := by
  have hN : (0:ℝ) < N := by exact_mod_cast g.pos
  have hL := g.logpos
  have h := approx_floor (show 0 < (N:ℝ)^s/L N^12/(d:ℝ) by positivity)
  rw [Nat.floor_div_natCast,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_rpow hN,log_pow] at h
  norm_num at h
  change |log ((rad N s/d:ℕ):ℝ) - max (s * L N - 12*log (L N) - log d) 0| ≤ 1 at h
  have hx := log_nonneg g.one
  unfold A
  rw [abs_le] at *
  constructor
  · have htl : max (s * L N - log d) 0 ≤
        max (s * L N - 12*log (L N) - log d) 0 + 12*log (L N) := by
      apply max_le
      · linarith [le_max_left (s * L N - 12*log (L N) - log d) 0]
      · exact add_nonneg (le_max_right _ _) (by positivity)
    linarith
  · have := max_le_max_left (0:ℝ) (show s*L N - 12*log (L N) - log d ≤ s*L N - log d by linarith)
    rw [max_comm 0,max_comm 0] at this
    linarith

private theorem A_bound (g : Good N) (hm : N ≤ M) (hm' : M ≤ N^3) :
    1 ≤ A M ∧ A M ≤ 4 * A N := by
  have hn : (0:ℝ) < N := by exact_mod_cast g.pos
  have hl : L N ≤ L M := log_le_log hn (by exact_mod_cast hm)
  have hu : L M ≤ 3 * L N := by
    have h := log_le_log (lt_of_lt_of_le hn (Nat.cast_le.mpr hm))
      (Nat.cast_le.mpr hm' : (M:ℝ) ≤ (↑(N^3:ℕ):ℝ))
    simpa [L,log_pow] using h
  have h1 : 1 ≤ L M := g.one.trans hl
  have h2 := log_le_log (zero_lt_one.trans_le h1) hu
  rw [log_mul (by norm_num) g.logpos.ne'] at h2
  unfold A
  constructor
  · exact le_add_of_nonneg_right (log_nonneg h1)
  · linarith [log_le_self (by norm_num : (0:ℝ) ≤ 3),log_nonneg g.one]

def Zok (N : ℕ) (C : ℝ) := ∀ (M d : ℕ) (s : ℝ), N ≤ M → M ≤ N^3 → Even M →
    0 < d → s ≤ 1 →
    |S M * Z M (rad N s/d) / L N - max (s - log d / L N) 0| ≤ C * A N^3 / L N

theorem z_estimate : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Good N → Zok N C := by
  have den : SelTr.Den := Conjectures.Goldbach.RoughUniformSelbergDenominator
  obtain ⟨c,hc,m,hu⟩ := den
  refine ⟨64*c^2+13,by nlinarith [sq_nonneg c],?_⟩
  filter_upwards [eventually_ge_atTop m] with N hN
  intro g M d s hm hm' he hd hs
  have hl := g.logpos
  have ha := g.A1
  obtain ⟨hb,hb'⟩ := A_bound g hm hm'
  have hS := SelTr.sPos M
  obtain ⟨hSM,hZ⟩ := hu M (hN.trans hm) he
  let T := rad N s / d
  have hT : T ≤ M := (Nat.div_le_self _ _).trans ((rad_le g hs).trans hm)
  have hz : |Z M T - log T / S M| ≤ c * A M ^ 2 := by
    by_cases h : 1 ≤ T
    · exact hZ T h hT
    · have ht : T = 0 := Nat.eq_zero_of_not_pos h
      simp [ht, SelTr.Z, SelTr.D]
      positivity
  have h1 : |S M * Z M T - log T| ≤ 64 * c^2 * A N^3 := by
    calc
      _ = S M * |Z M T - log T / S M| := by
        have ee : S M * Z M T - log T = S M * (Z M T - log T / S M) := by
          rw [mul_sub,mul_div_cancel₀ _ hS.ne']
        rw [ee,abs_mul,abs_of_pos hS]
      _ ≤ (c * (4 * A N)) * (c * (4 * A N)^2) :=
        mul_le_mul (hSM.trans (mul_le_mul_of_nonneg_left hb' hc.le))
          (hz.trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 := approx_rad g s hd
  have h3 : A N ≤ A N^3 := by simpa using (pow_le_pow_right₀ ha (show 1 ≤ (3:ℕ) by omega))
  have hi : max (s - log d / L N) 0 = max (s * L N - log d) 0 / L N := by
    rw [← max_div_div_right hl.le,sub_div,mul_div_cancel_right₀ _ hl.ne',zero_div]
  rw [hi,← sub_div,abs_div,abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  exact (abs_sub_le _ (log T) _).trans ((add_le_add h1 h2).trans (by linarith))

end QMix
