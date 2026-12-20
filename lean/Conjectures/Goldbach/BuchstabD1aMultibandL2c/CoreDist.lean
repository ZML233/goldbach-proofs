import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Weighted
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.CountSaving
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PairComplete

/- Reuse the two branches of the weighted prime count in the common core.
   The dyadic comparison is adapted from BBFinal.lean, Goldbach-Proofs
   contributors, Apache-2.0. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Small Capped save)
open BB.Count (revenue volume Price pool_price theta_low theta_split)
open BB.Blocks (Site dyadic)

variable {e : ℝ} {k N J : ℕ} {a b : Weight}

theorem core_scale (he : 0 < e) (h : Site k N) (ht : 4/e ≤ Real.log N) :
    save (2^k) 2 ≤ e * base N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.big; omega)
  have hp : 0 < Real.log N := lt_of_lt_of_le (by positivity) ht
  have hs : Real.log N ≤ Real.log ((2^k:ℕ):ℝ) := Real.log_le_log hn (Nat.cast_le.mpr h.high)
  have hb : ((2^k:ℕ):ℝ) ≤ 2*N := by exact_mod_cast h.low
  have ha : 2 ≤ e * sing N * Real.log N := by
    have h₁ := (div_le_iff₀ he).mp ht
    have h₂ := mul_le_mul_of_nonneg_right (sing_half N) (mul_pos hp he).le
    linarith only [h₁,h₂]
  have hsave : save (2^k) 2 ≤ 2*N / Real.log N ^ 2 :=
    div_le_div₀ (by positivity) hb (by positivity) (pow_le_pow_left₀ hp.le hs 2)
  refine hsave.trans ?_
  rw [base]
  field_simp
  linarith only [ha]

theorem core_sum [R6Large (2^k)] (ha : BB.Pack.Ready k N J a) (hu : Wang2.Pack.Unit N b)
    (hc : Capped (2^k) 0.49501 b) :
    Wang2.Pack.Unit N (a+b) ∧ Capped (2^k) 0.595 (a+b) := by
  have hx (n : ℕ) (hn : (a+b) n ≠ 0) : N.Coprime n ∧ R6Up (2^k) n 0.595 := by
    by_cases h : a n = 0
    · have h' : b n ≠ 0 := by simpa [h] using hn
      exact ⟨hu n h',(hc n h').raise (by norm_num)⟩
    exact ⟨ha.unit n h,ha.level n h⟩
  exact ⟨fun n h => (hx n h).1,fun n h => (hx n h).2⟩

theorem low_core (hgrh : DirichletGRH) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ w : Weight, Wang2.Pack.Unit N w → Small 1 w →
      Capped (2^(Nat.clog 2 N)) 0.49501 w →
      |revenue N w - volume N * Price (Nat.clog 2 N) w| ≤ e * base N := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 8,hlog.eventually_ge_atTop (4/e),
    FIGold.upper_clog_tendsto.eventually (theta_low hgrh 2),
    FIGold.upper_clog_tendsto.eventually (dyadic.eventually r6_large)]
    with N hn ht hlow hh hev w hu hs hc
  obtain ⟨hl,hr⟩ := FIGold.upper_clog_bounds (show 1 < N by omega)
  have h : Site (Nat.clog 2 N) N := ⟨hev,hl,hr,hn⟩
  have : R6Large (2^(Nat.clog 2 N)) := hh
  rw [← pool_price h hu (fun d hd => (hc d hd).raise (by norm_num))]
  exact (hlow N h w hu hs hc).trans (core_scale he h ht)

theorem high_core (J : ℕ) (hgrh : DirichletGRH) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ hi lo : Weight,
      BB.Pack.Ready (Nat.clog 2 N) N J hi → Wang2.Pack.Unit N lo → Small 1 lo →
      Capped (2^(Nat.clog 2 N)) 0.49501 lo →
      |revenue N (hi+lo) - volume N * Price (Nat.clog 2 N) (hi+lo)| ≤ e * base N := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 8,hlog.eventually_ge_atTop (4/e),
    FIGold.upper_clog_tendsto.eventually (theta_split hgrh BB.First.good J 2),
    FIGold.upper_clog_tendsto.eventually (dyadic.eventually r6_large)]
    with N hn ht hsplit hh hev hi lo hhi hu hs hc
  obtain ⟨hl,hr⟩ := FIGold.upper_clog_bounds (show 1 < N by omega)
  have h : Site (Nat.clog 2 N) N := ⟨hev,hl,hr,hn⟩
  have : R6Large (2^(Nat.clog 2 N)) := hh
  obtain ⟨hu',hc'⟩ := core_sum hhi hu hc
  rw [← pool_price h hu' hc']
  exact (hsplit N h hi lo hhi hu hs hc).trans (core_scale he h ht)

end L2cCurve
end
