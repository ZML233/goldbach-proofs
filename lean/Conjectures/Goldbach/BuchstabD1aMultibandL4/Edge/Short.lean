import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Cell
import Conjectures.Goldbach.BuchstabD1aMultibandL1.LocalDistribution

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, L1 LocalBridge and LocalTiles,
PortWangSieveS1BaseCountLowerPremise.MotionEstimates and
Dyadic2kLitHighModulusGhClosure.Part011 (d48a8dcf).
The distribution argument here is for a single physical rectangle with
its own short-side moment estimate and a restricted range of cuts. -/
noncomputable section
namespace L4Edge
open WangS7 FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped Classical
private theorem trim_mask (L : ℕ) (A : ℕ → ℝ) :
    (fun n => (trim L A n : ℂ)) = hbMasked L (fun n => (A n : ℂ)) := by
  funext n
  simp only [trim, hbMasked, Nat.coprime_comm (m := L)]
  split <;> simp

private theorem mask_pair (r L : ℕ) (a : ℕ → ℂ) :
    hbMasked r (hbMasked L a) = hbMasked (r * L) a := by
  funext n
  simp only [hbMasked, Nat.coprime_mul_iff_right]
  split_ifs <;> simp_all

private theorem short_mask {H N u J L : ℕ} {a : ℕ → ℂ}
    (ha : R4ShortAt H N u 3 J a) (hL : 0 < L) (hLH : L ≤ H) :
    R4ShortAt H N u 2 J (hbMasked L a) := by
  intro q _ χ hχ hq b A X hb hb'
  rw [hb_mask_twist]
  refine ha q χ hχ hq (b * L) A X (Nat.mul_pos hb hL) ?_
  rw [Nat.cast_mul, show 3 = 2 + 1 by decide, pow_succ]
  exact mul_le_mul hb' (Nat.cast_le.mpr hLH) (by positivity) (by positivity)


def exponent (J a : ℕ) := r4BdhCut (2*J+2) (r4ZeroBudget J a)

theorem short (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N : ℕ) (B A : ArithmeticFunction ℝ),
      R4Physical H P M N B A →
      R4ShortAt H N (exponent J a) 3 (exponent J a) (fun n => (A n:ℂ)) →
      shortBudget J a H N A := by
  let K := 8
  let T := exponent J a
  have hK : 0 < K := by decide
  have hη : (0:ℝ) < 1 / 1000000 := by norm_num
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (3 * (K : ℝ)),
    hlog.eventually_ge_atTop (2 * ((K : ℝ)^2 + 4 * (1 + (2 * Real.pi)^2))),
    ht.eventually ((tendsto_rpow_atTop hη).eventually_ge_atTop (K : ℝ)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow T (C := 1) (by norm_num) hη)]
    with H hl hk hc hk' ht' P M N B A h hsw L hL hLH
  have hn := h.short
  have hh : 2*N ≤ H := (Nat.mul_le_mul_right N (show 2 ≤ M by have := h.order; omega)).trans h.upper
  have hw := short_mask hsw hL hLH
  rw [trim_mask]
  refine hw.bdh (by omega) (by omega) hK ?_ hl hk hc hk' (by simpa only [one_mul,T,exponent] using ht')
  intro r
  rw [mask_pair]
  have hw' : R4Envelope H 4 A := h.shortWeight
  exact hw'.dyadic_energy (by omega) hh hl (r * L)

end L4Edge
end
