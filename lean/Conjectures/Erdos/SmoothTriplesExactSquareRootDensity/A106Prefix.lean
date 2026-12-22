import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A074Rows
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A087Ascent
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A094Witness

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Prefix.Scheduled
/-! # The initial segment cut on the scheduled slots -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
open ArrayChowla.Entropy.StageBins (Label chosen)

namespace Scheduled

variable {Q P : ℕ}

/-- The maximum initial segment length used as the record budget parameter. -/
abbrev cutoff (Q : ℕ) := ⌊X Q (h Q * k Q)⌋₊

/-- The initial segment slots, ordered by stage and by position within the stage. -/
abbrev slots (s : Bins.Supply Q) := s.block (h Q)

theorem cutoff_lower (a : Ranges Q) : Q^2 ≤ cutoff Q := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine le_trans ?_ (a.base.trans (X_mono Q (Nat.zero_le _)))
  exact pow_le_pow_left₀ (Nat.cast_nonneg Q) (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) 2

theorem cutoff_large (a : Ranges Q) : 200 ≤ cutoff Q := by
  apply Nat.le_floor
  refine le_trans ?_ (a.large.trans (X_mono Q (Nat.zero_le _)))
  norm_num

theorem top (a : Ranges Q) (hp : cutoff Q ^ 6 ≤ P) : 3 * cutoff Q < P := by
  have hk := cutoff_large a
  have h : 3 * cutoff Q < cutoff Q ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le ((Nat.pow_le_pow_right (by omega) (show 2 ≤ 6 by decide)).trans hp)

/-- Every initial segment slot has early-slot reciprocal mass. -/
theorem volume (s : Bins.Supply Q) (i : Fin (h Q) × Fin (k Q)) :
    log (u Q)^10 ≤ (slots s i).V := by
  have hi : i.1.val * k Q + i.2.val < h Q * k Q := by
    have hmul := Nat.mul_le_mul_right (k Q) (show i.1.val + 1 ≤ h Q from i.1.isLt)
    rw [Nat.succ_mul] at hmul
    exact (Nat.add_lt_add_left i.2.isLt _).trans_le hmul
  simpa only [v, ite_eq_left hi] using s.volume (i.1.val * k Q + i.2.val)

/-- The same initial threshold works for every possible supply of slots. -/
theorem budget_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε^2 := by
  filter_upwards [Block.early_eventually hε] with Q h s
  exact h (slots s) (volume s)

theorem step_range (a : Large Q) : Sample.Schedule.L Q ^ h Q ≤ 3/2 :=
  (pow_le_pow_right₀ (L_ge_one Q) a.hm).trans a.L_m

theorem length (s : Bins.Supply Q) (b : Label (slots s)) :
    Q^2 * Block.step (chosen (slots s) b) ≤ cutoff Q := by
  exact Block.length_le _ ((pow_le_pow_left₀ (Nat.cast_nonneg _)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)) 2).trans
    s.ranges.base) (s.block_X _ b)

theorem cap (a : Large Q) (s : Bins.Supply Q) (b : Label (slots s))
    {B₀ : ℝ} (hB : 0 ≤ B₀) :
    B₀ * (Fixed.cap (chosen (slots s) b))^2 ≤ B Q B₀ (h Q) :=
  Block.cap_le _ hB fun j => s.stage_cap j.val (j.isLt.trans_le a.hm) (fun i => b (j,i))

end Scheduled

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Costs
/-! # Uniform numerical bounds for the prime-row comparison -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
namespace Scheduled

variable {Q P : ℕ} {B₀ ε : ℝ}

private def majorant (Q : ℕ) : ℝ := exp (5 * exp (u Q / 4))

private theorem majorant_sq (a : Large Q) : majorant Q ^ 2 ≤ (Q:ℝ) := by
  have hw : 10 ≤ exp (3 * u Q / 4) := by
    linarith only [a.hu, add_one_le_exp (3*u Q/4)]
  have he := mul_le_mul_of_nonneg_right hw (exp_pos (u Q/4)).le
  rw [← exp_add, show 3 * u Q / 4 + u Q / 4 = u Q by ring, a.exp_u] at he
  have hq : (0:ℝ) < Q := zero_lt_one.trans a.q1
  rw [← log_le_log_iff (by unfold majorant; positivity) hq, Real.log_pow,
    majorant, log_exp, Nat.cast_ofNat]
  linarith only [he]

private theorem u_le_majorant (a : Large Q) : u Q ≤ majorant Q := by
  unfold majorant
  linarith only [a.hu, add_one_le_exp (u Q / 4), add_one_le_exp (5 * exp (u Q / 4))]

private theorem majorant_le (a : Large Q) : majorant Q ≤ (Q:ℝ) :=
  (le_self_pow₀ (a.u1.trans (u_le_majorant a)) (show (2:ℕ) ≠ 0 by decide)).trans
    (majorant_sq a)

theorem log_prime_scale (a : Large Q) (hp : 0 < P) (hX : (P:ℝ) ≤ X Q (n Q)) :
    log P ≤ exp (exp (u Q / 4)) := by
  have hn : (n Q:ℝ)^7 ≤ u Q ^ 14 := by
    rw [show (14:ℕ) = 2*7 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) a.nhi 7
  refine (Real.log_le_log (Nat.cast_pos.mpr hp) hX).trans ?_
  rw [log_X]
  apply exp_le_exp.mpr
  linarith only [a.late_E (show n Q ≤ n Q from le_rfl), hn,
    a.tiny_pow (show 14 ≤ 20 by decide), (by positivity : 0 ≤ (n Q:ℝ)^7)]

private theorem product_bound (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hp : 0 < P) (hX : (P:ℝ) ≤ X Q (n Q)) :
    (B Q B₀ (h Q))^2 * log P ≤ majorant Q := by
  have hB : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
    rw [← log_le_log_iff (B_pos Q (zero_lt_one.trans_le hb) _) (exp_pos _), log_exp]
    exact a.log_B hb hb' a.hm
  refine (mul_le_mul_of_nonneg_left (log_prime_scale a hp hX) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (B_pos _ (zero_lt_one.trans_le hb) _).le hB 2) (exp_pos _).le).trans_eq ?_
  rw [sq, ← exp_add, ← exp_add, majorant]
  exact congrArg exp (by ring)

/-- On the actual schedule the explicit prime-row cost conditions reduce
to upper and lower bounds for the single prime scale and the seed cap. -/
theorem costs (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hP : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hε : 20000000 ≤ ε^2 * u Q) :
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  have hp : 0 < P := (Nat.zero_le _).trans_lt (top a.ranges hP)
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast a.q2
  have hB := a.B_one hb (h Q)
  have hqK : (Q:ℝ)^2 ≤ cutoff Q := by exact_mod_cast cutoff_lower a.ranges
  refine ⟨cutoff_large a.ranges, hP, ?_, hq, hqK, hB, ?_, ?_⟩
  · have h₁ : exp (exp (u Q / 4)) ≤ majorant Q :=
      exp_le_exp.mpr (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
    exact (log_prime_scale a hp hX).trans ((h₁.trans (majorant_le a)).trans
      ((le_self_pow₀ a.q1.le (by decide : (2:ℕ) ≠ 0)).trans hqK))
  · have ht : 4 ≤ exp (3 * exp (u Q / 4)) := by
      linarith only [a.hu, add_one_le_exp (u Q/4), add_one_le_exp (3 * exp (u Q/4))]
    have he : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
      rw [← log_le_log_iff (zero_lt_one.trans_le hB) (exp_pos _), log_exp]
      exact a.log_B hb hb' a.hm
    refine (mul_le_mul ht he (zero_le_one.trans hB) (exp_pos _).le).trans
      (le_trans ?_ (majorant_le a))
    rw [← exp_add, majorant, show (3:ℝ)*exp (u Q/4) + 2*exp (u Q/4) = 5*exp (u Q/4) by ring]
  · have h := hε.trans (mul_le_mul_of_nonneg_left (u_le_majorant a) (sq_nonneg _))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (product_bound a hb hb' hp hX) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right h (zero_le_one.trans (a.u1.trans (u_le_majorant a)))).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (majorant_sq a) (sq_nonneg _)

theorem costs_eventually (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
      cutoff Q ^ 6 ≤ P → (P:ℝ) ≤ X Q (n Q) →
      Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  filter_upwards [large, u_atTop.eventually_ge_atTop (20000000 / ε^2)]
    with Q a hu B₀ P hb hb' hP hX
  exact costs a hb hb' hP hX ((div_le_iff₀ (pow_pos hε 2)).mp hu |>.trans_eq (mul_comm _ _))

end Scheduled

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Refinement
/-! # Fixing the fit after all scale choices

The prime-row records may still depend on the refined fit. The conclusion
chooses a single fit and all its records at the same time. Arbitrarily
small tolerances are allowed because the modulus is fixed first.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy Filter
open ArrayChowla.Entropy.StageBins (Label)

namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)
  {A : Finset ℕ} {U V ε δ B Γ e : ℝ} {u : Cut} {N : ℕ}
  (hw : Sample.SeedWeights A U V δ Q)

/-- Fitted messages with an explicit count and mean error. -/
def Messages (u : Cut) (B e : ℝ) (Y : Obs) : Prop :=
  ∃ (σ : Label s → Type) (_ : ∀ a, Fintype (σ a))
    (R : Combine.Records (G.family (ofWeights hw)) B σ),
    (∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P) ∧ R.meanBefore u Y ≤ e

/-- Any eventual bound for the messages in the fit limit yields a candidate
with an actual ordinary prediction. -/
theorem candidate_of_eventual (hN : N ≤ K) (hε : 0 < ε) (hδ : δ ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (he : ∀ᶠ Y in (Ascent.fits u : Filter Obs), G.Messages hw u B e Y) :
    Combine.Candidate u ε N e := by
  let t := ε / ((3*K).factorial : ℝ)
  have hm : (0:ℝ) < (3*K).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3*K).factorial : ℝ)*t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit := Ascent.eventually_fit u (K*P*32) (pow_pos ht 2)
  obtain ⟨Y, hf, σ, hσ, R, hrecord, herr⟩ := (hfit.and he).exists
  have htime (a : Label s) : G.T a * P * 32 ≤ K * P * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le a).trans (G.length a)))
  exact G.candidate hw R hN hδ hbudget hc hrecord hf htime ht.le hprec herr

end Scale

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Construction
/-! # The concrete initial segment in the paired prime construction

The family below uses exactly the initial seed, scheduled slots, products
of rounded stage lengths, and one common suffix prime band. It has no input
hypotheses about the number of labels or the size of the public record.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
open ArrayChowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ B₀ e : ℝ} {cut : Cut}

/-- All the scale hypotheses for the initial segment follow from the slot bounds. -/
def scale (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) :
    Scale (slots s) Q P (cutoff Q) :=
  Block.scale (slots s) (step_range a) (s.block_separate _) s.ranges.hQ
    (s.block_lower _) (top s.ranges hp) (length s)
    (fun b c j => s.stage_d_le j.val (fun i => b (j,i)) (fun i => c (j,i)))

/-- The time and dictionary lengths are the initial lengths multiplied
by the same product of rounded stage factors. -/
theorem scale_lengths (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (b : Label (slots s)) :
    (scale a s hp).T b = Q * Block.step (chosen (slots s) b) ∧
    (scale a s hp).H b = Q^2 * Block.step (chosen (slots s) b) :=
  ⟨rfl,rfl⟩

theorem scale_weight (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z =
      Divisors.W A U V z * Fixed.L (chosen (slots s) b) z :=
  rfl

theorem scale_bound (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z ≤ B Q (V / Divisors.mass A) (h Q) :=
  ((scale a s hp).weight_bound hw b z).trans (cap a s b (zero_le_one.trans hw.capLo))

/-- Uniform numerical conditions on the initial scale. They do not
depend on the fitted prediction or the suffix choices. -/
structure Ready (N Q : ℕ) (ε : ℝ) : Prop where
  large : Large Q
  start : N ≤ Q
  budget : ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε^2
  comparison : ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
    cutoff Q ^ 6 ≤ P → (P:ℝ) ≤ X Q (n Q) →
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε

theorem ready_eventually (N : ℕ) (hε : 0 < ε) : ∀ᶠ Q in atTop, Ready N Q ε := by
  filter_upwards [large, eventually_ge_atTop N, budget_eventually hε, costs_eventually hε]
    with Q ha hN hb hc
  exact ⟨ha, hN, hb, hc⟩

theorem Ready.start_le (a : Ready N Q ε) : N ≤ cutoff Q :=
  a.start.trans ((by rw [sq]; exact Nat.le_mul_self Q : Q ≤ Q^2).trans
    (cutoff_lower a.large.ranges))

theorem Ready.mass (a : Ready N Q ε) (cut : Cut)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε) :
    ((scale a.large s hp).family (ofWeights hw)).Mass ε :=
  (scale a.large s hp).mass_of_weights hw cut hδ (a.budget s)

/-- At each fixed suffix the remaining row estimate can be proved along
the simultaneous refinement filter. No particular accuracy is required
until extracting the final prediction. -/
theorem Ready.candidate (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s hp).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) e Y) :
    Combine.Candidate cut ε N e :=
  (scale a.large s hp).candidate_of_eventual hw a.start_le hε hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi hp hX) he

end Scheduled

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Setting
/-! # Arithmetic setting for the suffix rows

A single factorial can be used for all complete-period integrals. Only
the smaller initial segment modulus is exposed to the row decoder.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
open ArrayChowla.Entropy.StageBins (Label chosen)

namespace Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
    (G : Scale s Q P K) (Z : Seed Q)

theorem W_period (a : Label s) :
    Haar.Depends (3*K).factorial ((G.family Z).W a) :=
  (Z.weight_period.of_dvd G.seed_dvd).mul
    ((Fixed.L_dep (chosen s a)).of_dvd (G.chosen_dvd a))

theorem W_mul {d : ℕ} (hd : (3*K).factorial.Coprime d) (a : Label s) (n : ℕ) :
    (G.family Z).W a (d*n) = (G.family Z).W a n :=
  congrArg₂ (· * ·) (Z.weight_mul (hd.of_dvd_left G.seed_dvd).symm n)
    ((Fixed.L_flags (chosen s a)).mul (fun _ hr =>
      hd.of_dvd_left ((Fixed.prime_dvd_q _ hr).trans (G.chosen_dvd a))) n)

theorem W_mean_le {M : ℕ} [NeZero M] (hm : (3*K).factorial ∣ M) (a : Label s) :
    Haar.mean M ((G.family Z).W a) ≤ 1 := by
  have hd := G.seed_dvd.trans hm
  have hq := (G.chosen_dvd a).trans hm
  have h := Haar.mean_mul M hd hq
    (G.seed_coprime.of_dvd_right (StageBins.chosen_q_dvd s a)) Z.weight_period
    (Fixed.L_dep (chosen s a))
  rw [((G.separate.fixed a).L_density hq).integral, mul_one] at h
  exact h.le.trans ((Haar.mean_mono M Z.weight_le).trans_eq (Z.uncut_mean hd))

end Scale

namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ R₀ ξ : ℝ} {J : Type*} [Fintype J]

/-- The suffix only needs separation and size information. All arithmetic
hypotheses on the old weight follow from the actual construction. -/
theorem Ready.setting (a : Ready N Q ε) (s : Bins.Supply Q)
    (hp : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s))
    {M : ℕ} [NeZero M] (hM : (2*P).factorial ∣ M) (j : J → Bin)
    (hs : Fixed.Separate j) (hlo : ∀ c, P ≤ Fixed.d j c)
    (hhi : ∀ c, Fixed.d j c ≤ 3 * P)
    (hl : ∀ p ∈ Fixed.S j, 3 * cutoff Q < p) (hu : ∀ p ∈ Fixed.S j, p < P)
    (hcap : Fixed.cap j ≤ R₀) (hr : 1 + 16 * log P ≤ R₀)
    (hξ : 1 / (cutoff Q : ℝ) ≤ ξ) :
    Rows.Setting M P ((scale a.large s hp).H b) (3*cutoff Q).factorial j
      (((scale a.large s hp).family (ofWeights hw)).W b)
      (B Q (V / Divisors.mass A) (h Q)) R₀ ξ := by
  let G := scale a.large s hp
  have hc := a.comparison _ _ hw.capLo hw.capHi hp hX
  have ht := G.top
  have hb := G.length b
  have hk := hc.length
  have hK : (200:ℝ) ≤ cutoff Q := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ cutoff Q := by linarith only [hK]
  have hpk : (cutoff Q : ℝ) ≤ (primes P).card :=
    (le_self_pow₀ hk1 (show (4:ℕ) ≠ 0 by decide)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hc.band_card)
  have hpr : (0:ℝ) < (primes P).card := (zero_lt_one.trans_le hk1).trans_le hpk
  have hbase : (3*cutoff Q).factorial ∣ M :=
    (Nat.factorial_dvd_factorial (show 3*cutoff Q ≤ 2*P by omega)).trans hM
  have hcop (p) (h : p ∈ Fixed.S j) : (3*cutoff Q).factorial.Coprime p :=
    ((Fixed.prime j h).coprime_factorial_of_lt (hl p h)).symm
  refine ⟨?_, ?_, hs, card_pos.mp (Nat.cast_pos.mp hpr),
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hk1) hpk).trans hξ, ?_, hcap, hlo, hhi,
    ?_, hu, hbase, ?_, ?_, hcop, ?_, G.W_period _ b, (G.family _).W_nonneg b,
    scale_bound a.large s hp hw b, G.W_mean_le _ hbase b, ?_, fun p h => G.W_prime _ h b⟩
  · have hq := a.large.hQ
    rw [(scale_lengths a.large s hp b).2]
    exact (by nlinarith only [hq] : 8 ≤ Q^2).trans
      (Nat.le_mul_of_pos_right _ (Block.step_pos _))
  · change G.H b < P
    omega
  · refine le_trans (add_le_add le_rfl ?_) hr
    rw [div_le_iff₀ hpr]
    linarith only [Sieve.prime_count hc.large_band]
  · intro p h
    exact hb.trans_lt ((show cutoff Q ≤ 3 * cutoff Q by omega).trans_lt (hl p h))
  · exact hs.q_dvd fun p h =>
      (Nat.dvd_factorial (Fixed.prime j h).pos (show p ≤ 2*P from by have := hu p h; omega)).trans hM
  · exact fun p h =>
      (Nat.dvd_factorial (mem_primes.mp h).2.pos (mem_primes.mp h).1.2.le).trans hM
  · exact fun p h => ((mem_primes.mp h).2.coprime_factorial_of_lt
      (ht.trans_le (mem_primes.mp h).1.1)).symm
  · intro c
    exact G.W_mul _ (Nat.Coprime.prod_right fun i _ =>
      hcop _ (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)) b

end Scheduled

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Selection
/-! # Selecting the suffix after the common refinement

The row estimates for different suffixes are allowed to depend on the fit.
Simultaneous refinement at finitely many precisions makes the entire averaged
estimate available before selecting a single prime band.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Sample.Schedule Filter Real
open ArrayChowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q N : ℕ} {A : Finset ℕ} {U V ε δ : ℝ} {cut : Cut}

/-- Extract one common suffix from a weighted mean bound which holds
eventually along the simultaneous refinement filter. -/
theorem Ready.select (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    {J : Type*} [Fintype J] (w : J → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1)
    (P : J → ℕ) (hp : ∀ j, cutoff Q ^ 6 ≤ P j) (hX : ∀ j, (P j:ℝ) ≤ X Q (n Q))
    (hr : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∃ e : J → ℝ,
      (∀ j, (scale a.large s (hp j)).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) (e j) Y) ∧
      ∑ j, w j * e j ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  let t := ε / ((3*cutoff Q).factorial : ℝ)
  have hm : (0:ℝ) < (3*cutoff Q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3*cutoff Q).factorial:ℝ)*t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∀ j, Fit cut (cutoff Q * P j * 32) Y (t^2) :=
    Filter.eventually_all.mpr fun j => Ascent.eventually_fit cut _ (pow_pos ht 2)
  obtain ⟨Y, hf, e, hrec, he⟩ := (hfit.and hr).exists
  refine Combine.Candidate.select w e hw₀ h1 ?_ he
  intro j
  obtain ⟨σ,hσ,R,hrecord,herr⟩ := hrec j
  let G := scale a.large s (hp j)
  have htime (b : Label (slots s)) : G.T b * P j * 32 ≤ cutoff Q * P j * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le b).trans (G.length b)))
  exact G.candidate hw R a.start_le hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi (hp j) (hX j)) hrecord (hf j) htime ht.le hprec herr

end Scheduled

end ArrayChowla.Prefix
end
end
