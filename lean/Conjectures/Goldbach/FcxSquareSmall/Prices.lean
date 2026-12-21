import Conjectures.Goldbach.FcxSquareSmall.Profile

/-
SPDX-License-Identifier: Apache-2.0
Numerical bounds for the two readings and their homogeneous increments.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include Integrals.
-/

noncomputable section
namespace OrderTriple
open Real MeasureTheory OAI.NumberTheory.Beal.Cyclic

lemma gainIso_cuts {s w c d : ℝ} (hd : d ≤ c) :
    gainIso s w c d =
    cut 1 2 w d + cut 1 2 w (2*c-d) - log 2 * w - s*w := by
  have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (log 1) (log 2) :=
    Continuous.intervalIntegrable (by fun_prop) ..
  rw [gainIso, cut, cut, ← intervalIntegral.integral_add (hi _) (hi _),
    show log 2 * w = ∫ _t in log 1..log 2, w by simp,
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [two, sub_mul]
  have h := mul_le_mul_of_nonneg_right hd (exp_pos (-t)).le
  grind

lemma gainIso_inc {s w c d u x : ℝ} (hd : d ≤ c) (hx : 0 ≤ x) :
    gainIso s w c d + x*gainIso s u 1 1 ≤ gainIso s (w+x*u) (c+x) (d+x) := by
  rw [gainIso_cuts hd, gainIso_cuts le_rfl, gainIso_cuts (add_le_add_left hd _),
    show 2*(c+x)-(d+x) = 2*c-d+x by ring, show (2:ℝ)*1-1=1 by norm_num]
  have h (k : ℝ) := cut_add (a := 1) (b := 2) (by norm_num) (by norm_num) w k (x*u) (x*1)
  have he (k : ℝ) := h k
  have hh₁ := he d
  have hh₂ := he (2*c-d)
  rw [cut_smul _ _ _ _ hx, mul_one] at hh₁ hh₂
  linarith only [hh₁,hh₂]

private lemma logIso18_17 : 57158413/1000000000 ≤ log ((18:ℝ)/17) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 18 17 57158413 57158414 (by decide) (by decide +kernel)).1

private lemma logIso60_53 : 124052648/1000000000 ≤ log ((60:ℝ)/53) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 60 53 124052648 124052649 (by decide) (by decide +kernel)).1

private lemma logIso50_41 : 198450938/1000000000 ≤ log ((50:ℝ)/41) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 41 198450938 198450939 (by decide) (by decide +kernel)).1

private lemma logIso22_15 : 382992252/1000000000 ≤ log ((22:ℝ)/15) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 22 15 382992252 382992253 (by decide) (by decide +kernel)).1

private lemma logIso650_369 : 566175718/1000000000 ≤ log ((650:ℝ)/369) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 650 369 566175718 566175719 (by decide) (by decide +kernel)).1

private lemma logIso100_53 : 634878272/1000000000 ≤ log ((100:ℝ)/53) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 100 53 634878272 634878273 (by decide) (by decide +kernel)).1

lemma increment_priceIso : 0.36426 ≤ gainIso (fee true) (15/22) 1 1 := by
  rw [gainIso_cuts (by norm_num), cut_eval (z:=(22/15)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    cut_eval (z:=(22/15)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), log_one]
  linarith only [fee_short,log_two_lt_d9,logIso22_15]

lemma plain_priceIso : 1.87837 ≤ gainIso (fee true) (369/100) (11/2) (9/2) := by
  rw [gainIso_cuts (by norm_num), cut_eval (z:=(50/41)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    cut_eval (z:=(650/369)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), log_one]
  linarith only [fee_short,log_two_lt_d9,logIso50_41,logIso650_369]

lemma atTwo_priceIso : 1.93725 ≤ gainIso (fee true) (17/4) (13/2) (9/2) := by
  rw [gainIso_cuts (by norm_num), cut_eval (z:=(18/17)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    cut_eval (z:=2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), log_one]
  linarith only [fee_short,log_two_lt_d9,logIso18_17,log_two_gt_d9]

lemma atThree_priceIso : 1.28373 ≤ gainIso (fee true) (53/20) 4 3 := by
  rw [gainIso_cuts (by norm_num), cut_eval (z:=(60/53)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    cut_eval (z:=(100/53)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), log_one]
  linarith only [fee_short,log_two_lt_d9,logIso60_53,logIso100_53]

/-- The gain for a prime of order 11 and increments beyond that order. -/
def earnIso (m : ℝ) : ℝ := 1.87837 + 0.18213 * (m-11)

def bonusIso (p : ℕ) : ℝ :=
  if p = 2 then 0.05888 else if p = 3 then -0.09464 else 0

def resting (p : ℕ) : ℝ := if p = 3 then -1/4 else 0

lemma OfferIso.add_depth {c d g t w : ℝ} (p : ℕ) (hd : d ≤ c) (ht : 0 ≤ t)
    (hw : 0 ≤ w) (hg : g ≤ gainIso (fee true) w c d) :
    OfferIso (fee true) (c+t) (d+t) .first p (g+0.36426*t) := by
  refine ⟨w+t*(15/22), by positivity, ?_⟩
  refine le_trans ?_ (gainIso_inc hd ht)
  linarith only [hg, mul_le_mul_of_nonneg_left increment_priceIso ht]

theorem plain_offer {m : ℝ} (p : ℕ) (hm : 11 ≤ m) :
    OfferIso (fee true) (m/2) (m/2-1) .first p (earnIso m) := by
  have h := OfferIso.add_depth p (by norm_num) (show 0 ≤ (m-11)/2 by linarith)
    (by norm_num) plain_priceIso
  rw [show (11:ℝ)/2+(m-11)/2=m/2 by ring, show (9:ℝ)/2+(m-11)/2=m/2-1 by ring] at h
  exact h.mono (by unfold earnIso; linarith)

theorem even_offer {m : ℝ} (hm : 11 ≤ m) :
    OfferIso (fee true) (1+m/2) (1+m/2-2) .first 2 (earnIso m + bonusIso 2) := by
  have h := OfferIso.add_depth 2 (by norm_num) (show 0 ≤ (m-11)/2 by linarith)
    (by norm_num) atTwo_priceIso
  rw [show (13:ℝ)/2+(m-11)/2=1+m/2 by ring, show (9:ℝ)/2+(m-11)/2=1+m/2-2 by ring] at h
  exact h.mono (by norm_num [earnIso,bonusIso]; linarith)

theorem three_offer {m : ℝ} (hm : 11 ≤ m) :
    OfferIso (fee true) (contact3 true (m/2)) (der3 true (m/2))
      .first 3 (earnIso m + bonusIso 3 - 1/2) := by
  have h := OfferIso.add_depth 3 (by norm_num) (show 0 ≤ (m-11)/2 by linarith)
    (by norm_num) atThree_priceIso
  rw [der3_eq true (by linarith),show contact3 true (m/2) = 4+(m-11)/2 by
    norm_num [contact3,extra]; ring,show (4:ℝ)+(m-11)/2-1 = 3+(m-11)/2 by ring]
  exact h.mono (by norm_num [earnIso,bonusIso]; linarith)

end OrderTriple
end
