import Mathlib
import Conjectures.Erdos.Oai14OrderTriple

/- SPDX-License-Identifier: Apache-2.0
   Theorem 1.2, pair estimate, from OpenAI, Beal's conjecture and primes
   of order three, 14 December 2026. We use the verified X estimate of
   OrderTriple by quietsmile, applied with the sum as the marked term. -/

open Real OrderTriple OAI.NumberTheory.Beal

private theorem pairMassBound {n : ℕ} (hn : 0 < n) : mass n ≤ log n := by
  have hd : (base n)^3 ∣ n := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero 3 (base_pos n).ne') hn.ne').mp
    rw [Nat.factorization_pow]
    intro p
    rw [Finsupp.smul_apply, base_factorization]
    split
    · rename_i h
      rw [(Finset.mem_filter.mp h).2.2]
      norm_num
    · simp
  have hle : ((base n : ℝ)^3) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn hd
  have hpos : 0 < (base n : ℝ) := by exact_mod_cast base_pos n
  have hl := log_le_log (pow_pos hpos 3) hle
  rw [log_pow, Nat.cast_ofNat] at hl
  exact hl

private theorem orderPairFromX (hx : XEstimate)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a+b=c) (hcop : a.Coprime b)
    (fa : Full 3 a) (fb : Full 3 b) (fc : Full 3 c) :
    c^5027 < (2^65 : ℕ)^5027 * (base (a*b))^37500 := by
  have hc : 0 < c := by omega
  have bd := hx (OrderTriple.primitive ha hb e hcop).cab fc fa fb
  rw [xBound,logHt,max_eq_left (show max a b ≤ c from max_le (by omega) (by omega)),
    ite_eq_left e, ← mass_mul ha hb hcop] at bd
  have mc := pairMassBound hc
  have sv := saving_nonneg c
  apply clear_powers hc
  push_cast
  unfold mass at bd mc
  linarith only [bd,mc,sv,Real.log_two_gt_d9]

theorem Conjectures.Erdos.Oai14OrderPair : (by
  classical
  exact
    let P := fun n : ℕ => ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p ∧ n.factorization p = 3), p
    let full := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → p^3 ∣ n
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
    full a → full b → full c →
    c^5027 < (2^65 : ℕ)^5027 * (P (a*b))^37500) := by
  intro P full a b c ha hb e cop fa fb fc
  have hx : XEstimate := x_estimate
    (Completion.Suffices.comparison (Realization.suffices_bound .X)) x_local
  exact orderPairFromX hx ha hb e cop (full_three ha fa) (full_three hb fb)
    (full_three (by omega) fc)
