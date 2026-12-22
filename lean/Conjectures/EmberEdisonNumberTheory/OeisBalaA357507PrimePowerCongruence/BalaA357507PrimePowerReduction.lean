import Conjectures.EmberEdisonNumberTheory.OeisBalaA357507PrimePowerCongruence.BalaA212334
import Conjectures.EmberEdisonNumberTheory.OeisBalaA357507PrimePowerCongruence.BalaA357507

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A357507
-/

namespace Oeis.Bala

open OMA.S_oeis_a357507

private theorem adjacent_apery (n : ℕ) (hn : 0 < n) :
    apery n + 7 * apery (n - 1) = 12 * OeisA212334.a n := by
  simpa only [OeisA212334.a, if_neg hn.ne', Apery357507.w] using
    Apery357507.adjacent n hn

private theorem a212334_prime_cubic {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    OeisA212334.a p ≡ 1 [MOD p ^ 3] := by
  apply Nat.ModEq.of_dvd (pow_dvd_pow p (show 3 ≤ 5 by decide))
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  rw [OeisA212334.a, if_neg hp.ne_zero, Nat.cast_sum, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  simp only [Nat.zero_add, Nat.cast_one]
  change (Apery357507.Source212334.summand p 0 : ZMod (p ^ 5)) +
    (∑ k ∈ Finset.Ico 1 p, (Apery357507.Source212334.summand p k : ZMod (p ^ 5))) = 1
  rw [Apery357507.Source212334.sum_summand hp h5]
  simp [Apery357507.Source212334.summand]

private theorem adjacent_apery_step {p m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hm : 1 ≤ m) :
    apery (p ^ (m + 1)) + 7 * apery (p ^ (m + 1) - 1) ≡
      apery (p ^ m) + 7 * apery (p ^ m - 1) [MOD p ^ (3 * (m + 1) + 3)] := by
  rw [adjacent_apery _ (pow_pos hp.pos _), adjacent_apery _ (pow_pos hp.pos _)]
  have step := a212334_prime_power_congruence p (m + 1) hp h5 (by omega)
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub] at step
  exact (show Nat.ModEq _ _ _ from step).mul_left 12

private theorem adjacent_apery_cubic {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hW : ∀ m, 1 ≤ m → apery (p ^ (m + 1) - 1) ≡
      apery (p ^ m - 1) [MOD p ^ (3 * (m + 1))]) (j : ℕ) :
    (apery (p ^ (j + 1)) + 7 * apery (p ^ (j + 1) - 1) ≡ 12 [MOD p ^ 3]) ∧
    (apery (p ^ (j + 1) - 1) ≡ 1 [MOD p ^ 3]) := by
  induction j with
  | zero =>
    simp only [zero_add, pow_one]
    refine ⟨?_, ?_⟩
    · rw [adjacent_apery _ hp.pos]
      simpa only [mul_one] using (a212334_prime_cubic hp h5).mul_left 12
    · by_cases h7 : 7 ≤ p
      · exact Apery357507.prior_cubic hp h7
      · have h : p = 5 := by interval_cases p <;> norm_num at *
        subst p
        decide
  | succ j ih =>
    exact ⟨((adjacent_apery_step hp h5 (m := j + 1) (by omega)).of_dvd
      (pow_dvd_pow p (by omega))).trans ih.1,
      ((hW (j + 1) (by omega)).of_dvd (pow_dvd_pow p (by omega))).trans ih.2⟩

private theorem weighted_product {R : Type*} [CommRing R] (a b t : R)
    (hsq : t ^ 2 = 0) (hlin : t * (a - 5 * b) = 0) :
    (a - 7 * t) ^ 5 * (b + t) ^ 7 = a ^ 5 * b ^ 7 := by
  have hf : (a - 7 * t) ^ 5 = a ^ 5 - 35 * a ^ 4 * t := by
    linear_combination (490 * a ^ 3 - 3430 * a ^ 2 * t + 12005 * a * t ^ 2 -
      16807 * t ^ 3) * hsq
  have hg : (b + t) ^ 7 = b ^ 7 + 7 * b ^ 6 * t := by
    linear_combination (21 * b ^ 5 + 35 * b ^ 4 * t + 35 * b ^ 3 * t ^ 2 +
      21 * b ^ 2 * t ^ 3 + 7 * b * t ^ 4 + t ^ 5) * hsq
  rw [hf, hg]
  linear_combination (7 * a ^ 4 * b ^ 6) * hlin - (245 * a ^ 4 * b ^ 6) * hsq

theorem a357507_prime_power_of_shifted_apery {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hW : ∀ m, 1 ≤ m → apery (p ^ (m + 1) - 1) ≡
      apery (p ^ m - 1) [MOD p ^ (3 * (m + 1))])
    (m : ℕ) (hm : 1 ≤ m) :
    a357507 (p ^ (m + 1)) ≡ a357507 (p ^ m) [MOD p ^ (3 * (m + 1) + 3)] := by
  let n := p ^ (m + 1)
  let n₀ := p ^ m
  let e := 3 * (m + 1)
  let M := p ^ (e + 3)
  let d : ℤ := (apery (n - 1) : ℤ) - (apery (n₀ - 1) : ℤ)
  let s : ℤ := (apery n₀ : ℤ) - 5 * (apery (n₀ - 1) : ℤ)
  have hd : (p : ℤ) ^ e ∣ d := by
    simpa only [n, n₀, e, d, Int.natCast_pow] using Nat.modEq_iff_dvd.mp (hW m hm).symm
  have hs : (p : ℤ) ^ 3 ∣ s := by
    have he : m - 1 + 1 = m := by omega
    have h := adjacent_apery_cubic hp h5 hW (m - 1)
    rw [he] at h
    have hsum := h.1.trans (by
      simpa only [mul_one] using (h.2.mul_left 12).symm)
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).2 hsum
    push_cast at hz
    have hz' : (s : ZMod (p ^ 3)) = 0 := by
      dsimp only [s, n₀]
      push_cast
      linear_combination hz
    simpa only [Int.natCast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd s _).1 hz'
  have hsq : (M : ℤ) ∣ d ^ 2 := by
    change ((p ^ (e + 3) : ℕ) : ℤ) ∣ d ^ 2
    rw [Int.natCast_pow]
    refine (pow_dvd_pow (p : ℤ) (show e + 3 ≤ e * 2 by dsimp [e]; omega)).trans ?_
    simpa only [pow_mul] using pow_dvd_pow_of_dvd hd 2
  have hlin : (M : ℤ) ∣ d * s := by
    change ((p ^ (e + 3) : ℕ) : ℤ) ∣ d * s
    rw [Int.natCast_pow, pow_add]
    exact mul_dvd_mul hd hs
  let R := ZMod M
  let a : R := apery n₀
  let b : R := apery (n₀ - 1)
  let t : R := (d : R)
  have hab := (ZMod.natCast_eq_natCast_iff _ _ _).2 (adjacent_apery_step hp h5 hm)
  change ((apery n + 7 * apery (n - 1) : ℕ) : R) =
    ((apery n₀ + 7 * apery (n₀ - 1) : ℕ) : R) at hab
  push_cast at hab
  have hb' : (apery (n - 1) : R) = b + t := by
    dsimp only [b, t, d]
    push_cast
    ring
  have ha' : (apery n : R) = a - 7 * t := by
    rw [hb'] at hab
    change (apery n : R) + 7 * (b + t) = a + 7 * b at hab
    linear_combination hab
  have hsq' : t ^ 2 = 0 := by
    change (d : ZMod M) ^ 2 = 0
    simpa only [Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd (d ^ 2) M).2 hsq
  have hlin' : t * (a - 5 * b) = 0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 hlin
    dsimp only [s] at hz
    push_cast at hz
    exact hz
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  change (a357507 n : R) = (a357507 n₀ : R)
  simp only [a357507, Nat.cast_mul, Nat.cast_pow]
  rw [ha', hb']
  exact weighted_product a b t hsq' hlin'

end Oeis.Bala
