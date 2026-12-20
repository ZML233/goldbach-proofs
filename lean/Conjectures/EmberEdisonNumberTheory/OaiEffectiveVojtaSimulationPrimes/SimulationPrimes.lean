import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the OpenAI effective Vojta and collision formalizations.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/D/Collision.lean
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

private lemma prime_count (u : ℕ) (hu : 100 ≤ u) :
    2 * u ≤ Nat.primeCounting (u ^ 3) := by
  have h : (100 : ℝ) ≤ u := by exact_mod_cast hu
  have hu' : (1 : ℝ) < u := by linarith
  have hv : (1 : ℝ) < (u : ℝ) ^ 3 := one_lt_pow₀ hu' (by decide)
  have : (2 : ℝ) * u ≤ (Nat.primeCounting (u ^ 3) : ℝ) := by
    refine le_trans ?_ (Chebyshev.pi_ge (u ^ 3))
    rw [Nat.cast_pow]
    apply (le_div_iff₀ (Real.log_pos hv)).mpr
    rw [Real.log_pow]
    have hlarge : (u : ℝ) ^ 3 + 1 ≤ (u : ℝ) ^ 4 := by
      rw [pow_succ _ 3]
      nlinarith only [hv, h]
    have hlog := Real.log_le_log (by positivity) hlarge
    rw [Real.log_pow] at hlog
    push_cast at *
    linarith only [
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num))
        (show 0 ≤ (u : ℝ) ^ 3 by positivity),
      mul_le_mul_of_nonneg_left h (sq_nonneg (u : ℝ)),
      hlog,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (x := (u : ℝ)) (by linarith))
        (show 0 ≤ 6 * (u : ℝ) + 4 by positivity),
      sq_nonneg (u : ℝ), h]
  exact_mod_cast this

lemma exists_primes (u : ℕ) (hu : 100 ≤ u) :
    ∃ q : Fin u → ℕ, Injective q ∧ (∀ j, (q j).Prime) ∧
      (∀ j, u ≤ q j) ∧ (∀ j, q j ≤ u ^ 3) := by
  let S := Nat.primesLE (u ^ 3)
  have hcard : 2 * u ≤ #S := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact prime_count u hu
  have hm : u ≤ #(S \ range u) := by
    have h := card_le_card_sdiff_add_card (s := S) (t := range u)
    rw [card_range] at h
    omega
  obtain ⟨f⟩ : Nonempty (Fin u ↪ (S \ range u : Finset ℕ)) :=
    Embedding.nonempty_of_card_le (by simpa)
  have hmem (j : Fin u) :
      ((f j).val ≤ u ^ 3 ∧ (f j).val.Prime) ∧ u ≤ (f j).val := by
    have h := mem_sdiff.mp (f j).prop
    exact ⟨Nat.mem_primesLE.mp h.1, not_lt.mp (mt mem_range.mpr h.2)⟩
  exact ⟨fun j ↦ (f j).val, Subtype.val_injective.comp f.injective,
    fun j ↦ (hmem j).1.2, fun j ↦ (hmem j).2, fun j ↦ (hmem j).1.1⟩

private lemma bad_le {e : ℤ} (he : e ≠ 0) {A : ℝ} (he' : |(e : ℝ)| ≤ exp A) :
    (e.natAbs.primeFactors.card : ℝ) ≤ 2 * A := by
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr he) (Nat.prod_primeFactors_dvd e.natAbs)
  have h' := e.natAbs.primeFactors.pow_card_le_prod (fun p ↦ p) 2
    (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
  let k := e.natAbs.primeFactors.card
  have hk : (0 : ℝ) ≤ k := by positivity
  have hpow : (2 : ℝ) ^ k ≤ |(e : ℝ)| := by
    have hcast : (2 : ℝ) ^ k ≤ (e.natAbs : ℝ) := by
      exact_mod_cast h'.trans h
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hcast
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ k) (hpow.trans he')
  rw [Real.log_pow, Real.log_exp] at hlog
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have htwo := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    linarith only [htwo]
  linarith [mul_le_mul_of_nonneg_left hlog2 hk]

/-- Supply at least `n` primes with log in `[L, 6L]`. -/
theorem helper_primes {n : ℕ} {e : ℤ} {A L : ℝ} (hL : 10 ≤ L) (he : e ≠ 0)
    (he' : |(e : ℝ)| ≤ exp A)
    (h : n + 2 * A ≤ exp L) :
    ∃ f : Fin n → ℕ, Injective f ∧
      ∀ i, (f i).Prime ∧ (¬ (f i : ℤ) ∣ e) ∧ L ≤ log (f i) ∧ log (f i) ≤ 6 * L := by
  let u := ⌈exp L⌉₊
  have hexp1 : (2 : ℝ) ≤ exp 1 := le_of_lt Real.exp_one_gt_two
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hexp2 : 2 ≤ exp L := hexp1.trans (Real.exp_monotone hL1)
  have h100 : (100 : ℝ) ≤ exp L := by
    calc
      _ ≤ (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) hexp1 10
      _ = exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ exp L := Real.exp_monotone hL
  have hu : 100 ≤ u := by
    exact_mod_cast h100.trans (Nat.le_ceil (exp L))
  obtain ⟨q, hq, hq', hlo, hhi⟩ := exists_primes u hu
  let P := univ.map (Embedding.mk q hq)
  let bad := e.natAbs.primeFactors
  let good := P \ bad
  have hc : n + bad.card ≤ P.card := by
    simp only [P, card_map, card_univ, Fintype.card_fin]
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
    exact ((add_le_add le_rfl (bad_le he he')).trans h).trans (Nat.le_ceil _)
  obtain ⟨f⟩ : Nonempty (Fin n ↪ good) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact Nat.le_of_add_le_add_right (hc.trans (card_le_card_sdiff_add_card))
  refine ⟨Subtype.val ∘ f, Subtype.val_injective.comp f.injective, ?_⟩
  intro i
  dsimp only [comp_apply]
  obtain ⟨hm, hn⟩ := mem_sdiff.mp (f i).property
  obtain ⟨j, _, heq⟩ := mem_map.mp hm
  change q j = _ at heq
  rw [← heq] at hn ⊢
  have hp : (0 : ℝ) < q j := by exact_mod_cast (hq' j).pos
  refine ⟨hq' j, fun hd ↦ hn ((hq' j).mem_primeFactors ?_ (Int.natAbs_ne_zero.mpr he)),
    (le_log_iff_exp_le hp).mpr ?_, (log_le_iff_le_exp hp).mpr ?_⟩
  · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hlo j))
  · refine (Nat.cast_le.mpr (hhi j)).trans ?_
    have hu_exp : (u : ℝ) ≤ (exp L) ^ 2 := by
      refine (Nat.ceil_lt_add_one (exp_pos L).le).le.trans ?_
      nlinarith [sq_nonneg (exp L - 2)]
    calc
      ((u ^ 3 : ℕ) : ℝ) = (u : ℝ) ^ 3 := by push_cast; rfl
      _ ≤ ((exp L) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hu_exp 3
      _ = exp (6 * L) := by rw [← pow_mul, ← Real.exp_nat_mul]; norm_num

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
