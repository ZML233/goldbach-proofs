import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.TreeBuild
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The proposition `Window` repeats just the conclusion of
`Conjectures.EmberEdisonNumberTheory.FrontierPrimeProgressionWindow`.
The interval extraction below is conditional on this input. This file does
not load or check the GRH modules used in the source theorem.

Source of the statement: Copyright 2026 the Goldbach Frontier authors.
SPDX-License-Identifier: Apache-2.0
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

namespace GN06.Segments.Gate.TreeBuild

def Window : Prop :=
    (∃ K : ℝ, 0 < K ∧ ∀ (q a : ℕ), 0 < q → a.Coprime q → ∀ u : ℝ, 2 ≤ u →
      |(∑ p ∈ (Nat.primesLE ⌊u⌋₊).filter (fun p => p ≡ a [MOD q]), Real.log p) - u / q.totient| ≤
        K * Real.sqrt u * Real.log (2 * (q : ℝ) * u)^2)

private lemma sixteenth_root (x : ℝ) (hx : 0 ≤ x) : ∃ t : ℝ, 0 ≤ t ∧ t ^ 16 = x := by
  refine ⟨Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))), Real.sqrt_nonneg _, ?_⟩
  rw [show 16 = 2 * 2 * 2 * 2 by rfl, pow_mul, pow_mul, pow_mul]
  rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

private lemma log_cap {t u : ℝ} (ht : 0 ≤ t) (hu : 1 ≤ u) (hu' : u ≤ t ^ 64) :
    0 ≤ Real.log u ∧ Real.log u ≤ 64 * t := by
  refine ⟨Real.log_nonneg hu, ?_⟩
  calc
    Real.log u ≤ Real.log (t ^ 64) := Real.log_le_log (lt_of_lt_of_le zero_lt_one hu) hu'
    _ = 64 * Real.log t := by rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ 64 * t := mul_le_mul_of_nonneg_left (Real.log_le_self ht) (by norm_num)

private lemma theta_error {t u q K : ℝ} (ht : 0 ≤ t) (hK : 0 < K)
    (hu : 1 ≤ u) (hu' : u ≤ 2 * t ^ 16) (hq : 2 ≤ q) (hq' : q ≤ t ^ 16)
    (ht' : 2 ≤ t ^ 16) :
    K * Real.sqrt u * Real.log (2 * q * u) ^ 2 ≤ 8192 * K * t ^ 10 := by
  have huq : 1 ≤ 2 * q * u := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [hq])) hu
  have hcap : 2 * q * u ≤ t ^ 64 := by
    calc
      _ ≤ (t ^ 16 * t ^ 16) * (t ^ 16 * t ^ 16) := by
        have hu'' := hu'.trans (mul_le_mul_of_nonneg_right ht' (by positivity))
        exact mul_le_mul (mul_le_mul ht' hq' (by linarith only [hq]) (by positivity))
          hu'' (by linarith only [hu]) (by positivity)
      _ = t ^ 64 := by ring
  have hs : Real.sqrt u ≤ 2 * t ^ 8 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hu'.trans ?_⟩
    have hn : 0 ≤ t ^ 16 := by positivity
    linarith only [hn]
  obtain ⟨hl, hl'⟩ := log_cap ht huq hcap
  calc
    _ ≤ (K * (2 * t ^ 8)) * (64 * t) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hK.le)
        (pow_le_pow_left₀ hl hl' 2) (by positivity) (by positivity)
    _ = 8192 * K * t ^ 10 := by ring

/-- When `q^4 ≤ x`, the main term exceeds both endpoint errors plus the
largest total logarithmic weight that 1568 primes could contribute. -/
private lemma theta_gap {x q φ K : ℝ} (hK : 0 < K) (hq : 2 ≤ q)
    (hφ : 0 < φ) (hφq : φ ≤ q) (hqx : q ^ 4 ≤ x)
    (hx : (16384 * K + 100352) ^ 16 < x) :
    K * Real.sqrt x * Real.log (2 * q * x) ^ 2 +
    K * Real.sqrt (2 * x) * Real.log (2 * q * (2 * x)) ^ 2 +
    1568 * Real.log (2 * x) < x / φ := by
  have hq1 : 1 ≤ q := by linarith only [hq]
  have hqx' : q ≤ x := (le_self_pow₀ hq1 (by decide : 4 ≠ 0)).trans hqx
  have hx2 : 2 ≤ x := hq.trans hqx'
  have hx1 : 1 ≤ x := hq1.trans hqx'
  obtain ⟨t, ht, ht16⟩ := sixteenth_root x (by linarith only [hx1])
  have htL : 16384 * K + 100352 < t :=
    lt_of_pow_lt_pow_left₀ 16 ht (by rw [ht16]; exact hx)
  have ht1 : 1 ≤ t := by linarith only [hK, htL]
  have ht2 : 2 ≤ t ^ 16 := ht16.symm ▸ hx2
  have hqt : q ≤ t ^ 16 := ht16.symm ▸ hqx'
  have hu : 1 ≤ 2 * x := by linarith only [hx1]
  have hmain : t ^ 12 ≤ x / φ := by
    have hq4 : q ≤ t ^ 4 := by
      by_contra! h
      have hs := pow_lt_pow_left₀ h (by positivity) (by decide : 4 ≠ 0)
      rw [← pow_mul, show 4 * 4 = 16 by rfl, ht16] at hs
      exact (not_lt_of_ge hqx) hs
    apply (le_div_iff₀ hφ).mpr
    calc
      t ^ 12 * φ ≤ t ^ 12 * t ^ 4 :=
        mul_le_mul_of_nonneg_left (hφq.trans hq4) (by positivity)
      _ = x := by rw [← pow_add, show 12 + 4 = 16 by rfl, ht16]
  have hlow := theta_error ht hK hx1 (by rw [ht16]; linarith only [hx1]) hq hqt ht2
  have hhigh := theta_error ht hK hu (by rw [ht16]) hq hqt ht2
  have hlog : 1568 * Real.log (2 * x) ≤ 100352 * t ^ 10 := by
    have hcap : 2 * x ≤ t ^ 64 := by
      calc
        2 * x ≤ t ^ 16 * t ^ 16 :=
          mul_le_mul ht2 ht16.ge (by linarith only [hx1]) (by positivity)
        _ = t ^ 32 := by ring
        _ ≤ t ^ 64 := pow_le_pow_right₀ ht1 (by decide)
    have hmul := (log_cap ht hu hcap).2
    linarith only [hmul, le_self_pow₀ ht1 (by decide : 10 ≠ 0)]
  have htpos : 0 < t := by linarith only [ht1]
  have hroom : (16384 * K + 100352) * t ^ 10 < t ^ 12 := by
    calc
      _ < t ^ 2 * t ^ 10 := mul_lt_mul_of_pos_right
        (htL.trans_le (le_self_pow₀ ht1 (by decide))) (by positivity)
      _ = t ^ 12 := by ring
  linarith only [hmain, hlow, hhigh, hlog, hroom]

private lemma extract_primes (q X a : ℕ) (hX : 2 ≤ X)
    (hθ : 1568 * Real.log (2 * (X : ℝ)) <
      (∑ p ∈ (Nat.primesLE (2 * X)).filter (fun p => p ≡ a [MOD q]), Real.log p) -
      (∑ p ∈ (Nat.primesLE X).filter (fun p => p ≡ a [MOD q]), Real.log p)) :
    ∃ P : Finset ℕ, 1568 < P.card ∧
      ∀ p ∈ P, p.Prime ∧ X < p ∧ p ≤ 2 * X ∧ p ≡ a [MOD q] := by
  let A := (Nat.primesLE X).filter (fun p => p ≡ a [MOD q])
  let B := (Nat.primesLE (2 * X)).filter (fun p => p ≡ a [MOD q])
  have hAB : A ⊆ B := Finset.filter_subset_filter _ (Nat.primesLE_mono (by omega))
  let P := B \ A
  have hP : ∀ p ∈ P, p.Prime ∧ X < p ∧ p ≤ 2 * X ∧ p ≡ a [MOD q] := by
    intro p hp
    obtain ⟨hB, hA⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hprimes, hmod⟩ := Finset.mem_filter.mp hB
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hprimes
    refine ⟨hprime, ?_, hle, hmod⟩
    by_contra! h
    exact hA (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h, hprime⟩, hmod⟩)
  refine ⟨P, ?_, hP⟩
  have hsum : 1568 * Real.log (2 * (X : ℝ)) < ∑ p ∈ P, Real.log p := by
    rw [show P = B \ A by rfl, Finset.sum_sdiff_eq_sub hAB]
    exact hθ
  by_contra! hcard
  apply (not_le_of_gt hsum)
  calc
    _ ≤ ∑ _p ∈ P, Real.log (2 * (X : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime, _, hle, _⟩ := hP p hp
      exact Real.log_le_log (Nat.cast_pos.mpr hprime.pos) (by exact_mod_cast hle)
    _ = (P.card : ℝ) * Real.log (2 * (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1568 * Real.log (2 * (X : ℝ)) := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ 2 * X by omega)

/-- The cutoff depends only on the uniform error constant in `Window`. -/
theorem of_window (hw : Window) : ∃ X₀, PrimeIntervals 4 X₀ := by
  obtain ⟨K, hK, hθ⟩ := hw
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt ((16384 * K + 100352) ^ 16)
  refine ⟨X₀, ?_⟩
  intro q X a hq hqx hX ha
  have hq0 : 0 < q := by omega
  have hqX : q ≤ X := (le_self_pow₀ (by omega : 1 ≤ q) (by decide : 4 ≠ 0)).trans hqx
  have hx2 : 2 ≤ X := hq.trans hqX
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  have hgap := theta_gap (x := (X : ℝ)) (q := (q : ℝ)) hK (by exact_mod_cast hq)
    hφ (Nat.cast_le.mpr (Nat.totient_le q)) (by exact_mod_cast hqx)
    (hX₀.trans_le (Nat.cast_le.mpr hX))
  have hlow := (abs_le.mp (hθ q a hq0 ha X (by exact_mod_cast hx2))).2
  have hhigh := (abs_le.mp (hθ q a hq0 ha (2 * X : ℕ)
    (by exact_mod_cast (show 2 ≤ 2 * X by omega)))).1
  rw [Nat.floor_natCast] at hlow hhigh
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at hhigh
  apply extract_primes q X a hx2
  linarith only [hgap, hlow, hhigh]

end GN06.Segments.Gate.TreeBuild
