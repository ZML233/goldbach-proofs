import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic

/- SignBStatements -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/Statements.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
License in the repository LICENSE.
Reorganized for this project with explicit dependencies and resource limits,
and updated for the pinned compiler and library.
-/

/-
char2-chowla-twin-primes
Copyright (c) 2026 Zach Conn (zpconn).
Original attribution at https://github.com/zpconn/char2-chowla-twin-primes/blob/db019c0/NOTICE
Licensed under the Apache License, Version 2.0.

This repository incorporates verbatim definitions in `lean/Statements.lean` (§0) and
`lean/Control.lean` (`theorem_1_1`) from:

  LeanEval (`leanprover/lean-eval`, commit 063acb7),
  `LeanEval/NumberTheory/ChowlaAndTwinPrimeOverFqT.lean`,
  originating from `ImperialCollegeLondon/AnnalsChallenge` (v1.0.0, commit e32eb14),
  `AnnalsChallenge/AnnalsOfMathematics/2022-196-2-ChowlaAndTwinPrimeOverFqT.lean`.
  Copyright (c) 2026 Thomas Browning. Licensed under the Apache License, Version 2.0.

This repository also adapts characteristic-agnostic `Stacks` étale-cohomology bridge
utilities under `lean/Lib/Etale/` from:

  AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
  Copyright (c) 2026 Axiom Math. Licensed under the Apache License, Version 2.0.
-/

/-!
# Fixed-`q` Chowla and quantitative twin primes over `𝔽_q[T]` in characteristic 2

Shared definitions (§0–§1) and definition checks (§3). The public theorem declarations
of §2 live in `main.lean`, and the syntactic comparison against LeanEval's `theorem_1_1`
lives in `lean/Control.lean`.
-/


namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid

open scoped Asymptotics Polynomial

/-! ## §0. Definitions from LeanEval (verbatim)

From here to the definition of `𝔖_q`, the text is lines 29–105 of
`LeanEval/NumberTheory/ChowlaAndTwinPrimeOverFqT.lean` (leanprover/lean-eval, 063acb7), unchanged.
That file is `AnnalsChallenge/AnnalsOfMathematics/2022-196-2-ChowlaAndTwinPrimeOverFqT.lean`
(ImperialCollegeLondon/AnnalsChallenge, v1.0.0, e32eb14):
Copyright (c) 2026 Thomas Browning. Released under Apache 2.0 license. Authors: Thomas Browning. -/

variable {F : Type*} [Field F]

set_option maxHeartbeats 4000000 in
/-- `|F[T]/(f)| = |F| ^ deg(f)`; see Equation (1.1) in the paper. -/
theorem cardQuot_span_eq_pow_natDegree {f : F[X]} (hf : f ≠ 0) :
    (Ideal.span {f}).cardQuot = Nat.card F ^ f.natDegree := by
  have : FiniteDimensional F (F[X] ⧸ Ideal.span {f}) := (AdjoinRoot.powerBasis hf).finite
  rw [Submodule.cardQuot_apply, ← finrank_quotient_span_eq_natDegree]
  exact Module.natCard_eq_pow_finrank

variable [Finite F]

/-- `|F[T]/(f)|` defines a norm on `F[T]`; see Equation (1.1) in the paper. -/
noncomputable def ringNorm : RingNorm (F[X])  := {
  toFun f := (Ideal.span {f}).cardQuot, add_le' f g := by
    norm_cast
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hfg : f + g = 0
    · simp [hfg]
    grw [cardQuot_span_eq_pow_natDegree hf, cardQuot_span_eq_pow_natDegree hg,
      cardQuot_span_eq_pow_natDegree hfg, Polynomial.natDegree_add_le f g, max_def]
    · split_ifs
      · apply self_le_add_left
      · apply self_le_add_right
    · exact Nat.card_pos
  map_zero' := by simp
  neg' := by simp
  mul_le' f g := by
    norm_cast
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    have hfg : f * g ≠ 0 := mul_ne_zero hf hg
    rw [cardQuot_span_eq_pow_natDegree hf, cardQuot_span_eq_pow_natDegree hg,
      cardQuot_span_eq_pow_natDegree hfg, Polynomial.natDegree_mul hf hg, pow_add]
  eq_zero_of_map_eq_zero' f hf := by
    contrapose! hf
    rw [cardQuot_span_eq_pow_natDegree hf, Nat.cast_ne_zero]
    exact pow_ne_zero _ Nat.card_pos.ne'
}

/-- The norm of `f ∈ F[T]` is defined to be `|F[T]/(f)|`; see Equation (1.1) in the paper. -/
noncomputable instance : NormedCommRing (F[X]) where
  __ := ringNorm.toNormedRing
  mul_comm := mul_comm

set_option maxHeartbeats 4000000 in
/-- The norm of `f ∈ F[T]` is defined to be `|F[T]/(f)|`; see Equation (1.1) in the paper. -/
theorem norm_eq_cardQuot (f : F[X]) : ‖f‖ = (Ideal.span {f}).cardQuot := by
  rfl

set_option maxHeartbeats 4000000 in
/-- The norm of a nonzero `f ∈ F[T]` is `|F| ^ deg(f)`; see Equation (1.1) in the paper. -/
theorem norm_eq_pow_natDegree {f : F[X]} (hf : f ≠ 0) : ‖f‖ = Nat.card F ^ f.natDegree := by
  rw [norm_eq_cardQuot, cardQuot_span_eq_pow_natDegree hf, Nat.cast_pow]

variable (F) in
/-- The primes of a polynomial ring are the monic irreducibles;
see the sentence after Equation (1.4) in the paper. -/
def primes : Set F[X] :=
  {P : F[X] | P.Monic ∧ Irreducible P}

/-- The norm on `F[T]` can be applied to the primes of `F[T]`. -/
noncomputable instance : Norm (primes F) where
  norm := fun ⟨P, _, _⟩ ↦ ‖P‖

open Classical in
/-- The real-valued indicator function associated to a predicate;
see Equation (1.4) in the paper. -/
noncomputable def indicator (pred : Prop) : ℝ := if pred then 1 else 0

open Classical in
/-- The Hardy-Littlewood constant associated to prime tuples of the form `{f, f + h}`;
see Equation (1.4) in the paper. -/
noncomputable def 𝔖_q (h : F[X]) : ℝ :=
  ∏' P : primes F, (1 - ‖P‖⁻¹ - ‖P‖⁻¹ * indicator (¬ (P : F[X]) ∣ h)) / (1 - ‖P‖⁻¹) ^ 2

/-! ## §1. The three new definitions -/

variable (F) in
/-- The set `ℳ_n` of monic polynomials of degree `n` in `F[T]`.
This is the predicate Mathlib uses for the same set in `Polynomial.monicEquivDegreeLT`. -/
def monicOfDegree (n : ℕ) : Set F[X] :=
  {f : F[X] | f.Monic ∧ f.natDegree = n}

open Classical in
/-- The polynomial von Mangoldt function: `vonMangoldt(f) = deg P` if `f = P ^ m` for a monic irreducible
`P` and an integer `m ≥ 1`, and `vonMangoldt(f) = 0` otherwise.
Such a `P` is unique when it exists; see `vonMangoldt_prime_pow`. -/
noncomputable def vonMangoldt (f : F[X]) : ℕ :=
  if hf : ∃ P ∈ primes F, ∃ m : ℕ, 1 ≤ m ∧ f = P ^ m then hf.choose.natDegree else 0



/-- The lower bound `4 (2k)^(4k) / (2k - 1)^(4k - 2)` on `q` in Part 1.
The exponent `4 * k - 2` is a subtraction of natural numbers, which is exact for `k ≥ 1`. -/
noncomputable def chowlaThreshold (k : ℕ) : ℝ :=
  4 * (2 * (k : ℝ)) ^ (4 * k) / (2 * (k : ℝ) - 1) ^ (4 * k - 2)

/-! ## §3. Checks on the definitions

Each declaration is a fact that has to hold if the definitions mean what the statement says. -/

section Checks

set_option maxHeartbeats 4000000 in
/-- `ℳ_n` is finite, so each `∑' f : monicOfDegree F n, _` in §2 is a finite sum. -/
theorem monicOfDegree_finite (n : ℕ) : (monicOfDegree F n).Finite := by
  have h₁ : Finite (Polynomial.degreeLT F n) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv F n).symm.toEquiv
  have h₂ : Finite {p : F[X] // p.Monic ∧ p.natDegree = n} :=
    Finite.of_equiv _ (Polynomial.monicEquivDegreeLT n).symm
  exact Set.finite_coe_iff.mp h₂

omit [Finite F] in
set_option maxHeartbeats 4000000 in
/-- `vonMangoldt(P ^ m) = deg P` for a monic irreducible `P` and an integer `m ≥ 1`. -/
theorem vonMangoldt_prime_pow {P : F[X]} (hP : P ∈ primes F) {m : ℕ} (hm : 1 ≤ m) :
    vonMangoldt (P ^ m) = P.natDegree := by
  have h : ∃ Q ∈ primes F, ∃ l : ℕ, 1 ≤ l ∧ P ^ m = Q ^ l := ⟨P, hP, m, hm, rfl⟩
  obtain ⟨hQ, l, hl, hPQ⟩ := h.choose_spec
  have hdvd : h.choose ∣ P ^ m :=
    (dvd_pow_self h.choose (by omega)).trans (dvd_of_eq hPQ.symm)
  have hQP : h.choose = P :=
    Polynomial.eq_of_monic_of_associated hQ.1 hP.1
      (hQ.2.associated_of_dvd hP.2 (hQ.2.prime.dvd_of_dvd_pow hdvd))
  simp only [vonMangoldt, h, ↓reduceDIte]
  exact congrArg Polynomial.natDegree hQP

omit [Finite F] in
set_option maxHeartbeats 4000000 in
/-- `vonMangoldt(f) = 0` unless `f = P ^ m` for a monic irreducible `P` and an integer `m ≥ 1`. -/
theorem vonMangoldt_eq_zero {f : F[X]}
    (hf : ¬ ∃ P ∈ primes F, ∃ m : ℕ, 1 ≤ m ∧ f = P ^ m) : vonMangoldt f = 0 := by
  simp only [vonMangoldt, hf, ↓reduceDIte]

omit [Finite F] in
set_option maxHeartbeats 4000000 in
/-- `μ(f) = (-1) ^ r` if `f` is a product of `r` distinct monic irreducible polynomials. -/
theorem moebius_prod_primes (s : Finset (primes F)) :
    moebius (∏ P ∈ s, (P : F[X])) = (-1) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert Q s hQ ih =>
    have hrel : IsRelPrime (Q : F[X]) (∏ P ∈ s, (P : F[X])) := by
      refine Q.2.2.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hQ ?_
      obtain ⟨P, hPs, hQP⟩ := Q.2.2.prime.exists_mem_finset_dvd hdvd
      have hEq : (Q : F[X]) = P :=
        Polynomial.eq_of_monic_of_associated Q.2.1 P.2.1 (Q.2.2.associated_of_dvd P.2.2 hQP)
      rwa [Subtype.ext hEq]
    rw [Finset.prod_insert hQ, Finset.card_insert_of_notMem hQ, pow_succ', hrel.moebius_mul, ih,
      Q.2.2.moebius_eq]

omit [Finite F] in
set_option maxHeartbeats 4000000 in
/-- `μ(f) = 0` if the monic polynomial `f` is not a product of distinct monic irreducible
polynomials. -/
theorem moebius_eq_zero_of_not_prod_primes {f : F[X]} (hf : f.Monic)
    (h : ¬ ∃ s : Finset (primes F), f = ∏ P ∈ s, (P : F[X])) : moebius f = 0 := by
  classical
  refine moebius_of_not_squarefree fun hsq ↦ h ?_
  have hnd : (normalizedFactors f).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hsq
  have hmem : ∀ x ∈ (normalizedFactors f).toFinset, x ∈ primes F := fun x hx ↦ by
    rw [Multiset.mem_toFinset] at hx
    refine ⟨?_, irreducible_of_normalized_factor x hx⟩
    rw [← normalize_normalized_factor x hx]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor x hx).ne_zero
  refine ⟨(normalizedFactors f).toFinset.subtype (· ∈ primes F), ?_⟩
  rw [Finset.prod_subtype_eq_prod_filter (fun x ↦ x), Finset.filter_true_of_mem hmem,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
    Multiset.map_id', prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

set_option maxHeartbeats 4000000 in
/-- The Euler factor of `𝔖_q` at a prime `P ∣ h` of norm `x = |P| > 1` is `|P| / (|P| - 1)`. -/
theorem eulerFactor_of_dvd {x : ℝ} (hx : 1 < x) {pred : Prop} (h : ¬ pred) :
    (1 - x⁻¹ - x⁻¹ * indicator pred) / (1 - x⁻¹) ^ 2 = x / (x - 1) := by
  have h0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hxy : x * x⁻¹ = 1 := mul_inv_cancel₀ h0
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy : 1 - x⁻¹ ≠ 0 := by
    intro hy
    have hinv : x⁻¹ = 1 := by linarith
    rw [hinv, mul_one] at hxy
    linarith
  simp only [indicator, h, ↓reduceIte]
  rw [div_eq_div_iff (pow_ne_zero 2 hy) h1]
  linear_combination (1 - x⁻¹) * hxy

set_option maxHeartbeats 4000000 in
/-- The Euler factor of `𝔖_q` at a prime `P ∤ h` of norm `x = |P| > 1` is
`1 - 1 / (|P| - 1) ^ 2`. -/
theorem eulerFactor_of_not_dvd {x : ℝ} (hx : 1 < x) {pred : Prop} (h : pred) :
    (1 - x⁻¹ - x⁻¹ * indicator pred) / (1 - x⁻¹) ^ 2 = 1 - 1 / (x - 1) ^ 2 := by
  have h0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hxy : x * x⁻¹ = 1 := mul_inv_cancel₀ h0
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hw : (x - 1) * (x - 1)⁻¹ = 1 := mul_inv_cancel₀ h1
  have hy : 1 - x⁻¹ ≠ 0 := by
    intro hy
    have hinv : x⁻¹ = 1 := by linarith
    rw [hinv, mul_one] at hxy
    linarith
  simp only [indicator, h, ↓reduceIte]
  rw [one_div, ← inv_pow, div_eq_iff (pow_ne_zero 2 hy)]
  linear_combination
    ((x - 1)⁻¹ * (1 - x⁻¹) + x⁻¹) * (x⁻¹ * hw - (x - 1)⁻¹ * hxy)

set_option maxHeartbeats 4000000 in
/-- A prime `P` of `F[T]` has norm `|P| > 1`. -/
theorem one_lt_norm_primes (P : primes F) : 1 < ‖P‖ := by
  obtain ⟨P, hmonic, hirr⟩ := P
  change 1 < ‖P‖
  rw [norm_eq_pow_natDegree hmonic.ne_zero]
  have hcard : (1 : ℝ) < Nat.card F := by exact_mod_cast Finite.one_lt_card
  exact one_lt_pow₀ hcard hirr.natDegree_pos.ne'

open Classical in
set_option maxHeartbeats 4000000 in
/-- `𝔖_q(h)` in the form written in Part 2: the factor at `P` is `|P| / (|P| - 1)` if `P ∣ h` and
`1 - 1 / (|P| - 1) ^ 2` if `P ∤ h`. For `h ≠ 0` only finitely many `P` divide `h`, so this is
`∏_{P ∣ h} |P| / (|P| - 1) * ∏_{P ∤ h} (1 - 1 / (|P| - 1) ^ 2)`. -/
theorem 𝔖_q_eq (h : F[X]) :
    𝔖_q h =
      ∏' P : primes F, if (P : F[X]) ∣ h then ‖P‖ / (‖P‖ - 1) else 1 - 1 / (‖P‖ - 1) ^ 2 := by
  unfold 𝔖_q
  refine tprod_congr fun P ↦ ?_
  have hP : 1 < ‖P‖ := one_lt_norm_primes P
  split_ifs with hdvd
  · exact eulerFactor_of_dvd hP (not_not.mpr hdvd)
  · exact eulerFactor_of_not_dvd hP hdvd

end Checks

end ChowlaAndTwinPrimeOverFqT
end

/- SignBSeries -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/SingularSeries.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for this project with explicit dependencies and resource limits,
and updated for the pinned compiler and library.
-/

/-!
# Convergence and positivity of the Hardy–Littlewood singular series `𝔖_q(h)`

Proves unconditionally (for any finite field `F` and nonzero `h : F[X]`):
* `𝔖_q_multipliable`: the Euler product defining `𝔖_q h` converges (`Multipliable`);
* `singularSeries_pos_of_three_le_card`: `𝔖_q h > 0` whenever `3 ≤ Nat.card F`;
* `singularSeries_pos_char_two_proof`: `𝔖_q h > 0` for `𝔽_{2^a}[T]` with `2 ^ a ≥ 2 ^ 19`.
-/


namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Polynomial

section SingularSeries

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
set_option maxHeartbeats 4000000 in
/-- Every prime `P ∈ primes F` is nonzero and has `natDegree ≥ 1`. -/
lemma primes_ne_zero (P : primes F) : (P : F[X]) ≠ 0 :=
  P.2.1.ne_zero

omit [Finite F] in
set_option maxHeartbeats 4000000 in
lemma primes_natDegree_pos (P : primes F) : 0 < (P : F[X]).natDegree :=
  P.2.2.natDegree_pos

set_option maxHeartbeats 4000000 in
/-- The set of primes of degree `d` is finite and has cardinality at most `(Nat.card F) ^ d`. -/
lemma primes_of_natDegree_finite (d : ℕ) :
    ({P : primes F | (P : F[X]).natDegree = d}).Finite := by
  have hsub : Subtype.val '' {P : primes F | (P : F[X]).natDegree = d} ⊆ monicOfDegree F d := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨P.2.1, hP⟩
  exact ((monicOfDegree_finite d).subset hsub).of_finite_image Subtype.val_injective.injOn

omit [Finite F] in
set_option maxHeartbeats 4000000 in
lemma card_monicOfDegree_eq (d : ℕ) :
    Nat.card (monicOfDegree F d) = Nat.card F ^ d := by
  have e₁ : monicOfDegree F d ≃ Polynomial.degreeLT F d := Polynomial.monicEquivDegreeLT d
  have e₂ : Polynomial.degreeLT F d ≃ (Fin d → F) := (Polynomial.degreeLTEquiv F d).toEquiv
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_pi]
  simp

set_option maxHeartbeats 4000000 in
lemma ncard_primes_of_natDegree_le (d : ℕ) :
    Set.ncard {P : primes F | (P : F[X]).natDegree = d} ≤ Nat.card F ^ d := by
  have hfin : (monicOfDegree F d).Finite := monicOfDegree_finite d
  have hsub : Subtype.val '' {P : primes F | (P : F[X]).natDegree = d} ⊆ monicOfDegree F d := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨P.2.1, hP⟩
  calc Set.ncard {P : primes F | (P : F[X]).natDegree = d}
      = Set.ncard (Subtype.val '' {P : primes F | (P : F[X]).natDegree = d}) :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ Set.ncard (monicOfDegree F d) := Set.ncard_le_ncard hsub hfin
    _ = Nat.card (monicOfDegree F d) := Set.ncard_def _
    _ = Nat.card F ^ d := card_monicOfDegree_eq d

omit [Finite F] in
set_option maxHeartbeats 4000000 in
/-- Only finitely many primes `P : primes F` divide a nonzero polynomial `h`. -/
lemma finite_primes_dvd {h : F[X]} (hh : h ≠ 0) :
    ({P : primes F | (P : F[X]) ∣ h}).Finite := by
  classical
  have hsub : Subtype.val '' {P : primes F | (P : F[X]) ∣ h} ⊆
      ↑(normalizedFactors h).toFinset := by
    rintro _ ⟨P, hP, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    obtain ⟨Q, hQmem, hPQ⟩ := exists_mem_normalizedFactors_of_dvd hh P.2.2 hP
    have hQmonic : Q.Monic := by
      rw [← normalize_normalized_factor Q hQmem]
      exact Polynomial.monic_normalize (irreducible_of_normalized_factor Q hQmem).ne_zero
    have hEq : (P : F[X]) = Q := Polynomial.eq_of_monic_of_associated P.2.1 hQmonic hPQ
    rwa [hEq]
  exact ((normalizedFactors h).toFinset.finite_toSet.subset hsub).of_finite_image
    Subtype.val_injective.injOn

set_option maxHeartbeats 4000000 in
/-- For any `P : primes F`, `2 ≤ ‖P‖` and `1 / (‖P‖ - 1)^2 ≤ 4 / ‖P‖^2`. -/
lemma two_le_norm_primes (P : primes F) : (2 : ℝ) ≤ ‖P‖ := by
  have hcard : 2 ≤ Nat.card F := Finite.one_lt_card
  have hdeg : 1 ≤ (P : F[X]).natDegree := primes_natDegree_pos P
  change (2 : ℝ) ≤ ‖(P : F[X])‖
  rw [norm_eq_pow_natDegree (primes_ne_zero P)]
  have h1 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hcard
  have h2 : (Nat.card F : ℝ) ^ 1 ≤ (Nat.card F : ℝ) ^ (P : F[X]).natDegree :=
    pow_le_pow_right₀ (by linarith) hdeg
  rw [pow_one] at h2
  exact h1.trans h2

set_option maxHeartbeats 4000000 in
lemma inv_norm_sub_one_sq_le (P : primes F) :
    (1 : ℝ) / (‖P‖ - 1) ^ 2 ≤ 4 / ‖P‖ ^ 2 := by
  have h2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hpos1 : 0 < ‖P‖ - 1 := by linarith
  have hpos2 : 0 < ‖P‖ := by linarith
  have hhalf : ‖P‖ / 2 ≤ ‖P‖ - 1 := by linarith
  have hsq : (‖P‖ / 2) ^ 2 ≤ (‖P‖ - 1) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hpos1) (sq_pos_of_pos hpos2)]
  nlinarith

set_option maxHeartbeats 4000000 in
/-- Summability of `1 / ‖P‖^2` over all primes `P : primes F`. -/
lemma summable_inv_norm_sq_primes :
    Summable fun P : primes F ↦ (1 : ℝ) / ‖P‖ ^ 2 := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card F))
  have hqpos : 0 < q := by linarith
  have hqinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : Summable fun d : ℕ ↦ (q⁻¹) ^ d :=
    summable_geometric_of_lt_one (by positivity) hqinv_lt
  refine summable_of_sum_le (c := ∑' d : ℕ, (q⁻¹) ^ d) (fun P ↦ by positivity) fun s ↦ ?_
  classical
  set N := s.sup (fun P : primes F ↦ (P : F[X]).natDegree) + 1
  have hdecomp : ∑ P ∈ s, (1 : ℝ) / ‖P‖ ^ 2 =
      ∑ d ∈ Finset.range N, ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        (1 : ℝ) / ‖P‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : primes F ↦ (P : F[X]).natDegree)
      (t := Finset.range N)]
    intro P hP
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun P : primes F ↦ (P : F[X]).natDegree) hP)
  rw [hdecomp]
  have hstep : ∀ d ∈ Finset.range N,
      ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d), (1 : ℝ) / ‖P‖ ^ 2 ≤
        (q⁻¹) ^ d := by
    intro d _
    have hconst : ∀ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        (1 : ℝ) / ‖P‖ ^ 2 = 1 / (q ^ d) ^ 2 := by
      intro P hP
      have hdeg : (P : F[X]).natDegree = d := (Finset.mem_filter.mp hP).2
      change (1 : ℝ) / ‖(P : F[X])‖ ^ 2 = 1 / (q ^ d) ^ 2
      rw [norm_eq_pow_natDegree (primes_ne_zero P), hdeg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card ≤
        Nat.card F ^ d := by
      have hsub : (↑(s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)) : Set (primes F)) ⊆
          {P : primes F | (P : F[X]).natDegree = d} := by
        intro P hP
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).2
      calc (s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card
          = Set.ncard (↑(s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)) : Set (primes F)) :=
            (Set.ncard_coe_finset _).symm
        _ ≤ Set.ncard {P : primes F | (P : F[X]).natDegree = d} :=
            Set.ncard_le_ncard hsub (primes_of_natDegree_finite d)
        _ ≤ Nat.card F ^ d := ncard_primes_of_natDegree_le d
    have hcard_real : ((s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card : ℝ) ≤ q ^ d := by
      simp only [q]
      exact_mod_cast hcard_le
    calc ((s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card : ℝ) * (1 / (q ^ d) ^ 2)
        ≤ q ^ d * (1 / (q ^ d) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = (q⁻¹) ^ d := by
          rw [inv_pow]
          field_simp [pow_ne_zero d hqpos.ne']
  calc ∑ d ∈ Finset.range N,
        ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d), (1 : ℝ) / ‖P‖ ^ 2
      ≤ ∑ d ∈ Finset.range N, (q⁻¹) ^ d := Finset.sum_le_sum hstep
    _ ≤ ∑' d : ℕ, (q⁻¹) ^ d := hgeom.sum_le_tsum _ (fun _ _ ↦ by positivity)

set_option maxHeartbeats 4000000 in
/-- Summability of `1 / (‖P‖ - 1)^2` over all primes `P : primes F`. -/
lemma summable_inv_norm_sub_one_sq_primes :
    Summable fun P : primes F ↦ (1 : ℝ) / (‖P‖ - 1) ^ 2 := by
  refine (summable_inv_norm_sq_primes.mul_left 4).of_nonneg_of_le (fun P ↦ by positivity) fun P ↦ ?_
  calc (1 : ℝ) / (‖P‖ - 1) ^ 2 ≤ 4 / ‖P‖ ^ 2 := inv_norm_sub_one_sq_le P
    _ = 4 * ((1 : ℝ) / ‖P‖ ^ 2) := by ring

open Classical in
/-- The Euler factor function appearing in `𝔖_q h`. -/
noncomputable def singularFactor (h : F[X]) (P : primes F) : ℝ :=
  (1 - ‖P‖⁻¹ - ‖P‖⁻¹ * indicator (¬ (P : F[X]) ∣ h)) / (1 - ‖P‖⁻¹) ^ 2

open Classical in
set_option maxHeartbeats 4000000 in
lemma singularFactor_eq_ite (h : F[X]) (P : primes F) :
    singularFactor h P =
      if (P : F[X]) ∣ h then ‖P‖ / (‖P‖ - 1) else 1 - 1 / (‖P‖ - 1) ^ 2 := by
  unfold singularFactor
  have hP : 1 < ‖P‖ := one_lt_norm_primes P
  split_ifs with hdvd
  · exact eulerFactor_of_dvd hP (not_not.mpr hdvd)
  · exact eulerFactor_of_not_dvd hP hdvd

set_option maxHeartbeats 4000000 in
lemma summable_log_singularFactor {h : F[X]} (hh : h ≠ 0) :
    Summable fun P : primes F ↦ Real.log (singularFactor h P) := by
  have hsum_neg : Summable fun P : primes F ↦ -((1 : ℝ) / (‖P‖ - 1) ^ 2) :=
    summable_inv_norm_sub_one_sq_primes.neg
  have hlog : Summable fun P : primes F ↦ Real.log (1 + -((1 : ℝ) / (‖P‖ - 1) ^ 2)) :=
    Real.summable_log_one_add_of_summable hsum_neg
  refine hlog.congr_cofinite ?_
  have hfin : ({P : primes F | (P : F[X]) ∣ h}).Finite := finite_primes_dvd hh
  filter_upwards [hfin.compl_mem_cofinite] with P hP
  have hndvd : ¬ (P : F[X]) ∣ h := hP
  rw [singularFactor_eq_ite]
  simp [hndvd, sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
lemma singularFactor_pos_of_two_lt_norm (h : F[X]) (P : primes F) (hnorm : 2 < ‖P‖) :
    0 < singularFactor h P := by
  rw [singularFactor_eq_ite]
  split_ifs
  · exact div_pos (by linarith) (by linarith)
  · have h1 : (1 : ℝ) < (‖P‖ - 1) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) / (‖P‖ - 1) ^ 2 < 1 := (div_lt_one (by linarith)).mpr h1
    linarith

set_option maxHeartbeats 4000000 in
lemma eventually_singularFactor_pos (h : F[X]) :
    ∀ᶠ P : primes F in cofinite, 0 < singularFactor h P := by
  have hfin : ({P : primes F | (P : F[X]).natDegree = 1}).Finite := primes_of_natDegree_finite 1
  filter_upwards [hfin.compl_mem_cofinite] with P hP
  apply singularFactor_pos_of_two_lt_norm
  have hdeg_pos : 0 < (P : F[X]).natDegree := primes_natDegree_pos P
  have hdeg_ge : 2 ≤ (P : F[X]).natDegree := by
    have hne : (P : F[X]).natDegree ≠ 1 := hP
    omega
  have hcard : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  change (2 : ℝ) < ‖(P : F[X])‖
  rw [norm_eq_pow_natDegree (primes_ne_zero P)]
  have hpow : (Nat.card F : ℝ) ^ 2 ≤ (Nat.card F : ℝ) ^ (P : F[X]).natDegree :=
    pow_le_pow_right₀ (by linarith) hdeg_ge
  nlinarith

open Classical in
set_option maxHeartbeats 4000000 in
/-- The product defining `𝔖_q(h)` converges for every nonzero `h ∈ F[T]`. -/
theorem 𝔖_q_multipliable_proof {h : F[X]} (hh : h ≠ 0) :
    Multipliable fun P : primes F ↦
      (1 - ‖P‖⁻¹ - ‖P‖⁻¹ * indicator (¬ (P : F[X]) ∣ h)) / (1 - ‖P‖⁻¹) ^ 2 :=
  Real.multipliable_of_summable_log' (eventually_singularFactor_pos h)
    (summable_log_singularFactor hh)

set_option maxHeartbeats 4000000 in
/-- Whenever `3 ≤ |F|`, every prime has `‖P‖ ≥ 3 > 2`, hence `𝔖_q h > 0` for all `h ≠ 0`. -/
theorem singularSeries_pos_of_three_le_card (hF : 3 ≤ Nat.card F) {h : F[X]} (hh : h ≠ 0) :
    0 < 𝔖_q h := by
  have hpos : ∀ P : primes F, 0 < singularFactor h P := by
    intro P
    apply singularFactor_pos_of_two_lt_norm
    have hcard : (3 : ℝ) ≤ Nat.card F := by exact_mod_cast hF
    have hdeg : 1 ≤ (P : F[X]).natDegree := primes_natDegree_pos P
    change (2 : ℝ) < ‖(P : F[X])‖
    rw [norm_eq_pow_natDegree (primes_ne_zero P)]
    have hpow : (Nat.card F : ℝ) ^ 1 ≤ (Nat.card F : ℝ) ^ (P : F[X]).natDegree :=
      pow_le_pow_right₀ (by linarith) hdeg
    linarith
  have heq : 𝔖_q h = Real.exp (∑' P : primes F, Real.log (singularFactor h P)) :=
    (Real.rexp_tsum_eq_tprod hpos (summable_log_singularFactor hh)).symm
  rw [heq]
  exact Real.exp_pos _

set_option maxHeartbeats 4000000 in
/-- **Part 2, positivity of the singular series** for `𝔽_{2^a}[T]` (`2 ^ a ≥ 2 ^ 19`). -/
theorem singularSeries_pos_char_two_proof {a : ℕ} (hq : (2 : ℕ) ^ a ≥ 2 ^ 19)
    (h : (GaloisField 2 a)[X]) (hh : h ≠ 0) : 𝔖_q h > 0 := by
  have ha : a ≠ 0 := by
    intro h0
    subst h0
    norm_num at hq
  have hcard : Nat.card (GaloisField 2 a) = 2 ^ a := GaloisField.card 2 a ha
  apply singularSeries_pos_of_three_le_card _ hh
  rw [hcard]
  omega

end SingularSeries

end ChowlaAndTwinPrimeOverFqT
end
