import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Mobius

/-
SPDX-License-Identifier: Apache-2.0
Square divisors, residue classes and the uniform bound on the tail.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaLiouvilleSquareSieveAndTauSquaredTail proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Square
open Polynomial Finset
open scoped Classical
noncomputable section

def antiDiff (m : ℕ) : ℝ :=
  (3 * (m : ℝ) ^ 2 + 9 * (m : ℝ) + 9) / (2 * (3 : ℝ) ^ m)

lemma antiDiff_step (m : ℕ) :
    antiDiff m - antiDiff (m + 1) = ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) := by
  unfold antiDiff
  rw [zpow_neg, zpow_natCast]
  have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
  have h3' : (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ m * 3 := pow_succ (3 : ℝ) m
  rw [h3']
  push_cast
  field_simp [h3]
  ring

lemma series_eq_sub_antiDiff (U : ℕ) :
    (Finset.range (U + 1)).sum
      (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) =
      9 / 2 - antiDiff (U + 1) := by
  induction U with
  | zero =>
    simp [antiDiff]
    norm_num
  | succ U ih =>
    rw [Finset.sum_range_succ, ih, ← antiDiff_step (U + 1)]
    ring

lemma conjunct2a (U : ℕ) :
    (Finset.range (U + 1)).sum
      (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) ≤ 9 / 2 := by
  rw [series_eq_sub_antiDiff]
  have hpos : 0 ≤ antiDiff (U + 1) := by
    unfold antiDiff
    positivity
  linarith

lemma geom_three_inv_sum_le (K : ℕ) :
    (Finset.range K).sum (fun j => (3 : ℝ) ^ (-(j : ℤ))) ≤ 3 / 2 := by
  have heq : ∀ K : ℕ, (Finset.range K).sum (fun j => (3 : ℝ) ^ (-(j : ℤ))) =
      3 / 2 - (3 / 2) * (3 : ℝ) ^ (-(K : ℤ)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep : (3 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) = (3 : ℝ) ^ (-(K : ℤ)) * (3 : ℝ)⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_neg_one]
      rw [hstep]
      ring
  rw [heq K]
  have hnn : 0 ≤ (3 / 2 : ℝ) * (3 : ℝ) ^ (-(K : ℤ)) := by positivity
  linarith

omit [DecidableEq 𝕂] in
lemma q_inv_pow (m : ℕ) :
    (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) ≤ (3 : ℝ) ^ (-(m : ℤ)) := by
  rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_left₀ (by norm_num) (card_real 𝕂) _)

lemma q_series (U : ℕ) :
    (Finset.range (U + 1)).sum
      (fun m => ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ))) ≤ 9 / 2 := by
  exact le_trans (Finset.sum_le_sum (fun m _ =>
    mul_le_mul_of_nonneg_left (q_inv_pow (𝕂 := 𝕂) m) (sq_nonneg _))) (conjunct2a U)

lemma conjunct2b (N u : ℕ) (C₀ δ₀ : ℝ) (hC₀ : 0 ≤ C₀) (hδ₀ : 0 < δ₀) (hu : 4 * u ≤ N / 2) :
    (Finset.range (2 * u + 1)).sum
      (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) *
        (Fintype.card 𝕂 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ))))) ≤
      (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) := by
  have hterm : ∀ m ∈ Finset.range (2 * u + 1),
      C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) *
        (Fintype.card 𝕂 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ)))) ≤
      C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) *
        (Fintype.card 𝕂 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have h4m : 4 * m ≤ N := by omega
    have h4mr : 4 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4m
    have hexp : -(δ₀ * ((N : ℝ) - 2 * (m : ℝ))) ≤ -((δ₀ / 2) * (N : ℝ)) := by nlinarith
    have hpow : (Fintype.card 𝕂 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ)))) ≤
        (Fintype.card 𝕂 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le hexp
    have hnn : 0 ≤ C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) := by positivity
    exact mul_le_mul_of_nonneg_left hpow hnn
  calc
    (Finset.range (2 * u + 1)).sum
        (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) *
          (Fintype.card 𝕂 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ)))))
      ≤ (Finset.range (2 * u + 1)).sum
        (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)) *
          (Fintype.card 𝕂 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) := Finset.sum_le_sum hterm
    _ = ((Finset.range (2 * u + 1)).sum
          (fun m => ((m + 1 : ℝ) ^ 2) * (Fintype.card 𝕂 : ℝ) ^ (-(m : ℤ)))) *
        (C₀ * (Fintype.card 𝕂 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
    _ ≤ (9 / 2) * (C₀ * (Fintype.card 𝕂 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) := by
          exact mul_le_mul_of_nonneg_right (q_series (𝕂 := 𝕂) (2 * u)) (by positivity)
    _ = (9 / 2) * C₀ * (Fintype.card 𝕂 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) := by ring

def polyOfVec {d : ℕ} (c : Fin d → 𝕂) : (Polynomial 𝕂) :=
  ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
lemma coeff_polyOfVec_lt {d : ℕ} (c : Fin d → 𝕂) (i : Fin d) :
    (polyOfVec c).coeff (i : ℕ) = c i := by
  unfold polyOfVec
  change (Polynomial.lcoeff 𝕂 (i : ℕ)) (∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) = c i
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul]
  · intro j _ hji
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
lemma coeff_polyOfVec_ge {d : ℕ} (c : Fin d → 𝕂) {k : ℕ} (hk : d ≤ k) :
    (polyOfVec c).coeff k = 0 := by
  unfold polyOfVec
  change (Polynomial.lcoeff 𝕂 k) (∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : k ≠ (j : ℕ) := by omega
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

lemma degree_polyOfVec_lt {d : ℕ} (c : Fin d → 𝕂) :
    (polyOfVec c).degree < (d : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  exact coeff_polyOfVec_ge c hk

lemma polyOfVec_injective (d : ℕ) :
    Function.Injective (polyOfVec (𝕂 := 𝕂) (d := d)) := by
  intro c₁ c₂ h
  funext i
  rw [← coeff_polyOfVec_lt c₁ i, ← coeff_polyOfVec_lt c₂ i, h]

def monicDeg (d : ℕ) : Finset (Polynomial 𝕂) :=
  Finset.univ.image (fun c : Fin d → 𝕂 => Polynomial.X ^ d + polyOfVec c)

lemma mem_monicDeg {d : ℕ} {p : (Polynomial 𝕂)} :
    p ∈ monicDeg (𝕂 := 𝕂) d ↔ p.Monic ∧ p.natDegree = d := by
  constructor
  · intro hp
    rw [monicDeg, Finset.mem_image] at hp
    obtain ⟨c, _, rfl⟩ := hp
    have hdeg : (polyOfVec c).degree < (Polynomial.X ^ d : (Polynomial 𝕂)).degree := by
      rw [Polynomial.degree_X_pow]
      exact degree_polyOfVec_lt c
    refine ⟨(Polynomial.monic_X_pow d).add_of_left hdeg, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]
  · rintro ⟨hmon, hdeg⟩
    rw [monicDeg, Finset.mem_image]
    refine ⟨fun i : Fin d => p.coeff i, Finset.mem_univ _, ?_⟩
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    by_cases hk : k < d
    · have hne : k ≠ d := by omega
      simp only [hne, ↓reduceIte, zero_add]
      exact coeff_polyOfVec_lt (fun i : Fin d => p.coeff i) ⟨k, hk⟩
    · rw [coeff_polyOfVec_ge _ (by omega), add_zero]
      by_cases heq : k = d
      · subst heq
        simp only [↓reduceIte, ← hdeg]
        exact hmon.leadingCoeff.symm
      · simp only [heq, ↓reduceIte]
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma card_monicDeg (d : ℕ) : (monicDeg (𝕂 := 𝕂) d).card = (Fintype.card 𝕂) ^ d := by
  unfold monicDeg
  rw [Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    exact polyOfVec_injective d (add_left_cancel h)

def monicLe (u : ℕ) : Finset (Polynomial 𝕂) :=
  (Finset.range (u + 1)).biUnion (monicDeg (𝕂 := 𝕂))

lemma mem_monicLe {u : ℕ} {p : (Polynomial 𝕂)} :
    p ∈ monicLe (𝕂 := 𝕂) u ↔ p.Monic ∧ p.natDegree ≤ u := by
  simp only [monicLe, Finset.mem_biUnion, Finset.mem_range, mem_monicDeg]
  constructor
  · rintro ⟨d, hd, hmon, hdeg⟩
    exact ⟨hmon, by omega⟩
  · rintro ⟨hmon, hdeg⟩
    exact ⟨p.natDegree, by omega, hmon, rfl⟩

def monicOf (p : (Polynomial 𝕂)) : (Polynomial 𝕂) :=
  if p = 0 then 0 else p * Polynomial.C (p.leadingCoeff)⁻¹

omit [Fintype 𝕂] [CharP 𝕂 3] in
lemma monicOf_monic {p : (Polynomial 𝕂)} (hp : p ≠ 0) : (monicOf p).Monic := by
  unfold monicOf
  simp only [hp, ↓reduceIte]
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  exact mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)

lemma monicOf_ne_zero {p : (Polynomial 𝕂)} (hp : p ≠ 0) : monicOf p ≠ 0 :=
  (monicOf_monic hp).ne_zero

omit [Fintype 𝕂] [CharP 𝕂 3] in
lemma monicOf_associated (p : (Polynomial 𝕂)) : Associated (monicOf p) p := by
  by_cases hp : p = 0
  · subst hp; simp [monicOf]
  · unfold monicOf
    simp only [hp, ↓reduceIte]
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    let u : (Polynomial 𝕂)ˣ :=
      { val := Polynomial.C p.leadingCoeff
        inv := Polynomial.C p.leadingCoeff⁻¹
        val_inv := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1]
        inv_val := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1] }
    refine ⟨u, ?_⟩
    change p * Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff = p
    rw [mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1, mul_one]

lemma monicOf_dvd_iff {p q : (Polynomial 𝕂)} : monicOf p ∣ q ↔ p ∣ q :=
  (monicOf_associated p).dvd_iff_dvd_left

lemma dvd_monicOf_iff {p q : (Polynomial 𝕂)} : q ∣ monicOf p ↔ q ∣ p :=
  (monicOf_associated p).dvd_iff_dvd_right

omit [Fintype 𝕂] [CharP 𝕂 3] in
lemma monicOf_natDegree (p : (Polynomial 𝕂)) : (monicOf p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp [monicOf]
  · unfold monicOf
    simp only [hp, ↓reduceIte]
    rw [Polynomial.natDegree_mul hp
      (Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))),
      Polynomial.natDegree_C, add_zero]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
lemma monic_eq_of_associated {p q : (Polynomial 𝕂)} (hp : p.Monic) (hq : q.Monic)
    (h : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hlc : q.leadingCoeff = p.leadingCoeff * c := by
    rw [← hu, ← hcu, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  rw [hp.leadingCoeff, hq.leadingCoeff, one_mul] at hlc
  rw [← hu, ← hcu, ← hlc, Polynomial.C_1, mul_one]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
lemma poly_mul_div_cancel_left {d q : (Polynomial 𝕂)} (hd : d ≠ 0) : (d * q) / d = q := by
  have hrem : (d * q) % d = 0 := EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right d q)
  have hdiv := EuclideanDomain.div_add_mod (d * q) d
  rw [hrem, add_zero] at hdiv
  exact mul_left_cancel₀ hd hdiv

lemma poly_mul_div_cancel_right {d q : (Polynomial 𝕂)} (hd : d ≠ 0) : (q * d) / d = q := by
  rw [mul_comm]
  exact poly_mul_div_cancel_left hd

lemma poly_mul_div_of_dvd {a b : (Polynomial 𝕂)} (hb : b ≠ 0) (h : b ∣ a) : b * (a / b) = a := by
  obtain ⟨q, rfl⟩ := h
  rw [poly_mul_div_cancel_left hb]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
lemma monic_of_monic_mul_left {a b : (Polynomial 𝕂)} (ha : a.Monic) (hab : (a * b).Monic) :
    b.Monic := by
  rw [Polynomial.Monic] at hab ⊢
  rw [Polynomial.leadingCoeff_mul, ha.leadingCoeff, one_mul] at hab
  exact hab

lemma monic_div_of_dvd {a b : (Polynomial 𝕂)} (ha : a.Monic) (hb : b.Monic) (h : b ∣ a) :
    (a / b).Monic := by
  have heq : b * (a / b) = a := poly_mul_div_of_dvd hb.ne_zero h
  rw [← heq] at ha
  exact monic_of_monic_mul_left hb ha

lemma poly_exists_squarefree_mul_sq (f : (Polynomial 𝕂)) (hf : f ≠ 0) :
    ∃ s r : (Polynomial 𝕂), Squarefree s ∧ r.Monic ∧ f = s * r ^ 2 := by
  suffices h : ∀ d : ℕ, ∀ f : (Polynomial 𝕂), f ≠ 0 → f.natDegree ≤ d →
      ∃ s r : (Polynomial 𝕂), Squarefree s ∧ r.Monic ∧ f = s * r ^ 2 from
    h f.natDegree f hf le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hf hdeg
    by_cases hsq : Squarefree f
    · exact ⟨f, 1, hsq, Polynomial.monic_one, by ring⟩
    · rw [Squarefree] at hsq
      push Not at hsq
      obtain ⟨g, hgdvd, hgnu⟩ := hsq
      have hg0 : g ≠ 0 := by
        intro h0; subst h0; simp only [zero_mul, zero_dvd_iff] at hgdvd; exact hf hgdvd
      have hgpos : 1 ≤ g.natDegree := by
        by_contra h0
        have hd0 : g.natDegree = 0 := by omega
        have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc0 : g.coeff 0 ≠ 0 := by
          intro hc; rw [hc, Polynomial.C_0] at hgc; exact hg0 hgc
        apply hgnu
        rw [hgc, Polynomial.isUnit_C]
        exact isUnit_iff_ne_zero.mpr hc0
      let g₀ := monicOf g
      have hg₀m : g₀.Monic := monicOf_monic hg0
      have hg₀deg : g₀.natDegree = g.natDegree := monicOf_natDegree g
      have hgdvd' : g₀ ^ 2 ∣ f := by
        rw [sq]
        exact (mul_dvd_mul (monicOf_associated g).dvd (monicOf_associated g).dvd).trans hgdvd
      obtain ⟨q, hq⟩ := hgdvd'
      have hq0 : q ≠ 0 := by
        intro h0; subst h0; simp at hq; exact hf hq
      have hqdeg : q.natDegree < d := by
        have h1 : f.natDegree = (g₀ ^ 2).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (pow_ne_zero 2 hg₀m.ne_zero) hq0]
        have h2 : (g₀ ^ 2).natDegree = 2 * g₀.natDegree := by
          rw [Polynomial.natDegree_pow]
        omega
      obtain ⟨s, r, hs, hr, hsr⟩ := ih q.natDegree hqdeg q hq0 le_rfl
      exact ⟨s, g₀ * r, hs, hg₀m.mul hr, by rw [hq, hsr]; ring⟩

lemma poly_sq_decomp_unique {f s₁ r₁ s₂ r₂ : (Polynomial 𝕂)} (hf : f ≠ 0)
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂)
    (hr₁ : r₁.Monic) (hr₂ : r₂.Monic)
    (h₁ : f = s₁ * r₁ ^ 2) (h₂ : f = s₂ * r₂ ^ 2) : r₁ = r₂ := by
  have hs₁0 : s₁ ≠ 0 := by intro h; subst h; simp at h₁; exact hf h₁
  have hs₂0 : s₂ ≠ 0 := by intro h; subst h; simp at h₂; exact hf h₂
  have hnf : UniqueFactorizationMonoid.normalizedFactors (s₁ * r₁ ^ 2) =
      UniqueFactorizationMonoid.normalizedFactors (s₂ * r₂ ^ 2) := by
    rw [← h₁, ← h₂]
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hs₁0 (pow_ne_zero 2 hr₁.ne_zero),
      UniqueFactorizationMonoid.normalizedFactors_mul hs₂0 (pow_ne_zero 2 hr₂.ne_zero),
      sq, sq,
      UniqueFactorizationMonoid.normalizedFactors_mul hr₁.ne_zero hr₁.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_mul hr₂.ne_zero hr₂.ne_zero] at hnf
  have hnf_r : UniqueFactorizationMonoid.normalizedFactors r₁ =
      UniqueFactorizationMonoid.normalizedFactors r₂ := by
    ext p
    have hcnt := congrArg (Multiset.count p) hnf
    simp only [Multiset.count_add] at hcnt
    have hnd₁ : (UniqueFactorizationMonoid.normalizedFactors s₁).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hs₁0).mp hs₁
    have hnd₂ : (UniqueFactorizationMonoid.normalizedFactors s₂).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hs₂0).mp hs₂
    have hle₁ : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors s₁) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnd₁ p
    have hle₂ : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors s₂) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnd₂ p
    omega
  have ha₁ : Associated (UniqueFactorizationMonoid.normalizedFactors r₁).prod r₁ :=
    UniqueFactorizationMonoid.prod_normalizedFactors hr₁.ne_zero
  have ha₂ : Associated (UniqueFactorizationMonoid.normalizedFactors r₂).prod r₂ :=
    UniqueFactorizationMonoid.prod_normalizedFactors hr₂.ne_zero
  rw [hnf_r] at ha₁
  exact monic_eq_of_associated hr₁ hr₂ (ha₁.symm.trans ha₂)

def lamLe (mu : (Polynomial 𝕂) → ℤ) (u : ℕ) (f : (Polynomial 𝕂)) : ℤ :=
  ((monicLe (𝕂 := 𝕂) u).filter (fun D => D ^ 2 ∣ f)).sum (fun D => mu (f / D ^ 2))

lemma lamLe_spec (mu lam : (Polynomial 𝕂) → ℤ)
    (hmu : ∀ f : (Polynomial 𝕂),
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (hlam : ∀ f : (Polynomial 𝕂),
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (u : ℕ) {f : (Polynomial 𝕂)} (hf : f ≠ 0) :
    (lamLe mu u f = lam f ∨ lamLe mu u f = 0) ∧
    (lam f ≠ lamLe mu u f → ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ f) := by
  obtain ⟨s, r, hs, hr, hsr⟩ := poly_exists_squarefree_mul_sq f hf
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hsr; exact hf hsr
  have hzero_ne : ∀ D ∈ (monicLe (𝕂 := 𝕂) u).filter (fun D => D ^ 2 ∣ f), D ≠ r → mu (f / D ^ 2) = 0 := by
    intro D hD hDne
    rw [Finset.mem_filter, mem_monicLe] at hD
    have hD20 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD.1.1.ne_zero
    have hq0 : f / D ^ 2 ≠ 0 := by
      intro h0
      have heq := poly_mul_div_of_dvd hD20 hD.2
      rw [h0, mul_zero] at heq
      exact hf heq.symm
    have hnsq : ¬ Squarefree (f / D ^ 2) := by
      intro hsq
      have heq : f = (f / D ^ 2) * D ^ 2 := by
        rw [mul_comm]
        exact (poly_mul_div_of_dvd hD20 hD.2).symm
      exact hDne (poly_sq_decomp_unique hf hsq hs hD.1.1 hr heq hsr)
    exact ((hmu (f / D ^ 2)).2 hq0).2 hnsq
  by_cases hru : r.natDegree ≤ u
  · have hr_mem : r ∈ (monicLe (𝕂 := 𝕂) u).filter (fun D => D ^ 2 ∣ f) := by
      rw [Finset.mem_filter, mem_monicLe]
      exact ⟨⟨hr, hru⟩, ⟨s, by rw [hsr, mul_comm]⟩⟩
    have heq : lamLe mu u f = lam f := by
      unfold lamLe
      rw [Finset.sum_eq_single r hzero_ne (fun h => absurd hr_mem h)]
      have hdiv : f / r ^ 2 = s := by
        rw [hsr]
        exact poly_mul_div_cancel_right (pow_ne_zero 2 hr.ne_zero)
      rw [hdiv, ((hmu s).2 hs0).1 hs, (hlam f).2 hf]
      have hnf : UniqueFactorizationMonoid.normalizedFactors f =
          UniqueFactorizationMonoid.normalizedFactors s +
            (UniqueFactorizationMonoid.normalizedFactors r +
              UniqueFactorizationMonoid.normalizedFactors r) := by
        rw [hsr, UniqueFactorizationMonoid.normalizedFactors_mul hs0 (pow_ne_zero 2 hr.ne_zero),
            sq, UniqueFactorizationMonoid.normalizedFactors_mul hr.ne_zero hr.ne_zero]
      rw [hnf, Multiset.card_add, Multiset.card_add, ← two_mul, pow_add, pow_mul]
      simp
    exact ⟨Or.inl heq, fun hne => absurd heq.symm hne⟩
  · have hval : lamLe mu u f = 0 := by
      unfold lamLe
      refine Finset.sum_eq_zero fun D hD => hzero_ne D hD ?_
      intro hDr
      subst hDr
      rw [Finset.mem_filter, mem_monicLe] at hD
      exact hru hD.1.2
    refine ⟨Or.inr hval, fun _ => ⟨r, hr, by omega, ⟨s, by rw [hsr, mul_comm]⟩⟩⟩

lemma norm_int_le_one_of_sq_eq_one {z : ℤ} (h : z = 1 ∨ z = -1 ∨ z = 0) :
    ‖(z : ℂ)‖ ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> simp

omit [Fintype 𝕂] [CharP 𝕂 3] in
lemma lam_vals (lam : (Polynomial 𝕂) → ℤ)
    (hlam : ∀ f : (Polynomial 𝕂),
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (f : (Polynomial 𝕂)) : lam f = 1 ∨ lam f = -1 ∨ lam f = 0 := by
  by_cases hf : f = 0
  · exact Or.inr (Or.inr ((hlam f).1 hf))
  · rw [(hlam f).2 hf]
    rcases neg_one_pow_eq_or ℤ (UniqueFactorizationMonoid.normalizedFactors f).card with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

omit [Fintype 𝕂] [CharP 𝕂 3] in
lemma mu_vals (mu : (Polynomial 𝕂) → ℤ)
    (hmu : ∀ f : (Polynomial 𝕂),
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (f : (Polynomial 𝕂)) : mu f = 1 ∨ mu f = -1 ∨ mu f = 0 := by
  by_cases hf : f = 0
  · exact Or.inr (Or.inr ((hmu f).1 hf))
  · by_cases hsq : Squarefree f
    · rw [((hmu f).2 hf).1 hsq]
      rcases neg_one_pow_eq_or ℤ (UniqueFactorizationMonoid.normalizedFactors f).card with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (((hmu f).2 hf).2 hsq))

def polyGcd (a b : (Polynomial 𝕂)) : (Polynomial 𝕂) := monicOf (EuclideanDomain.gcd a b)

lemma polyGcd_monic {a b : (Polynomial 𝕂)} (h : a ≠ 0 ∨ b ≠ 0) : (polyGcd a b).Monic := by
  unfold polyGcd
  apply monicOf_monic
  intro hg
  rcases h with ha | hb
  · have := EuclideanDomain.gcd_dvd_left a b
    rw [hg, zero_dvd_iff] at this
    exact ha this
  · have := EuclideanDomain.gcd_dvd_right a b
    rw [hg, zero_dvd_iff] at this
    exact hb this

lemma polyGcd_dvd_left (a b : (Polynomial 𝕂)) : polyGcd a b ∣ a :=
  monicOf_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left a b)

lemma polyGcd_dvd_right (a b : (Polynomial 𝕂)) : polyGcd a b ∣ b :=
  monicOf_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right a b)

omit [Fintype 𝕂] [CharP 𝕂 3] in
lemma polyGcd_bezout {a b : (Polynomial 𝕂)} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ u v : (Polynomial 𝕂), u * a + v * b = polyGcd a b := by
  have hg0 : EuclideanDomain.gcd a b ≠ 0 := by
    intro hg
    rcases h with ha | hb
    · have := EuclideanDomain.gcd_dvd_left a b; rw [hg, zero_dvd_iff] at this; exact ha this
    · have := EuclideanDomain.gcd_dvd_right a b; rw [hg, zero_dvd_iff] at this; exact hb this
  let c : (Polynomial 𝕂) := Polynomial.C ((EuclideanDomain.gcd a b).leadingCoeff)⁻¹
  refine ⟨c * EuclideanDomain.gcdA a b, c * EuclideanDomain.gcdB a b, ?_⟩
  unfold polyGcd monicOf
  simp only [hg0, ↓reduceIte]
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  calc
    c * EuclideanDomain.gcdA a b * a + c * EuclideanDomain.gcdB a b * b
      = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * c := by ring
    _ = EuclideanDomain.gcd a b * c := by rw [← hbez]

lemma coprime_div_polyGcd {a b : (Polynomial 𝕂)} (h : a ≠ 0 ∨ b ≠ 0) :
    IsCoprime (a / polyGcd a b) (b / polyGcd a b) := by
  have hg0 : polyGcd a b ≠ 0 := (polyGcd_monic h).ne_zero
  obtain ⟨u, v, huv⟩ := polyGcd_bezout h
  refine ⟨u, v, ?_⟩
  apply mul_left_cancel₀ hg0
  have ha : polyGcd a b * (a / polyGcd a b) = a := poly_mul_div_of_dvd hg0 (polyGcd_dvd_left a b)
  have hb : polyGcd a b * (b / polyGcd a b) = b := poly_mul_div_of_dvd hg0 (polyGcd_dvd_right a b)
  calc
    polyGcd a b * (u * (a / polyGcd a b) + v * (b / polyGcd a b))
      = u * (polyGcd a b * (a / polyGcd a b)) + v * (polyGcd a b * (b / polyGcd a b)) := by ring
    _ = u * a + v * b := by rw [ha, hb]
    _ = polyGcd a b * 1 := by rw [huv, mul_one]

def polyLcm (p q : (Polynomial 𝕂)) : (Polynomial 𝕂) :=
  polyGcd p q * (p / polyGcd p q) * (q / polyGcd p q)

lemma polyLcm_eq_mul_div_right {p q : (Polynomial 𝕂)} (hp : p ≠ 0) :
    polyLcm p q = p * (q / polyGcd p q) := by
  unfold polyLcm
  rw [poly_mul_div_of_dvd (polyGcd_monic (Or.inl hp)).ne_zero (polyGcd_dvd_left p q)]

lemma polyLcm_eq_mul_div_left {p q : (Polynomial 𝕂)} (hq : q ≠ 0) :
    polyLcm p q = q * (p / polyGcd p q) := by
  unfold polyLcm
  rw [mul_right_comm,
      poly_mul_div_of_dvd (polyGcd_monic (Or.inr hq)).ne_zero (polyGcd_dvd_right p q)]

lemma polyLcm_monic {p q : (Polynomial 𝕂)} (hp : p.Monic) (hq : q.Monic) : (polyLcm p q).Monic := by
  rw [polyLcm_eq_mul_div_right hp.ne_zero]
  exact hp.mul (monic_div_of_dvd hq (polyGcd_monic (Or.inl hp.ne_zero)) (polyGcd_dvd_right p q))

lemma dvd_polyLcm_left {p q : (Polynomial 𝕂)} (hp : p ≠ 0) : p ∣ polyLcm p q := by
  rw [polyLcm_eq_mul_div_right hp]; exact dvd_mul_right _ _

lemma dvd_polyLcm_right {p q : (Polynomial 𝕂)} (hq : q ≠ 0) : q ∣ polyLcm p q := by
  rw [polyLcm_eq_mul_div_left hq]; exact dvd_mul_right _ _

lemma polyLcm_dvd {p q t : (Polynomial 𝕂)} (hp : p ≠ 0) (_hq : q ≠ 0) (hpt : p ∣ t) (hqt : q ∣ t) :
    polyLcm p q ∣ t := by
  have hg0 : polyGcd p q ≠ 0 := (polyGcd_monic (Or.inl hp)).ne_zero
  have hcop : IsCoprime (p / polyGcd p q) (q / polyGcd p q) := coprime_div_polyGcd (Or.inl hp)
  obtain ⟨t₁, ht₁⟩ := hpt
  have hq_eq : polyGcd p q * (q / polyGcd p q) = q :=
    poly_mul_div_of_dvd hg0 (polyGcd_dvd_right p q)
  have hp_eq : polyGcd p q * (p / polyGcd p q) = p :=
    poly_mul_div_of_dvd hg0 (polyGcd_dvd_left p q)
  have hdvd1 : q / polyGcd p q ∣ (p / polyGcd p q) * t₁ := by
    obtain ⟨t₂, ht₂⟩ := hqt
    refine ⟨t₂, ?_⟩
    apply mul_left_cancel₀ hg0
    calc
      polyGcd p q * ((p / polyGcd p q) * t₁) = (polyGcd p q * (p / polyGcd p q)) * t₁ := by ring
      _ = t := by rw [hp_eq, ← ht₁]
      _ = (polyGcd p q * (q / polyGcd p q)) * t₂ := by rw [hq_eq, ht₂]
      _ = polyGcd p q * ((q / polyGcd p q) * t₂) := by ring
  have hdvd2 : q / polyGcd p q ∣ t₁ := hcop.symm.dvd_of_dvd_mul_left hdvd1
  obtain ⟨t₃, ht₃⟩ := hdvd2
  refine ⟨t₃, ?_⟩
  rw [ht₁, ht₃, polyLcm_eq_mul_div_right hp]
  ring

lemma polyLcm_natDegree_le {p q : (Polynomial 𝕂)} (hp : p.Monic) (hq : q.Monic) :
    (polyLcm p q).natDegree ≤ p.natDegree + q.natDegree := by
  have hq' : (q / polyGcd p q).Monic :=
    monic_div_of_dvd hq (polyGcd_monic (Or.inl hp.ne_zero)) (polyGcd_dvd_right p q)
  have hqdeg : (q / polyGcd p q).natDegree ≤ q.natDegree := by
    have hmul := poly_mul_div_of_dvd (polyGcd_monic (Or.inl hp.ne_zero)).ne_zero
      (polyGcd_dvd_right p q)
    have hdeg : q.natDegree = (polyGcd p q).natDegree + (q / polyGcd p q).natDegree := by
      conv_lhs => rw [← hmul]
      exact Polynomial.natDegree_mul (polyGcd_monic (Or.inl hp.ne_zero)).ne_zero hq'.ne_zero
    omega
  rw [polyLcm_eq_mul_div_right hp.ne_zero, Polynomial.natDegree_mul hp.ne_zero hq'.ne_zero]
  omega

lemma card_pairs_polyLcm_deg_le (u m : ℕ) :
    (((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).filter
      (fun D => (polyLcm D.1 D.2).natDegree = m)).card ≤ (m + 1) ^ 2 * (Fintype.card 𝕂) ^ m := by
  let S := ((monicLe (𝕂 := 𝕂) u) ×ˢ (monicLe (𝕂 := 𝕂) u)).filter (fun D => (polyLcm D.1 D.2).natDegree = m)
  let I := ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun ij => ij.1 + ij.2 ≤ m)
  let T := I.biUnion (fun ij =>
    monicDeg (𝕂 := 𝕂) ij.1 ×ˢ (monicDeg (𝕂 := 𝕂) ij.2 ×ˢ monicDeg (𝕂 := 𝕂) (m - ij.1 - ij.2)))
  let φ : (Polynomial 𝕂) × (Polynomial 𝕂) → (Polynomial 𝕂) × (Polynomial 𝕂) × (Polynomial 𝕂) := fun D =>
    (polyGcd D.1 D.2, D.1 / polyGcd D.1 D.2, D.2 / polyGcd D.1 D.2)
  have hmaps : ∀ D ∈ S, φ D ∈ T := by
    intro D hD
    simp only [S, Finset.mem_filter, Finset.mem_product, mem_monicLe] at hD
    obtain ⟨⟨⟨hD1m, _⟩, ⟨hD2m, _⟩⟩, hdegM⟩ := hD
    let g := polyGcd D.1 D.2
    let v := D.1 / g
    let w := D.2 / g
    have hgm : g.Monic := polyGcd_monic (Or.inl hD1m.ne_zero)
    have hvm : v.Monic := monic_div_of_dvd hD1m hgm (polyGcd_dvd_left D.1 D.2)
    have hwm : w.Monic := monic_div_of_dvd hD2m hgm (polyGcd_dvd_right D.1 D.2)
    have hsum : g.natDegree + v.natDegree + w.natDegree = m := by
      have h1 : (g * v * w).natDegree = m := hdegM
      rw [Polynomial.natDegree_mul (mul_ne_zero hgm.ne_zero hvm.ne_zero) hwm.ne_zero,
          Polynomial.natDegree_mul hgm.ne_zero hvm.ne_zero] at h1
      exact h1
    dsimp only [φ]
    simp only [T, I, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, mem_monicDeg]
    refine ⟨(g.natDegree, v.natDegree), ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    exact ⟨⟨hgm, rfl⟩, ⟨hvm, rfl⟩, ⟨hwm, by change w.natDegree = m - g.natDegree - v.natDegree; omega⟩⟩
  have hinj : Set.InjOn φ S := by
    intro D₁ hD₁ D₂ hD₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, mem_monicLe] at hD₁ hD₂
    have hg1 : polyGcd D₁.1 D₁.2 ≠ 0 := (polyGcd_monic (Or.inl hD₁.1.1.1.ne_zero)).ne_zero
    have hg2 : polyGcd D₂.1 D₂.2 ≠ 0 := (polyGcd_monic (Or.inl hD₂.1.1.1.ne_zero)).ne_zero
    have h1 : polyGcd D₁.1 D₁.2 = polyGcd D₂.1 D₂.2 := congrArg Prod.fst heq
    have h2 : D₁.1 / polyGcd D₁.1 D₁.2 = D₂.1 / polyGcd D₂.1 D₂.2 :=
      congrArg (fun x => x.2.1) heq
    have h3 : D₁.2 / polyGcd D₁.1 D₁.2 = D₂.2 / polyGcd D₂.1 D₂.2 :=
      congrArg (fun x => x.2.2) heq
    apply Prod.ext
    · rw [← poly_mul_div_of_dvd hg1 (polyGcd_dvd_left D₁.1 D₁.2),
          ← poly_mul_div_of_dvd hg2 (polyGcd_dvd_left D₂.1 D₂.2), h2, h1]
    · rw [← poly_mul_div_of_dvd hg1 (polyGcd_dvd_right D₁.1 D₁.2),
          ← poly_mul_div_of_dvd hg2 (polyGcd_dvd_right D₂.1 D₂.2), h3, h1]
  calc
    S.card ≤ T.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ ≤ I.sum (fun ij => (monicDeg (𝕂 := 𝕂) ij.1 ×ˢ (monicDeg (𝕂 := 𝕂) ij.2 ×ˢ monicDeg (𝕂 := 𝕂) (m - ij.1 - ij.2))).card) :=
      Finset.card_biUnion_le
    _ = I.sum (fun _ => (Fintype.card 𝕂) ^ m) := by
      refine Finset.sum_congr rfl fun ij hij => ?_
      simp only [I, Finset.mem_filter] at hij
      rw [Finset.card_product, Finset.card_product, card_monicDeg, card_monicDeg, card_monicDeg,
          ← pow_add, ← pow_add]
      congr 1
      omega
    _ = I.card * (Fintype.card 𝕂) ^ m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).card * (Fintype.card 𝕂) ^ m :=
      Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = (m + 1) ^ 2 * (Fintype.card 𝕂) ^ m := by
      rw [Finset.card_product, Finset.card_range, sq]

lemma monic_linear_shift_iff {N : ℕ} {L R₀ Y : (Polynomial 𝕂)}
    (hL : L.Monic) (hℓ : L.natDegree < N) (hR₀ : R₀.degree < L.degree) :
    L * Y + R₀ ∈ monicDeg (𝕂 := 𝕂) N ↔ Y ∈ monicDeg (𝕂 := 𝕂) (N - L.natDegree) := by
  have hR₀N : R₀.degree < (N : WithBot ℕ) := by
    refine hR₀.trans ?_
    rw [Polynomial.degree_eq_natDegree hL.ne_zero]
    exact_mod_cast hℓ
  constructor
  · intro hX
    rw [mem_monicDeg] at hX ⊢
    have hdegX : (L * Y + R₀).degree = (N : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hX.1.ne_zero, hX.2]
    have hLY_eq : L * Y = (L * Y + R₀) + (-R₀) := by ring
    have hR₀_lt : (-R₀).degree < (L * Y + R₀).degree := by
      rw [Polynomial.degree_neg, hdegX]; exact hR₀N
    have hLYm : (L * Y).Monic := by
      rw [hLY_eq]
      exact hX.1.add_of_left hR₀_lt
    have hLYdeg : (L * Y).natDegree = N := by
      rw [hLY_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hR₀_lt, hX.2]
    have hYm : Y.Monic := monic_of_monic_mul_left hL hLYm
    have hYdeg : L.natDegree + Y.natDegree = N := by
      rw [← Polynomial.natDegree_mul hL.ne_zero hYm.ne_zero, hLYdeg]
    exact ⟨hYm, by omega⟩
  · intro hY
    rw [mem_monicDeg] at hY ⊢
    have hLYm : (L * Y).Monic := hL.mul hY.1
    have hLYdeg : (L * Y).natDegree = N := by
      rw [Polynomial.natDegree_mul hL.ne_zero hY.1.ne_zero, hY.2]
      omega
    have hR₀_lt : R₀.degree < (L * Y).degree := by
      rw [Polynomial.degree_eq_natDegree hLYm.ne_zero, hLYdeg]
      exact hR₀N
    refine ⟨hLYm.add_of_left hR₀_lt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hR₀_lt, hLYdeg]

lemma residue_class_eq_image {N : ℕ} {L X₀ : (Polynomial 𝕂)}
    (hL : L.Monic) (hℓ : L.natDegree < N) (_hX₀ : X₀ ∈ monicDeg (𝕂 := 𝕂) N) :
    (monicDeg (𝕂 := 𝕂) N).filter (fun X => L ∣ X - X₀) =
      (monicDeg (𝕂 := 𝕂) (N - L.natDegree)).image (fun Y => L * Y + X₀ %ₘ L) := by
  let R₀ := X₀ %ₘ L
  let Q₀ := X₀ /ₘ L
  have hdiv : R₀ + L * Q₀ = X₀ := Polynomial.modByMonic_add_div X₀ L
  have hR₀ : R₀.degree < L.degree := Polynomial.degree_modByMonic_lt X₀ hL
  ext X
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hXN, ⟨T, hT⟩⟩
    refine ⟨Q₀ + T, ?_, ?_⟩
    · rw [← monic_linear_shift_iff hL hℓ hR₀]
      have heq : L * (Q₀ + T) + R₀ = X := by
        calc
          L * (Q₀ + T) + R₀ = (R₀ + L * Q₀) + L * T := by ring
          _ = X₀ + (X - X₀) := by rw [hdiv, ← hT]
          _ = X := by ring
      rwa [heq]
    · calc
        L * (Q₀ + T) + R₀ = (R₀ + L * Q₀) + L * T := by ring
        _ = X₀ + (X - X₀) := by rw [hdiv, ← hT]
        _ = X := by ring
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨(monic_linear_shift_iff hL hℓ hR₀).mpr hY, ⟨Y - Q₀, ?_⟩⟩
    change L * Y + R₀ - X₀ = L * (Y - Q₀)
    calc
      L * Y + R₀ - X₀ = L * Y + R₀ - (R₀ + L * Q₀) := by rw [hdiv]
      _ = L * (Y - Q₀) := by ring

lemma card_residue_class_le {N : ℕ} {q X₀ : (Polynomial 𝕂)} (hq : q.Monic) :
    ((monicDeg (𝕂 := 𝕂) N).filter (fun X => q ∣ X - X₀)).card ≤
      if q.natDegree < N then (Fintype.card 𝕂) ^ (N - q.natDegree) else 1 := by
  by_cases hemp : ((monicDeg (𝕂 := 𝕂) N).filter (fun X => q ∣ X - X₀)).Nonempty
  · obtain ⟨X₁, hX₁⟩ := hemp
    rw [Finset.mem_filter] at hX₁
    have hsub : (monicDeg (𝕂 := 𝕂) N).filter (fun X => q ∣ X - X₀) ⊆
        (monicDeg (𝕂 := 𝕂) N).filter (fun X => q ∣ X - X₁) := by
      intro X hX
      rw [Finset.mem_filter] at hX ⊢
      refine ⟨hX.1, ?_⟩
      have heq : X - X₁ = (X - X₀) - (X₁ - X₀) := by ring
      rw [heq]
      exact dvd_sub hX.2 hX₁.2
    split_ifs with hlt
    · calc
        ((monicDeg (𝕂 := 𝕂) N).filter (fun X => q ∣ X - X₀)).card
          ≤ ((monicDeg (𝕂 := 𝕂) N).filter (fun X => q ∣ X - X₁)).card := Finset.card_le_card hsub
        _ = ((monicDeg (𝕂 := 𝕂) (N - q.natDegree)).image (fun Y => q * Y + X₁ %ₘ q)).card := by
            rw [residue_class_eq_image hq hlt hX₁.1]
        _ ≤ (monicDeg (𝕂 := 𝕂) (N - q.natDegree)).card := Finset.card_image_le
        _ = (Fintype.card 𝕂) ^ (N - q.natDegree) := card_monicDeg _
    · have hsub1 : (monicDeg (𝕂 := 𝕂) N).filter (fun X => q ∣ X - X₀) ⊆ {X₁} := by
        intro X hX
        have hX' := hsub hX
        rw [Finset.mem_filter] at hX'
        rw [Finset.mem_singleton]
        by_contra hne
        have hsub0 : X - X₁ ≠ 0 := sub_ne_zero.mpr hne
        have hdeg_lt : (X - X₁).degree < (N : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro k hk
          rw [Polynomial.coeff_sub]
          have hXm := mem_monicDeg.mp hX'.1
          have hX1m := mem_monicDeg.mp hX₁.1
          by_cases heq : k = N
          · subst heq
            have hcX : X.coeff k = 1 := by rw [← hXm.2]; exact hXm.1.leadingCoeff
            have hcX1 : X₁.coeff k = 1 := by rw [← hX1m.2]; exact hX1m.1.leadingCoeff
            rw [hcX, hcX1, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        have hdeg_ge : q.degree ≤ (X - X₁).degree := Polynomial.degree_le_of_dvd hX'.2 hsub0
        have hqN : (N : WithBot ℕ) ≤ q.degree := by
          rw [Polynomial.degree_eq_natDegree hq.ne_zero]
          exact_mod_cast (not_lt.mp hlt)
        exact not_lt_of_ge (hqN.trans hdeg_ge) hdeg_lt
      exact (Finset.card_le_card hsub1).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    split_ifs <;> positivity

lemma dvd_linear_iff_dvd_diff {a b D2 X₀ X : (Polynomial 𝕂)} (ha : a ≠ 0) (_hD2 : D2.Monic)
    (hX₀ : D2 ∣ a * X₀ + b) :
    D2 ∣ a * X + b ↔ (D2 / polyGcd a D2) ∣ X - X₀ := by
  let g := polyGcd a D2
  have hg : g.Monic := polyGcd_monic (Or.inl ha)
  have hga : g * (a / g) = a := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_left a D2)
  have hgD : g * (D2 / g) = D2 := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_right a D2)
  have hcop : IsCoprime (a / g) (D2 / g) := coprime_div_polyGcd (Or.inl ha)
  have hdiff : D2 ∣ a * X + b ↔ D2 ∣ a * (X - X₀) := by
    have heq : a * X + b = (a * X₀ + b) + a * (X - X₀) := by ring
    rw [heq]
    exact dvd_add_right hX₀
  rw [hdiff]
  constructor
  · intro hd
    have hd' : (D2 / g) ∣ (a / g) * (X - X₀) := by
      obtain ⟨t, ht⟩ := hd
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ hg.ne_zero
      calc
        g * ((a / g) * (X - X₀)) = (g * (a / g)) * (X - X₀) := by ring
        _ = a * (X - X₀) := by rw [hga]
        _ = D2 * t := ht
        _ = (g * (D2 / g)) * t := by rw [hgD]
        _ = g * ((D2 / g) * t) := by ring
    exact hcop.symm.dvd_of_dvd_mul_left hd'
  · intro hd
    obtain ⟨t, ht⟩ := hd
    refine ⟨(a / g) * t, ?_⟩
    calc
      a * (X - X₀) = (g * (a / g)) * ((D2 / g) * t) := by rw [hga, ht]
      _ = (g * (D2 / g)) * ((a / g) * t) := by ring
      _ = D2 * ((a / g) * t) := by rw [hgD]

lemma card_linear_sq_dvd_le {N : ℕ} {a b D : (Polynomial 𝕂)}
    (ha : a ≠ 0) (hD : D.Monic) (hdeg : 2 * D.natDegree ≤ N + a.natDegree) :
    ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D ^ 2 ∣ a * X + b)).card ≤
      (Fintype.card 𝕂) ^ (N + a.natDegree - 2 * D.natDegree) := by
  by_cases hemp : ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D ^ 2 ∣ a * X + b)).Nonempty
  · obtain ⟨X₀, hX₀⟩ := hemp
    rw [Finset.mem_filter] at hX₀
    let g := polyGcd a (D ^ 2)
    let q := D ^ 2 / g
    have hD2 : (D ^ 2).Monic := hD.pow 2
    have hg : g.Monic := polyGcd_monic (Or.inl ha)
    have hq : q.Monic := monic_div_of_dvd hD2 hg (polyGcd_dvd_right a (D ^ 2))
    have hfilt : (monicDeg (𝕂 := 𝕂) N).filter (fun X => D ^ 2 ∣ a * X + b) =
        (monicDeg (𝕂 := 𝕂) N).filter (fun X => q ∣ X - X₀) := by
      ext X
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => dvd_linear_iff_dvd_diff ha hD2 hX₀.2
    rw [hfilt]
    have hle := card_residue_class_le (N := N) (X₀ := X₀) hq
    have hg_le : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd (polyGcd_dvd_left a (D ^ 2)) ha
    have hq_deg : g.natDegree + q.natDegree = 2 * D.natDegree := by
      have hmul : g * q = D ^ 2 := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_right a (D ^ 2))
      rw [← Polynomial.natDegree_mul hg.ne_zero hq.ne_zero, hmul, Polynomial.natDegree_pow]
    refine hle.trans ?_
    split_ifs with hlt
    · exact Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) (by omega)
    · exact Nat.one_le_pow _ _ (Fintype.card_pos (α := 𝕂))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    exact Nat.zero_le _

lemma tail_count_bound {N u : ℕ} {a b : (Polynomial 𝕂)} (ha : a ≠ 0)
    (hrow : ∀ X ∈ monicDeg (𝕂 := 𝕂) N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree) :
    (((monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) ≤
      (Fintype.card 𝕂 : ℝ) ^ (N : ℝ) * (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ)) := by
  let M := (N + a.natDegree) / 2
  let bad := (monicDeg (𝕂 := 𝕂) N).filter (fun X => ∃ D : (Polynomial 𝕂), D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)
  let Dset := (Finset.Icc (u + 1) M).biUnion (monicDeg (𝕂 := 𝕂))
  have hsub : bad ⊆ Dset.biUnion (fun D => (monicDeg (𝕂 := 𝕂) N).filter (fun X => D ^ 2 ∣ a * X + b)) := by
    intro X hX
    simp only [bad, Finset.mem_filter] at hX
    obtain ⟨hXN, D, hDm, hDu, hDdvd⟩ := hX
    have hF := hrow X hXN
    have hDdeg : 2 * D.natDegree ≤ N + a.natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hDdvd hF.1.ne_zero
      rw [Polynomial.natDegree_pow, hF.2] at h1
      exact h1
    simp only [Finset.mem_biUnion, Finset.mem_filter, Dset, Finset.mem_Icc]
    exact ⟨D, ⟨D.natDegree, ⟨by omega, by omega⟩, mem_monicDeg.mpr ⟨hDm, rfl⟩⟩, hXN, hDdvd⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (u + 1) M : Set ℕ) (monicDeg (𝕂 := 𝕂)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (monicDeg (𝕂 := 𝕂) k₁) (monicDeg (𝕂 := 𝕂) k₂)
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    have h1 := (mem_monicDeg.mp hD₁).2
    have h2 := (mem_monicDeg.mp hD₂).2
    exact hne (h1.symm.trans h2)
  have hcard_nat : bad.card ≤
      (Finset.Icc (u + 1) M).sum (fun k => (Fintype.card 𝕂) ^ k * (Fintype.card 𝕂) ^ (N + a.natDegree - 2 * k)) := by
    calc
      bad.card ≤ (Dset.biUnion (fun D => (monicDeg (𝕂 := 𝕂) N).filter (fun X => D ^ 2 ∣ a * X + b))).card :=
        Finset.card_le_card hsub
      _ ≤ Dset.sum (fun D => ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D ^ 2 ∣ a * X + b)).card) :=
        Finset.card_biUnion_le
      _ = (Finset.Icc (u + 1) M).sum (fun k =>
            (monicDeg (𝕂 := 𝕂) k).sum (fun D => ((monicDeg (𝕂 := 𝕂) N).filter (fun X => D ^ 2 ∣ a * X + b)).card)) := by
          unfold Dset
          exact Finset.sum_biUnion hdisj
      _ ≤ (Finset.Icc (u + 1) M).sum (fun k =>
            (monicDeg (𝕂 := 𝕂) k).sum (fun _ => (Fintype.card 𝕂) ^ (N + a.natDegree - 2 * k))) := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun D hD => ?_
          rw [Finset.mem_Icc] at hk
          have hDm := mem_monicDeg.mp hD
          rw [← hDm.2]
          exact card_linear_sq_dvd_le ha hDm.1 (by omega)
      _ = (Finset.Icc (u + 1) M).sum (fun k => (Fintype.card 𝕂) ^ k * (Fintype.card 𝕂) ^ (N + a.natDegree - 2 * k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_const, card_monicDeg, smul_eq_mul]
  have hcard_real : (bad.card : ℝ) ≤
      (Finset.Icc (u + 1) M).sum (fun k =>
        (Fintype.card 𝕂 : ℝ) ^ (N : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (a.natDegree : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(k : ℤ))) := by
    refine (Nat.cast_le.mpr hcard_nat).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have h2k : 2 * k ≤ N + a.natDegree := by omega
    have hpow : (((Fintype.card 𝕂) ^ k * (Fintype.card 𝕂) ^ (N + a.natDegree - 2 * k) : ℕ) : ℝ) =
        (Fintype.card 𝕂 : ℝ) ^ (N : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (a.natDegree : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(k : ℤ)) := by
      push_cast
      rw [← pow_add]
      have hsub_eq : k + (N + a.natDegree - 2 * k) = N + a.natDegree - k := by omega
      rw [hsub_eq, Real.rpow_natCast, Real.rpow_natCast, ← pow_add, zpow_neg, zpow_natCast]
      have h3k : (Fintype.card 𝕂 : ℝ) ^ k ≠ 0 := by positivity
      rw [eq_mul_inv_iff_mul_eq₀ h3k, ← pow_add]
      congr 1
      omega
    exact le_of_eq hpow
  have hgeom : (Finset.Icc (u + 1) M).sum (fun k => (Fintype.card 𝕂 : ℝ) ^ (-(k : ℤ))) ≤
      (Fintype.card 𝕂 : ℝ) ^ (-(u : ℝ)) := by
    by_cases hle : u + 1 ≤ M
    · have hsum_eq : (Finset.Icc (u + 1) M).sum (fun k => (Fintype.card 𝕂 : ℝ) ^ (-(k : ℤ))) =
          (Fintype.card 𝕂 : ℝ) ^ (-((u + 1 : ℕ) : ℤ)) *
            (Finset.range (M - u)).sum (fun j => (Fintype.card 𝕂 : ℝ) ^ (-(j : ℤ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - (u + 1)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + (u + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [← zpow_add₀ (by positivity : (Fintype.card 𝕂 : ℝ) ≠ 0)]
          congr 1
          omega
      rw [hsum_eq]
      calc
        (Fintype.card 𝕂 : ℝ) ^ (-((u + 1 : ℕ) : ℤ)) *
            (Finset.range (M - u)).sum (fun j => (Fintype.card 𝕂 : ℝ) ^ (-(j : ℤ)))
          ≤ (Fintype.card 𝕂 : ℝ) ^ (-((u + 1 : ℕ) : ℤ)) * (3 / 2) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun j _ =>
              q_inv_pow (𝕂 := 𝕂) j)).trans (geom_three_inv_sum_le (M-u))) (by positivity)
        _ ≤ (Fintype.card 𝕂 : ℝ) ^ (-(u : ℤ)) := by
            rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by positivity :
              (Fintype.card 𝕂 : ℝ) ≠ 0), zpow_neg_one, mul_assoc]
            refine mul_le_of_le_one_right (by positivity) ?_
            rw [inv_mul_le_iff₀ (by positivity),mul_one]
            linarith [card_real 𝕂]
        _ = (Fintype.card 𝕂 : ℝ) ^ (-(u : ℝ)) := by
            rw [← Real.rpow_intCast]; simp
    · have hemp : Finset.Icc (u + 1) M = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.sum_empty]
      positivity
  calc
    (bad.card : ℝ)
      ≤ (Finset.Icc (u + 1) M).sum (fun k =>
          (Fintype.card 𝕂 : ℝ) ^ (N : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (a.natDegree : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(k : ℤ))) := hcard_real
    _ = (Fintype.card 𝕂 : ℝ) ^ (N : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (a.natDegree : ℝ) *
        (Finset.Icc (u + 1) M).sum (fun k => (Fintype.card 𝕂 : ℝ) ^ (-(k : ℤ))) := by
        rw [Finset.mul_sum]
    _ ≤ (Fintype.card 𝕂 : ℝ) ^ (N : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (a.natDegree : ℝ) * (Fintype.card 𝕂 : ℝ) ^ (-(u : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (Fintype.card 𝕂 : ℝ) ^ (N : ℝ) * (Fintype.card 𝕂 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity), sub_eq_add_neg]


end
end Square

end PureThree
