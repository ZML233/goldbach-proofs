import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C076OAI

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Gram.Core
/-! # A weighted Gram bound with simultaneous selection

Only the finite Cauchy inequality for linear combinations is required.
This applies to harmonic sums and to weighted laws, including degenerate
pairings. A failed uniform estimate supplies a single violating vector.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace ArrayChowla.Gram

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

private lemma weighted_sq (hw : ∀ i ∈ s, 0 ≤ w i) (e : ι → ℝ) :
    (∑ i ∈ s, w i * e i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * e i ^ 2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

private lemma quadratic_bound {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (e : ι → ℝ) (c : ι → ℂ) (hc : ∀ i ∈ s, ‖c i‖ = w i * e i) :
    ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖ ≤
      (U + δ * ∑ i ∈ s, w i) * ∑ i ∈ s, w i * e i ^ 2 := by
  classical
  have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ‖c i * conj (c j) * G i j‖ ≤
        (if i = j then U * (w i * e i^2) else 0) + δ * (‖c i‖ * ‖c j‖) := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      rw [hc i hi]
      calc
        _ = w i * ‖G i i‖ * (w i * e i ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hd i hi)
          (mul_nonneg (hw i hi) (sq_nonneg _))
    · rw [ite_eq_right he, zero_add, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (ho i hi j hj he) (by positivity)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i = j then U * (w i * e i^2) else 0) +
        δ * (‖c i‖ * ‖c j‖)) :=
      (norm_sum_le _ _).trans <| sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans <| sum_le_sum (hterm i hi)
    _ = U * (∑ i ∈ s, w i * e i ^ 2) + δ * (∑ i ∈ s, w i * e i)^2 := by
      simp only [sum_add_distrib]
      congr 1
      · rw [mul_sum]
        exact sum_congr rfl fun i hi => by simp [hi]
      · rw [← sum_congr rfl hc, sq, sum_mul_sum]
        simp only [mul_sum]
    _ ≤ _ := by
      rw [add_mul, mul_assoc δ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (weighted_sq hw e) hδ)

/-- The weighted Bessel estimate. Diagonal entries may grow like the
reciprocal of the corresponding individual weight. -/
theorem bessel {g : ι → ℂ} {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (hs : ∀ c : ι → ℂ, ‖∑ i ∈ s, c i * g i‖ ^ 2 ≤
      F * ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖) :
    (∑ i ∈ s, w i * ‖g i‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  let c : ι → ℂ := fun i => w i * conj (g i)
  have hnorm (i) (hi : i ∈ s) : ‖c i‖ = w i * ‖g i‖ := by
    unfold c
    rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hw i hi)]
  let A := ∑ i ∈ s, w i * ‖g i‖^2
  have ha : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsum : ∑ i ∈ s, c i * g i = (A:ℂ) := by
    unfold A
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold c
    rw [mul_assoc, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hq := quadratic_bound hw hδ hd ho (fun i => ‖g i‖) c hnorm
  have hb := (hs c).trans (mul_le_mul_of_nonneg_left hq hF)
  rw [hsum, Complex.norm_of_nonneg ha, ← mul_assoc F] at hb
  rcases ha.eq_or_lt with hz|hz
  · rw [show (∑ i ∈ s, w i * ‖g i‖^2) = 0 from hz.symm]
    exact mul_nonneg hF (add_nonneg hU (mul_nonneg hδ (sum_nonneg hw)))
  · rw [sq A] at hb
    exact le_of_mul_le_mul_right hb hz

/-- A witness to a small exceptional set, usable without assuming suprema
are attained. -/
def Control (s : Finset ι) (w : ι → ℝ) (ε B : ℝ) (Good : ι → Prop) : Prop :=
  ∃ e : ι → ℝ, (∀ i ∈ s, ¬Good i → ε ≤ e i) ∧ (∑ i ∈ s, w i * e i^2) ≤ B

/-- Select one index where four uniform statements hold simultaneously. -/
theorem select_four {P Q R T : ι → Prop} {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hε : 0 ≤ ε)
    (hP : Control s w ε B P) (hQ : Control s w ε B Q)
    (hR : Control s w ε B R) (hT : Control s w ε B T)
    (h : 4 * B < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, P i ∧ Q i ∧ R i ∧ T i := by
  obtain ⟨p,hp,hp'⟩ := hP
  obtain ⟨q,hq,hq'⟩ := hQ
  obtain ⟨r,hr,hr'⟩ := hR
  obtain ⟨t,ht,ht'⟩ := hT
  by_contra hn
  have he (i) (hi : i ∈ s) :
      ε^2 ≤ p i^2 + q i^2 + r i^2 + t i^2 := by
    have a : ¬(P i ∧ Q i ∧ R i ∧ T i) := fun hh => hn ⟨i,hi,hh⟩
    rw [not_and_or, not_and_or, not_and_or] at a
    rcases a with h|h|h|h
    · linarith only [pow_le_pow_left₀ hε (hp i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hq i hi h) 2, sq_nonneg (p i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hr i hi h) 2, sq_nonneg (q i),
        sq_nonneg (p i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (ht i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (p i)]
  have hb := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hb
  linarith only [hb,hp',hq',hr',ht',h]

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Pairing
/-! # Application of the Gram bound with finite arbitrary positive weights -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace ArrayChowla.Gram

variable {α ι : Type*} {S : Finset α} {μ : α → ℝ}

/-- A finite sesquilinear pairing, linear in the first variable. -/
def pair (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) : ℂ :=
  ∑ n ∈ S, (μ n : ℂ) * a n * conj (b n)

lemma pair_symm (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) :
    pair S μ a b = conj (pair S μ b a) := by
  simp only [pair, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  exact sum_congr rfl fun n _ => by ring

lemma norm_pair_self (hμ : ∀ n ∈ S, 0 ≤ μ n) (a : α → ℂ) :
    ‖pair S μ a a‖ = ∑ n ∈ S, μ n * ‖a n‖^2 := by
  have he : pair S μ a a = ((∑ n ∈ S, μ n * ‖a n‖^2 : ℝ) : ℂ) := by
    rw [pair, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [he, Complex.norm_of_nonneg (sum_nonneg fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))]

lemma pair_sq (hμ : ∀ n ∈ S, 0 ≤ μ n) (a b : α → ℂ) :
    ‖pair S μ a b‖^2 ≤ ‖pair S μ b b‖ * ‖pair S μ a a‖ := by
  rw [norm_pair_self hμ, norm_pair_self hμ, pair]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _)) ?_
  intro n hn
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hμ n hn)]
  exact le_of_eq (by ring)

private lemma pair_sum (s : Finset ι) (c : ι → ℂ) (a : ι → α → ℂ) (b : α → ℂ) :
    pair S μ (fun n => ∑ i ∈ s, c i * a i n) b =
      ∑ i ∈ s, c i * pair S μ (a i) b := by
  simp only [pair, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

/-- Synthesis for finite weights, valid even if some weights vanish. -/
theorem pair_bessel (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ} {a : ι → α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖^2) ≤ F)
    (hd : ∀ i ∈ s, w i * ‖pair S μ (a i) (a i)‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖pair S μ (a i) (a j)‖ ≤ δ) :
    (∑ i ∈ s, w i * ‖pair S μ f (a i)‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  have he (i : ι) : ‖pair S μ f (a i)‖ = ‖pair S μ (a i) f‖ := by
    rw [pair_symm, Complex.norm_conj]
  simp_rw [he]
  refine bessel (G := fun i j => pair S μ (a i) (a j)) hw hδ hF hU hd ho ?_
  intro c
  let v := fun n => ∑ i ∈ s, c i * a i n
  have hexp : pair S μ v v = ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * pair S μ (a i) (a j) := by
    rw [show pair S μ v v = _ from pair_sum s c a v]
    refine sum_congr rfl fun i _ => ?_
    rw [pair_symm, show pair S μ v (a i) = _ from pair_sum s c a (a i), map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← pair_symm, mul_assoc]
  rw [← pair_sum, ← hexp]
  refine (pair_sq hμ v f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rwa [norm_pair_self hμ]

/-- A normalized test class can vary with the index. -/
theorem control_of_pair {Good : ι → Prop} {Valid : ι → (α → ℂ) → Prop}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖^2) ≤ F)
    (hd : ∀ i ∈ s, ∀ a, Valid i a → w i * ‖pair S μ a a‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b, Valid i a → Valid j b → ‖pair S μ a b‖ ≤ δ)
    (hwit : ∀ i ∈ s, ∃ a, Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖)) :
    Control s w ε (F * (U + δ * ∑ i ∈ s, w i)) Good := by
  classical
  have hall (i : ι) : ∃ a, i ∈ s → Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖) := by
    by_cases h : i ∈ s
    · obtain ⟨a,ha⟩ := hwit i h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose a ha using hall
  exact ⟨fun i => ‖pair S μ f (a i)‖, fun i hi => (ha i hi).2,
    pair_bessel hw hδ hF hU hμ hf (fun i hi => hd i hi _ (ha i hi).1)
      (fun i hi j hj h => ho i hi j hj h _ _ (ha i hi).1 (ha j hj).1)⟩

end ArrayChowla.Gram
end
end

-- Chowla.Swap.Pairs
/-! # Disjoint pairs of comparable primes and rational swaps

Greedily take the least remaining prime and pair it if possible. Skipping
a prime at least doubles the least possible size of the next one, so the
total lost reciprocal mass is bounded by a geometric series.
-/

noncomputable section

namespace ArrayChowla.Swap
private theorem primes_large_sum (B n : ℕ) :
    ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ B < p) ∧
      (n : ℝ) / 2 ≤ ∑ p ∈ t, (p : ℝ)⁻¹ := by
  induction n generalizing B with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    let k := B + 1
    let s := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
    have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ B < p := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hp
      have hprime := (Nat.mem_primesBelow.mp h₁).2
      exact ⟨hprime, Nat.lt_of_not_ge fun h =>
        h₂ (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le h, hprime⟩)⟩
    have hsum : (1 : ℝ) / 2 ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
      simpa only [one_div, s] using one_half_le_sum_primes_ge_one_div k
    obtain ⟨t, ht, hmass⟩ := ih (max B (s.sup id))
    have hdisj : Disjoint s t := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hp'
      have hsup : p ≤ s.sup id := Finset.le_sup (f := id) hp
      exact ((ht p hp').2.not_ge) (hsup.trans (le_max_right _ _))
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hs p h
      · exact ⟨(ht p h).1, (le_max_left _ _).trans_lt (ht p h).2⟩
    · rw [Finset.sum_union hdisj, Nat.cast_succ]
      linarith

/-- A finite greedy matching. A skipped minimum `p` leaves only entries
greater than `2 * p`, so its cost is covered by the change in the final term. -/
private theorem select_pairs (t : Finset ℕ) (C : ℕ) (hC : 0 < C)
    (hmin : ∀ p ∈ t, C ≤ p) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, a.1 ∈ t ∧ a.2 ∈ t ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint ({a.1, a.2} : Finset ℕ) {b.1, b.2}) ∧
      (∑ p ∈ t, (p : ℝ)⁻¹) ≤ 2 * (∑ a ∈ s, (a.1 : ℝ)⁻¹) + 2 * (C : ℝ)⁻¹ := by
  induction t using Finset.strongInductionOn generalizing C with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · let p := t.min' ht
      have hp : p ∈ t := t.min'_mem ht
      have hp0 := hC.trans_le (hmin p hp)
      by_cases hpair : ∃ q ∈ t.erase p, q ≤ 2 * p
      · obtain ⟨q, hq, hle⟩ := hpair
        have hqt := Finset.mem_of_mem_erase hq
        have hlt : p < q := lt_of_le_of_ne (t.min'_le q hqt) (Finset.mem_erase.mp hq).1.symm
        let u := (t.erase p).erase q
        have hu : u ⊂ t :=
          Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hp)
        obtain ⟨s, hs, hd, hm⟩ := ih u hu C hC (fun r hr => hmin r (hu.1 hr))
        have avoids (a : ℕ × ℕ) (ha : a ∈ s) :
            Disjoint ({p, q} : Finset ℕ) {a.1, a.2} := by
          refine Finset.disjoint_left.mpr ?_
          intro x hx hx'
          have hxu : x ∈ u := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · exact (hs a ha).1
            · exact (hs a ha).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxu)).1 h
          · exact (Finset.mem_erase.mp hxu).1 h
        have hnew : (p, q) ∉ s := fun h =>
          Finset.notMem_erase p t (Finset.mem_of_mem_erase (hs (p, q) h).1)
        refine ⟨insert (p, q) s, ?_, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact ⟨hp, hqt, hlt, hle⟩
          · exact ⟨hu.1 (hs a ha).1, hu.1 (hs a ha).2.1, (hs a ha).2.2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha <;>
            rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact avoids b hb
          · exact (avoids a ha).symm
          · exact hd a ha b hb hab
        · rw [← t.add_sum_erase _ hp, ← (t.erase p).add_sum_erase _ hq, Finset.sum_insert hnew]
          have hweight : (q : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast hlt.le)
          dsimp only
          unfold u at hm
          linarith only [hm, hweight]
      · have hnext (q : ℕ) (hq : q ∈ t.erase p) : 2 * p ≤ q :=
          le_of_not_ge fun h => hpair ⟨q, hq, h⟩
        obtain ⟨s, hs, hd, hm⟩ :=
          ih (t.erase p) (Finset.erase_ssubset hp) (2 * p) (by positivity) hnext
        refine ⟨s, ?_, hd, ?_⟩
        · intro a ha
          exact ⟨Finset.mem_of_mem_erase (hs a ha).1, Finset.mem_of_mem_erase (hs a ha).2.1,
            (hs a ha).2.2⟩
        · rw [← t.add_sum_erase _ hp]
          have hweight : (p : ℝ)⁻¹ ≤ (C : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast hmin p hp)
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev] at hm
          linarith only [hm, hweight]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      refine ⟨∅, by simp, by simp, ?_⟩
      rw [Finset.sum_empty, Finset.sum_empty]
      positivity

/-- There are disjoint comparable prime pairs beyond any threshold whose
smaller members have arbitrarily large total reciprocal mass. -/
theorem exists_prime_pairs (B : ℕ) (K : ℝ) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint ({a.1, a.2} : Finset ℕ) {b.1, b.2}) ∧
      K ≤ ∑ a ∈ s, (a.1 : ℝ)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K + 4)
  obtain ⟨t, ht, hmass⟩ := primes_large_sum B n
  obtain ⟨s, hs, hd, hm⟩ := select_pairs t 1 Nat.one_pos (fun p hp => (ht p hp).1.pos)
  refine ⟨s, ?_, hd, ?_⟩
  · intro a ha
    obtain ⟨hp, hq, hlt, hle⟩ := hs a ha
    exact ⟨(ht a.1 hp).1, (ht a.2 hq).1, (ht a.1 hp).2, hlt, hle⟩
  · rw [Nat.cast_one, inv_one] at hm
    linarith only [hn, hmass, hm]

private theorem den_prime_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    ((p : ℚ) / q).den = q := by
  have he := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (q : ℤ))
    (by exact_mod_cast hq.pos)
    (by simpa only [Int.natAbs_natCast] using (Nat.coprime_primes hp hq).mpr h)
  simpa only [Int.cast_natCast, Int.ofNat_inj] using he

/-- Large prime swaps send every site of a finite nonzero list outside
any fixed finite set. The reduced denominator of the ratio is the only
quantity that needs to be bounded. -/
theorem exists_swap_bound (J E : Finset ℚ) (hJ : 0 ∉ J) :
    ∃ B : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → B < p → B < q → p ≠ q →
      ∀ s ∈ J, (p : ℚ) / q * s ∉ E ∧ (q : ℚ) / p * s ∉ E := by
  let B := J.sup (fun s => E.sup (fun e => (e / s).den))
  have avoids (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqB : B < q) (hpq : p ≠ q)
      (s : ℚ) (hs : s ∈ J) : (p : ℚ) / q * s ∉ E := by
    intro he
    have hs0 : s ≠ 0 := fun h => hJ (h ▸ hs)
    have hden : (((p : ℚ) / q * s) / s).den ≤ B :=
      (Finset.le_sup (f := fun e => (e / s).den) he).trans
        (Finset.le_sup (f := fun z => E.sup (fun e => (e / z).den)) hs)
    rw [mul_div_cancel_right₀ _ hs0, den_prime_ratio hp hq hpq] at hden
    exact hqB.not_ge hden
  exact ⟨B, fun p q hp hq hpB hqB hne s hs =>
    ⟨avoids p q hp hq hqB hne s hs, avoids q p hq hp hpB hne.symm s hs⟩⟩

end ArrayChowla.Swap
end

-- Chowla.Witness.Directions
/-! # Independent directions and one Cauchy–Schwarz step

Each direction is the difference of two independent uniform samples
from a nonempty finite set. Keeping the pairs, even when differences
coincide, retains the exact multiplicities.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace ArrayChowla.Witness

section Means

variable {X Y Z : Type*}

theorem re_avg (A : Finset X) (F : X → ℂ) :
    (𝔼 x ∈ A, F x).re = 𝔼 x ∈ A, (F x).re := by
  simp [Finset.expect_eq_sum_div_card]

theorem star_avg (A : Finset X) (F : X → ℂ) :
    star (𝔼 x ∈ A, F x) = 𝔼 x ∈ A, star (F x) := by
  simp [Finset.expect_eq_sum_div_card]

theorem avg_norm_sq (A : Finset X) (F : X → ℂ) :
    ‖𝔼 x ∈ A, F x‖ ^ 2 = 𝔼 x ∈ A, 𝔼 y ∈ A, (F x * star (F y)).re := by
  rw [← mul_star_re_eq_norm_sq, star_avg, Finset.expect_mul_expect]
  simp only [re_avg]

theorem avg_sq (A : Finset X) (ha : A.Nonempty) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ 2 ≤ 𝔼 x ∈ A, f x ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq A f (fun _ => (1 : ℝ))
  simpa [Finset.expect_const ha] using h

/-- Signed Jensen for exponents 1, 2, 4, ... -/
theorem avg_pow (A : Finset X) (ha : A.Nonempty) (n : ℕ) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ (2 ^ n) ≤ 𝔼 x ∈ A, f x ^ (2 ^ n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' (2 : ℕ) n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (avg_sq A ha f) _).trans (ih fun x => f x ^ 2)

theorem avg_cycle {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (A : Finset X) (B : Finset Y) (C : Finset Z) (F : X → Y → Z → M) :
    (𝔼 x ∈ A, 𝔼 y ∈ B, 𝔼 z ∈ C, F x y z) =
      𝔼 y ∈ B, 𝔼 z ∈ C, 𝔼 x ∈ A, F x y z := by
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  exact Finset.expect_comm _ _ _

theorem sq_re_le_sq_norm (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end Means

/-- Sample a direction from a nonempty finite set. -/
abbrev Dir (G : Type*) := {Q : Finset G // Q.Nonempty}

variable {G : Type*}

def pairs (Q : Dir G) : Finset (G × G) := Q.val ×ˢ Q.val

theorem pairs_ne (Q : Dir G) : (pairs Q).Nonempty :=
  Q.property.product Q.property

def draws : List (Dir G) → Finset (List (G × G))
  | [] => {[]}
  | Q :: A => (pairs Q ×ˢ draws A).image (fun p => p.1 :: p.2)

theorem draws_ne (A : List (Dir G)) : (draws A).Nonempty := by
  induction A with
  | nil => exact ⟨[], by simp [draws]⟩
  | cons Q A ih =>
    rw [draws]
    exact ((pairs_ne Q).product ih).image _

variable [AddCommGroup G]

def step (p : G × G) : G := p.2 - p.1

def steps (ps : List (G × G)) : List G := ps.map step

theorem avg_draws_cons {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (Q : Dir G) (A : List (Dir G)) (F : List G → M) :
    (𝔼 d ∈ draws (Q :: A), F (steps d)) =
      𝔼 p ∈ pairs Q, 𝔼 d ∈ draws A, F (step p :: steps d) := by
  have hin : Function.Injective (fun p : (G × G) × List (G × G) => p.1 :: p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa using h
  rw [draws, Finset.expect_image hin.injOn, Finset.expect_product]
  rfl

variable [Fintype G]

/-- The law of a sampled difference can be represented by two independent
    translates of a common uniform origin. -/
theorem re_shift (Q : Dir G) (A B : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) =
      (𝔼 x, (𝔼 a ∈ Q.val, A (x + a)) * star (𝔼 b ∈ Q.val, B (x + b))).re := by
  simp only [star_avg, Finset.expect_mul_expect, re_avg]
  rw [pairs, Finset.expect_product, avg_cycle Finset.univ Q.val Q.val]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro b _
  symm
  apply Fintype.expect_equiv (Equiv.addRight a)
  intro x
  simp only [Equiv.coe_addRight, step]
  rw [show x + a + (b - a) = x + b by abel]

theorem re_square (Q : Dir G) (A : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re) =
      𝔼 x, ‖𝔼 a ∈ Q.val, A (x + a)‖ ^ 2 := by
  unfold multiplicativeDerivative
  rw [re_shift Q A A]
  simp only [re_avg, mul_star_re_eq_norm_sq]

/-- Remove the bounded side of one direction. -/
theorem drop_side (Q : Dir G) (A B : G → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) ^ 2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re := by
  rw [re_shift, re_square]
  refine (sq_re_le_sq_norm _).trans ?_
  refine (norm_expect_mul_star_sq_le _ _).trans ?_
  apply mul_le_of_le_one_right (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  apply pow_le_one₀ (norm_nonneg _)
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Q.property fun _ _ => hB _)

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Box
/-! # Alternating box averages and uniform directions -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace ArrayChowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating cube average with independent difference directions.
    The empty cube has value the real part of the ordinary mean. -/
def box (A : List (Dir G)) (f : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 x, (cubeProduct f (steps r) x).re

@[simp] theorem box_nil (f : G → ℂ) : box [] f = 𝔼 x, (f x).re := by
  simp [box, draws, steps]

theorem box_cons (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f = 𝔼 p ∈ pairs Q, box A (multiplicativeDerivative f (step p)) := by
  unfold box
  rw [avg_draws_cons Q A (fun hs => 𝔼 x, (cubeProduct f hs x).re)]
  simp only [cubeProduct_cons_eq_derivative]

theorem box_append (A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ B) f = 𝔼 r ∈ draws A, box B (cubeProduct f (steps r)) := by
  induction A generalizing f with
  | nil =>
    have he : cubeProduct f [] = f := funext (cubeProduct_nil f)
    simp [draws, steps, he]
  | cons Q A ih =>
    rw [List.cons_append, box_cons,
      avg_draws_cons Q A (fun hs => box B (cubeProduct f hs))]
    apply Finset.expect_congr rfl
    intro p _
    rw [ih]
    apply Finset.expect_congr rfl
    intro r _
    exact congrArg (box B) (funext (cubeProduct_cons_eq_derivative f _ _)).symm

theorem box_perm {A B : List (Dir G)} (h : A.Perm B) (f : G → ℂ) :
    box A f = box B f := by
  induction h generalizing f with
  | nil => rfl
  | cons Q _ ih => simp only [box_cons, ih]
  | swap Q R A =>
    simp only [box_cons]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro a _
    apply Finset.expect_congr rfl
    intro b _
    rw [multiplicativeDerivative_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem box_singleton (Q : Dir G) (f : G → ℂ) :
    box [Q] f = 𝔼 x, ‖𝔼 a ∈ Q.val, f (x + a)‖ ^ 2 := by
  simp only [box_cons, box_nil]
  exact re_square Q f

theorem box_nonneg {A : List (Dir G)} (hA : A ≠ []) (f : G → ℂ) :
    0 ≤ box A f := by
  cases A with
  | nil => exact absurd rfl hA
  | cons Q A =>
    have he : (Q :: A).Perm (A ++ [Q]) := List.perm_append_comm (l₁ := [Q])
    rw [box_perm he, box_append]
    apply Finset.expect_nonneg
    intro r _
    rw [box_singleton]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem box_le_one (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    box A f ≤ 1 := by
  apply Finset.expect_le (draws_ne A)
  intro r _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (Complex.re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

theorem box_star (A : List (Dir G)) (f : G → ℂ) :
    box A (fun x => star (f x)) = box A f := by
  simp only [box, cubeProduct_star]
  simp only [Complex.star_def, Complex.conj_re]

omit [Fintype G] in
theorem cube_translate (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    cubeProduct (fun y => f (y + t)) hs x = cubeProduct f hs (x + t) := by
  induction hs generalizing x with
  | nil => simp
  | cons h hs ih =>
    simp only [cubeProduct_cons, ih]
    rw [add_right_comm x h t]

theorem box_translate (A : List (Dir G)) (f : G → ℂ) (t : G) :
    box A (fun x => f (x + t)) = box A f := by
  simp only [box, cube_translate]
  apply Finset.expect_congr rfl
  intro r _
  exact Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem box_cross (A : List (Dir G)) (f : G → ℂ) (h k : G) :
    box A (fun x => star (f (x + h)) * f (x + k)) =
      box A (multiplicativeDerivative f (k - h)) := by
  have he : (fun x => star (f (x + h)) * f (x + k)) =
      (fun x => star (multiplicativeDerivative f (k - h) (x + h))) := by
    funext x
    simp only [multiplicativeDerivative, star_mul, star_star]
    rw [show x + h + (k - h) = x + k by abel, mul_comm]
  rw [he, box_star, box_translate]

/-- A uniform direction. -/
def full (G : Type*) [Fintype G] [Nonempty G] : Dir G := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem box_full (A : List (Dir G)) (f : G → ℂ) :
    box (full G :: A) f = 𝔼 t, box A (multiplicativeDerivative f t) := by
  rw [box_cons, pairs, Finset.expect_product, Finset.expect_comm]
  change (𝔼 a, 𝔼 b, box A (multiplicativeDerivative f (a - b))) = _
  exact expect_pair_sub_real (fun t => box A (multiplicativeDerivative f t))

theorem box_uniform (n : ℕ) (f : G → ℂ) :
    box (List.replicate n (full G)) f = (gowersMoment n f).re := by
  induction n generalizing f with
  | zero => simp [gowersMoment]
  | succ n ih =>
    rw [List.replicate_succ, box_full, gowersMoment, expect_re]
    simp only [ih]

theorem box_uniform_pow (n : ℕ) (hn : 0 < n) (f : G → ℂ) :
    box (List.replicate n (full G)) f = gowersNorm n f ^ (2 ^ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [box_uniform, gowersNorm_pow]

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Mixed
/-! # One distinguished vertex in a pair of boxes -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace ArrayChowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating product over all vertices except the origin. -/
def puncture (f : G → ℂ) : List G → G → ℂ
  | [], _ => 1
  | h :: hs, x => puncture f hs x * star (cubeProduct f hs (x + h))

omit [Fintype G] in
theorem cube_puncture (f : G → ℂ) (hs : List G) (x : G) :
    cubeProduct f hs x = f x * puncture f hs x := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih => rw [cubeProduct_cons, ih, puncture, mul_assoc]

omit [Fintype G] in
theorem puncture_derivative (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture (multiplicativeDerivative f t) hs x =
      puncture f hs x * star (puncture f hs (x + t)) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_derivative, puncture, puncture, add_right_comm x t h]
    simp only [star_mul, star_star]
    ring

omit [Fintype G] in
theorem puncture_star (f : G → ℂ) (hs : List G) (x : G) :
    puncture (fun y => star (f y)) hs x = star (puncture f hs x) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_star, puncture, star_mul, mul_comm]

omit [Fintype G] in
theorem puncture_cons (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture f (t :: hs) x =
      star (f (x + t)) * puncture (multiplicativeDerivative f t) hs x := by
  rw [puncture, puncture_derivative, cube_puncture, star_mul]
  ring

/-- The two independent families of directions share exactly one vertex.
    Its function is z, and off that vertex the families carry f and g. -/
def mixed (A B : List (Dir G)) (z f g : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 s ∈ draws B,
    𝔼 x, (z x * puncture f (steps r) x * puncture g (steps s) x).re

theorem mixed_swap (A B : List (Dir G)) (z f g : G → ℂ) :
    mixed A B z f g = mixed B A z g f := by
  unfold mixed
  rw [Finset.expect_comm]
  simp only [mul_right_comm (z _) (puncture f _ _) (puncture g _ _)]

theorem mixed_step_fixed (Q : Dir G) (u v : List G) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (z x * puncture f (step p :: u) x * puncture g v x).re)^2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x,
        (multiplicativeDerivative z (step p) x *
          puncture (multiplicativeDerivative f (step p)) u x *
          puncture (multiplicativeDerivative g (step p)) v x).re := by
  let A := fun x => z x * puncture f u x * puncture g v x
  have he (p : G × G) (x : G) : z x * puncture f (step p :: u) x * puncture g v x =
      A x * star (cubeProduct f u (x + step p)) := by
    rw [puncture]
    unfold A
    ring
  simp only [he]
  refine (drop_side Q A (cubeProduct f u) (cubeProduct_norm_le_one f hf u)).trans_eq ?_
  apply Finset.expect_congr rfl
  intro p _
  apply Finset.expect_congr rfl
  intro x _
  rw [puncture_derivative, puncture_derivative]
  congr 1
  simp only [multiplicativeDerivative, A, star_mul]
  ring

/-- Remove one bounded face, with all other directions held fixed. -/
theorem mixed_step (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    mixed (Q :: A) B z f g ^ 2 ≤
      𝔼 p ∈ pairs Q, mixed A B (multiplicativeDerivative z (step p))
        (multiplicativeDerivative f (step p)) (multiplicativeDerivative g (step p)) := by
  unfold mixed
  rw [avg_draws_cons Q A (fun hs =>
    𝔼 s ∈ draws B, 𝔼 x, (z x * puncture f hs x * puncture g (steps s) x).re)]
  rw [avg_cycle (pairs Q) (draws A) (draws B), avg_cycle (pairs Q) (draws A) (draws B)]
  refine (avg_sq _ (draws_ne A) _).trans ?_
  apply Finset.expect_le_expect
  intro r _
  refine (avg_sq _ (draws_ne B) _).trans ?_
  exact Finset.expect_le_expect fun s _ => mixed_step_fixed Q (steps r) (steps s) z f g hf

theorem mixed_cons (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (ih : ∀ t : G, (mixed A B (multiplicativeDerivative z t)
        (multiplicativeDerivative f t) (multiplicativeDerivative g t)) ^
          (2 ^ (A.length + B.length)) ≤ box (A ++ B) (multiplicativeDerivative z t)) :
    mixed (Q :: A) B z f g ^ (2 ^ ((Q :: A).length + B.length)) ≤ box ((Q :: A) ++ B) z := by
  rw [List.length_cons, Nat.add_right_comm A.length 1 B.length,
    pow_succ', pow_mul, List.cons_append, box_cons]
  refine (pow_le_pow_left₀ (sq_nonneg _) (mixed_step Q A B z f g hf) _).trans ?_
  refine (avg_pow _ (pairs_ne Q) _ _).trans ?_
  exact Finset.expect_le_expect fun p _ => ih (step p)

/-- One-vertex Gowers–Cauchy–Schwarz for the two independent families.
    The result includes the empty family case, where both sides are signed. -/
theorem mixed_bound (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    mixed A B z f g ^ (2 ^ (A.length + B.length)) ≤ box (A ++ B) z := by
  induction A generalizing z f g with
  | nil =>
    induction B generalizing z f g with
    | nil => simp [mixed, draws, steps, puncture]
    | cons Q B ih =>
      rw [mixed_swap, Nat.add_comm ([] : List (Dir G)).length, List.nil_append]
      have hstep (t : G) := ih (multiplicativeDerivative z t) (multiplicativeDerivative f t)
        (multiplicativeDerivative g t) (multiplicativeDerivative_norm_le_one f hf t)
        (multiplicativeDerivative_norm_le_one g hg t)
      have hswap (t : G) : mixed B [] (multiplicativeDerivative z t)
          (multiplicativeDerivative g t) (multiplicativeDerivative f t) ^
          (2 ^ (B.length + ([] : List (Dir G)).length)) ≤
          box (B ++ []) (multiplicativeDerivative z t) := by
        rw [mixed_swap]
        simpa only [List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil]
          using hstep t
      simpa only [List.append_nil] using mixed_cons Q B [] z g f hg hswap
  | cons Q A ih =>
    apply mixed_cons Q A B z f g hf
    intro t
    exact ih _ _ _ (multiplicativeDerivative_norm_le_one f hf t)
      (multiplicativeDerivative_norm_le_one g hg t)

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Origin
/-! # Duplicating the label and removing the common origin -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace ArrayChowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A punctured face after the first step has been fixed. -/
def leaf (A : List (Dir G)) (f : G → ℂ) (h x : G) : ℂ :=
  𝔼 r ∈ draws A, star (f (x + h)) * puncture (multiplicativeDerivative f h) (steps r) x

theorem box_origin (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f =
      (𝔼 x, f x * (𝔼 a ∈ pairs Q, leaf A f (step a) x)).re := by
  rw [box_cons]
  simp only [leaf, Finset.mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs Q) (draws A)]
  apply Finset.expect_congr rfl
  intro a _
  unfold box
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro x _
  rw [cube_puncture, multiplicativeDerivative, mul_assoc]

/-- The two families after the original common vertex is removed. -/
def corner (A B : List (Dir G)) (f : G → ℂ) (h k : G) : ℝ :=
  mixed A B (fun x => star (f (x + h)) * f (x + k))
    (multiplicativeDerivative f h) (fun x => star (multiplicativeDerivative f k x))

theorem leaf_cross (A B : List (Dir G)) (f : G → ℂ) (h k : G) :
    (𝔼 x, (leaf A f h x * star (leaf B f k x)).re) = corner A B f h k := by
  simp only [leaf, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (draws A) (draws B)]
  unfold corner mixed
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro x _
  simp only [puncture_star, star_mul, star_star]
  congr 1
  ring

theorem corner_bound (A B : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h k : G) :
    corner A B f h k ^ (2 ^ (A.length + B.length)) ≤
      box (A ++ B) (multiplicativeDerivative f (k - h)) := by
  rw [← box_cross]
  exact mixed_bound A B _ _ _ (multiplicativeDerivative_norm_le_one f hf h)
    (fun x => by rw [norm_star]; exact multiplicativeDerivative_norm_le_one f hf k x)

variable {I : Type*}

/-- Cauchy–Schwarz at the original common vertex. The label and all
    its sampled directions are independently duplicated. -/
theorem drop_origin (S : Finset I) (Q : I → Dir G) (A : I → List (Dir G))
    {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (Q i :: A i) f) ^ 2 ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        corner (A i) (A j) f (step a) (step b) := by
  let V := fun (i : I) (x : G) => 𝔼 a ∈ pairs (Q i), leaf (A i) f (step a) x
  have he : (𝔼 i ∈ S, box (Q i :: A i) f) =
      (𝔼 x, f x * (𝔼 i ∈ S, V i x)).re := by
    rw [re_avg]
    simp_rw [Finset.mul_expect S, re_avg S]
    rw [Finset.expect_comm Finset.univ S]
    apply Finset.expect_congr rfl
    intro i _
    rw [box_origin, re_avg]
  have hcs := norm_expect_mul_star_sq_le f (fun x => star (𝔼 i ∈ S, V i x))
  simp only [star_star, norm_star] at hcs
  have hmax : (𝔼 x, ‖f x‖ ^ 2) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)
  rw [he]
  refine (sq_re_le_sq_norm _).trans (hcs.trans ?_)
  refine (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) hmax).trans_eq ?_
  simp only [avg_norm_sq]
  rw [avg_cycle Finset.univ S S]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro j _
  simp only [V, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs (Q i)) (pairs (Q j))]
  simp only [leaf_cross]

/-- Before invoking coprimality, the new direction is the difference
    of an independent step from each of the two labels. -/
theorem merge_difference (S : Finset I) (hS : S.Nonempty) (Q : I → Dir G)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 * 2 ^ (t + t)) ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a)) := by
  let A : I → List (Dir G) := fun i => List.replicate t (Q i)
  simp only [List.replicate_succ (n := t)]
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (drop_origin S Q A hf) _).trans ?_
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro i _
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro j _
  refine (avg_pow _ (pairs_ne (Q i)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro a _
  refine (avg_pow _ (pairs_ne (Q j)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro b _
  simpa only [A, List.length_replicate] using
    corner_bound (A i) (A j) hf (step a) (step b)

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Merge
/-! # One replacement with a uniform direction -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace ArrayChowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

variable {I : Type*}

/-- The only mixing property needed of a family of directions. -/
def Mixing (S : Finset I) (Q : I → Dir G) (ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ F : G → ℝ, (∀ x, |F x| ≤ 1) →
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j), F (step b - step a)) ≤
      (𝔼 t, F t) + ε

theorem abs_box_le (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    |box A f| ≤ 1 := by
  unfold box
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le (draws_ne A) ?_)
  intro r _
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  exact (Complex.abs_re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

variable {S : Finset I} {Q : I → Dir G} {ε : ℝ}

/-- Replace the difference of two sampled directions at distinct labels
    by a uniform direction. On the diagonal the whole cost is at most one. -/
theorem Mixing.one (hm : Mixing S Q ε) (hε : 0 ≤ ε)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (A : List (Dir G)) {f : G → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
      box A (multiplicativeDerivative f (step b - step a))) ≤
      box (full G :: A) f + (ε + if j = i then 1 else 0) := by
  by_cases he : j = i
  · rw [ite_eq_left he]
    have h0 := box_nonneg (A := full G :: A) (by simp) f
    refine le_trans (b := 1) ?_ (by linarith)
    apply Finset.expect_le (pairs_ne _)
    intro a _
    apply Finset.expect_le (pairs_ne _)
    intro b _
    exact box_le_one A (multiplicativeDerivative_norm_le_one f hf _)
  · rw [ite_eq_right he, add_zero, box_full]
    exact hm i hi j hj (Ne.symm he) (fun t => box A (multiplicativeDerivative f t))
      (fun t => abs_box_le A (multiplicativeDerivative_norm_le_one f hf t))

/-- One replacement, with the powers and diagonal cost explicit. -/
theorem Mixing.merge (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
  rw [pow_succ' (2 : ℕ)]
  refine (merge_difference S hS Q t hf).trans ?_
  have hdiag (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, (ε + if j = i then (1 : ℝ) else 0)) = ε + 1 / S.card := by
    rw [Finset.expect_add_distrib, Finset.expect_const hS]
    simp [Finset.expect_eq_sum_div_card, hi]
  have hstep (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a))) ≤
      (𝔼 j ∈ S, box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
    rw [← hdiag i hi, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun j hj => hm.one hε hi hj _ hf
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const hS]

theorem box_suffix (R A : List (Dir G)) (f : G → ℂ) :
    box (A ++ R) f = 𝔼 r ∈ draws R, box A (cubeProduct f (steps r)) := by
  rw [box_perm (List.perm_append_comm (l₁ := A) (l₂ := R)), box_append]

theorem box_splice (R A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ (B ++ (full G :: R))) f =
      𝔼 r ∈ draws R, box (full G :: (A ++ B)) (cubeProduct f (steps r)) := by
  rw [← List.append_assoc, box_perm List.perm_middle]
  rw [← List.cons_append, box_suffix R]

/-- Retain all additional directions and average them back after Jensen. -/
theorem Mixing.merge_suffix (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i) ++ R) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (List.replicate t (Q i) ++ (List.replicate t (Q j) ++ (full G :: R))) f) +
      (ε + 1 / S.card) := by
  simp only [box_splice R, box_suffix R]
  rw [Finset.expect_comm S (draws R), ← avg_cycle (draws R) S S]
  refine (avg_pow _ (draws_ne R) _ _).trans ?_
  have hstep (r : List (G × G)) (_ : r ∈ draws R) :=
    hm.merge hε hS t (cubeProduct_norm_le_one f hf (steps r))
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const (draws_ne R)]

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Iterate
/-! # Iteration of the coprime-direction replacement -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace ArrayChowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

section Powers

/-- Powers on the unit interval amplify an additive comparison error
    by at most the exponent. -/
theorem pow_le_error {x y δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hδ : 0 ≤ δ) (h : x ≤ y + δ) (n : ℕ) :
    x ^ n ≤ y ^ n + n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    calc
      _ ≤ (y ^ n + n * δ) * x := mul_le_mul_of_nonneg_right ih hx
      _ = y ^ n * x + n * δ * x := add_mul _ _ _
      _ ≤ y ^ n * (y + δ) + n * δ :=
        (add_le_add) (mul_le_mul_of_nonneg_left h (pow_nonneg hy _))
          (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hδ) hx')
      _ ≤ _ := by
        have hh := mul_le_of_le_one_left hδ (show y ^ n ≤ 1 from pow_le_one₀ hy hy')
        linarith only [hh]

/-- Number of squarings needed to replace one block of t steps. -/
def depth : ℕ → ℕ
  | 0 => 0
  | t + 1 => t + t + 1 + depth t + depth t

def cost : ℕ → ℝ
  | 0 => 0
  | t + 1 => cost t + (2 : ℝ) ^ depth t * (cost t + 2 ^ depth t)

theorem cost_nonneg (t : ℕ) : 0 ≤ cost t := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    rw [cost]
    positivity

theorem three_powers (t : ℕ) {x y z w δ : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hδ : 0 ≤ δ) (h₁ : x ^ (2 ^ (t + t + 1)) ≤ y + δ)
    (h₂ : y ^ (2 ^ depth t) ≤ z + cost t * δ)
    (h₃ : z ^ (2 ^ depth t) ≤ w + cost t * δ) :
    x ^ (2 ^ depth (t + 1)) ≤ w + cost (t + 1) * δ := by
  have he := pow_le_error (pow_nonneg hx _) (pow_le_one₀ hx hx') hy hy' hδ h₁ (2 ^ depth t)
  have h₄ : (x ^ (2 ^ (t + t + 1))) ^ (2 ^ depth t) ≤
      z + (cost t + 2 ^ depth t) * δ := by
    push_cast at he
    linarith only [he, h₂]
  have hh := cost_nonneg t
  have h₅ := pow_le_error (pow_nonneg (pow_nonneg hx _) _)
    (pow_le_one₀ (pow_nonneg hx _) (pow_le_one₀ hx hx'))
    hz hz' (by positivity) h₄ (2 ^ depth t)
  push_cast at h₅
  rw [depth, pow_add (2 : ℕ) (_ + _) (depth t), pow_add (2 : ℕ) _ (depth t),
    pow_mul, pow_mul, cost]
  linarith only [h₅, h₃]

end Powers

/-- A block of uniform directions, of the final order for t steps. -/
def block (G : Type*) [Fintype G] [Nonempty G] (t : ℕ) : List (Dir G) :=
  List.replicate (2 ^ t - 1) (full G)

theorem block_succ (t : ℕ) (R : List (Dir G)) :
    block G (t + 1) ++ R = block G t ++ (block G t ++ (full G :: R)) := by
  have h : 2 ^ (t + 1) - 1 = (2 ^ t - 1) + ((2 ^ t - 1) + 1) := by
    have hp : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
    rw [pow_succ]
    omega
  unfold block
  rw [h, List.replicate_add, List.replicate_add]
  simp only [List.replicate_one, List.append_assoc, List.cons_append, List.nil_append]

variable {I : Type*} {S : Finset I} {Q : I → Dir G} {ε : ℝ}

/-- Replacing a family of t repeated directions by 2^t − 1 independent
    uniform directions. R records all outer directions held in reserve. -/
theorem Mixing.iterate (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i) ++ R) f) ^ (2 ^ depth t) ≤
      box (block G t ++ R) f + cost t * (ε + 1 / S.card) := by
  induction t generalizing R with
  | zero => simp [block, depth, cost, Finset.expect_const hS]
  | succ t ih =>
    let A := fun i => List.replicate t (Q i)
    let U := block G t
    let T := full G :: R
    let δ := ε + 1 / S.card
    let Y := 𝔼 i ∈ S, 𝔼 j ∈ S, box (A i ++ (A j ++ T)) f
    let Z := 𝔼 j ∈ S, box (A j ++ (U ++ T)) f
    have hsecond : Y ^ (2 ^ depth t) ≤ Z + cost t * δ := by
      unfold Y Z
      rw [Finset.expect_comm]
      refine (avg_pow S hS (depth t) _).trans ?_
      have hpt (j : I) (_ : j ∈ S) :
          (𝔼 i ∈ S, box (A i ++ (A j ++ T)) f) ^ (2 ^ depth t) ≤
          box (A j ++ (U ++ T)) f + cost t * δ := by
        rw [box_perm (List.perm_append_comm_assoc (A j) U T)]
        exact ih (A j ++ T)
      refine (Finset.expect_le_expect hpt).trans_eq ?_
      rw [Finset.expect_add_distrib, Finset.expect_const hS]
    rw [block_succ]
    refine three_powers t ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hm.merge_suffix hε hS t R hf)
      hsecond (ih (U ++ T))
    · apply Finset.expect_nonneg
      intro i _
      exact box_nonneg (by simp [List.replicate_succ]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro i _
      apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp) f
    · exact Finset.expect_le hS fun _ _ => Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp [T]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · exact add_nonneg hε (by positivity)

/-- The final uniform box is exactly the ambient Gowers power. -/
theorem Mixing.concat (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    {t : ℕ} (ht : 0 < t) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i)) f) ^ (2 ^ depth t) ≤
      gowersNorm (2 ^ t - 1) f ^ (2 ^ (2 ^ t - 1)) + cost t * (ε + 1 / S.card) := by
  have hpow : 1 < (2 : ℕ) ^ t := one_lt_pow₀ (by decide) ht.ne'
  have he := hm.iterate hε hS t [] hf
  simpa only [List.append_nil, block, box_uniform_pow _ (Nat.sub_pos_of_lt hpow)] using he

end ArrayChowla.Witness
end
end

-- Chowla.Reverse.Cubes
/-! # Counting interval cubes and their repeated vertices -/

noncomputable section
open Filter OAI.Erdos3
open scoped Topology Classical
namespace ArrayChowla.Reverse

abbrev window (H : ℕ) : Finset ℤ := Finset.Ico 0 H

abbrev Cube (j H : ℕ) := SupportedCube j (window H : Set ℤ)

variable {j H : ℕ}

/-- The shift attached to a vertex. All points of a supported cube are nonnegative. -/
def vertex (p : Cube j H) (ω : Fin j → Bool) : ℕ :=
  (p.val.2 + cubeShift p.val.1 ω).toNat

/-- A small nonnegative box of base points and steps fits inside the interval. -/
private def smallCube {r : ℕ} (hr : r + j * r < H)
    (u : Fin (r + 1) × (Fin j → Fin (r + 1))) : Cube j H := by
  refine ⟨((fun i => ((u.2 i).val : ℤ)), (u.1.val : ℤ)), ?_⟩
  intro ω
  change ((u.1.val : ℤ) + ∑ i, if ω i then ((u.2 i).val : ℤ) else 0) ∈ window H
  have h₁ : 0 ≤ ∑ i, if ω i then ((u.2 i).val : ℤ) else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split <;> omega
  have h₂ : (∑ i, if ω i then ((u.2 i).val : ℤ) else 0) ≤ (j : ℤ) * r := by
    calc
      _ ≤ ∑ _i : Fin j, (r : ℤ) := Finset.sum_le_sum fun i _ => by split <;> omega
      _ = _ := by simp
  have h₃ : (r : ℤ) + j * (r : ℤ) < H := by exact_mod_cast hr
  exact Finset.mem_Ico.mpr (by omega)

private theorem smallCube_injective {r : ℕ} (hr : r + j * r < H) :
    Function.Injective (smallCube hr) := by
  intro u v he
  apply Prod.ext
  · apply Fin.ext
    exact_mod_cast (show (u.1.val : ℤ) = v.1.val from congrArg (fun p => p.val.2) he)
  · funext i
    apply Fin.ext
    exact_mod_cast (show ((u.2 i).val : ℤ) = (v.2 i).val from
      congrArg (fun p => p.val.1 i) he)

/-- The total number of cubes grows at least as fast as (H / (j+1))^(j+1). -/
theorem card_cube_lower (j : ℕ) (hH : 0 < H) :
    H ^ (j + 1) ≤ (j + 1) ^ (j + 1) * Nat.card (Cube j H) := by
  let r := (H - 1) / (j + 1)
  have hd : (H - 1) % (j + 1) + (j + 1) * r = H - 1 := Nat.mod_add_div _ _
  have hm := Nat.mod_lt (H - 1) (by omega : 0 < j + 1)
  have hr : r + j * r < H := by rw [add_mul, one_mul] at hd; omega
  have hu : H ≤ (j + 1) * (r + 1) := by rw [mul_add, mul_one]; omega
  have hj : (r + 1) ^ (j + 1) ≤ Nat.card (Cube j H) := by
    have h := Nat.card_le_card_of_injective (smallCube hr) (smallCube_injective hr)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, pow_succ, Nat.mul_comm (r+1)] using h
  exact (Nat.pow_le_pow_left hu _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hj)

/-- The cubes on which two different Boolean vertices give the same shift. -/
noncomputable def diagonals (j H : ℕ) : Finset (Cube j H) :=
  Finset.univ.filter fun p => ¬ Function.Injective (vertex p)

private abbrev Witness (j : ℕ) := (Fin j → Bool) × (Fin j → Bool) × Fin j

private def Collides (p : Cube j H) (k : Witness j) : Prop :=
  k.1 k.2.2 ≠ k.2.1 k.2.2 ∧ cubeShift p.val.1 k.1 = cubeShift p.val.1 k.2.1

private theorem witness_exists (p : ↥(diagonals j H)) : ∃ k, Collides p.val k := by
  have hb : ¬ Function.Injective (vertex p.val) :=
    (Finset.mem_filter.mp p.property).2
  unfold Function.Injective at hb
  push Not at hb
  obtain ⟨ω, ω', he, hn⟩ := hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  refine ⟨(ω, ω', i), hi, ?_⟩
  have h1 := Finset.mem_Ico.mp (p.val.property ω)
  have h2 := Finset.mem_Ico.mp (p.val.property ω')
  unfold vertex at he
  change cubeShift p.val.val.1 ω = cubeShift p.val.val.1 ω'
  omega

/-- Record the base in the slot of one differing bit and all the other axis points. -/
private def encode (p : Cube j H) (i : Fin j) (a : Fin j) : Fin H :=
  if a = i then
    ⟨p.val.2.toNat, by have h := Finset.mem_Ico.mp p.base_mem; omega⟩
  else
    ⟨(p.val.2 + p.val.1 a).toNat, by have h := Finset.mem_Ico.mp (p.axis_mem a); omega⟩

private theorem recover_step {u v : Fin j → ℤ} {ω ω' : Fin j → Bool} {i : Fin j}
    (hω : ω i ≠ ω' i) (hu : cubeShift u ω = cubeShift u ω')
    (hv : cubeShift v ω = cubeShift v ω') (h : ∀ a, a ≠ i → u a = v a) : u i = v i := by
  have aux (w : Fin j → Bool) :
      cubeShift u w - cubeShift v w = if w i then u i - v i else 0 := by
    unfold cubeShift
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · cases w i <;> simp
    · intro a _ ha
      simp [h a ha]
    · simp
  have h₁ := aux ω
  have h₂ := aux ω'
  rw [hu, hv] at h₁
  cases e₁ : ω i <;> cases e₂ : ω' i <;> simp [e₁, e₂] at hω h₁ h₂ <;> omega

private theorem recover_cube {p q : Cube j H} {k : Witness j}
    (hp : Collides p k) (hq : Collides q k)
    (he : encode p k.2.2 = encode q k.2.2) : p = q := by
  have hb : p.val.2 = q.val.2 := by
    have hp' := Finset.mem_Ico.mp p.base_mem
    have hq' := Finset.mem_Ico.mp q.base_mem
    have ee := congrArg Fin.val (congrFun he k.2.2)
    simp only [encode, ↓reduceIte] at ee
    omega
  have hs (a : Fin j) (ha : a ≠ k.2.2) : p.val.1 a = q.val.1 a := by
    have hp' := Finset.mem_Ico.mp (p.axis_mem a)
    have hq' := Finset.mem_Ico.mp (q.axis_mem a)
    have ee := congrArg Fin.val (congrFun he a)
    simp only [encode, ha, ↓reduceIte] at ee
    omega
  apply Subtype.ext
  refine Prod.ext (funext fun a => ?_) hb
  by_cases ha : a = k.2.2
  · subst a
    exact recover_step hp.1 hp.2 hq.2 hs
  · exact hs a ha

/-- At a fixed collision and differing bit, H^j codes suffice. -/
theorem card_diagonals_le (j H : ℕ) :
    (diagonals j H).card ≤ (2 ^ j * (2 ^ j * j)) * H ^ j := by
  choose k hk using (@witness_exists j H)
  let code (p : ↥(diagonals j H)) := (k p, encode p.val (k p).2.2)
  have hinj : Function.Injective code := by
    intro p q h
    have he : k p = k q := congrArg Prod.fst h
    have ec : encode p.val (k p).2.2 = encode q.val (k q).2.2 := congrArg Prod.snd h
    rw [he] at ec
    exact Subtype.ext (recover_cube (he ▸ hk p) (hk q) ec)
  have hcard := Fintype.card_le_of_injective code hinj
  simpa only [Witness, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] using hcard

theorem card_cube_pos (j : ℕ) (hH : 0 < H) : 0 < (Nat.card (Cube j H) : ℝ) := by
  have h : (window H).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  exact Nat.cast_pos.mpr (card_supportedCube_pos j h)

/-- The fraction of degenerate cubes tends to zero, with order-dependent bound O(1/H). -/
theorem eventually_diagonals_lt (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ((diagonals j H).card : ℝ) / Nat.card (Cube j H) < δ := by
  let B : ℕ := 2 ^ j * (2 ^ j * j)
  let C : ℕ := B * (j + 1) ^ (j + 1)
  have hlim : Tendsto (fun H : ℕ => (C : ℝ) / H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (gt_mem_nhds hδ)]
    with H hH hsmall
  refine lt_of_le_of_lt ?_ hsmall
  rw [div_le_div_iff₀ (card_cube_pos j hH) (by positivity)]
  have hmul : (diagonals j H).card * H ≤ C * Nat.card (Cube j H) := by
    calc
      _ ≤ B * H ^ j * H := Nat.mul_le_mul_right H (card_diagonals_le j H)
      _ = B * H ^ (j + 1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ B * ((j + 1) ^ (j + 1) * Nat.card (Cube j H)) :=
        Nat.mul_le_mul_left _ (card_cube_lower j hH)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  exact_mod_cast hmul

end ArrayChowla.Reverse
end

-- Chowla.LocalSieve.Kernel
/-! # A finite dual large sieve estimate

A square of side twice the length gives a triangular majorant for the
interval. The scalar product on this square is the nonnegative square
of a geometric sum, so a uniform row sum bound suffices.
-/

noncomputable section
noncomputable section

open Finset
open scoped ComplexConjugate BigOperators
namespace ArrayChowla.LocalSieve

/-- The nonnegative kernel obtained by averaging on a square. -/
def kernel (m : ℕ) (x y : ℂ) : ℝ :=
  ‖∑ k ∈ range m, (x * conj y)^k‖^2

theorem kernel_nonneg (m : ℕ) (x y : ℂ) : 0 ≤ kernel m x y := sq_nonneg _

theorem kernel_symm (m : ℕ) (x y : ℂ) : kernel m x y = kernel m y x := by
  unfold kernel
  rw [← Complex.norm_conj (∑ k ∈ range m, (x * conj y)^k)]
  simp only [map_sum, map_pow, map_mul, starRingEnd_self_apply, mul_comm (conj x)]

variable {ι : Type*} [Fintype ι]

private def wave (z c : ι → ℂ) (u : ℕ × ℕ) : ℂ :=
  ∑ i, c i * (z i)^u.1 * conj ((z i)^u.2)

private theorem square_expand (c : ι → ℂ) :
    ‖∑ i, c i‖^2 = ∑ a : ι × ι, (c a.1 * conj (c a.2)).re := by
  rw [Fintype.sum_prod_type]
  simp only [← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem grid_eq (m : ℕ) (z c : ι → ℂ) :
    ∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2 =
      ∑ i, ∑ j, (c i * conj (c j)).re * kernel m (z i) (z j) := by
  simp only [wave, square_expand]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let w := z i * conj (z j)
  have h : ∀ k l : ℕ,
      (c i * (z i)^k * conj ((z i)^l)) * conj (c j * (z j)^k * conj ((z j)^l)) =
        c i * conj (c j) * (w^k * conj (w^l)) := by
    intro k l
    simp only [w, map_mul, map_pow, mul_pow, starRingEnd_self_apply]
    ring
  rw [sum_product]
  simp only [h, ← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul]
  rw [Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.normSq_eq_norm_sq]
  rfl

private theorem grid_lower (N : ℕ) (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (N : ℝ) * (∑ n ∈ range N, ‖∑ i, c i * z i^n‖^2) ≤
      ∑ u ∈ range (2*N) ×ˢ range (2*N), ‖wave z c u‖^2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun u => (u.1 + u.2,u.2)
  have hi : Function.Injective f := by
    rintro ⟨n,l⟩ ⟨n',l'⟩ h
    obtain ⟨he, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.add_right_cancel he) rfl
  have hs : (range N ×ˢ range N).image f ⊆ range (2*N) ×ˢ range (2*N) := by
    intro u hu
    obtain ⟨⟨n,l⟩,hnl,rfl⟩ := mem_image.mp hu
    have hn : n < N := mem_range.mp (mem_product.mp hnl).1
    have hl : l < N := mem_range.mp (mem_product.mp hnl).2
    simp only [f, mem_product, mem_range]
    omega
  have he (n l : ℕ) : wave z c (f (n,l)) = ∑ i, c i * z i^n := by
    refine sum_congr rfl fun i _ => ?_
    change c i * z i^(n+l) * conj (z i^l) = _
    rw [pow_add, ← mul_assoc, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, hz, one_pow, one_pow, Complex.ofReal_one, mul_one]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f := fun u => ‖wave z c u‖^2) (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi.injOn, sum_product, mul_sum]
  simp only [he, sum_const, card_range, nsmul_eq_mul, le_refl]

private theorem grid_upper (m : ℕ) (z c : ι → ℂ) (A : ℝ)
    (hA : ∀ i, (∑ j, kernel m (z i) (z j)) ≤ A) :
    (∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2) ≤ A * ∑ i, ‖c i‖^2 := by
  let f (i j : ι) := ‖c i‖^2 * kernel m (z i) (z j)
  have h (i j : ι) :
      2 * ((c i * conj (c j)).re * kernel m (z i) (z j)) ≤ f i j + f j i := by
    have he := Complex.re_le_norm (c i * conj (c j))
    rw [norm_mul, Complex.norm_conj] at he
    unfold f
    rw [kernel_symm m (z j) (z i), ← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg ..)
    nlinarith only [he, sq_nonneg (‖c i‖ - ‖c j‖)]
  have hu : ∑ i, ∑ j, f i j ≤ A * ∑ i, ‖c i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold f
    rw [← mul_sum, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hA i) (sq_nonneg _)
  have hc := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [← mul_sum, sum_add_distrib] at hc
  rw [sum_comm (f := fun i j => f j i)] at hc
  rw [grid_eq]
  linarith only [hc,hu]

/-- Duality for the finite matrix of powers. -/
theorem large_sieve_of_kernel {N : ℕ} (hN : 0 < N) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ i, (∑ j, kernel (2*N) (z i) (z j)) ≤ (N : ℝ)*A)
    (f : ℕ → ℂ) :
    (∑ i, ‖∑ n ∈ range N, f n * z i^n‖^2) ≤ A * ∑ n ∈ range N, ‖f n‖^2 := by
  let u := fun i => ∑ n ∈ range N, f n * z i^n
  let S := ∑ i, ‖u i‖^2
  let c := fun i => conj (u i)
  let g := fun n : ℕ => ∑ i, c i * z i^n
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have he : (S : ℂ) = ∑ n ∈ range N, f n * g n := by
    unfold S
    rw [Complex.ofReal_sum]
    simp only [g,mul_sum]
    rw [sum_comm (s := range N)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change (∑ n ∈ range N, f n * z i^n) * c i = _
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hg : (∑ n ∈ range N, ‖g n‖^2) ≤ A*S := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
    rw [← mul_assoc]
    have h := (grid_lower N z c hz).trans (grid_upper (2*N) z c _ hA)
    simpa only [c, Complex.norm_conj] using h
  have hh : S ≤ ∑ n ∈ range N, ‖f n‖ * ‖g n‖ := by
    rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← Complex.norm_real, he]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
  change S ≤ _
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hA₀ (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ h
  calc
    S * S ≤ (∑ n ∈ range N, ‖f n‖ * ‖g n‖)^2 :=
      (sq S).symm.le.trans (pow_le_pow_left₀ hs hh _)
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ (fun n => ‖f n‖) (fun n => ‖g n‖)
    _ ≤ (∑ n ∈ range N, ‖f n‖^2) * (A*S) :=
      mul_le_mul_of_nonneg_left hg (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

end ArrayChowla.LocalSieve
end
end
