import Mathlib
import Conjectures.Erdos.P436.C20Entropy
import Conjectures.Erdos.P436.C21Extract

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Law.Band
/-! # Prime bands and sliding words -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open scoped BigOperators

def primes (P : ℕ) : Finset ℕ := (Ico P (2*P)).filter Nat.Prime

theorem mem_primes {p P : ℕ} : p ∈ primes P ↔ (P ≤ p ∧ p < 2*P) ∧ p.Prime := by
  simp [primes]

theorem bdd_expect {α : Type*} (s : Finset α) (F : α → Obs)
    (h : ∀ a ∈ s, Bdd (F a)) : Bdd fun X n => 𝔼 a ∈ s, F a X n := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  exact (bdd_sum s F h).mul (bdd_const _)

theorem I_expect (u : Cut) (b : ℕ) {α : Type*} (s : Finset α) (F : α → Obs)
    (h : ∀ a ∈ s, Bdd (F a)) :
    I u b (fun X n => 𝔼 a ∈ s, F a X n) = 𝔼 a ∈ s, I u b (F a) := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  rw [I_mul_const _ _ (bdd_sum s F h), I_sum u b s F h]

def markMean (P : ℕ) : Obs :=
  fun _ n => 𝔼 p ∈ primes P, Erase.mark p n

def recoveryCost (u : Cut) (P : ℕ) (f C : Obs) : ℝ :=
  𝔼 p ∈ primes P, I u 2 (fun X n => |f X n - C X (p*n)|)

def Slides (P : ℕ) (C : Obs) (D : Finset (Fin P → ℝ)) : Prop :=
  ∀ X n, (fun i : Fin P => C X (n+i.val)) ∈ D

def word (P : ℕ) (C : Obs) (X n : ℕ) (i : Fin P) : ℝ :=
  C X (n+i.val)

def step (s : Finset ℕ) (C : Obs) (p v : ℕ) : Obs :=
  fun X n => ∏ h ∈ s, C X (n+v+p*h)

def factor (P p : ℕ) : Obs := fun X n => if n ≤ p*X then (P:ℝ) / p else 0

def unmarked (P : ℕ) (s : Finset ℕ) (C : Obs) : Obs :=
  fun X n => 𝔼 p ∈ primes P, 𝔼 v ∈ range P, factor P p X n * step s C p v X n

def marked (P : ℕ) (s : Finset ℕ) (C : Obs) : Obs :=
  fun X n => 𝔼 p ∈ primes P, 𝔼 v ∈ range P,
    Erase.mark p (n+v) * (factor P p X n * step s C p v X n)

variable {P p : ℕ} {C : Obs}

theorem UnitBound.step (hC : UnitBound C) (s : Finset ℕ) (p v : ℕ) :
    UnitBound (Law.step s C p v) := by
  intro X n
  simp only [Law.step, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hC _ _)

theorem unit_factor (hp : p ∈ primes P) : UnitBound (factor P p) := by
  obtain ⟨⟨h,_⟩, h'⟩ := mem_primes.mp hp
  intro X n
  unfold factor
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  simp

theorem UnitBound.mul {f g : Obs} (hf : UnitBound f) (hg : UnitBound g) :
    UnitBound fun X n => f X n * g X n := by
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans (hf X n)

theorem bdd_mark (p v : ℕ) : Bdd (fun _ n => Erase.mark p (n+v)) := by
  refine ⟨p, fun X n => ?_⟩
  simp only [Erase.mark]
  split <;> simp

theorem reads_markMean (P : ℕ) : Reads ∅ (markMean P) := by
  unfold markMean
  simp only [expect_eq_sum_div_card]
  have h : Reads ∅ (fun _ n => ∑ p ∈ primes P, Erase.mark p n) := by
    apply Reads.sum (primes P) (F := fun p _ n => Erase.mark p n)
    intro p hp
    exact (Reads.const _).restrictDvd (mem_primes.mp hp).2.pos
  exact h.map (· / ((primes P).card : ℝ))

theorem markMean_nonneg (P X n : ℕ) : 0 ≤ markMean P X n :=
  expect_nonneg fun _ _ => Erase.mark_nonneg _ _

theorem markMean_bound (P X n : ℕ) : |markMean P X n| ≤ 2 * (P:ℝ) := by
  rw [abs_of_nonneg (markMean_nonneg P X n)]
  by_cases h : (primes P).Nonempty
  · refine (expect_le_expect (s := primes P) (f := fun p => Erase.mark p n)
      (g := fun _ => 2 * (P:ℝ)) ?_).trans_eq (expect_const h _)
    intro p hp
    have hp' := (mem_primes.mp hp).1.2.le
    unfold Erase.mark
    split
    · exact_mod_cast hp'
    positivity
  simp [markMean, not_nonempty_iff_eq_empty.mp h]

theorem bdd_unmarked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    Bdd (unmarked P s C) :=
  bdd_expect _ _ fun p hp => bdd_expect _ _ fun v _ =>
    ((unit_factor hp).mul (hC.step s p v)).bdd

theorem bdd_marked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    Bdd (marked P s C) :=
  bdd_expect _ _ fun p hp => bdd_expect _ _ fun v _ =>
    (bdd_mark p v).mul ((unit_factor hp).mul (hC.step s p v)).bdd

end Chowla.Law
end
end

-- Chowla.Rows.Flags
/-! # Finite prime flags for row weights -/

noncomputable section
open Finset
namespace Chowla.Rows

/-- The value depends only on which members of `S` divide the integer. -/
def Flags (S : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ S, p ∣ x ↔ p ∣ y) → f x = f y

variable {S : Finset ℕ} {f g : ℕ → ℝ}

theorem Flags.map (hf : Flags S f) (F : ℝ → ℝ) : Flags S (fun n => F (f n)) :=
  fun x y h => congrArg F (hf x y h)

theorem Flags.map₂ (hf : Flags S f) (hg : Flags S g) (F : ℝ → ℝ → ℝ) :
    Flags S (fun n => F (f n) (g n)) :=
  fun x y h => congrArg₂ F (hf x y h) (hg x y h)

theorem Flags.period (hf : Flags S f) {m : ℕ} (hm : ∀ p ∈ S, p ∣ m) :
    Function.Periodic f m :=
  fun _ => hf _ _ fun p hp => Nat.dvd_add_left (hm p hp)

theorem Flags.mul (hf : Flags S f) {a : ℕ} (ha : ∀ p ∈ S, p.Coprime a) (n : ℕ) :
    f (a*n) = f n := by
  refine hf _ _ fun p hp => ⟨fun h => (ha p hp).dvd_of_dvd_mul_left h, ?_⟩
  exact fun h => dvd_mul_of_dvd_right h _

theorem Flags.bdd (hf : Flags S f) (hp : ∀ p ∈ S, p.Prime) :
    Law.Bdd (fun _ n => f n) := by
  have h := hf.period (m := Erase.modulus S) fun _ ht => Erase.dvd_modulus ht
  have hread : Law.Reads ∅ (fun _ n => f n) := by
    simpa only [h.map_mod_nat] using
      (Law.Reads.residue (J := ∅) _ (Erase.modulus_pos hp) f)
  exact hread.bdd

end Chowla.Rows
end

-- Chowla.Rows.Single
/-! # A single residue in the comparison of row moments

Along a row, a large prime can mark at most one site. Replacing that exclusive
choice by independent choices at the sites costs at most an exponential factor
with logarithm of order the number of sites divided by the square of the prime.
The local factors need not be monotone in their prime flags.
-/

noncomputable section
open Finset Real
open scoped BigOperators
noncomputable section
namespace Chowla.Rows

variable {p : ℕ} {ι : Type*} {s : Finset ι}

private theorem exp_ratio {x : ℝ} (hp : 8 ≤ p) (hx : |x| ≤ 3) :
    exp (x / p) ≤ exp (18 / (p : ℝ)^2) * (1 + x / p) := by
  have h : (8 : ℝ) ≤ p := by exact_mod_cast hp
  have ht : (0 : ℝ) < p := by linarith
  have ha : |x / p| ≤ 1/2 := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    linarith
  have hq := (abs_le.mp (abs_exp_sub_one_sub_id_le (le_trans ha (by norm_num)))).2
  have hs : x ^ 2 ≤ 9 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh
    norm_num at hh
    exact hh
  have hmin : (1:ℝ)/2 ≤ 1 + x / p := by linarith [(abs_le.mp ha).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
    (show 0 ≤ 1 + x / p by linarith))
  have hs' := div_le_div_of_nonneg_right hs (sq_nonneg (p : ℝ))
  have hl := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ 18 / (p : ℝ)^2)
  rw [div_pow] at hq
  rw [show 18 / (p:ℝ)^2 * (1/2) = 9 / (p:ℝ)^2 by ring] at hl
  linarith only [hq, hs', hl]

private theorem spike_product (s : Finset ι) (active : ι → Prop)
    [DecidablePred active] (a : ι → ℝ)
    (hu : ∀ i ∈ s, active i → ∀ j ∈ s, active j → j = i) :
    (∏ i ∈ s, (1 + if active i then a i else 0)) =
      1 + ∑ i ∈ s, if active i then a i else 0 := by
  by_cases h : ∃ i ∈ s, active i
  · obtain ⟨i, hi, ha⟩ := h
    have h0 : ∀ j ∈ s, j ≠ i → ¬ active j :=
      fun j hj hne ht => hne (hu i hi ha j hj ht)
    rw [prod_eq_single_of_mem i hi, sum_eq_single_of_mem i hi]
    · intro j hj hne; simp [h0 j hj hne]
    · intro j hj hne; simp [h0 j hj hne]
  push Not at h
  rw [prod_eq_one (fun i hi => by simp [h i hi]),
      sum_eq_zero (fun i hi => by simp [h i hi]), add_zero]

theorem mean_hit (hp : 0 < p) (v : ℕ) (a : ℝ) :
    (𝔼 j ∈ range p, if p ∣ v+j then a else 0) = a / p := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have e (j) : (if p ∣ v+j then a else (0 : ℝ)) = Erase.mark p (v+j) * (a/p) := by
    unfold Erase.mark
    split
    · field_simp
    · simp
  simp_rw [e]
  rw [expect_eq_sum_div_card, ← sum_mul, Erase.sum_mark_comm hp, card_range]
  field_simp

/-- Marginal product bound for arbitrary one-hit choices. -/
theorem single_moment (hp : 8 ≤ p) (v : ι → ℕ)
    (hu : ∀ j, ∀ i ∈ s, p ∣ v i+j → ∀ k ∈ s, p ∣ v k+j → k = i)
    (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 1/2 ≤ x i ∧ x i ≤ 2)
    (hy : ∀ i ∈ s, 1/2 ≤ y i ∧ y i ≤ 2) :
    (𝔼 j ∈ range p, ∏ i ∈ s, (if p ∣ v i+j then x i else y i)) ≤
      exp (s.card * (18 / (p : ℝ)^2)) *
        ∏ i ∈ s, (y i + (x i - y i)/p) := by
  let a (i) := x i / y i - 1
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hya (i) (hi : i ∈ s) : 0 < y i := by linarith [(hy i hi).1]
  have ab (i) (hi : i ∈ s) : |a i| ≤ 3 := by
    obtain ⟨h₁, h₂⟩ := hx i hi
    obtain ⟨h₃, h₄⟩ := hy i hi
    have hb : x i / y i ≤ 4 := (div_le_iff₀ (hya i hi)).mpr (by linarith)
    have hc := div_nonneg (show 0 ≤ x i by linarith) (hya i hi).le
    unfold a
    rw [abs_le]
    constructor <;> linarith
  have hj (j : ℕ) : (∏ i ∈ s, (if p ∣ v i+j then x i else y i)) =
      (∏ i ∈ s, y i) * (1 + ∑ i ∈ s, if p ∣ v i+j then a i else 0) := by
    rw [← spike_product s (fun i => p ∣ v i+j) a (hu j), ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    split
    · unfold a
      rw [add_sub_cancel, mul_div_cancel₀ _ (hya i hi).ne']
    · simp
  simp_rw [hj]
  rw [← mul_expect, expect_add_distrib, expect_const (nonempty_range_iff.mpr (by omega)),
      expect_sum_comm]
  simp_rw [mean_hit (by omega : 0 < p)]
  calc
    _ ≤ (∏ i ∈ s, y i) * exp (∑ i ∈ s, a i / p) := by
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i hi => (hya i hi).le))
      rw [add_comm]
      exact add_one_le_exp _
    _ = ∏ i ∈ s, y i * exp (a i / p) := by rw [exp_sum, prod_mul_distrib]
    _ ≤ ∏ i ∈ s, exp (18 / (p:ℝ)^2) * (y i + (x i-y i)/p) := by
      apply prod_le_prod₀
      · exact fun i hi => mul_nonneg (hya i hi).le (exp_pos _).le
      intro i hi
      apply le_trans (mul_le_mul_of_nonneg_left (exp_ratio hp (ab i hi)) (hya i hi).le)
      unfold a
      have hn := (hya i hi).ne'
      exact le_of_eq (by field_simp)
    _ = _ := by rw [prod_mul_distrib, prod_const, exp_nat_mul]

end Chowla.Rows
end
end

-- Chowla.Entropy.Period
/-! # Transfer of complete-period expectations to the ordinary law -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Entropy.Haar

theorem Depends.bdd {M : ℕ} [NeZero M] {f : ℕ → ℝ} (hf : Depends M f) :
    Bdd fun _ n => f n := by
  refine ⟨∑ z : ZMod M, |f z.val|, fun _ n => ?_⟩
  have h : f n = f (n : ZMod M).val := hf _ _ (by simp [Nat.ModEq, ZMod.val_natCast])
  dsimp only
  rw [h]
  exact single_le_sum (f := fun z : ZMod M => |f z.val|) (fun _ _ => abs_nonneg _)
    (mem_univ (n : ZMod M))

/-- Shift invariance averages the original function over a complete period. -/
theorem I_eq_mean (u : Cut) (k M : ℕ) [NeZero M] {f : ℕ → ℝ} (hf : Depends M f) :
    I u k (fun _ n => f n) = k * mean M f := by
  have he (n : ℕ) : (𝔼 z : ZMod M, f (n + z.val)) = mean M f := by
    simpa only [mean, Nat.add_comm n] using (mean_shift M hf n)
  calc
    _ = 𝔼 z : ZMod M, I u k (fun _ n => f (n+z.val)) := by
      simp only [I_shift u k hf.bdd, Fintype.expect_const]
    _ = I u k (fun _ n => 𝔼 z : ZMod M, f (n+z.val)) :=
      (I_expect u k univ (fun z : ZMod M => fun _ n => f (n+z.val))
        (fun z _ => (hf.shift z.val).bdd)).symm
    _ = _ := by simp only [he, I_const]

theorem mean_of_dvd {m M : ℕ} [NeZero m] [NeZero M] {f : ℕ → ℝ}
    (hd : m ∣ M) (hf : Depends m f) : mean M f = mean m f := by
  let L := (ZMod.castHom hd (ZMod m)).toAddMonoidHom
  have he (z : ZMod M) : f z.val = f (L z).val := by
    apply hf
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    change (z.val : ZMod m) = ZMod.castHom hd (ZMod m) z
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold mean
  rw [← Sieve.expect_hom L (ZMod.castHom_surjective hd) (fun z => f z.val)]
  exact expect_congr rfl fun z _ => he z

end Chowla.Entropy.Haar
end
end

-- Chowla.Rows.Product
/-! # Row products over many primes

One prime is averaged out at a time by CRT translations. No independence
is needed between positions, or between tests picked at different rows.
-/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {ι : Type*} {M p : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}

theorem Flags.depends (hf : Flags S f) (hd : ∀ p ∈ S, p ∣ M) : Depends M f :=
  fun _ _ h => hf _ _ fun p hp => h.dvd_iff (hd p hp)

theorem Flags.modulus (hf : Flags S f) : Depends (Erase.modulus S) f :=
  fun _ _ h => hf _ _ fun _ hp => h.dvd_iff (Erase.dvd_modulus hp)

private def rep (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :=
  (Nat.chineseRemainder hc b x).val

private theorem rep_old {q : ℕ} (hc : p.Coprime (Erase.modulus S))
    (hq : q ∈ S) (b x : ℕ) : q ∣ rep hc b x ↔ q ∣ x :=
  (Nat.chineseRemainder hc b x).prop.2.dvd_iff (Erase.dvd_modulus hq)

private theorem rep_new (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :
    p ∣ rep hc b x ↔ p ∣ b :=
  (Nat.chineseRemainder hc b x).prop.1.dvd_iff (dvd_refl _)

private def omitFlag (hc : p.Coprime (Erase.modulus S)) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  f (rep hc 1 x) + (f (rep hc 0 x) - f (rep hc 1 x))/p

private theorem omit_flags (hc : p.Coprime (Erase.modulus S))
    (hf : Flags (insert p S) f) : Flags S (omitFlag hc f) := by
  intro x y h
  have hh (b : ℕ) : f (rep hc b x) = f (rep hc b y) := by
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [rep_new, rep_new]
    · rw [rep_old hc hq, rep_old hc hq, h q hq]
  unfold omitFlag
  rw [hh, hh]

private theorem rep_shift (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x j : ℕ) :
    f (x + rep hc 1 0 * j) =
      if p ∣ x+j then f (rep hc 0 x) else f (rep hc 1 x) := by
  have he : p ∣ x + rep hc 1 0 * j ↔ p ∣ x + j := by
    have h := (((Nat.chineseRemainder hc 1 0).prop.1.mul_right j).add_left x)
    rw [one_mul] at h
    exact h.dvd_iff (dvd_refl _)
  have hold (q : ℕ) (hq : q ∈ S) (b : ℕ) :
      q ∣ x + rep hc 1 0 * j ↔ q ∣ rep hc b x := by
    rw [rep_old hc hq]
    exact Nat.dvd_add_left (dvd_mul_of_dvd_left ((rep_old hc hq _ _).mpr (dvd_zero q)) j)
  split
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha]
    exact hold _ hq _
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha, show q ≠ 1 by omega]
    exact hold _ hq _

private theorem omit_expect (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x : ℕ) :
    omitFlag hc f x = 𝔼 j ∈ range p, f (x + rep hc 1 0 * j) := by
  have he (j : ℕ) : f (x + rep hc 1 0 * j) =
      f (rep hc 1 x) + (if p ∣ x+j then f (rep hc 0 x) - f (rep hc 1 x) else 0) := by
    rw [rep_shift hc hp hf]
    split <;> simp
  simp_rw [he]
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr (by omega)),
    mean_hit (by omega : 0 < p)]
  rfl

private theorem translate_average (M : ℕ) [NeZero M]
    (hf : Depends M f) (d : ℕ) (hp : 0 < p) :
    Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) = Haar.mean M f := by
  rw [show Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) =
      𝔼 j ∈ range p, Haar.mean M (fun x => f (x + d * j)) from expect_comm univ (range p) (fun z : ZMod M => fun j => f (z.val+d*j))]
  simp only [mean_shift M hf, expect_const (nonempty_range_iff.mpr hp.ne')]

private theorem omit_mean (M : ℕ) [NeZero M] (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hd : ∀ q ∈ insert p S, q ∣ M) (hf : Flags (insert p S) f) :
    Haar.mean M (omitFlag hc f) = Haar.mean M f := by
  rw [funext (omit_expect hc hp hf)]
  exact translate_average M (hf.depends hd) _ (by omega)

private theorem omit_bounds (hc : p.Coprime (Erase.modulus S)) (hp : 8 ≤ p)
    (hf : Flags (insert p S) f) (hb : ∀ x, 1/2 ≤ f x ∧ f x ≤ 2) (x : ℕ) :
    1/2 ≤ omitFlag hc f x ∧ omitFlag hc f x ≤ 2 := by
  rw [omit_expect hc hp hf]
  have hn : (range p).Nonempty := nonempty_range_iff.mpr (by omega)
  constructor
  · exact (expect_const hn _).symm.le.trans (expect_le_expect fun _ _ => (hb _).1)
  · exact (expect_le_expect fun _ _ => (hb _).2).trans (expect_const hn _).le

/-- Upper bound for a product along sites distinct modulo all contributing primes. -/
theorem product_moment (M : ℕ) [NeZero M] (s : Finset ι) (v : ι → ℕ)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hl : ∀ p ∈ S, 8 ≤ p)
    (hd : ∀ p ∈ S, p ∣ M)
    (hu : ∀ p ∈ S, ∀ j, ∀ i ∈ s, p ∣ v i+j → ∀ k ∈ s, p ∣ v k+j → k = i)
    (F : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Flags S (F i))
    (hb : ∀ i ∈ s, ∀ x, 1/2 ≤ F i x ∧ F i x ≤ 2) :
    Haar.mean M (fun n => ∏ i ∈ s, F i (n + v i)) ≤
      exp (s.card * ∑ p ∈ S, 18/(p : ℝ)^2) * ∏ i ∈ s, Haar.mean M (F i) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have he (i) (hi : i ∈ s) (n) : F i n = Haar.mean M (F i) := by
      have hh : F i = fun _ => F i n :=
        funext fun x => hf i hi x n (by simp)
      exact (congrArg (Haar.mean M) hh).trans (mean_const _ _) |>.symm
    have eq (n) : (∏ i ∈ s, F i (n + v i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => he i hi _
    simp only [eq, sum_empty, mul_zero, exp_zero, one_mul, mean_const, le_refl]
  | @insert p S hps ih =>
    have hp8 := hl p (mem_insert_self _ _)
    have hc : p.Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    let G (i) := omitFlag hc (F i)
    have hg (i) (hi : i ∈ s) : Flags S (G i) := omit_flags hc (hf i hi)
    have hgb (i) (hi : i ∈ s) := omit_bounds hc hp8 (hf i hi) (hb i hi)
    have hstep := ih (fun _ h => hp _ (mem_insert_of_mem h))
      (fun _ h => hl _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h))
      (fun _ h => hu _ (mem_insert_of_mem h)) G hg hgb
    have hmean : (∏ i ∈ s, Haar.mean M (G i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => omit_mean M hc hp8 hd (hf i hi)
    rw [hmean] at hstep
    have hm : Depends M (fun n => ∏ i ∈ s, F i (n + v i)) :=
      fun x y h => prod_congr rfl fun i hi => (hf i hi).depends hd _ _ (h.add_right _)
    let d := rep hc 1 0
    let C := exp (s.card * (18/(p:ℝ)^2))
    have hx (n) : (𝔼 j ∈ range p, ∏ i ∈ s, F i (n+d*j+v i)) ≤
        C * ∏ i ∈ s, G i (n + v i) := by
      have he (j) : (∏ i ∈ s, F i (n+d*j+v i)) =
          ∏ i ∈ s, if p ∣ n+v i+j then F i (rep hc 0 (n+v i)) else F i (rep hc 1 (n+v i)) := by
        refine prod_congr rfl fun i hi => ?_
        rw [Nat.add_right_comm]
        exact rep_shift hc hp8 (hf i hi) _ _
      simp_rw [he]
      refine single_moment hp8 (fun i => n+v i) ?_
        (fun i => F i (rep hc 0 (n+v i))) (fun i => F i (rep hc 1 (n+v i)))
        (fun i hi => hb i hi _) (fun i hi => hb i hi _)
      intro j i hi hei k hk hek
      exact hu p (mem_insert_self _ _) (n+j) i hi (by simpa [add_assoc, add_comm, add_left_comm] using hei)
        k hk (by simpa [add_assoc, add_comm, add_left_comm] using hek)
    rw [← translate_average M hm d (by omega : 0 < p)]
    apply le_trans (mean_mono M hx)
    rw [mean_const_mul]
    apply le_trans (mul_le_mul_of_nonneg_left hstep (exp_pos _).le)
    rw [← mul_assoc, ← exp_add, sum_insert hps, mul_add]

end Chowla.Rows
end
end

-- Chowla.Rows.Sites
/-! # Integer sites on a divisibility row -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {N H e p : ℕ}

def sites (N e n : ℕ) : Finset (Fin N) := univ.filter (fun i => e ∣ n+i.val)

@[simp] theorem mem_sites {n : ℕ} {i : Fin N} : i ∈ sites N e n ↔ e ∣ n+i.val := by
  simp [sites]

theorem modEq_sites {n : ℕ} {i j : Fin N} (hi : i ∈ sites N e n) (hj : j ∈ sites N e n) :
    i.val ≡ j.val [MOD e] :=
  Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hi)).trans
    (Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hj)).symm)

theorem quotient_lt (he : 0 < e) (hn : N ≤ e*H) (i : Fin N) : i.val/e < H :=
  (Nat.div_lt_iff_lt_mul he).mpr ((i.isLt.trans_le hn).trans_eq (Nat.mul_comm _ _))

def index (he : 0 < e) (hn : N ≤ e*H) (i : Fin N) : Fin H :=
  ⟨i.val/e, quotient_lt he hn i⟩

theorem injOn_index (he : 0 < e) (hn : N ≤ e*H) (n) :
    Set.InjOn (index he hn) (sites N e n) := by
  intro i hi j hj heq
  apply Fin.ext
  have ha : i.val/e = j.val/e := congrArg Fin.val heq
  have hb : i.val % e = j.val % e := modEq_sites hi hj
  exact (Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div])

theorem card_sites (he : 0 < e) (hn : N ≤ e*H) (n) : (sites N e n).card ≤ H := by
  simpa using card_le_card_of_injOn (t := (univ : Finset (Fin H))) (index he hn)
    (fun i _ => mem_univ _) (injOn_index he hn n)

theorem distinct_sites (hn : N ≤ e*H) (hp : H ≤ p) (hc : e.Coprime p)
    (n j : ℕ) (i : Fin N) (hi : i ∈ sites N e n) (hei : p ∣ i.val+j)
    (k : Fin N) (hk : k ∈ sites N e n) (hek : p ∣ k.val+j) : k = i := by
  have h : k.val ≡ i.val [MOD p] := Nat.ModEq.add_right_cancel' j
    ((Nat.modEq_zero_iff_dvd.mpr hek).trans (Nat.modEq_zero_iff_dvd.mpr hei).symm)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨modEq_sites hk hi, h⟩
  have hl := hn.trans (Nat.mul_le_mul_left e hp)
  exact Fin.ext (hm.eq_of_lt_of_lt (k.isLt.trans_le hl) (i.isLt.trans_le hl))

theorem sites_congr {x y : ℕ} (h : x ≡ y [MOD e]) :
    sites N e x = sites N e y := by
  ext i
  simp only [mem_sites]
  exact (h.add_right i.val).dvd_iff (dvd_refl _)

theorem expect_mark {N : ℕ} (e n : ℕ) (F : Fin N → ℝ) :
    (𝔼 i : Fin N, Erase.mark e (n+i.val) * F i) =
      ((e:ℝ)/N) * ∑ i ∈ sites N e n, F i := by
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, sites, sum_filter]
  simp only [Erase.mark, ite_mul, zero_mul]
  rw [div_mul_eq_mul_div, mul_sum]
  simp only [mul_ite, mul_zero]

theorem inv_square_tail (S : Finset ℕ) (hH : 0 < H) (hp : ∀ p ∈ S, H < p) :
    ∑ p ∈ S, 18/(p:ℝ)^2 ≤ 18/(H:ℝ) := by
  induction S using Finset.induction_on_max_value (fun n : ℕ => -(n:ℤ)) generalizing H with
  | empty => simp; positivity
  | insert p S hps hm ih =>
    have hh := hp p (mem_insert_self _ _)
    have hlt (q) (hq : q ∈ S) : p < q := by
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      have := hm q hq
      omega
    rw [sum_insert hps]
    apply le_trans (add_le_add le_rfl (ih (hH.trans hh) hlt))
    have h : (H:ℝ) + 1 ≤ p := by exact_mod_cast hh
    have hp' : (0:ℝ) < p := by exact_mod_cast hH.trans hh
    have hH' : (0:ℝ) < H := by exact_mod_cast hH
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hp'.le]

theorem cost_sites {S : Finset ℕ} (hH : 0 < H) (he : 0 < e) (hn : N ≤ e*H)
    (hp : ∀ p ∈ S, H < p) (n : ℕ) :
    ((sites N e n).card:ℝ) * (∑ p ∈ S, 18/(p:ℝ)^2) ≤ 18 := by
  have hc : ((sites N e n).card:ℝ) ≤ H := by exact_mod_cast card_sites he hn n
  apply le_trans (mul_le_mul hc (inv_square_tail S hH hp) (by positivity) (by positivity))
  rw [mul_div_cancel₀ _ (show (H:ℝ) ≠ 0 by positivity)]

end Chowla.Rows
end
end

-- Chowla.Entropy.BinMean
/-! # Arithmetic of a single bin -/

noncomputable section
noncomputable section
open Finset Chowla.Erase Chowla.Rows
open scoped BigOperators
namespace Chowla.Entropy

variable {T : Type*} [Fintype T] [DecidableEq T] {r : T → ℕ}

theorem extra_flags (r : T → ℕ) (t : T) :
    Flags ((univ.erase t).image r) (fun z => extra r z t) := by
  intro x y h
  have he (s : T) (hs : s ∈ univ.erase t) : r s ∣ x ↔ r s ∣ y :=
    h (r s) (mem_image_of_mem _ hs)
  unfold extra extraMark
  refine congrArg (_ * ·) <| sum_congr rfl fun s hs => ?_
  have hm : mark (r s) x = mark (r s) y := by simp only [mark, he s hs]
  dsimp only
  rw [hm]
  refine congrArg (_ * ·) <| prod_congr rfl fun j hj => ?_
  simp only [exclusion, he j (mem_erase.mp hj).2]

theorem binWeight_flags (r : T → ℕ) :
    Flags (univ.image r) (binWeight r) := by
  intro x y h
  unfold binWeight
  refine congrArg (_ * ·) <| sum_congr rfl fun t ht => ?_
  have he : extra r x t = extra r y t :=
    extra_flags r t _ _ fun p hp => h p (image_mono r (erase_subset _ _) hp)
  simp only [he, mark, h (r t) (mem_image_of_mem _ ht)]

namespace Haar

theorem of_flags {S : Finset ℕ} {F : ℕ → ℝ} {m : ℕ}
    (h : Flags S F) (hd : ∀ p ∈ S, p ∣ m) : Depends m F := by
  intro x y he
  refine h x y fun p hp => ?_
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    show x % p = y % p from he.of_dvd (hd p hp)]

theorem depends_extra (r : T → ℕ) (t : T) :
    Depends (∏ i ∈ univ.erase t, r i) (fun z => extra r z t) := by
  refine of_flags (extra_flags r t) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

theorem depends_binWeight (r : T → ℕ) : Depends (∏ i, r i) (binWeight r) := by
  refine of_flags (binWeight_flags r) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

variable (M : ℕ) [NeZero M]

theorem mean_extra (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) (t : T) :
    mean M (fun z => extra r z t) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (s : T) :
      mean M (fun z => mark (r s) z * ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z) = 1 := by
    let S := (univ.erase t).erase s
    have hcop : (r s).Coprime (∏ j ∈ S, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    have he := Depends.prod (q := r) (F := fun i => exclusion (r i)) S
      (fun i _ => Depends.exclusion (r i))
    rw [mean_mul M (hd s) (prod_dvd M hc hd S) hcop (Depends.mark _) he,
      mean_mark M (hd s), mean_prod M hc hd (fun i => Depends.exclusion (r i))]
    simp only [mean_exclusion M (hp _) (hd _), prod_const_one, one_mul]
  have hcard : (1 : ℝ) < Fintype.card T := by
    exact_mod_cast (show 1 < Fintype.card T by omega)
  unfold extra extraMark
  rw [mean_const_mul, mean_sum M _ (fun s z => mark (r s) z *
    ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z)]
  simp only [hmain, sum_const, card_erase_of_mem (mem_univ t), card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub (show 1 ≤ Fintype.card T by omega), Nat.cast_one]
  exact inv_mul_cancel₀ (sub_pos.mpr hcard).ne'

theorem mean_binWeight (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) :
    mean M (binWeight r) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (t : T) : mean M (fun z => mark (r t) z * extra r z t) = 1 := by
    have hcop : (r t).Coprime (∏ j ∈ univ.erase t, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    rw [mean_mul M (hd t) (prod_dvd M hc hd _) hcop (Depends.mark _) (depends_extra r t),
      mean_mark M (hd t), mean_extra M hp hi hd hm t, one_mul]
  unfold binWeight
  rw [mean_const_mul, mean_sum M _ (fun t z => mark (r t) z * extra r z t)]
  simp only [hmain, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (show Fintype.card T ≠ 0 by omega))

end Haar
end Chowla.Entropy
end
end

-- Chowla.Entropy.Bin
/-! # The residue densities attached to one prime bin -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Bin
open Haar

variable (b : Bin)

instance : Nonempty b.Letter :=
  Set.Nonempty.to_subtype (show (b.S : Set ℕ).Nonempty from
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) b.hm))

def K (t : b.Letter) : ℕ → ℝ := mark t.val
def U (t : b.Letter) (z : ℕ) : ℝ := extra (fun i : b.Letter => i.val) z t
def L : ℕ → ℝ := binWeight (fun i : b.Letter => i.val)
def V (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.K t z
def A (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.U t z

theorem card : Fintype.card b.Letter = b.m := Fintype.card_coe _
theorem m_pos : 0 < b.m := lt_of_lt_of_le (by decide : 0 < 2) b.hm
theorem q_pos : 0 < b.q := modulus_pos b.hp
theorem x_pos : 0 < b.x := zero_lt_one.trans_le b.hx
theorem mass_pos : 0 < b.mass := div_pos (by exact_mod_cast b.m_pos) b.x_pos
theorem cap_pos : 0 < b.cap :=
  div_pos (mul_pos (by norm_num) b.x_pos) (by exact_mod_cast b.m_pos)

theorem q_eq : b.q = ∏ t : b.Letter, t.val := (prod_coe_sort b.S id).symm
theorem prime (t : b.Letter) : t.val.Prime := b.hp _ t.property
theorem coprime : Pairwise (fun i j : b.Letter => i.val.Coprime j.val) :=
  fun i j h => (Nat.coprime_primes (b.prime i) (b.prime j)).mpr (fun he => h (Subtype.ext he))
theorem dvd_q (t : b.Letter) : t.val ∣ b.q := dvd_modulus t.property
theorem small' : ∑ t : b.Letter, (t.val : ℝ)⁻¹ ≤ 1/2 :=
  (sum_coe_sort b.S (fun p => (p : ℝ)⁻¹)).le.trans b.small
theorem hm' : 2 ≤ Fintype.card b.Letter := b.card.symm ▸ b.hm

theorem U_le (t : b.Letter) (z : ℕ) : b.U t z ≤ b.cap := by
  rw [cap, ← b.card]
  exact extra_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z t

theorem L_le (z : ℕ) : b.L z ≤ b.cap^2 := by
  rw [cap, ← b.card]
  exact binWeight_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z

theorem A_le (z : ℕ) : b.A z ≤ b.cap :=
  (expect_le_expect (s := univ) (f := fun i => b.U i z)
    (g := fun _ => b.cap) (fun i _ => b.U_le i z)).trans_eq (Fintype.expect_const _)

theorem mass_cap : b.mass * b.cap = 8 := by
  have h : 0 < (b.m : ℝ) := by exact_mod_cast b.m_pos
  have hx := b.x_pos
  unfold mass cap
  field_simp

theorem mass_le_one : b.mass ≤ 1 := by
  have h : ∑ _t : b.Letter, 1 / (2*b.x) ≤ 1/2 :=
    (sum_le_sum (fun t _ => one_div_le_one_div_of_le
      (show 0 < (t.val : ℝ) by exact_mod_cast (b.prime t).pos) (b.hi _ t.property))).trans
      (by simpa only [one_div] using b.small')
  rw [sum_const, card_univ, b.card, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_iff₀ (mul_pos (by norm_num) b.x_pos)] at h
  exact div_le_one_of_le₀ (by linarith) b.x_pos.le

theorem cap_big : 8 ≤ b.cap := by
  rw [← b.mass_cap]
  exact mul_le_of_le_one_left b.cap_pos.le b.mass_le_one

theorem L_eq (z : ℕ) : b.L z = 𝔼 t : b.Letter, b.K t z * b.U t z := by
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
  rfl

variable {M : ℕ} [NeZero M] (hd : b.q ∣ M)
include hd

theorem K_density (t : b.Letter) : Density M t.val (b.K t) :=
  mark_density ((b.dvd_q t).trans hd)

theorem U_density (t : b.Letter) : Density M b.q (b.U t) := by
  refine ⟨hd, ?_, fun z => extra_nonneg b.prime z t,
    mean_extra M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm' t⟩
  rw [b.q_eq]
  exact (depends_extra _ t).of_dvd (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))

theorem L_density : Density M b.q b.L := by
  refine ⟨hd, ?_, binWeight_nonneg b.prime,
    mean_binWeight M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm'⟩
  rw [b.q_eq]
  exact depends_binWeight _

omit hd in
private theorem uniform_sum : ∑ _t : b.Letter, (b.m : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, b.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast b.m_pos.ne')

omit hd in
theorem V_eq : b.V = mixture (fun _ => (b.m : ℝ)⁻¹) b.K := by
  funext z
  simp only [V, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

omit hd in
theorem A_eq : b.A = mixture (fun _ => (b.m : ℝ)⁻¹) b.U := by
  funext z
  simp only [A, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

theorem V_density : Density M b.q b.V := by
  rw [b.V_eq]
  exact density_mixture hd b.dvd_q (fun _ => by positivity) b.uniform_sum (b.K_density hd)

theorem A_density : Density M b.q b.A := by
  rw [b.A_eq]
  exact density_mixture hd (fun _ => dvd_refl _) (fun _ => by positivity)
    b.uniform_sum (b.U_density hd)

theorem second_A : second M b.A ≤ b.cap := (b.A_density hd).second_le b.A_le

theorem second_V : second M b.V ≤ b.cap := by
  rw [b.V_eq]
  have h := second_mixture_le b.coprime (fun _ => by positivity) b.uniform_sum (b.K_density hd)
    (δ := b.cap / 4) (by
      intro i
      have hi := ((b.K_density hd i).second_le (mark_le i.val)).trans (b.hi _ i.property)
      have hm : (0 : ℝ) < b.m := by exact_mod_cast b.m_pos
      unfold cap
      field_simp
      linarith)
  exact h.trans (by linarith [b.cap_big])

end Chowla.Entropy.Bin
end
end

-- Chowla.Entropy.Slot
/-! # A slot of disjoint bins

Both choices of letter weight, a single mark or its extra mark,
have mean one. Averaging over the bin prior gives excess second
moment at most eight divided by the slot mass.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

theorem Bin.coprime_of_disjoint {a b : Bin} (hd : Disjoint a.S b.S) : a.q.Coprime b.q := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes (a.hp p hp) (b.hp q hq)).mpr ?_
  intro he
  subst q
  exact disjoint_left.mp hd hp hq

namespace Slot
open Haar

variable (s : Slot)

instance : Nonempty s.Label := ⟨⟨0, s.pos⟩⟩

theorem V_pos : 0 < s.V :=
  sum_pos (fun i _ => (s.bin i).mass_pos) univ_nonempty

theorem prior_pos (i : s.Label) : 0 < s.prior i :=
  div_pos (s.bin i).mass_pos s.V_pos

theorem prior_nonneg (i : s.Label) : 0 ≤ s.prior i := (s.prior_pos i).le

theorem prior_sum : ∑ i, s.prior i = 1 := by
  unfold prior
  rw [← sum_div]
  exact div_self s.V_pos.ne'

theorem prior_cap (i : s.Label) : s.prior i * (s.bin i).cap = 8 / s.V := by
  rw [prior, div_mul_eq_mul_div, (s.bin i).mass_cap]

theorem coprime : Pairwise (fun i j => (s.bin i).q.Coprime (s.bin j).q) :=
  fun i j h => Bin.coprime_of_disjoint (s.disj i j h)

theorem bin_subset (i : s.Label) : (s.bin i).S ⊆ s.S :=
  fun _ hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩

theorem coprime_of_disjoint {s t : Slot} (hd : Disjoint s.S t.S) : s.q.Coprime t.q := by
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun j _ =>
    Bin.coprime_of_disjoint (hd.mono (s.bin_subset i) (t.bin_subset j))

theorem dvd_q (i : s.Label) : (s.bin i).q ∣ s.q :=
  dvd_prod_of_mem (fun j => (s.bin j).q) (mem_univ i)

theorem q_pos : 0 < s.q := prod_pos fun i _ => (s.bin i).q_pos

/-- Mark averaged over the bin and its uniform letter. -/
def markMean : ℕ → ℝ := mixture s.prior fun i => (s.bin i).V

/-- Extra mark averaged over the same distribution. -/
def extraMean : ℕ → ℝ := mixture s.prior fun i => (s.bin i).A

variable {M : ℕ} [NeZero M] (hd : s.q ∣ M)
include hd

theorem markMean_density : Density M s.q s.markMean :=
  density_mixture hd s.dvd_q s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).V_density ((s.dvd_q i).trans hd))

theorem extraMean_density : Density M s.q s.extraMean :=
  density_mixture hd s.dvd_q s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).A_density ((s.dvd_q i).trans hd))

theorem second_markMean : second M s.markMean ≤ 1 + 8 / s.V := by
  refine second_mixture_le s.coprime s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).V_density ((s.dvd_q i).trans hd)) (fun i => ?_)
  rw [← s.prior_cap i]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((s.bin i).second_V ((s.dvd_q i).trans hd))) (s.prior_nonneg i)

theorem second_extraMean : second M s.extraMean ≤ 1 + 8 / s.V := by
  refine second_mixture_le s.coprime s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).A_density ((s.dvd_q i).trans hd)) (fun i => ?_)
  rw [← s.prior_cap i]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((s.bin i).second_A ((s.dvd_q i).trans hd))) (s.prior_nonneg i)

end Slot
end Chowla.Entropy
end
end

-- Chowla.Entropy.Fixed
/-! # A fixed tuple of prime bins -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy

variable {ι : Type*} [Fintype ι]

/-- The uniform mean on a product is the product of the means. -/
theorem expect_prod_letters [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)]
    (F : ∀ i, T i → ℝ) :
    (𝔼 d : ∀ i, T i, ∏ i, F i (d i)) = ∏ i, 𝔼 t, F i t := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_pi, Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum]

namespace Fixed
open Haar
variable (b : ι → Bin)

/-- One choice of a prime in each bin. -/
abbrev Choice := ∀ i, (b i).Letter

def r (i : ι) (t : (b i).Letter) : ℕ := t.val
def d (c : Choice b) : ℕ := step (r b) c
def U (c : Choice b) (z : ℕ) : ℝ := ∏ i, (b i).U (c i) z
def L (z : ℕ) : ℝ := ∏ i, (b i).L z
def V [DecidableEq ι] (z : ℕ) : ℝ := 𝔼 c : Choice b, mark (d b c) z
def A [DecidableEq ι] (z : ℕ) : ℝ := 𝔼 c : Choice b, U b c z
def q : ℕ := ∏ i, (b i).q
def S : Finset ℕ := univ.biUnion (fun i => (b i).S)
def off (c : Choice b) : Finset ℕ :=
  univ.biUnion (fun i => (b i).S.erase (c i).val)
def cap : ℝ := ∏ i, (b i).cap
def X : ℝ := ∏ i, (b i).x
def Separate : Prop := Pairwise (fun i j => Disjoint (b i).S (b j).S)

theorem q_pos : 0 < q b := prod_pos fun i _ => (b i).q_pos
theorem cap_pos : 0 < cap b := prod_pos fun i _ => (b i).cap_pos
theorem X_pos : 0 < X b := prod_pos fun i _ => (b i).x_pos
theorem d_pos (c : Choice b) : 0 < d b c := prod_pos fun i _ => ((b i).prime (c i)).pos

theorem X_le (c : Choice b) : X b ≤ d b c := by
  unfold d step
  rw [Nat.cast_prod]
  exact prod_le_prod₀ (fun i _ => (b i).x_pos.le) (fun i _ => (b i).lo _ (c i).property)

theorem U_nonneg (c : Choice b) (z : ℕ) : 0 ≤ U b c z :=
  prod_nonneg fun i _ => extra_nonneg (b i).prime _ _

theorem U_le (c : Choice b) (z : ℕ) : U b c z ≤ cap b :=
  prod_le_prod₀ (fun i _ => extra_nonneg (b i).prime _ _) (fun i _ => (b i).U_le _ _)

theorem L_nonneg (z : ℕ) : 0 ≤ L b z :=
  prod_nonneg fun i _ => binWeight_nonneg (b i).prime _

theorem L_le (z : ℕ) : L b z ≤ (cap b)^2 := by
  rw [cap, ← prod_pow]
  exact prod_le_prod₀ (fun i _ => binWeight_nonneg (b i).prime _) (fun i _ => (b i).L_le z)

theorem dvd_q (i : ι) : (b i).q ∣ q b :=
  dvd_prod_of_mem (fun i => (b i).q) (mem_univ i)

theorem U_flags (c : Choice b) : Rows.Flags (off b c) (U b c) := by
  intro x y he
  refine prod_congr rfl fun i _ => extra_flags _ (c i) x y fun p hp => he p ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr
    ⟨fun h => (mem_erase.mp ht).1 (Subtype.ext h), t.property⟩⟩

theorem L_flags : Rows.Flags (S b) (L b) := by
  intro x y he
  refine prod_congr rfl fun i _ => binWeight_flags _ x y fun p hp => he p ?_
  obtain ⟨t, _, rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨i, mem_univ _, t.property⟩

theorem off_subset (c : Choice b) : off b c ⊆ S b :=
  biUnion_mono fun _ _ => erase_subset _ _

theorem prime {p : ℕ} (hp : p ∈ S b) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (b i).hp p hi

theorem prime_dvd_q {p : ℕ} (hp : p ∈ S b) : p ∣ q b := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (dvd_modulus hi).trans (dvd_q b i)

theorem L_dep : Depends (q b) (L b) := of_flags (L_flags b) (fun _ h => prime_dvd_q b h)

theorem U_dep (c : Choice b) : Depends (q b) (U b c) :=
  of_flags (U_flags b c) (fun _ h => prime_dvd_q b (off_subset b c h))

variable {b} (hs : Separate b)
include hs

omit [Fintype ι] in
theorem Separate.disjoint (i j : ι) (h : i ≠ j) :
    Disjoint (b i).S (b j).S := hs h

omit [Fintype ι] in
theorem Separate.coprime : Pairwise (fun i j => (b i).q.Coprime (b j).q) :=
  fun _ _ h => Bin.coprime_of_disjoint (hs h)

omit [Fintype ι] in
theorem Separate.sep (i j : ι) (t : (b i).Letter) (u : (b j).Letter)
    (he : r b i t = r b j u) : i = j := by
  by_contra h
  exact disjoint_left.mp (hs h) t.property (show t.val ∈ (b j).S by
    rw [show t.val = u.val from he]; exact u.property)

theorem Separate.off_coprime (c : Choice b) {p : ℕ} (hp : p ∈ off b c) :
    p.Coprime (d b c) := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨hne, hi⟩ := mem_erase.mp hi
  refine Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes ((b i).hp _ hi) ((b j).prime (c j))).mpr ?_
  intro he
  by_cases h : i = j
  · subst j
    exact hne he
  exact disjoint_left.mp (hs h) hi (he.symm ▸ (c j).property)

theorem Separate.U_mul (c : Choice b) (n : ℕ) : U b c (d b c * n) = U b c n :=
  (U_flags b c).mul (fun _ hp => hs.off_coprime c hp) n

theorem Separate.q_dvd {M : ℕ} (hd : ∀ p ∈ S b, p ∣ M) : q b ∣ M := by
  refine prod_dvd M hs.coprime (fun i => ?_) univ
  rw [(b i).q_eq]
  exact prod_dvd M (b i).coprime
    (fun t => hd _ (mem_biUnion.mpr ⟨i, mem_univ i, t.property⟩)) univ

theorem Separate.mark_d (c : Choice b) (z : ℕ) :
    mark (d b c) z = ∏ i, (b i).K (c i) z :=
  mark_step (r b) (fun i => (b i).prime) hs.sep c z

variable {M : ℕ} [NeZero M] (hd : q b ∣ M)
include hd

theorem Separate.L_density : Density M (q b) (L b) :=
  density_prod hs.coprime fun i => (b i).L_density ((dvd_q b i).trans hd)

theorem Separate.U_density (c : Choice b) : Density M (q b) (U b c) :=
  density_prod hs.coprime fun i => (b i).U_density ((dvd_q b i).trans hd) (c i)

variable [DecidableEq ι]
omit hd in
theorem Separate.V_eq (z : ℕ) : V b z = ∏ i, (b i).V z := by
  simp only [V, hs.mark_d]
  exact expect_prod_letters (fun i t => (b i).K t z)

omit hs hd in
theorem A_eq (b : ι → Bin) (z : ℕ) : A b z = ∏ i, (b i).A z :=
  expect_prod_letters (fun i t => (b i).U t z)

omit hd in
theorem Separate.L_eq (z : ℕ) :
    L b z = 𝔼 c : Choice b, mark (d b c) z * U b c z := by
  simp only [L, Bin.L_eq, hs.mark_d, U, ← prod_mul_distrib]
  exact (expect_prod_letters (fun i t => (b i).K t z * (b i).U t z)).symm

theorem Separate.V_density : Density M (q b) (V b) := by
  rw [funext hs.V_eq]
  exact density_prod hs.coprime fun i => (b i).V_density ((dvd_q b i).trans hd)

theorem Separate.second_V : second M (V b) ≤ cap b := by
  rw [funext hs.V_eq, second_prod hs.coprime
    (fun i => (b i).V_density ((dvd_q b i).trans hd))]
  exact prod_le_prod₀ (fun i _ => second_nonneg _ _)
    (fun i _ => (b i).second_V ((dvd_q b i).trans hd))

omit hd in
theorem Separate.V_flags : Rows.Flags (S b) (V b) := by
  intro x y he
  rw [hs.V_eq x, hs.V_eq y]
  refine prod_congr rfl fun i _ => expect_congr rfl fun t _ => ?_
  have hp : t.val ∈ S b := mem_biUnion.mpr ⟨i, mem_univ i, t.property⟩
  simp only [Bin.K, mark, he _ hp]

end Fixed
end Chowla.Entropy
end
end

-- Chowla.Sieve.PrimeCount
/-! # An elementary dyadic prime lower bound

We retain the top band in the Erdős argument for Bertrand's postulate, as
formalized in Mathlib.NumberTheory.Bertrand. The logarithmic cost of the
primes below the square root is at most n/12 once n ≥ 200^4. -/

noncomputable section
open Finset Filter
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

private lemma binom_upper {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) * (2*n)^(primes n).card := by
  let S := (range (2*n/3+1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have h2n : 0 < 2*n := by omega
  have hd : Disjoint S (primes n) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have := mem_range.mp (mem_filter.mp hp).1
    have := (mem_primes.mp hq).1.1
    omega
  have factor : n.centralBinom = (∏ p ∈ S, f p) * (∏ p ∈ primes n, f p) := by
    rw [← prod_union hd]
    symm
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    refine prod_subset ?_ ?_
    · intro p hp
      rw [mem_range]
      rcases mem_union.mp hp with hp | hp
      · have := mem_range.mp (mem_filter.mp hp).1
        omega
      · have := (mem_primes.mp hp).1.2
        omega
    intro p hp hx
    unfold f
    by_cases hprime : p.Prime
    · have hlt : p < 2*n := by
        have := mem_range.mp hp
        have hne : p ≠ 2*n := by
          rintro rfl
          exact Nat.not_prime_mul (by decide) (by omega) hprime
        omega
      have hlo : 2*n < 3*p := by
        by_contra! h
        exact hx (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩))
      have hhi : p ≤ n := by
        by_contra! h
        exact hx (mem_union_right _ (mem_primes.mpr ⟨⟨h.le, hlt⟩, hprime⟩))
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hhi hlo, pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  have hf (p : ℕ) : f p ≤ 2*n := Nat.pow_factorization_choose_le h2n
  rw [factor]
  apply mul_le_mul'
  · calc
      _ ≤ ∏ p ∈ S, (if p ≤ Nat.sqrt (2*n) then 2*n else 1) * p := by
        refine prod_le_prod fun p hp => ?_
        have hp' := (mem_filter.mp hp).2
        split
        · exact (hf p).trans (Nat.le_mul_of_pos_right _ hp'.pos)
        · next h =>
          rw [one_mul]
          exact (pow_right_mono₀ hp'.one_lt.le
            (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge h)))).trans
              (pow_one p).le
      _ = (2*n)^(S.filter (· ≤ Nat.sqrt (2*n))).card * primorial (2*n/3) := by
        rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
        rfl
      _ ≤ _ := by
        refine mul_le_mul' (pow_right_mono₀ h2n ?_) (primorial_le_four_pow _)
        have hsub : S.filter (· ≤ Nat.sqrt (2*n)) ⊆ Icc 1 (Nat.sqrt (2*n)) := by
          intro p hp
          obtain ⟨hp, ht⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.pos, ht⟩
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  · simpa only [prod_const] using
      (prod_le_prod (s := primes n) (fun p _ => hf p))

private lemma log_four : 1 ≤ Real.log 4 := by
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma sqrt_cost {x : ℝ} (hx : 200^4 ≤ x) :
    Real.log x + Real.sqrt (2*x) * Real.log (2*x) ≤ x/12 := by
  have hx' : 0 < x := by linarith
  let y := Real.sqrt (Real.sqrt (2*x))
  have hy : 200 ≤ y := by
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    linarith
  have hy' : 0 ≤ y := by linarith
  have hy2 : y^2 = Real.sqrt (2*x) := Real.sq_sqrt (by positivity)
  have hy4 : y^4 = 2*x := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, hy2, Real.sq_sqrt (by positivity)]
  have h1 : Real.log (2*x) ≤ 4*y := by
    have h := Real.log_le_self hy'
    unfold y at h
    rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)] at h
    unfold y
    linarith
  calc
    _ ≤ 4*y + y^2 * (4*y) := by
      rw [hy2]
      exact add_le_add ((Real.log_le_log hx' (by linarith : x ≤ 2*x)).trans h1)
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ ≤ x/12 := by
      have h2 : 1 ≤ y^2 := by nlinarith only [hy]
      have h3 : 192 ≤ y := by linarith
      nlinarith only [hy4, mul_le_mul_of_nonneg_right h2 hy',
        mul_le_mul_of_nonneg_right h3 (show 0 ≤ y^3 by positivity)]

/-- The fixed constant 8 is shared with the dyadic erasure budget. -/
theorem prime_count {P : ℕ} (hP : 200^4 ≤ P) :
    (P:ℝ) ≤ 8 * Real.log P * (primes P).card := by
  have h2 : 2 < P := by omega
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast h2.le
  have hbin := (Nat.four_pow_lt_mul_centralBinom P (by omega)).le.trans
    (Nat.mul_le_mul_left P (binom_upper h2))
  have hreal : (4:ℝ)^P ≤ (P:ℝ) * ((2*(P:ℝ))^Nat.sqrt (2*P) *
      4^(2*P/3) * (2*(P:ℝ))^(primes P).card) := by exact_mod_cast hbin
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hs : (Nat.sqrt (2*P) : ℝ) ≤ Real.sqrt (2*P) := by
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  have ht : ((2*P/3 : ℕ) : ℝ) ≤ 2*P/3 := by
    exact Nat.cast_div_le.trans (by norm_cast)
  have hlog2 : Real.log (2*P) ≤ 2*Real.log P := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) hp']
  have hcost := sqrt_cost (show (200:ℝ)^4 ≤ P by exact_mod_cast hP)
  linarith only [hlog, hcost, mul_le_mul_of_nonneg_left log_four hp.le,
    mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*P)),
    mul_le_mul_of_nonneg_right ht (zero_le_one.trans log_four),
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (primes P).card)]

theorem eventually_prime_count :
    ∀ᶠ P : ℕ in atTop, (P:ℝ) ≤ 8 * Real.log P * (primes P).card :=
  (eventually_ge_atTop (200^4)).mono fun _ hP => prime_count hP

end Chowla.Sieve
end

-- Chowla.Sieve.Distribution
/-! # Interval distribution of the polynomial majorant

Each interval can lose an additive P/U. In particular, any subset
carrying at least P/D mass has diameter at least P/(4D) provided
P and U both exceed 4D. -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

structure Accurate (j P U : ℕ) (W : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ W n
  estimate : ∀ a b : ℕ, b ≤ 2*P → ∀ F : Polynomial ℝ, F.natDegree ≤ j →
    U * ‖∑ n ∈ Ico a b, ePhase (F.eval n) * ((W n : ℂ) - 1)‖ ≤ (P:ℝ)

variable {j P U R D T : ℕ} {W : ℕ → ℝ}

theorem accurate_sieve [NeZero (4*P)] (he : ∀ a b, 4 * U *
      gowersNorm (j+1) (fluctuation (j+1) R P a b (N := 4*P)) ≤ 1) :
    Accurate j P U (weight (j+1) R P) := by
  refine ⟨weight_nonneg _ _ _, fun a b hb F hf => ?_⟩
  apply (mul_le_mul_of_nonneg_left
    (polynomial_discrepancy (a := a) (N := 4*P) (R := R) (P := P) (by omega : 2*b ≤ 4*P) F hf)
      (Nat.cast_nonneg U)).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (he a b) (Nat.cast_nonneg (α := ℝ) P)]

theorem Accurate.interval (h : Accurate j P U W) (a b : ℕ) (hb : b ≤ 2*P) :
    U * (∑ n ∈ Ico a b, W n) ≤ U * ((b-a:ℕ):ℝ) + P := by
  have h0 := h.estimate a b hb 0 (by simp)
  simp only [eval_zero, ePhase_zero, one_mul, sum_sub_distrib, ← Complex.ofReal_sum,
    sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h0
  have hh := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg U)).trans h0
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re] at hh
  linarith only [hh]

theorem Accurate.initialSegment (h : Accurate j P U W) (hU : 0 < U) :
    ∑ n ∈ range (2*P), W n ≤ 3*P := by
  have ht := h.interval 0 (2*P) le_rfl
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at ht
  push_cast at ht
  have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hU : (0:ℝ) < U)).mp
  linarith only [ht, mul_le_mul_of_nonneg_right hU' (Nat.cast_nonneg (α := ℝ) P)]

theorem sieve_mass (hR : 0 < R) (hp : threshold j R ≤ P)
    (hcount : (P:ℝ) ≤ 8 * Real.log P * (primes P).card)
    (hcost : 8 * T * loss j R ≤ (D:ℝ))
    (S : Finset ℕ) (hs : S ⊆ primes P) (hm : (primes P).card ≤ T*S.card) :
    (P:ℝ) ≤ D * ∑ n ∈ S, weight j R P n := by
  have hp' := (threshold_gt j hR).le.trans hp
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ P by exact_mod_cast hp')
  have hmass : ∑ _n ∈ S, Real.log P ≤ loss j R * ∑ n ∈ S, weight j R P n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨⟨hl, _⟩, hn'⟩ := mem_primes.mp (hs hn)
    exact prime_le_weight hR hp hn' hl
  calc
    _ ≤ 8 * Real.log P * (primes P).card := hcount
    _ ≤ 8 * Real.log P * ((T:ℝ) * S.card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
    _ = (8 * T:ℝ) * ∑ _n ∈ S, Real.log P := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (8 * T:ℝ) * (loss j R * ∑ n ∈ S, weight j R P n) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcost (sum_nonneg fun _ _ => weight_nonneg _ _ _ _)

theorem Accurate.separated (h : Accurate j P U W) (hp : 0 < P) (hU : 4*D ≤ U)
    (hP : 4*D ≤ P) (S : Finset ℕ) (hs : S ⊆ range (2*P))
    (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n) :
    ∃ p ∈ S, ∃ q ∈ S, p ≤ q ∧ P ≤ 4*D*(q-p) := by
  have hp' := (Nat.cast_pos.mpr hp : (0:ℝ) < P)
  have hd : 0 < D := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, zero_mul] at hm
    exact hp'.not_ge hm
  have hne : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, mul_zero] at hm
    exact hp'.not_ge hm
  let p := S.min' hne
  let q := S.max' hne
  have hq : q ∈ S := max'_mem _ _
  have hpS : p ∈ S := min'_mem _ _
  have hpq : p ≤ q := min'_le S _ hq
  refine ⟨p, hpS, q, hq, hpq, ?_⟩
  have htop : q+1 ≤ 2*P := mem_range.mp (hs hq)
  have hsub : S ⊆ Ico p (q+1) :=
    fun n hn => mem_Ico.mpr ⟨min'_le _ _ hn, Nat.lt_succ_of_le (le_max' _ _ hn)⟩
  have hl := hm.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => h.nonneg n)) (Nat.cast_nonneg _))
  have hu := h.interval p (q+1) htop
  rw [show q+1-p = (q-p)+1 by omega, Nat.cast_add, Nat.cast_one] at hu
  have hU' : 4*(D:ℝ) ≤ U := by exact_mod_cast hU
  have hP' : 4*(D:ℝ) ≤ P := by exact_mod_cast hP
  have hpos : (0:ℝ) < U := Nat.cast_pos.mpr (by omega)
  have hh : (P:ℝ) ≤ 4*D*((q-p:ℕ):ℝ) := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [mul_le_mul_of_nonneg_left hl hpos.le,
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) D),
      mul_le_mul_of_nonneg_right hU' hp'.le,
      mul_le_mul_of_nonneg_right hP' hpos.le,
      show 0 ≤ (P:ℝ) * U by positivity]
  exact_mod_cast hh

end Chowla.Sieve
end
end

-- Chowla.Sieve.Accuracy
/-! # Polynomial accuracy in the depth parameter -/

noncomputable section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

theorem eventual_accuracy (j d : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ {P : ℕ}, threshold (j+1) R ≤ P →
      Accurate j P (R^d) (weight (j+1) R P) := by
  let C := 4^(2^(j+1)) * uniformityConstant (j+1)
  have hl : Tendsto (fun R : ℕ => C *
      ((R:ℝ)^(d * 2^(j+1)) * (2⁻¹:ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (d * 2^(j+1))
        (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds zero_lt_one)] with R hr herr
  intro P hp
  have hP : 0 < P := (Nat.zero_lt_one.trans (threshold_gt (j+1) hr)).trans_le hp
  have : NeZero (4*P) := ⟨(show 0 < 4*P by positivity).ne'⟩
  refine accurate_sieve fun a b => ?_
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^(j+1) ≠ 0) zero_le_one
  rw [one_pow, Nat.cast_pow, mul_pow, mul_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (uniformity (Nat.succ_pos j) hr hp (show P ≤ 4*P by omega) a b) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by unfold C; ring)) herr.le

/-- The price of extracting density 1/T is at most T¹² at depth T. -/
theorem eventual_mass_cost (s : ℕ) :
    ∀ᶠ T : ℕ in atTop, 8 * T * loss s T ≤ ((↑(T^12:ℕ)):ℝ) := by
  have hl : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hl.eventually (eventually_ge_atTop (8 * lossConstant s))] with T ht hc
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hc' : 8 * lossConstant s ≤ (T:ℝ)^2 :=
    hc.trans (by nlinarith only [ht'])
  rw [Nat.cast_pow]
  calc
    _ ≤ 8 * T * (lossConstant s * (T:ℝ)^9) :=
      mul_le_mul_of_nonneg_left (loss_le s ht) (by positivity)
    _ = (8 * lossConstant s) * (T:ℝ)^10 := by ring
    _ ≤ (T:ℝ)^2 * (T:ℝ)^10 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by ring

end Chowla.Sieve
end
end

-- Chowla.Sieve.Harmonic
/-! # From near visits of the monomial to an integer Weyl sum -/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {j P U D A : ℕ} {W : ℕ → ℝ} {α η : ℝ}

theorem Accurate.harmonic (h : Accurate j P U W) (x : ℝ) :
    U * ‖harmonicSum W (2*P) j x - harmonicSum (fun _ => 1) (2*P) j x‖ ≤ (P:ℝ) := by
  have he := h.estimate 0 (2*P) le_rfl (C x * X^j) (natDegree_C_mul_X_pow_le _ _)
  rw [Nat.Ico_zero_eq_range] at he
  refine le_of_eq_of_le ?_ he
  unfold harmonicSum
  rw [← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, Complex.ofReal_one]
  ring

/-- Extract the harmonic with a bias in reciprocal-integer form. -/
theorem Accurate.integer_harmonic (h : Accurate j P U W) (hp : 0 < P) (hd : 0 < D)
    (hU : 16*D ≤ U) (S : Finset ℕ) (hs : S ⊆ primes P)
    (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j)) (hη : 512*D*η ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k < 32*D ∧
      ((↑(2*P:ℕ):ℝ) / (↑(32*D:ℕ):ℝ)) ≤
        ‖harmonicSum (fun _ => 1) (2*P) j (k*α)‖ := by
  have hs' : S ⊆ range (2*P) := fun n hn => mem_range.mpr (mem_primes.mp (hs hn)).1.2
  obtain ⟨k,hk,hk',hh⟩ := harmonic_witness hp hd h.nonneg (h.initialSegment (by omega)) S hs'
    hm hnear hη
  refine ⟨k, hk, hk', ?_⟩
  have hu : 16*(D:ℝ) ≤ U := by exact_mod_cast hU
  have he := (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (h.harmonic (k*α))
  have ht := norm_le_norm_sub_add (harmonicSum W (2*P) j (k*α))
    (harmonicSum (fun _ => 1) (2*P) j (k*α))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (↑(32*D:ℕ):ℝ))]
  push_cast
  linarith only [hh, he, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) D)]

/-- A finite leading-coefficient bound in exactly the form needed from
Weyl's inequality. The input coefficient is arbitrary. -/
def MonomialBound (j P D A : ℕ) : Prop :=
  ∀ x : ℝ, ((↑(2*P:ℕ):ℝ) / (↑(32*D:ℕ):ℝ)) ≤
    ‖harmonicSum (fun _ => 1) (2*P) j x‖ →
      ∃ q : ℕ, 0 < q ∧ q ≤ A ∧ ∃ a : ℤ,
        |q*x-a| * (P:ℝ)^j ≤ A

theorem Accurate.coarse (h : Accurate j P U W) (hp : 0 < P) (hd : 0 < D)
    (hU : 16*D ≤ U) (S : Finset ℕ) (hs : S ⊆ primes P)
    (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j)) (hη : 512*D*η ≤ 1)
    (hw : MonomialBound j P D A) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 32*D*A ∧ ∃ a : ℤ, |b*α-a| * (P:ℝ)^j ≤ (↑(32*D*A:ℕ):ℝ) := by
  obtain ⟨k, hk, hk', hc⟩ := h.integer_harmonic hp hd hU S hs hm hnear hη
  obtain ⟨q, hq, hq', a, ha⟩ := hw (k*α) hc
  refine ⟨k*q, Nat.mul_pos hk hq, Nat.mul_le_mul hk'.le hq', a, ?_⟩
  rw [Nat.cast_mul, mul_comm (k:ℝ), mul_assoc]
  exact ha.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))

end Chowla.Sieve
end
end

-- Chowla.Sieve.Weyl
/-! # OAI's inverse Weyl inequality on a monomial -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

theorem monomial_identity (N j : ℕ) (x : ℝ) :
    polynomialExponentialSum (C x * X^j) N =
      harmonicSum (fun _ => 1) N j x := by
  unfold polynomialExponentialSum harmonicSum
  symm
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_range] at hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a _ b _ he
    omega
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_mul, eval_C, eval_pow, eval_X, Int.cast_natCast,
      Complex.ofReal_one, one_mul, ePhase]

theorem monomial_bound {j D P : ℕ} (hj : 0 < j) (hd : 0 < D) (hp : 0 < P)
    (hw : weylBudget (j-1) (32*D) ≤ P) :
    MonomialBound j P D (weylBudget (j-1) (32*D)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  intro x hx
  rw [← monomial_identity] at hx
  obtain ⟨q, hq, hq', a, ha⟩ := polynomial_weyl_inverse k (C x * X^(k+1))
    (show 2 ≤ 32*D by omega) (natDegree_C_mul_X_pow_le _ _) (show 0 < 2*P by positivity)
      (hw.trans (show P ≤ 2*P by omega)) hx
  refine ⟨q, hq, hq', a, ?_⟩
  rw [coeff_C_mul_X_pow, ite_eq_left rfl, le_div_iff₀ (by positivity)] at ha
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (show P ≤ 2*P by omega)) _) (abs_nonneg _)).trans ha

end Chowla.Sieve
end
end
