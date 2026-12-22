import Mathlib
import Conjectures.Erdos.P436.C24Lift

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

-- Chowla.Erase.Approximation
/-! # Approximate dictionaries

The test need only lie within a specified sup norm distance of an entry.
Only the primes of the given band and the positions of the word are used.
-/

noncomputable section
noncomputable section
open Finset Filter
namespace Chowla.Erase

variable {P : ℕ} {S : Finset ℕ}

/-- Worst-case deterministic bound for one array. -/
lemma norm_discrepancy_three (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : ℕ → ℕ → ℂ} (hA : ∀ p ∈ S, ∀ v ∈ range P, ‖A p v‖ ≤ 1) (z : ℕ) :
    ‖discrepancy P S A z‖ ≤ 3 := by
  have hm : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  rw [discrepancy, norm_div, Complex.norm_natCast, div_le_iff₀ hm]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun p hp => norm_row_le hP
    (hb p hp).1 (hb p hp).2 (hA p hp) z) ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]

lemma discrepancy_diff_div (A B : ℕ → ℕ → ℂ) (c : ℂ) (z : ℕ) :
    discrepancy P S (fun p v => (A p v - B p v) / c) z =
      (discrepancy P S A z - discrepancy P S B z) / c := by
  have hr (p : ℕ) :
      row P p (fun v => (A p v - B p v) / c) z = (row P p (A p) z - row P p (B p) z) / c := by
    simp only [row, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib]
    rw [div_right_comm, sub_div]
  simp only [discrepancy, hr, ← sum_div, sum_sub_distrib]
  rw [div_right_comm, sub_div]

lemma norm_discrepancy_sub_le (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A B : ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p ∈ S, ∀ v ∈ range P, ‖A p v - B p v‖ ≤ δ) (z : ℕ) :
    ‖discrepancy P S A z - discrepancy P S B z‖ ≤ 3 * δ := by
  have h' : ∀ p ∈ S, ∀ v ∈ range P, ‖(A p v - B p v) / (δ : ℂ)‖ ≤ 1 := by
    intro p hp v hv
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, div_le_iff₀ hδ, one_mul]
    exact h p hp v hv
  have hh := norm_discrepancy_three hP hs hb
    (A := fun p v => (A p v - B p v) / (δ : ℂ)) h' z
  rwa [discrepancy_diff_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ, div_le_iff₀ hδ] at hh

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Supremum norm approximation on the relevant entries. -/
def Approximates (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ)
    (B : ℕ → ℕ → ℂ) (δ : ℝ) : Prop :=
  ∃ d, ∀ p ∈ S, ∀ v ∈ range P, ‖B p v - A d p v‖ ≤ δ

/-- Pointwise estimate independent of how the test and its approximant were chosen. -/
theorem norm_le_worst_add (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : Approximates P S A B δ) (z : ℕ) :
    ‖discrepancy P S B z‖ ≤ worst P S A z + 3 * δ := by
  obtain ⟨d,hd⟩ := h
  have hh := norm_discrepancy_sub_le hP hs hb hδ (A := B) (B := A d) hd z
  have hw := norm_discrepancy_le (P := P) (S := S) A d z
  exact le_trans (norm_le_norm_sub_add _ (discrepancy P S (A d) z)) (by linarith only [hh,hw])

theorem approx_mean_le (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, Approximates P S A (B n) δ) {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (B n) n‖) ≤ mean X (worst P S A) + 3 * δ := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    _ ≤ (∑ i ∈ range X, (worst P S A (i+1) + 3 * δ)) / (X : ℝ) :=
      div_le_div_of_nonneg_right
        (sum_le_sum fun i _ => norm_le_worst_add hP hs hb hδ (h (i+1)) (i+1)) hx.le
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hx.ne']
      rfl

/-- Ordinary estimate with both the finite-cutoff and approximation costs. -/
theorem approx_ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A)
    {B : ℕ → ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, Approximates P S A (B n) δ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3)
    {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (B n) n‖) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t + 3 * δ :=
  (approx_mean_le hP hs hb hδ h hX).trans
    (add_le_add_left (ordinary_bound hP hp hs hb hA ht ht' hX) _)

/-- This form allows the family of dictionaries to be chosen at the fixed
precision ε/6 before sending the band and cutoff parameters to infinity. -/
theorem approx_ordinary_small {ι : Type*} {l : Filter ι} {P : ι → ℕ} {S : ι → Finset ℕ}
    {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (nhds 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ X : ℕ in atTop, ∀ A : D i → ℕ → ℕ → ℂ, Bounded (P i) (S i) A →
      ∀ B : ℕ → ℕ → ℕ → ℂ, (∀ n, Approximates (P i) (S i) A (B n) (ε/6)) →
        mean X (fun n => ‖discrepancy (P i) (S i) (B n) n‖) < ε := by
  have he := ordinary_small hm hd hP hp hb (half_pos hε)
  filter_upwards [he, hP, hb, hm.eventually (eventually_gt_atTop 0)] with i hi hPi hbi hmi
  filter_upwards [hi, eventually_gt_atTop 0] with X hU hX
  intro A hA B hB
  have hh := approx_mean_le hPi (card_pos.mp hmi) hbi
    (show 0 < ε/6 by positivity) hB hX
  linarith only [hh,hU A hA]

end Chowla.Erase
end
end

-- Chowla.Erase.Law
/-! # Prime deletion in an ordinary cutoff law

The entire dictionary may depend on the cutoff. At a given position the
selector may read all the residues before choosing the dictionary entry.
The cost comes from the cardinality bound and from the time mass.
-/

noncomputable section
noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Chowla.Law

/-- The normalized discrepancy on a single real array. -/
def primeGap (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  𝔼 p ∈ primes P, 𝔼 v ∈ range P, (Erase.mark p (n+v) - 1) * A p v

lemma primeGap_abs (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) :
    |primeGap P A n| =
      ‖Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n‖ := by
  have he : (primeGap P A n : ℂ) =
      Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n := by
    simp only [primeGap, expect_eq_sum_div_card, Erase.discrepancy, Erase.row,
      card_range, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [← he, Complex.norm_real, Real.norm_eq_abs]

variable {P : ℕ} {D : Type*} {t : ℝ}

lemma primeGap_bound (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : ℕ → ℕ → ℝ} (hA : ∀ p ∈ primes P, ∀ v ∈ range P, |A p v| ≤ 1) (n : ℕ) :
    |primeGap P A n| ≤ 3 := by
  rw [primeGap_abs]
  apply Erase.norm_discrepancy_three hP hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
  intro p hp v hv
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hA p hp v hv

lemma bdd_primeGap (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : D → ℕ → ℕ → ℝ} (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) : Bdd (fun X n => primeGap P (A (pick X n)) n) :=
  ⟨3, fun X n => primeGap_bound hP hs (hA (pick X n)) n⟩

/-- Real prime deletion, uniform in a cutoff-dependent dictionary. -/
theorem I_abs_primeGap_family (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : ℕ → D → ℕ → ℕ → ℝ}
    (hA : ∀ X d, ∀ p ∈ primes P, ∀ v ∈ range P, |A X d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |primeGap P (A X (pick X n)) n|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t := by
  let : Nonempty D := ⟨pick 0 0⟩
  let f : Obs := fun X n => |primeGap P (A X (pick X n)) n|
  have hf : Bdd f := by
    refine ⟨3, fun X n => ?_⟩
    rw [abs_abs]
    exact primeGap_bound hP hs (hA _ _) n
  change I u b f ≤ _
  by_cases hb : b = 0
  · subst b
    rw [I_congr u 0 (g := fun _ _ => 0) (fun X n hn hx => by omega), I_zero]
    simp
  have hb' : 0 < b := Nat.pos_of_ne_zero hb
  let S := primes P
  let q := Erase.modulus S
  let c := Erase.price S.card (Fintype.card D) t
  have hmul : Tendsto (fun X => b*X) (u.U : Filter ℕ) atTop :=
    (tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hb') tendsto_id).mono_left u.large
  have hq := (tendsto_const_div_atTop_nhds_zero_nat (q : ℝ)).comp hmul
  have hT : Tendsto (fun X => (b : ℝ) * ((1 + (q : ℝ) / ((b*X : ℕ) : ℝ)) * c))
      (u.U : Filter ℕ) (𝓝 ((b : ℝ) * c)) := by
    simpa only [Function.comp_apply, add_zero, one_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add hq).mul_const c).const_mul (b : ℝ)
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) hT
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  let G (d : D) (p v : ℕ) : ℂ := A X d p v
  have hg : Erase.Bounded P S G := by
    intro d p hp v hv
    simp only [G, Complex.norm_real, Real.norm_eq_abs]
    exact hA X d p hp v hv
  have he : raw b f X = b * mean (b*X)
      (fun n => ‖Erase.discrepancy P S (G (pick X n)) n‖) := by
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb'
    simp only [raw, f, primeGap_abs, S, G, mean, Nat.cast_mul]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (Erase.adaptive_ordinary_bound hP
    (fun p hp => (mem_primes.mp hp).2) hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
    hg (pick X) ht ht' (Nat.mul_pos hb' hX)) (Nat.cast_nonneg _)

/-- Real prime deletion for any selector, including selectors observing the full sample. -/
theorem I_abs_primeGap (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : D → ℕ → ℕ → ℝ}
    (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |𝔼 p ∈ primes P, 𝔼 v ∈ range P,
      (Erase.mark p (n+v) - 1) * A (pick X n) p v|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t :=
  I_abs_primeGap_family u b hP hs (A := fun _ => A) (fun _ => hA) pick ht ht'

end Chowla.Law
end
end

-- Chowla.Erase.Words
/-! # Removing the prime mark on products of sliding words

For a fixed shift set, all required positions lie in a bounded number
of consecutive blocks. The time cutoff for each prime is recovered from
a single integer threshold. Clipping makes unused dictionary entries harmless.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Law

variable {P : ℕ} {s : Finset ℕ} {C : Obs} {D : Finset (Fin P → ℝ)}

/-- Clipping has no effect on an actual unit-bounded observation. -/
lemma clip_eq_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rw [clip, min_eq_right hi, max_eq_right lo]

namespace SlideCode

lemma cutoff_exists (P X n : ℕ) : ∃ k, n ≤ k * X ∨ 2 * P ≤ k :=
  ⟨2*P, Or.inr le_rfl⟩

/-- Ceiling of the time, truncated at the upper end of the prime band.
The definition also applies for a zero cutoff. -/
def cutoff (P X n : ℕ) : Fin (2*P+2) :=
  ⟨Nat.find (cutoff_exists P X n), by
    have h := Nat.find_min' (cutoff_exists P X n)
      (show n ≤ 2 * P * X ∨ 2 * P ≤ 2 * P from Or.inr le_rfl)
    omega⟩

lemma cutoff_le {p : ℕ} (hp : p ∈ primes P) (X n : ℕ) :
    (cutoff P X n).val ≤ p ↔ n ≤ p * X := by
  change Nat.find (cutoff_exists P X n) ≤ p ↔ _
  constructor
  · intro h
    rcases Nat.find_spec (cutoff_exists P X n) with he | he
    · exact he.trans (Nat.mul_le_mul_right X h)
    · exact ((mem_primes.mp hp).1.2.not_ge (he.trans h)).elim
  · exact fun h => Nat.find_min' (cutoff_exists P X n) (Or.inl h)

/-- Blocks needed for all positions `v+p*h`. -/
abbrev Blocks (s : Finset ℕ) := Fin (2*s.sup id + 1)

abbrev Code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :=
  Fin (2*P+2) × (Blocks s → ↥D)

lemma card_code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :
    Fintype.card (Code s D) = (2*P+2) * D.card^(2*s.sup id + 1) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]

def choose (s : Finset ℕ) (hD : Slides P C D) (X n : ℕ) : Code s D :=
  (cutoff P X n, fun k => ⟨word P C X (n + k.val * P), hD X (n + k.val * P)⟩)

def letter (hP : 0 < P) (d : Code s D) (j : ℕ) : ℝ :=
  if h : j / P < 2 * s.sup id + 1 then
    clip ((d.2 ⟨j / P,h⟩).val ⟨j % P, Nat.mod_lt j hP⟩)
  else 0

lemma abs_letter (hP : 0 < P) (d : Code s D) (j : ℕ) :
    |letter hP d j| ≤ 1 := by
  unfold letter
  split
  · exact abs_clip _
  simp

lemma position_lt (hP : 0 < P) {p v h : ℕ} (hp : p ∈ primes P)
    (hv : v ∈ range P) (hh : h ∈ s) :
    (v + p*h) / P < 2 * s.sup id + 1 := by
  refine (Nat.div_lt_iff_lt_mul hP).mpr ?_
  have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le
    (show h ≤ s.sup id from le_sup (f := id) hh)
  have hv' := mem_range.mp hv
  rw [show (2 * s.sup id + 1)*P = P + 2*P*s.sup id by ring]
  omega

lemma letter_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n j : ℕ) (hj : j / P < 2 * s.sup id + 1) :
    letter hP (choose s hD X n) j = C X (n+j) := by
  unfold letter
  rw [dite_eq_left hj]
  change clip (C X (n + (j / P) * P + j % P)) = _
  rw [clip_eq_of_abs_le_one (hC _ _), Nat.add_assoc, Nat.mul_comm,
    Nat.add_comm (P * (j/P)), Nat.mod_add_div]

/-- Every prime reads the same blocks and the same time threshold. -/
def array (hP : 0 < P) (d : Code s D) (p v : ℕ) : ℝ :=
  (if d.1.val ≤ p then (P:ℝ) / p else 0) *
    ∏ h ∈ s, letter hP d (v+p*h)

lemma abs_array (hP : 0 < P) (d : Code s D) (p : ℕ) (hp : p ∈ primes P)
    (v : ℕ) (_hv : v ∈ range P) :
    |array hP d p v| ≤ 1 := by
  rw [array, abs_mul, abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_letter _ _ _))).trans ?_
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (mem_primes.mp hp).1.1) (Nat.cast_nonneg _)
  simp

lemma array_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) {p v : ℕ} (hp : p ∈ primes P) (hv : v ∈ range P) :
    array hP (choose s hD X n) p v = factor P p X n * step s C p v X n := by
  have ht : (choose s hD X n).1.val ≤ p ↔ n ≤ p*X := cutoff_le hp X n
  rw [array, if_congr ht rfl rfl, factor, step]
  apply congrArg (fun w : ℝ => (if n ≤ p * X then (P:ℝ) / p else 0) * w)
  refine prod_congr rfl fun h hh => ?_
  rw [letter_choose hP hC hD _ _ _ (position_lt hP hp hv hh), Nat.add_assoc]

lemma primeGap_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) :
    primeGap P (array hP (choose s hD X n)) n =
      marked P s C X n - unmarked P s C X n := by
  rw [primeGap, marked, unmarked, ← expect_sub_distrib]
  refine expect_congr rfl fun p hp => ?_
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun v hv => ?_
  rw [array_choose hP hC hD X n hp hv, sub_mul, one_mul]

end SlideCode

/-- The unmarking estimate for a fixed finite pattern of sites. -/
theorem I_marked_sub_unmarked (u : Cut) (s : Finset ℕ) (hP : 0 < P)
    (hs : (primes P).Nonempty) (hC : UnitBound C) (hD : Slides P C D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    |I u (2*P) (marked P s C) - I u (2*P) (unmarked P s C)| ≤
      (2 * P : ℝ) * Erase.price (primes P).card
        ((2*P+2) * D.card^(2*s.sup id + 1)) t := by
  have h := I_abs_primeGap u (2*P) hP hs
    (A := SlideCode.array (s := s) (D := D) hP)
    (SlideCode.abs_array hP) (SlideCode.choose s hD) ht ht'
  change I u (2*P) (fun X n => |primeGap P
    (SlideCode.array hP (SlideCode.choose s hD X n)) n|) ≤ _ at h
  simp only [SlideCode.primeGap_choose hP hC hD, SlideCode.card_code,
    Nat.cast_mul, Nat.cast_ofNat] at h
  have h₁ := bdd_marked P s hC
  have h₂ := bdd_unmarked P s hC
  rw [← I_sub _ _ h₁ h₂]
  exact (abs_I_le u (2*P) (h₁.sub h₂)).trans h

end Chowla.Law
end
end

-- Chowla.Erase.Budget
/-! # Entropy budgets for prime deletion

The time threshold and the boundedly many concatenated words both fit
within the original tolerance when each word list has sufficiently small
logarithmic size compared with the number of primes.
-/

noncomputable section
noncomputable section
open Filter Finset
namespace Chowla.Law

private lemma price_bound {m d : ℕ} {t : ℝ} (ht : 0 < t) (hm : 0 < (m : ℝ))
    (h : Real.log (4 * (d : ℝ)) ≤ 2 * t^2 * m) :
    Erase.price m d t ≤ 22 * t := by
  have hdiv := (div_le_iff₀ hm).mpr h
  calc
    _ ≤ 18 * t + 2 * (2 * t^2) / t :=
      (add_le_add) le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv (by norm_num)) ht.le)
    _ = 22 * t := by field_simp; ring

private lemma eventually_cutoff_price {t : ℝ} (ht : 0 < t) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, (P : ℝ) ≤ 8 * Real.log P * m →
      0 < (m : ℝ) ∧ Real.log (4 * ((2*P+2 : ℕ) : ℝ)) ≤ t^2 * m := by
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := 2)).def
    (show 0 < t^2 / 16 by positivity)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually hlog, hnat.eventually (eventually_ge_atTop (16 : ℝ))]
    with P hL hP
  intro m hm
  have hpos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  change ‖Real.log (P : ℝ) ^ 2‖ ≤ t^2 / 16 * ‖(P : ℝ)‖ at hL
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hL
  have hh : 2 * Real.log (P : ℝ) ≤ t^2 * m := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hL, mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
  constructor
  · by_contra! hn
    linarith only [hh, hpos, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hn]
  · have hs : 4 * ((2 * P + 2 : ℕ) : ℝ) ≤ (P : ℝ)^2 := by
      push_cast
      nlinarith
    have hu := Real.log_le_log (by positivity) hs
    rw [Real.log_pow, Nat.cast_ofNat] at hu
    exact hu.trans hh

/-- Simultaneous price control for one word and the full product of shifted words. -/
theorem eventually_prices (s : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η t : ℝ, 0 < η ∧ 0 < t ∧ t ≤ 1/3 ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ 8 * Real.log P * (primes P).card → ∀ d : ℕ, 0 < d →
      Real.log d ≤ η*(primes P).card →
        Erase.price (primes P).card d t ≤ ε ∧
        Erase.price (primes P).card ((2*P+2) * d^(2*s.sup id + 1)) t ≤ ε := by
  let t := min (ε / 22) (1/3)
  let k := 2 * s.sup id + 1
  have hk : 0 < k := Nat.succ_pos _
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have he : 22 * t ≤ ε := by linarith only [show t ≤ ε/22 from min_le_left _ _]
  refine ⟨t^2 / k, t, by positivity, ht, min_le_right _ _, ?_⟩
  filter_upwards [eventually_cutoff_price ht] with P hP
  intro hp d hd hsize
  obtain ⟨hm,hc⟩ := hP _ hp
  have hkd : (k : ℝ) * Real.log d ≤ t^2 * (primes P).card := by
    refine (mul_le_mul_of_nonneg_left hsize hk'.le).trans ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hk'.ne']
  have hu : Real.log (4 * (((2 * P + 2) * d^k : ℕ) : ℝ)) ≤
      2 * t^2 * (primes P).card := by
    rw [Nat.cast_mul, Nat.cast_pow, ← mul_assoc, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    linarith only [hc, hkd]
  have hsmall : d ≤ (2 * P + 2) * d^k := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ d by omega) (show 1 ≤ k by omega)
  have hl : Real.log (4 * (d : ℝ)) ≤ Real.log (4 * (((2*P+2) * d^k : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsmall) (by norm_num))
  exact ⟨(price_bound ht hm (hl.trans hu)).trans he, (price_bound ht hm hu).trans he⟩

end Chowla.Law
end
end

-- Chowla.Witness.Cyclic
/-! # The coprime step estimate on a cyclic group -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

open Chowla.Join

variable {L P p q : ℕ} [NeZero L] {S : Finset ℕ}

/-- A cyclic direction sampled using multiples in canonical representatives. -/
def grid (L : ℕ) [NeZero L] (p : ℕ) : Dir (ZMod L) :=
  ⟨multiples L p, multiples_nonempty L p⟩

theorem shifted_crt (hP : 0 < P) (hL : 4 * P ≤ L)
    (hp : P ≤ p) (hp' : p < 2 * P) (hq : P ≤ q) (hq' : q < 2 * P)
    (hpq : p.Coprime q) (F : ZMod L → ℝ) (hF : ∀ x, |F x| ≤ 1) (b d : ZMod L) :
    (𝔼 a ∈ multiples L p, 𝔼 c ∈ multiples L q, F (d - c - (b - a))) ≤
      (𝔼 t, F t) + 32 * (P : ℝ)^2 / L := by
  have h := crt_mean_sub hP hL hp hp' hq hq' hpq (fun t => (F (t + (d - b)) : ℂ))
    (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hF _)
  have hr := (Complex.re_le_norm _).trans h
  simp only [Complex.sub_re, re_avg, Complex.ofReal_re] at hr
  have hshift : (𝔼 t, F (t + (d - b))) = 𝔼 t, F t :=
    Fintype.expect_equiv (Equiv.addRight (d - b)) _ _ (fun _ => rfl)
  rw [hshift] at hr
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add'.mp hr))
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro c _
  congr 1
  abel

theorem coprime_mixing (hP : 0 < P) (hL : 4 * P ≤ L)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j) :
    Mixing S (grid L) (32 * (P : ℝ)^2 / L) := by
  intro i hi j hj hne F hF
  obtain ⟨hi₁, hi₂⟩ := hband i hi
  obtain ⟨hj₁, hj₂⟩ := hband j hj
  simp only [pairs, grid, Finset.expect_product, step]
  rw [Finset.expect_comm]
  apply Finset.expect_le (multiples_nonempty L i)
  intro b _
  rw [← avg_cycle (multiples L j) (multiples L i) (multiples L j)]
  exact Finset.expect_le (multiples_nonempty L j) fun d _ =>
    shifted_crt hP hL hi₁ hi₂ hj₁ hj₂ (hc i hi j hj hne) F hF b d

/-- Concatenate all the local cyclic directions. The resulting Gowers
    order is exactly 2^s − 1. -/
theorem cyclic_join (hP : 0 < P) (hL : 4 * P ≤ L) (hS : S.Nonempty)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j)
    {s : ℕ} (hs : 0 < s) {f : ZMod L → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, box (List.replicate s (grid L p)) f) ^ (2 ^ depth s) ≤
      gowersNorm (2 ^ s - 1) f ^ (2 ^ (2 ^ s - 1)) +
        cost s * (32 * (P : ℝ)^2 / L + 1 / S.card) :=
  (coprime_mixing hP hL hband hc).concat (by positivity) hS hs hf

end Chowla.Witness
end
end

-- Chowla.Combine.Basic
/-! # Input to the combination of prime rows -/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine

open Law

/-- Mean prime mark with one prime omitted, retaining the full denominator. -/
def otherMark (P p z : ℕ) : ℝ :=
  𝔼 q ∈ primes P, if q = p then 0 else Erase.mark q z

/-- The error after fitting a row at each prime, including the cost of its
intersections with the other prime rows. -/
def before {σ : Type*} (u : Cut) (T P H : ℕ) (W : ℕ → ℝ)
    (Z : ℕ → ℕ → σ) (A : σ → ℕ → Fin (P*H) → ℝ) (Y : Obs) : ℝ :=
  1 / (T*P : ℝ) * I u (T*P*32) (fun X n =>
    𝔼 p ∈ primes P, 𝔼 v : Fin (P*H),
      Erase.mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
        (A (Z X n) p v - Y X (n+v.val))^2)

end Chowla.Combine
end
end

-- Chowla.Combine.Blocks
/-! # Aligned block assembly with all sliding windows controlled

A possible alignment is specified by the slot of the origin in its word.
For a fixed alignment any sliding window uses at most two words and one
initial slot. Averaging the loss over the alignments is exactly averaging
over the slots of the original word. No condition on the sample selector
is imposed.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law

variable {σ : Type*} {N : ℕ} [NeZero N]

def slot (r : Fin N) (n : ℕ) : Fin N := r + Fin.ofNat N n

private theorem slot_add (r : Fin N) (n : ℕ) (i : Fin N) :
    slot r (n+i.val) = slot r n + i := by
  unfold slot
  rw [add_assoc]
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  exact (Nat.mod_add_mod n N i.val).symm

/-- At positions before the first complete block the initial anchor is
clamped to zero. This keeps the dictionary bound valid at every n. -/
def aligned (Z : ℕ → ℕ → σ) (F : σ → Fin N → ℝ) (r : Fin N) : Obs :=
  fun X n => F (Z X (n - (slot r n).val)) (slot r n)

private def joinWords (F : σ → Fin N → ℝ) (d : Fin N × σ × σ) (i : Fin N) : ℝ :=
  F (if N ≤ d.1.val + i.val then d.2.2 else d.2.1) (d.1 + i)

/-- All the words produced by all alignments share a single dictionary. -/
theorem aligned_slides [Fintype σ] (Z : ℕ → ℕ → σ) (F : σ → Fin N → ℝ) :
    ∃ D : Finset (Fin N → ℝ), D.card ≤ N * (Fintype.card σ)^2 ∧
      ∀ r : Fin N, Slides N (aligned Z F r) D := by
  classical
  refine ⟨univ.image (joinWords F), card_image_le.trans ?_, ?_⟩
  · simp [sq]
  intro r X n
  let a := slot r n
  refine mem_image.mpr ⟨(a, Z X (n-a.val), Z X (n+N-a.val)), mem_univ _, ?_⟩
  funext i
  unfold aligned joinWords
  rw [slot_add]
  change F (if N ≤ a.val + i.val then Z X (n+N-a.val) else Z X (n-a.val)) (a+i) =
    F (Z X (n+i.val-(a+i).val)) (a+i)
  rw [Fin.val_add_eq_ite]
  split <;> congr 2 <;> omega

theorem assemble [Fintype σ] (u : Cut) (b : ℕ) {V Y : Obs}
    (hV : Bdd V) (hY : Bdd Y) (Z : ℕ → ℕ → σ)
    (F : σ → Fin N → ℝ) (hF : ∀ d i, |F d i| ≤ 1) :
    ∃ (C : Obs) (D : Finset (Fin N → ℝ)),
      UnitBound C ∧ Slides N C D ∧ D.card ≤ N * (Fintype.card σ)^2 ∧
      I u b (fun X n => V X n * (C X n - Y X n)^2) ≤
        I u b (fun X n => 𝔼 i : Fin N,
          V X (n+i.val) * (F (Z X n) i - Y X (n+i.val))^2) := by
  let G (i : Fin N) : Obs :=
    fun X n => V X n * (F (Z X (n-i.val)) i - Y X n)^2
  let E (r : Fin N) : Obs := fun X n => V X n * (aligned Z F r X n - Y X n)^2
  have hC (r : Fin N) : UnitBound (aligned Z F r) := fun _ _ => hF _ _
  have hE (r : Fin N) : Bdd (E r) := hV.mul (((hC r).bdd.sub hY).sq)
  have hG (i : Fin N) : Bdd (G i) := by
    have hf : UnitBound (fun X n => F (Z X (n-i.val)) i) := fun _ _ => hF _ _
    exact hV.mul (hf.bdd.sub hY).sq
  have he : (𝔼 r, I u b (E r)) = I u b (fun X n => 𝔼 i : Fin N,
      V X (n+i.val) * (F (Z X n) i - Y X (n+i.val))^2) := by
    calc
      _ = I u b (fun X n => 𝔼 r, E r X n) := (I_expect _ _ _ E (fun _ _ => hE _)).symm
      _ = I u b (fun X n => 𝔼 i, G i X n) := by
        apply I_congr
        intro X n _ _
        exact Fintype.expect_equiv (Equiv.addRight (Fin.ofNat N n)) _ _ fun _ => rfl
      _ = 𝔼 i, I u b (G i) := I_expect _ _ _ G fun _ _ => hG _
      _ = 𝔼 i : Fin N, I u b (fun X n => G i X (n+i.val)) :=
        expect_congr rfl fun i _ => (I_shift u b (hG i) i.val).symm
      _ = I u b (fun X n => 𝔼 i : Fin N, G i X (n+i.val)) :=
        (I_expect _ _ _ (fun i X n => G i X (n+i.val))
          (fun i _ => (hG i).comp (· + i.val))).symm
      _ = _ := by simp only [G, Nat.add_sub_cancel]
  obtain ⟨r, _, hr⟩ := exists_le_of_expect_le univ_nonempty he.le
  obtain ⟨D, hD, hslide⟩ := aligned_slides Z F
  exact ⟨_, D, hC r, hslide r, hD, hr⟩

end Chowla.Combine
end
end

-- Chowla.Combine.Algebra
/-! # A triangular expansion of prime-row disagreement

For every unordered pair, expose the smaller prime first. The discrepancy
between one and two marks is then a sum of centered marks with coefficients
using earlier primes alone. This form avoids any bound on the maximum
number of prime marks at one site.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P : ℕ} {w y : ℝ} {a : ℕ → ℝ}

/-- The row mean at a fixed site of a hypothetical record. -/
def center (P : ℕ) (a : ℕ → ℝ) : ℝ := 𝔼 p ∈ primes P, a p

theorem center_bound (hs : (primes P).Nonempty)
    (ha : ∀ p ∈ primes P, |a p| ≤ 1) : |center P a| ≤ 1 :=
  (abs_expect_le _ _).trans (expect_le hs ha)

theorem otherMark_nonneg (P p z : ℕ) : 0 ≤ otherMark P p z := by
  refine expect_nonneg fun q _ => ?_
  split
  · exact le_rfl
  exact mark_nonneg q z

/-- The row-specific error, with its intersection term. -/
def oldError (P z : ℕ) (w : ℝ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  𝔼 p ∈ primes P, mark p z * w * (1 + otherMark P p z) * (a p - y)^2

/-- The same error after replacing all the rows by the common mean. -/
def newError (P z : ℕ) (w : ℝ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  𝔼 p ∈ primes P, mark p z * w * (center P a - y)^2

/-- The coefficient multiplying the centered prime mark. -/
def coefficient (P p z : ℕ) (w : ℝ) (a : ℕ → ℝ) : ℝ :=
  𝔼 q ∈ primes P,
    (if q < p then 1 - 2 * mark q z else -1) * (w * (a p - a q)^2)

private theorem triangular (P z : ℕ) (w : ℝ) (a : ℕ → ℝ) :
    (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, mark p z * w * (a p - a q)^2) =
      (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, mark p z * mark q z * w * (a p - a q)^2) +
      𝔼 p ∈ primes P, (mark p z - 1) * coefficient P p z w a := by
  let D (p q : ℕ) := mark p z * w * (a p - a q)^2 -
    mark p z * mark q z * w * (a p - a q)^2 -
    (mark p z - 1) * ((if q < p then 1 - 2 * mark q z else -1) * (w * (a p - a q)^2))
  have h (p q : ℕ) : D p q = -D q p := by
    unfold D
    rcases lt_trichotomy p q with h|h|h
    · rw [ite_eq_right h.not_gt, ite_eq_left h]
      ring
    · subst q
      simp
    · rw [ite_eq_left h, ite_eq_right h.not_gt]
      ring
  have hz : (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, D p q) =
      -(𝔼 p ∈ primes P, 𝔼 q ∈ primes P, D p q) := by
    conv_lhs => rw [expect_comm]
    rw [← expect_neg_distrib]
    refine expect_congr rfl fun q _ => ?_
    rw [← expect_neg_distrib]
    exact expect_congr rfl fun p _ => h p q
  have hz' := eq_zero_of_neg_eq hz.symm
  unfold coefficient
  simp only [mul_expect]
  simp only [D, expect_sub_distrib] at hz'
  linarith only [hz']

theorem sq_triangle (x z y : ℝ) : (x - z)^2 ≤ 2 * (x - y)^2 + 2 * (z - y)^2 := by
  linarith only [sq_nonneg (x+z-2*y)]

private theorem joint_le (P z : ℕ) (hw : 0 ≤ w) (a : ℕ → ℝ) (y : ℝ) :
    (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, mark p z * mark q z * w * (a p - a q)^2) ≤
      4 * 𝔼 p ∈ primes P, mark p z * w * otherMark P p z * (a p - y)^2 := by
  let D (p q : ℕ) := mark p z * w * (if q = p then 0 else mark q z) * (a p - y)^2
  have he : (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, D p q) =
      𝔼 p ∈ primes P, mark p z * w * otherMark P p z * (a p - y)^2 := by
    simp only [D, otherMark, mul_expect, expect_mul]
  have h (p q : ℕ) : mark p z * mark q z * w * (a p - a q)^2 ≤
      2 * D p q + 2 * D q p := by
    by_cases hpq : q = p
    · subst q
      simp [D]
    unfold D
    rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq)]
    have hm := mul_le_mul_of_nonneg_left (sq_triangle (a p) (a q) y)
      (mul_nonneg (mul_nonneg (mark_nonneg p z) (mark_nonneg q z)) hw)
    linarith only [hm]
  refine (expect_le_expect fun p _ => expect_le_expect fun q _ => h p q).trans ?_
  simp only [expect_add_distrib, ← mul_expect]
  linarith only [expect_comm (primes P) (primes P) D, he]

private theorem mean_dist_le (hs : (primes P).Nonempty) (a : ℕ → ℝ) (x : ℝ) :
    (x - center P a)^2 ≤ 𝔼 q ∈ primes P, (x - a q)^2 := by
  have h := expect_mul_sq_le_sq_mul_sq (primes P) (fun _ => (1 : ℝ)) (fun q => x - a q)
  simpa only [one_mul, one_pow, expect_sub_distrib, expect_const hs, center] using h

/-- The only uncontrolled term is the sum of centered conditional tests. -/
theorem point_le (hs : (primes P).Nonempty) (z : ℕ) (hw : 0 ≤ w)
    (a : ℕ → ℝ) (y : ℝ) :
    newError P z w a y ≤ 8 * oldError P z w a y +
      2 * 𝔼 p ∈ primes P, (mark p z - 1) * coefficient P p z w a := by
  have h (p : ℕ) : mark p z * w * (center P a - y)^2 ≤
      2 * (𝔼 q ∈ primes P, mark p z * w * (a p - a q)^2) +
        2 * (mark p z * w * (a p - y)^2) := by
    rw [← mul_expect, mul_left_comm (2 : ℝ) (mark p z * w),
      mul_left_comm (2 : ℝ) (mark p z * w), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mark_nonneg _ _) hw)
    have hm := mean_dist_le hs a (a p)
    have hd := sq_triangle (center P a) y (a p)
    rw [sub_sq_comm (center P a), sub_sq_comm y] at hd
    linarith only [hm, hd]
  unfold newError
  refine (expect_le_expect fun p _ => h p).trans ?_
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, triangular]
  have hn : 0 ≤ 𝔼 p ∈ primes P, mark p z * w * (a p - y)^2 :=
    expect_nonneg fun p _ => mul_nonneg (mul_nonneg (mark_nonneg _ _) hw) (sq_nonneg _)
  unfold oldError
  simp only [mul_add, mul_one, add_mul, expect_add_distrib]
  linarith only [hn, joint_le P z hw a y]

end Chowla.Combine
end
end

-- Chowla.Combine.Exposure
/-! # Exposing the prime residues in increasing order

A step may read every earlier prime residue. A shift by a multiple of
the earlier primes which is one modulo the new prime resamples the new
residue and leaves every earlier step unchanged. An exponential moment
then pays for choosing a record after all the residues have been read.
-/

noncomputable section
open Finset
open scoped BigOperators
open Real (exp log)
noncomputable section
namespace Chowla.Combine
open Law

variable {S : Finset ℕ} {t : ℝ} {σ : Type*}

/-- A centered test of the next prime after the smaller residues are fixed. -/
structure Steps (S : Finset ℕ) (F : ℕ → ℕ → ℝ) : Prop where
  bounded : ∀ p ∈ S, ∀ n, |F p n| ≤ 3
  stable : ∀ p ∈ S, ∀ r, (∀ q ∈ S, q ≤ p → q ∣ r) → ∀ n, F p (n+r) = F p n
  center : ∀ p ∈ S, ∀ r, (∀ q ∈ S, q < p → q ∣ r) → r ≡ 1 [MOD p] →
    ∀ n, ∑ j ∈ range p, F p (n+j*r) = 0

theorem I_average_shift {α : Type*} (u : Cut) (b : ℕ) {g : Obs}
    (hg : Bdd g) (s : Finset α) (hs : s.Nonempty) (v : α → ℕ) :
    I u b (fun X n => 𝔼 i ∈ s, g X (n + v i)) = I u b g := by
  rw [I_expect u b s (fun i X n => g X (n + v i)) (fun i _ => hg.comp (· + v i))]
  simp only [I_shift u b hg, expect_const hs]

theorem bdd_exp {f : Obs} (hf : Bdd f) : Bdd fun X n => exp (f X n) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨exp a, fun X n => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (ha X n))⟩

variable {F : ℕ → ℕ → ℝ}

theorem Steps.exp_bdd (h : Steps S F) (A : Finset ℕ) (ha : A ⊆ S) (t : ℝ) :
    Bdd (fun _ n => exp (t * ∑ p ∈ A, F p n)) :=
  bdd_exp ((bdd_const t).mul (bdd_sum A (fun p _ n => F p n) fun p hp =>
    ⟨3, fun _ => h.bounded p (ha hp)⟩))

/-- A maximal prime can be integrated out directly in the ordinary law. -/
theorem Steps.exp_bound (h : Steps S F) (hp : ∀ p ∈ S, Nat.Prime p)
    (ht : |t| ≤ 1 / 3) (u : Cut) (b : ℕ) (A : Finset ℕ) (ha : A ⊆ S) :
    I u b (fun _ n => exp (t * ∑ p ∈ A, F p n)) ≤
      b * exp (A.card * (9 * t^2)) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert p A hlt ih =>
    have hp' := ha (mem_insert_self p A)
    have hA : A ⊆ S := subset_trans (subset_insert ..) ha
    have hn : p ∉ A := fun h => (hlt _ h).false
    let R := S.filter (· < p)
    have hc : Nat.Coprime p (Erase.modulus R) := by
      apply Nat.Coprime.prod_right
      intro q hq
      obtain ⟨hq, hqp⟩ := mem_filter.mp hq
      exact (Nat.coprime_primes (hp p hp') (hp q hq)).mpr hqp.ne'
    obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder hc 1 0
    have hd (q : ℕ) (hq : q ∈ S) (hqp : q < p) : q ∣ r :=
      dvd_trans (Erase.dvd_modulus (S := R) (mem_filter.mpr ⟨hq,hqp⟩))
        (Nat.modEq_zero_iff_dvd.mp hr')
    let f : Obs := fun _ n => exp (t * ∑ q ∈ insert p A, F q n)
    let g : Obs := fun _ n => exp (t * ∑ q ∈ A, F q n)
    have hf : Bdd f := h.exp_bdd _ ha t
    have hg : Bdd g := h.exp_bdd _ hA t
    have hh : (range p).Nonempty := nonempty_range_iff.mpr (hp p hp').ne_zero
    have hb := bdd_expect (range p) (fun j X n => f X (n+j*r)) fun j _ => hf.comp (· + j*r)
    change I u b f ≤ _
    rw [← I_average_shift u b hf (range p) hh (· * r)]
    calc
      _ ≤ I u b (fun X n => exp (9*t^2) * g X n) := by
        apply I_mono u b hb ((bdd_const _).mul hg)
        intro X n
        have he (j : ℕ) :
            f X (n+j*r) = exp (t * F p (n+j*r)) * g X n := by
          dsimp only [f, g]
          rw [sum_insert hn, mul_add, Real.exp_add]
          have hsum : (∑ q ∈ A, F q (n+j*r)) = ∑ q ∈ A, F q n := by
            refine sum_congr rfl fun q hq => h.stable q (hA hq) _ ?_ n
            exact fun z hz hle => dvd_mul_of_dvd_right (hd z hz (hle.trans_lt (hlt q hq))) j
          rw [hsum]
        simp only [he, ← expect_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [expect_eq_sum_div_card, card_range, div_le_iff₀
          (Nat.cast_pos.mpr (hp p hp').pos : 0 < (p : ℝ)), mul_comm]
        exact Erase.sum_exp_centered ht (h.center p hp' r hd hr n)
          (fun j _ => h.bounded p hp' _)
      _ = exp (9*t^2) * I u b g := I_const_mul _ _ _ hg
      _ ≤ exp (9*t^2) * (b * exp (A.card * (9*t^2))) :=
        mul_le_mul_of_nonneg_left (ih hA) (Real.exp_pos _).le
      _ = _ := by
        rw [card_insert_of_notMem hn, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
        ring

private theorem I_le_of_exp_le (u : Cut) (b : ℕ) {f : Obs} (hf : Bdd f) {a : ℝ}
    (h : I u b (fun X n => exp (f X n)) ≤ b * exp a) :
    I u b f ≤ b * a := by
  have hlin := I_mono u b ((hf.sub (bdd_const a)).add (bdd_const 1))
    ((bdd_exp hf).mul (bdd_const (exp (-a)))) (fun X n => by
      rw [← Real.exp_add, ← sub_eq_add_neg]
      exact Real.add_one_le_exp _)
  rw [I_add _ _ (hf.sub (bdd_const a)) (bdd_const 1), I_sub _ _ hf (bdd_const a),
    I_const, I_const, I_mul_const _ _ (bdd_exp hf)] at hlin
  have h' := hlin.trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
  linarith only [h']

/-- Cost for selecting among D records when there are M prime rows. -/
def price (M D : ℕ) (t : ℝ) : ℝ := 9*t + log D / M / t

theorem I_adapted [Fintype σ] (u : Cut) (b : ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, Nat.Prime p) (Z : ℕ → ℕ → σ) (G : σ → ℕ → ℕ → ℝ)
    (hG : ∀ d, Steps S (G d)) (ht : 0 < t) (ht' : t ≤ 1/3) :
    I u b (fun X n => 𝔼 p ∈ S, G (Z X n) p n) ≤
      b * price S.card (Fintype.card σ) t := by
  let F (d : σ) : Obs := fun _ n => exp (t * ∑ p ∈ S, G d p n)
  let g : Obs := fun X n => ∑ p ∈ S, G (Z X n) p n
  have hF : ∀ d ∈ univ, Bdd (F d) := fun d _ => (hG d).exp_bdd S (subset_refl _) t
  have hg : Bdd g := bdd_sum S (fun p X n => G (Z X n) p n)
    (fun p h => ⟨3, fun X n => (hG _).bounded p h n⟩)
  have ht'' : |t| ≤ 1/3 := by rwa [abs_of_pos ht]
  let : Nonempty σ := ⟨Z 0 0⟩
  have hσ : 0 < (Fintype.card σ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have he : I u b (fun X n => exp (t*g X n)) ≤
      b * exp (log (Fintype.card σ) + S.card * (9*t^2)) := by
    refine (I_mono u b (bdd_exp ((bdd_const t).mul hg)) (bdd_sum univ F hF)
      (fun X n => single_le_sum (f := fun d => F d X n)
        (fun d _ => (Real.exp_pos _).le) (mem_univ (Z X n)))).trans ?_
    rw [I_sum _ _ _ _ hF]
    refine (sum_le_card_nsmul univ (fun d => I u b (F d))
      (b * exp (S.card * (9*t^2))) (fun d _ => (hG d).exp_bound hp ht'' u b S (subset_refl _))).trans ?_
    rw [card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log hσ]
    exact le_of_eq (by ring)
  have hav := I_le_of_exp_le u b ((bdd_const t).mul hg) he
  rw [I_const_mul _ _ _ hg] at hav
  simp only [expect_eq_sum_div_card, div_eq_mul_inv, price]
  rw [I_mul_const _ _ hg]
  field_simp
  linarith only [hav]

end Chowla.Combine
end
end

-- Chowla.Combine.Moments
/-! # The cost of clipping the tests

At each position the scores use earlier prime marks. Their negative tails
are dominated by the square of one plus the full prime mark mean.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P p q d : ℕ} {B K : ℝ}

theorem I_mark (u : Cut) (b : ℕ) (hd : 0 < d) :
    I u b (fun _ n => mark d n) = b := by
  have he (n : ℕ) : mark d n = (d : ℝ) * (if d ∣ n then 1 else 0) := by simp [mark]
  simp only [he]
  rw [I_const_mul u b _ (Swap.bdd_dvd d), Swap.I_dvd u b hd, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), mul_one]

private theorem I_mark_pair (u : Cut) (b : ℕ) (hp : p ∈ primes P) (hq : q ∈ primes P) :
    I u b (fun _ n => mark p n * mark q n) ≤
      b * (1 + if p = q then 2 * (P : ℝ) else 0) := by
  obtain ⟨⟨_,hmax⟩,hp'⟩ := mem_primes.mp hp
  have hq' := (mem_primes.mp hq).2
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : mark p n * mark p n = (p : ℝ) * mark p n := by
      unfold mark
      split <;> simp
    have hb : Bdd (fun _ n => mark p n) := bdd_mark p 0
    simp only [he, ↓reduceIte]
    rw [I_const_mul u b _ hb, I_mark u b hp'.pos, mul_comm (p : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((show (p : ℝ) ≤ 2*P by exact_mod_cast hmax.le).trans
        (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg _)
  · have hc := (Nat.coprime_primes hp' hq').mpr h
    have he (n : ℕ) : mark p n * mark q n = mark (p*q) n := by
      have he' : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases h₁ : p ∣ n <;> by_cases h₂ : q ∣ n <;> simp [mark, he', h₁, h₂]
    simp only [he, I_mark u b (Nat.mul_pos hp'.pos hq'.pos), ite_eq_right h, add_zero, mul_one]
    exact le_rfl

/-- The full mean has only the diagonal contribution beyond the square
of its mean. -/
theorem I_markMean_sq (u : Cut) (b : ℕ) (hs : (primes P).Nonempty) :
    I u b (fun X n => (markMean P X n)^2) ≤
      b * (1 + 2 * (P : ℝ) / (primes P).card) := by
  let F (p q : ℕ) : Obs := fun _ n => mark p n * mark q n
  have hF (p q : ℕ) : Bdd (F p q) := (bdd_mark p 0).mul (bdd_mark q 0)
  simp only [markMean, sq]
  simp only [expect_mul]
  simp only [mul_expect]
  rw [I_expect u b (primes P) (fun p X n => 𝔼 q ∈ primes P, F p q X n)
    (fun p _ => bdd_expect _ _ (fun q _ => hF p q))]
  apply expect_le hs
  intro p hp
  rw [I_expect u b (primes P) (F p) (fun q _ => hF p q)]
  calc
    _ ≤ 𝔼 q ∈ primes P, b * (1 + if p = q then 2 * (P : ℝ) else 0) :=
      expect_le_expect fun q hq => I_mark_pair u b hp hq
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, expect_const hs, expect_eq_sum_div_card,
        sum_ite_eq, ite_eq_left hp]

def tail (P : ℕ) (B K : ℝ) (z : ℕ) : ℝ :=
  (64 * B^2 / K) * (1 + markMean P 0 z)^2

def tailCost (P : ℕ) (B K : ℝ) : ℝ :=
  (64 * B^2 / K) * (4 + 4 * P / (primes P).card)

theorem bdd_tail (P : ℕ) (B K : ℝ) : Bdd (fun _ n => tail P B K n) :=
  (bdd_const _).mul ((bdd_const 1).add (reads_markMean P).bdd).sq

theorem I_tail (u : Cut) (b : ℕ) (B : ℝ) (hK : 0 < K) (hs : (primes P).Nonempty) :
    I u b (fun _ n => tail P B K n) ≤ b * tailCost P B K := by
  have hM := (reads_markMean P).bdd
  have h := I_mono u b ((bdd_const 1).add hM).sq
    ((bdd_const 2).add ((bdd_const 2).mul hM.sq)) (fun X n => by
      linarith only [sq_nonneg (1 - markMean P X n)])
  rw [I_add _ _ (bdd_const 2) ((bdd_const 2).mul hM.sq), I_const, I_const_mul _ _ _ hM.sq] at h
  change I u b (fun X n => (64 * B^2 / K) * (1 + markMean P X n)^2) ≤ _
  unfold tailCost
  rw [I_const_mul u b _ ((bdd_const 1).add hM).sq, mul_left_comm (b : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h' := I_markMean_sq u b hs
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h, h']

end Chowla.Combine
end
end

-- Chowla.Combine.Score
/-! # Centered prime marks tested against earlier prime residues -/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P H p : ℕ} {K t : ℝ} {σ : Type*}

theorem mark_of_modEq {x y p : ℕ} (h : x ≡ y [MOD p]) : mark p x = mark p y := by
  have he : p ∣ x ↔ p ∣ y := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨h.symm.trans, h.trans⟩
  simp only [mark, he]

theorem mark_add_dvd {p r : ℕ} (h : p ∣ r) (x : ℕ) : mark p (x+r) = mark p x := by
  apply mark_of_modEq
  simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_left x

private theorem mark_block_sum_le (hp : p ∈ primes P) (n H : ℕ) :
    ∑ v ∈ range (P*H), mark p (n+v) ≤ 2 * ((P*H : ℕ) : ℝ) := by
  obtain ⟨⟨hlo,hhi⟩, hp'⟩ := mem_primes.mp hp
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.mul_succ, sum_range_add, Nat.cast_add]
    have h : (∑ i ∈ range P, mark p (n+(P*H+i))) ≤ (p : ℝ) := by
      simp only [← Nat.add_assoc]
      rw [← sum_mark_comm hp'.pos (n+P*H)]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hlo) fun i _ _ => mark_nonneg _ _
    linarith only [ih, h, show (p : ℝ) ≤ 2 * P by exact_mod_cast hhi.le]

theorem mark_block_le (hP : 0 < P) (hH : 0 < H) (hp : p ∈ primes P) (n : ℕ) :
    (𝔼 v : Fin (P*H), mark p (n+v.val)) ≤ 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hP hH) : (0:ℝ) < (P*H:ℕ))]
  rw [Fin.sum_univ_eq_sum_range (fun v => mark p (n+v)) (P*H)]
  exact mark_block_sum_le hp n H

/-- One record specifies a test at each point in a row. The test for p may
read the prime marks for q strictly below p. -/
abbrev Test (P H : ℕ) := ℕ → Fin (P*H) → ℕ → ℝ

structure Earlier (P H : ℕ) (K : ℝ) (T : Test P H) : Prop where
  abs_le : ∀ p ∈ primes P, ∀ v z, |T p v z| ≤ K
  shift : ∀ p ∈ primes P, ∀ r, (∀ q ∈ primes P, q < p → q ∣ r) →
    ∀ v z, T p v (z+r) = T p v z

def score (P H : ℕ) (T : Test P H) (p n : ℕ) : ℝ :=
  𝔼 v : Fin (P*H), (mark p (n+v.val) - 1) * T p v (n+v.val)

variable {T : Test P H}

theorem Earlier.score_bound (h : Earlier P H K T) (hP : 0 < P) (hH : 0 < H)
    (hK : 0 < K) (hp : p ∈ primes P) (n : ℕ) : |score P H T p n| ≤ 3*K := by
  let : NeZero (P*H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  refine (abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 v : Fin (P*H), (mark p (n+v.val) + 1) * K := by
      refine expect_le_expect fun v _ => ?_
      rw [abs_mul]
      apply mul_le_mul _ (h.abs_le p hp v _) (abs_nonneg _) (add_nonneg (mark_nonneg _ _) zero_le_one)
      simpa only [abs_one, abs_of_nonneg (mark_nonneg _ _)] using abs_sub (mark p (n+v.val)) 1
    _ ≤ _ := by
      rw [← expect_mul, expect_add_distrib, expect_const univ_nonempty]
      exact mul_le_mul_of_nonneg_right (by linarith only [mark_block_le hP hH hp n]) hK.le

theorem Earlier.steps (h : Earlier P H K T) (hP : 0 < P) (hH : 0 < H) (hK : 0 < K) :
    Steps (primes P) (fun p n => score P H T p n / K) := by
  constructor
  · intro p hp n
    rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
    exact h.score_bound hP hH hK hp n
  · intro p hp r hr n
    unfold score
    congr 1
    refine expect_congr rfl fun v _ => ?_
    rw [Nat.add_right_comm n r, mark_add_dvd (hr p hp le_rfl),
      h.shift p hp r (fun q hq hlt => hr q hq hlt.le)]
  · intro p hp r hr hr' n
    have e (j : ℕ) : score P H T p (n+j*r) =
        𝔼 v : Fin (P*H), (mark p (n+v.val+j) - 1) * T p v (n+v.val) := by
      refine expect_congr rfl fun v _ => ?_
      rw [Nat.add_right_comm n (j*r), h.shift p hp (j*r)
        (fun q hq hlt => dvd_mul_of_dvd_right (hr q hq hlt) j)]
      have hj : j*r ≡ j [MOD p] := by simpa only [mul_one] using hr'.mul_left j
      rw [mark_of_modEq (hj.add_left (n+v.val))]
    simp only [e, ← sum_div, Fintype.expect_eq_sum_div_card]
    rw [sum_comm]
    simp only [← sum_mul, sum_sub_distrib, sum_mark_comm (mem_primes.mp hp).2.pos,
      sum_const, card_range, nsmul_eq_mul, mul_one, sub_self, zero_mul, mul_zero, zero_div]

theorem bdd_scores {T : σ → Test P H} (h : ∀ d, Earlier P H K (T d))
    (hP : 0 < P) (hH : 0 < H) (hK : 0 < K) (Z : ℕ → ℕ → σ) :
    Bdd (fun X n => 𝔼 p ∈ primes P, score P H (T (Z X n)) p n) :=
  bdd_expect _ (fun p X n => score P H (T (Z X n)) p n)
    (fun _ hp => ⟨3*K, fun X n => (h (Z X n)).score_bound hP hH hK hp n⟩)

theorem I_scores [Fintype σ] (u : Cut) (b : ℕ) {T : σ → Test P H}
    (h : ∀ d, Earlier P H K (T d)) (hP : 0 < P) (hH : 0 < H)
    (hs : (primes P).Nonempty) (hK : 0 < K) (Z : ℕ → ℕ → σ)
    (ht : 0 < t) (ht' : t ≤ 1/3) :
    I u b (fun X n => 𝔼 p ∈ primes P, score P H (T (Z X n)) p n) ≤
      b * (K * Combine.price (primes P).card (Fintype.card σ) t) := by
  have he := I_adapted u b hs (fun p hp => (mem_primes.mp hp).2) Z
    (fun d p n => score P H (T d) p n / K) (fun d => (h d).steps hP hH hK) ht ht'
  simp only [div_eq_mul_inv, ← expect_mul] at he
  rw [I_mul_const _ _ (bdd_scores h hP hH hK Z), ← div_eq_mul_inv, div_le_iff₀ hK] at he
  exact he.trans_eq (by ring)

end Chowla.Combine
end
end

-- Chowla.Combine.Clip
/-! # Clipping only the unfavorable side

An unexpectedly large negative coefficient is harmful only when its
prime is absent. Replacing it by the clipping threshold therefore costs
at most the lost coefficient, without an additional prime mark.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P H p : ℕ} {w B K : ℝ} {a : ℕ → ℝ}

theorem coefficient_bound (hs : (primes P).Nonempty) (hw : 0 ≤ w) (hw' : w ≤ B)
    (ha : ∀ p ∈ primes P, |a p| ≤ 1) (hp : p ∈ primes P) (z : ℕ) :
    -(8 * B * (1 + markMean P 0 z)) ≤ coefficient P p z w a ∧
      coefficient P p z w a ≤ 4*B := by
  have hB := hw.trans hw'
  have h (q : ℕ) (hq : q ∈ primes P) :
      0 ≤ w * (a p - a q)^2 ∧ w * (a p - a q)^2 ≤ 4 * B := by
    have hb : |a p - a q| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [ha p hp, ha q hq])
    have hb' : (a p - a q)^2 ≤ 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
    rw [mul_comm (4:ℝ)]
    exact ⟨mul_nonneg hw (sq_nonneg _), mul_le_mul hw' hb' (sq_nonneg _) hB⟩
  constructor
  · calc
      _ = 𝔼 q ∈ primes P, -(8*B*(1 + mark q z)) := by
        rw [expect_neg_distrib, ← mul_expect, expect_add_distrib, expect_const hs]
        rfl
      _ ≤ _ := by
        refine expect_le_expect fun q hq => ?_
        have hq' := mark_nonneg q z
        have hlo : -(1 + 2 * mark q z) ≤
            (if q < p then 1 - 2 * mark q z else -1) := by split <;> linarith
        obtain ⟨h₀,h₁⟩ := h q hq
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hlo h₀)
        rw [neg_mul, neg_le_neg_iff]
        refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
        linarith only [hB]
  · refine expect_le hs fun q hq => ?_
    obtain ⟨h₀,h₁⟩ := h q hq
    refine (mul_le_of_le_one_left h₀ ?_).trans h₁
    have := mark_nonneg q z
    split <;> linarith

/-- If x is clipped upwards to −K, the one-sided loss after multiplying
by m−1 is at most A²/K whenever m is nonnegative and x is at least −A. -/
private theorem clip_cost {x A m : ℝ} (hx : -A ≤ x) (hm : 0 ≤ m) (hK : 0 < K) :
    (m-1) * x ≤ (m-1) * max (-K) x + A^2/K := by
  rcases le_total (-K) x with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_left h]
  have ha : K ≤ A := by linarith
  have he : A ≤ A^2 / K := (le_div_iff₀ hK).mpr (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left ha (hK.le.trans ha))
  linarith only [mul_le_mul_of_nonneg_left h hm, hx, he, hK]

/-- The bounded test used in the exposure estimate. -/
def clipped (P H : ℕ) (K : ℝ) (W : Fin (P*H) → ℝ) (A : ℕ → Fin (P*H) → ℝ) : Test P H :=
  fun p v z => max (-K) (coefficient P p z (W v) (fun q => A q v))

variable {W : Fin (P*H) → ℝ} {A : ℕ → Fin (P*H) → ℝ}

theorem clipped_earlier (hs : (primes P).Nonempty) (hW : ∀ v, 0 ≤ W v ∧ W v ≤ B)
    (hA : ∀ p ∈ primes P, ∀ v, |A p v| ≤ 1) (hK : 0 < K) (hBK : 4*B ≤ K) :
    Earlier P H K (clipped P H K W A) := by
  constructor
  · intro p hp v z
    have hh := coefficient_bound (a := fun q => A q v) hs (hW v).1 (hW v).2
      (fun q hq => hA q hq v) hp z
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (hh.2.trans hBK)⟩
  · intro p hp r hr v z
    unfold clipped coefficient
    congr 1
    refine expect_congr rfl fun q hq => ?_
    by_cases h : q < p
    · rw [mark_add_dvd (hr q hq h)]
    rw [ite_eq_right h, ite_eq_right h]

theorem point_clipped (hs : (primes P).Nonempty) (hW : ∀ v, 0 ≤ W v ∧ W v ≤ B)
    (hA : ∀ p ∈ primes P, ∀ v, |A p v| ≤ 1) (hK : 0 < K)
    (v : Fin (P*H)) (z : ℕ) (y : ℝ) :
    newError P z (W v) (fun p => A p v) y ≤
      8 * oldError P z (W v) (fun p => A p v) y +
      2 * ((𝔼 p ∈ primes P, (mark p z - 1) * clipped P H K W A p v z) + tail P B K z) := by
  refine (point_le hs z (hW v).1 _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [← expect_const hs (tail P B K z), ← expect_add_distrib]
  refine expect_le_expect fun p hp => ?_
  have hh := coefficient_bound (a := fun q => A q v) hs (hW v).1 (hW v).2
    (fun q hq => hA q hq v) hp z
  refine (clip_cost hh.1 (mark_nonneg p z) hK).trans_eq ?_
  unfold clipped tail
  ring

end Chowla.Combine
end
end

-- Chowla.Sample.Error
/-! # Approximation error in the ordinary cutoff law

The loss from missing a required site is charged to the discarded term
itself. For all other terms we compare the fixed predictor on the shorter
initial segment to the signed dilation of a high-accuracy predictor.
-/

noncomputable section
open Finset Chowla.Law Chowla.Divisors
noncomputable section
namespace Chowla.Sample

def miss (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) (d : ℕ) (z : ℤ) : ℝ :=
  if (U ≤ w A z ∧ w A z ≤ V) ∧ (∀ s ∈ J, U ≤ wPlus A D (z + offset d s))
    then 0 else 1

def discarded (u : Cut) (b : ℕ) (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) : ℝ :=
  ∑ d ∈ A, I u b (fun _ n => miss A D J U V d ((d:ℤ)*n))

private def charge (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) (f g : Obs)
    (d : ℕ) : Obs :=
  fun X n => if d ∣ n then
    (f X n - value g X n d)^2 + miss A D J U V d n else 0

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H B b : ℕ}
  {U V δ ε : ℝ} {f g : Obs} {u : Cut}

theorem bdd_W (A : Finset ℕ) (U V : ℝ) : Bdd fun _ n => W A U V n := by
  refine ⟨A.card / mass A, fun X n => ?_⟩
  rw [abs_of_nonneg (W_nonneg ..)]
  exact (W_le ..).trans (div_le_div_of_nonneg_right (w_le_card ..) (mass_nonneg _))

private theorem bdd_miss (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) (d : ℕ) :
    Bdd fun _ n => miss A D J U V d n := by
  refine ⟨1, fun _ _ => ?_⟩
  dsimp only [miss]
  split <;> simp

private theorem bdd_charge (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ)
    (hf : UnitBound f) (hg : UnitBound g) (d : ℕ) :
    Bdd (charge A D J U V f g d) := by
  have hv : UnitBound (fun X n => value g X n d) := fun X n => abs_value hg X n d
  obtain ⟨C, hc⟩ := (hf.bdd.sub hv.bdd).sq.add (bdd_miss A D J U V d)
  refine ⟨max C 0, fun X n => ?_⟩
  unfold charge
  split
  · exact (hc X n).trans (le_max_left ..)
  · rw [abs_zero]; exact le_max_right ..

private theorem charge_nonneg (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ)
    (f g : Obs) (d X n : ℕ) : 0 ≤ charge A D J U V f g d X n := by
  unfold charge miss
  split
  · exact add_nonneg (sq_nonneg _) (by split <;> simp)
  · exact le_rfl

private theorem mean_error (T : Finset ℕ) (x : ℝ) (v : ℕ → ℝ)
    (w : ℝ) (hc : (T.card:ℝ) = w) (hw : 0 < w) :
    w * (x - (∑ d ∈ T, v d) / w)^2 ≤ ∑ d ∈ T, (x - v d)^2 := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun d => x - v d)
  simp only [one_mul, one_pow, sum_sub_distrib, sum_const, nsmul_eq_mul, hc, mul_one] at e
  rw [show x - (∑ d ∈ T, v d) / w = (w*x - ∑ d ∈ T, v d) / w by field_simp,
    div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left e hw.le]

private theorem error_point (h : Setup A D J Q H) (hf : UnitBound f)
    (hU : 0 < U) (V : ℝ) (g : Obs) (X n : ℕ) :
    W A U V n * (f X n - clean A D J U g X n)^2 ≤
      (mass A)⁻¹ * ∑ d ∈ A, charge A D J U V f g d X n := by
  unfold W
  split
  next hn =>
    let T := divisors A n
    let v := fun d => if ∀ s ∈ J, U ≤ wPlus A D ((n:ℤ) + offset d s)
      then value g X n d else 0
    have he : clean A D J U g X n = (∑ d ∈ T, v d) / w A n := by
      simp only [clean, kept, sum_filter, v, T]
    rw [he, div_eq_mul_inv, mul_comm (w A n), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h.hm.le)
    apply (mean_error T (f X n) v _ (divisors_card A n) (hU.trans_le hn.1)).trans
    dsimp only [T, divisors, charge]
    rw [← sum_filter]
    apply sum_le_sum
    intro d _
    simp only [v, miss, hn, true_and]
    split
    · simp
    next =>
      have hsq : (f X n)^2 ≤ 1 := by
        rw [← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hf X n) 2
      rw [sub_zero]
      exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))
  next =>
    rw [zero_mul]
    exact mul_nonneg (inv_nonneg.mpr h.hm.le)
      (sum_nonneg fun d _ => charge_nonneg ..)

private theorem I_charge (h : Setup A D J Q H) (hf : Fit u B f δ)
    (hg : Fit u b g ε) (hB : 2*Q*b ≤ B)
    (U V : ℝ) (d : ℕ) (hd : d ∈ A) :
    I u (Q*b) (charge A D J U V f g d) ≤
      2*(δ+ε) + I u b (fun _ n => miss A D J U V d ((d:ℤ)*n)) := by
  have hp := h.divpos hd
  have hdb := (Nat.mul_le_mul_right b (h.hA d hd).2.le).trans hB
  let M : Obs := fun _ n => miss A D J U V d ((d:ℤ)*n)
  let F : Obs := fun X n => L d * f X (d*n)
  have hF : Fit u b F δ := (hf.restrict hdb).dilate hp
  have hm : Bdd M := by
    simpa only [Int.natCast_mul] using
      (bdd_miss A D J U V d).comp (fun n => d*n)
  refine (I_prefix u (Nat.mul_le_mul_right b (h.hA d hd).1)
    (bdd_charge A D J U V hf.bound hg.bound d) (charge_nonneg A D J U V f g d)).trans ?_
  change I u (d*b) (fun X n => if d ∣ n then
    (f X n - value g X n d)^2 + miss A D J U V d n else 0) ≤ _
  rw [I_dilate u b (fun X n => (f X n - value g X n d)^2 + miss A D J U V d n) hp]
  have e (X n : ℕ) : (f X (d*n) - value g X (d*n) d)^2 = (F X n - g X n)^2 := by
    rw [value, Nat.mul_div_cancel_left _ hp]
    have eq : L d * (f X (d*n) - L d * g X n) = F X n - g X n := by
      rw [mul_sub, ← mul_assoc, ← sq, L_sq hp, one_mul]
    rw [← eq, mul_pow, L_sq hp, one_mul]
  simp only [e, Int.natCast_mul]
  rw [I_add u b (hF.bound.bdd.sub hg.bound.bdd).sq hm]
  exact add_le_add_left (hF.sqerr_le hg) _

theorem card_le_mass (h : Setup A D J Q H) :
    (A.card:ℝ) ≤ 2*Q*mass A := by
  rw [mass, mul_sum]
  calc
    _ = ∑ _d ∈ A, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hp : 0 < (d:ℝ) := by exact_mod_cast h.divpos hd
      rw [← div_eq_mul_inv, one_le_div hp]
      exact_mod_cast (h.hA _ hd).2.le

theorem clean_error (h : Setup A D J Q H) (hf : Fit u B f δ)
    (hg : Fit u b g ε) (hB : 2*Q*b ≤ B) (hU : 0 < U) (V : ℝ) :
    I u (Q*b) (fun X n => W A U V n * (f X n - clean A D J U g X n)^2) ≤
      4*Q*(δ+ε) + discarded u b A D J U V / mass A := by
  have hc (d : ℕ) (_ : d ∈ A) := bdd_charge A D J U V hf.bound hg.bound d
  have he := (bdd_W A U V).mul
    (hf.bound.bdd.sub (unit_clean A D J U hg.bound).bdd).sq
  apply (I_mono u (Q*b) he ((bdd_const _).mul (bdd_sum A _ hc))
    (error_point h hf.bound hU V g)).trans
  rw [I_const_mul _ _ _ (bdd_sum A _ hc), I_sum _ _ _ _ hc]
  calc
    _ ≤ (mass A)⁻¹ * ∑ d ∈ A, (2*(δ+ε) +
        I u b (fun _ n => miss A D J U V d ((d:ℤ)*n))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (I_charge h hf hg hB U V))
        (inv_nonneg.mpr h.hm.le)
    _ = (mass A)⁻¹ * (A.card * (2*(δ+ε)) + discarded u b A D J U V) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, discarded]
    _ ≤ (mass A)⁻¹ * ((2*Q*mass A) * (2*(δ+ε)) + discarded u b A D J U V) := by
      have hr : 0 ≤ 2*(δ+ε) := mul_nonneg (by norm_num) (add_nonneg hf.nonneg hg.nonneg)
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right (card_le_mass h) hr) _) (inv_nonneg.mpr h.hm.le)
    _ = _ := by
      have hm := h.hm
      field_simp
      ring

end Chowla.Sample
end
end
