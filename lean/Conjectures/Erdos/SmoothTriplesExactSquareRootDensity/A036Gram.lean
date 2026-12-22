import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A021Entropy

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Gram.Period
/-! # Arithmetic of a complete period

Separate an arbitrary second period from a prime band, so that all
other residues can be held fixed while applying a maximal inequality.
-/

noncomputable section
noncomputable section
open Finset Function

namespace ArrayChowla.Gram
open Erase

variable {p q : ℕ} {f g : ℕ → ℝ}

lemma pm_nonneg (hf : ∀ i, 0 ≤ f i) : 0 ≤ periodMean q f :=
  div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

lemma pm_mono (h : ∀ i, f i ≤ g i) : periodMean q f ≤ periodMean q g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma pm_add (q : ℕ) (f g : ℕ → ℝ) :
    periodMean q (fun i => f i + g i) = periodMean q f + periodMean q g := by
  simp only [periodMean,sum_add_distrib,add_div]

lemma pm_mul (q : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    periodMean q (fun i => x * f i) = x * periodMean q f := by
  simp only [periodMean,← mul_sum,mul_div_assoc]

lemma pm_mul' (q : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    periodMean q (fun i => f i * x) = periodMean q f * x := by
  simp only [periodMean,← sum_mul,div_mul_eq_mul_div]

lemma pm_const (hq : 0 < q) (x : ℝ) : periodMean q (fun _ => x) = x := by
  rw [periodMean,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀]
  positivity

lemma pm_sum {ι : Type*} (q : ℕ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    periodMean q (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, periodMean q (F i) := by
  unfold periodMean
  rw [sum_comm,sum_div]

lemma pm_shift (hf : Periodic f q) (v : ℕ) :
    periodMean q (fun z => f (z+v)) = periodMean q f := by
  induction v with
  | zero => rfl
  | succ v ih =>
    have hper : Periodic (fun z => f (z+v)) q := by
      intro n
      dsimp only
      rw [Nat.add_right_comm, hf]
    have he := period_sum_shift hper
    change ∑ z ∈ range q, f (z+1+v) = ∑ z ∈ range q, f (z+v) at he
    simp only [Nat.add_assoc, Nat.add_comm 1 v] at he
    rw [← ih,periodMean,periodMean,he]

lemma pm_multiple (hq : 0 < q) (hpq : p ∣ q) (hf : Periodic f p) :
    periodMean q f = periodMean p f := by
  obtain ⟨k,rfl⟩ := hpq
  have hk : 0 < k := Nat.pos_of_mul_pos_left hq
  have hh (l : ℕ) : ∑ z ∈ range (p*l), f z = l * ∑ z ∈ range p, f z := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, Nat.add_comm, sum_range_add]
      have h (i : ℕ) : f (p+i) = f i := by rw [Nat.add_comm,hf]
      simp_rw [h]
      rw [ih,Nat.cast_succ]
      ring
  rw [periodMean,periodMean,hh,Nat.cast_mul,mul_comm (p:ℝ),mul_div_mul_left]
  positivity

lemma range_bound (hq : 0 < q) (hf : Periodic f q) (hn : ∀ i, 0 ≤ f i) (H : ℕ) :
    ∑ z ∈ range H, f z ≤ ((H:ℝ) + q) * periodMean q f := by
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    have he : (q:ℝ) * periodMean q f = ∑ z ∈ range q, f z := by
      rw [periodMean,mul_div_cancel₀ _ (by positivity)]
    by_cases hh : H ≤ q
    · apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun i _ _ => hn i))
      rw [← he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (pm_nonneg hn)
    · have ht := ih (H-q) (by omega)
      have hadd : H = q+(H-q) := by omega
      conv_lhs => rw [hadd, sum_range_add]
      have h (i : ℕ) : f (q+i) = f i := by rw [Nat.add_comm,hf]
      simp_rw [h]
      rw [Nat.cast_sub (by omega : q ≤ H)] at ht
      linarith only [ht,he]

/-- The product law, including events depending jointly on the two residues. -/
lemma pm_split (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (F : ℕ → ℕ → ℝ)
    (hp' : ∀ y, Periodic (fun x => F x y) p) (hq' : ∀ x, Periodic (F x) q) :
    periodMean (p*q) (fun z => F z z) =
      periodMean q (fun y => periodMean p (fun x => F x y)) := by
  let r : Fin (p*q) → Fin q × Fin p := fun z =>
    (⟨z.val % q, Nat.mod_lt _ hq⟩, ⟨z.val % p, Nat.mod_lt _ hp⟩)
  have hr : Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Nat.mul_comm]⟩
    intro a b h
    have he : a.val ≡ b.val [MOD p*q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg (fun x : Fin q × Fin p => x.2.val) h,
          congrArg (fun x : Fin q × Fin p => x.1.val) h⟩
    exact Fin.ext (he.eq_of_lt_of_lt a.isLt b.isLt)
  have he : ∑ z ∈ range (p*q), F z z = ∑ y ∈ range q, ∑ x ∈ range p, F x y := by
    rw [← Fin.sum_univ_eq_sum_range (fun z => F z z)]
    calc
      _ = ∑ w : Fin q × Fin p, F w.2.val w.1.val := by
        refine Fintype.sum_bijective _ hr _ _ (fun z => ?_)
        change F z.val z.val = F (z.val % p) (z.val % q)
        exact ((hp' z.val).map_mod_nat z.val).symm.trans
          ((hq' (z.val % p)).map_mod_nat z.val).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        rw [← Fin.sum_univ_eq_sum_range (fun y => ∑ x ∈ range p, F x y)]
        exact sum_congr rfl fun y _ => Fin.sum_univ_eq_sum_range (fun x => F x y.val) p
  rw [periodMean,he,Nat.cast_mul]
  simp only [periodMean, ← sum_div]
  field_simp

lemma pm_independent (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hf : Periodic f p) (hg : Periodic g q) :
    periodMean (p*q) (fun z => f z * g z) = periodMean p f * periodMean q g := by
  rw [pm_split hp hq hc (fun x y => f x * g y)
    (fun y x => congrArg (fun t => t*g y) (hf x))
    (fun x y => congrArg (fun t => f x*t) (hg y))]
  simp only [pm_mul', pm_mul]

lemma coprime_moduli {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hd : Disjoint P Q) :
    (modulus P).Coprime (modulus Q) := by
  refine Nat.Coprime.prod_left fun p h => Nat.Coprime.prod_right fun q h' => ?_
  exact (Nat.coprime_primes (hp p h) (hq q h')).mpr
    (fun he => disjoint_left.mp hd h (he.symm ▸ h'))

end ArrayChowla.Gram
end
end

-- Chowla.Erase.Limit
/-! # Limits for prime deletion

The period estimate becomes small when the log of the number of arrays
is little-o of the number of primes. No growth assumption on the product
of the primes relative to the band index is needed in the iterated limit.
-/

noncomputable section
noncomputable section
open Finset Filter
open scoped Topology
namespace ArrayChowla.Erase

variable {ι : Type*} {l : Filter ι}
variable {P : ι → ℕ} {S : ι → Finset ℕ}
variable {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

/-- A fixed parameter can be used at every sufficiently late band. -/
lemma price_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/3 ∧
      ∀ᶠ i in l, price (S i).card (Fintype.card (D i)) t < ε := by
  have h4 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).comp hm
  have hR : Tendsto
      (fun i => Real.log (4 * Fintype.card (D i)) / (S i).card) l (𝓝 0) := by
    refine (show Tendsto (fun i => Real.log 4 / (S i).card +
      Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0) from
        by simpa using h4.add hd).congr' ?_
    filter_upwards with i
    have hD : 0 < (Fintype.card (D i) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Real.log_mul (by norm_num) hD.ne', add_div]
  let t := min (ε / 40) (1/3)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  refine ⟨t, ht, min_le_right _ _, ?_⟩
  have hT : Tendsto (fun i => price (S i).card (Fintype.card (D i)) t) l
      (𝓝 (18 * t)) := by
    simpa only [price, mul_zero, zero_div, add_zero] using
      (tendsto_const_nhds (x := 18 * t)).add ((hR.const_mul 2).div_const t)
  exact hT.eventually (gt_mem_nhds (by linarith [show t ≤ ε/40 from min_le_left _ _]))

/-- Main complete-period limit for a growing dictionary, uniform in its entries. -/
theorem cost_tendsto (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {A : ∀ i, D i → ℕ → ℕ → ℂ} (hA : ∀ᶠ i in l, Bounded (P i) (S i) (A i)) :
    Tendsto (fun i => cost (P i) (S i) (A i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨t,ht,ht',hu⟩ := price_small hm hd he
  filter_upwards [hP, hp, hb, hA, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hAi hui hmi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cost_nonneg _)]
  exact (period_bound hPi hpi (card_pos.mp hmi) hbi hAi ht ht').trans_lt hui

/-- First let the ordinary cutoff tend to infinity, then let the band grow.
The dictionary itself can be chosen after both parameters have been fixed. -/
theorem ordinary_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ X : ℕ in atTop,
      ∀ A : D i → ℕ → ℕ → ℂ, Bounded (P i) (S i) A →
        mean X (worst (P i) (S i) A) < ε := by
  obtain ⟨t,ht,ht',hu⟩ := price_small hm hd hε
  filter_upwards [hP, hp, hb, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hui hmi
  let c := price (S i).card (Fintype.card (D i)) t
  have hT : Tendsto (fun X : ℕ => (1 + (modulus (S i) : ℝ) / X) * c) atTop (𝓝 c) := by
    simpa only [add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (modulus (S i) : ℝ))).mul_const c
  filter_upwards [eventually_gt_atTop 0, hT.eventually (gt_mem_nhds hui)] with X hX hU
  exact fun _ hA => (ordinary_bound hPi hpi (card_pos.mp hmi) hbi hA ht ht' hX).trans_lt hU

end ArrayChowla.Erase
end
end

-- Chowla.Erase.Approximation
/-! # Approximate dictionaries

The test need only lie within a specified sup norm distance of an entry.
Only the primes of the given band and the positions of the word are used.
-/

noncomputable section
noncomputable section
open Finset Filter
namespace ArrayChowla.Erase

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

end ArrayChowla.Erase
end
end
