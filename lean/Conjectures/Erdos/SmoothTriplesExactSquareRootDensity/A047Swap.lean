import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A014Join
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A015LocalSieve
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A020Law
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A022LinearForms

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Swap.Deviation
/-! # Mean absolute errors of the two prime counts

The first count uses the initial segment of length bX. The second count uses
the longer initial segment of length 2bX and its own center. The reciprocal
mass of the first coordinates suffices for both error bounds.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
namespace ArrayChowla.Swap

variable (u : Cut) (b : ℕ)

/-- Mean absolute error of a count of distinct prime divisors. -/
theorem I_prime_deviation_le (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => |(∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ p ∈ a, (p : ℝ)⁻¹) := by
  rcases a.eq_empty_or_nonempty with h | h
  · subst a
    simp
  let μ := ∑ p ∈ a, (p : ℝ)⁻¹
  have hμ : 0 < μ := sum_pos (fun p hp => inv_pos.mpr (Nat.cast_pos.mpr (ha p hp).pos)) h
  let f : Obs := fun _ n => (∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) - μ
  have hf : Bdd f := (bdd_dvd_count a).sub (bdd_const μ)
  have hs := Real.sq_sqrt hμ.le
  have hpoint (X n : ℕ) : 2 * √μ * |f X n| ≤ (f X n)^2 + μ := by
    have hsq := sq_nonneg (√μ - |f X n|)
    rw [sub_sq, hs, sq_abs] at hsq
    linarith only [hsq]
  have hi := I_mono u b ((bdd_const (2 * √μ)).mul hf.abs) (hf.sq.add (bdd_const μ)) hpoint
  rw [I_const_mul u b _ hf.abs, I_add u b hf.sq (bdd_const μ), I_const] at hi
  have hv : I u b (fun X n => (f X n)^2) ≤ b * μ := I_prime_variance_le u b a ha
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr hμ))
  calc
    _ ≤ b * μ + b * μ := hi.trans (add_le_add_left hv _)
    _ = 2 * √μ * ((b : ℝ) * √μ) := by
      calc
        _ = 2 * (b : ℝ) * μ := by ring
        _ = 2 * (b : ℝ) * (√μ)^2 := by rw [hs]
        _ = _ := by ring

/-- Injective labels can be summed over their original index set. -/
theorem I_prime_deviation_indexed {α : Type*} (s : Finset α) (r : α → ℕ)
    (hr : Set.InjOn r (s : Set α)) (hp : ∀ i ∈ s, (r i).Prime) :
    I u b (fun _ n => |(∑ i ∈ s, if r i ∣ n then (1 : ℝ) else 0) -
      (∑ i ∈ s, (r i : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ i ∈ s, (r i : ℝ)⁻¹) := by
  have hp' : ∀ p ∈ s.image r, p.Prime := by
    intro p h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hp i hi
  simpa only [sum_image hr] using I_prime_deviation_le u b (s.image r) hp'

theorem pair_images_injective (s : Finset (ℕ × ℕ))
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) :
    Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
  constructor
  · intro a ha c hc he
    by_contra hne
    exact disjoint_left.mp (hd a ha c hc hne) (show a.1 ∈ ({a.1, a.2} : Finset ℕ) by simp)
      (by simp [he])
  · intro a ha c hc he
    by_contra hne
    exact disjoint_left.mp (hd a ha c hc hne) (show a.2 ∈ ({a.1, a.2} : Finset ℕ) by simp)
      (by simp [he])

/-- The reciprocal mass of the second coordinates is bounded by that of the first. -/
theorem pair_mass_le (s : Finset (ℕ × ℕ)) (hp : ∀ a ∈ s, 0 < a.1 ∧ a.1 ≤ a.2) :
    (∑ a ∈ s, (a.2 : ℝ)⁻¹) ≤ ∑ a ∈ s, (a.1 : ℝ)⁻¹ := by
  refine sum_le_sum fun a ha => ?_
  simpa only [one_div] using one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (hp a ha).1 : (0 : ℝ) < a.1) (Nat.cast_le.mpr (hp a ha).2)

/-- Simultaneous deviation estimates for the two counts of a prime matching. -/
theorem pair_deviation_le {B : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) :
    I u b (fun _ n => |(∑ a ∈ s, if a.1 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.1 : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
    I u (2*b) (fun _ n => |(∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.2 : ℝ)⁻¹)|) ≤ 2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) := by
  obtain ⟨hfst, hsnd⟩ := pair_images_injective s hd
  have hm := pair_mass_le s (fun a ha => ⟨(hs a ha).1.pos, (hs a ha).2.2.2.1.le⟩)
  refine ⟨I_prime_deviation_indexed u b s Prod.fst hfst (fun a ha => (hs a ha).1), ?_⟩
  apply (I_prime_deviation_indexed u (2*b) s Prod.snd hsnd (fun a ha => (hs a ha).2.1)).trans
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity)

/-- Disjoint comparable prime pairs of any prescribed reciprocal mass with both
absolute error bounds on the ordinary law. -/
theorem exists_prime_pairs_deviation (B : ℕ) (K : ℝ) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) ∧
      K ≤ (∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
      I u b (fun _ n => |(∑ a ∈ s, if a.1 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.1 : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
      I u (2*b) (fun _ n => |(∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.2 : ℝ)⁻¹)|) ≤ 2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) := by
  obtain ⟨s, hs, hd, hK⟩ := exists_prime_pairs B K
  exact ⟨s, hs, hd, hK, pair_deviation_le u b s hs hd⟩

end ArrayChowla.Swap
end
end

-- Chowla.Swap.Transport
/-! # Positive observations under prime swaps

Changing p to q sends the positive initial segment of length bX to a subset
of the q-multiples in the initial segment of length 2bX. Summing first and
then using the second coordinate deviation controls the total cost
without any independence assumption on the observation.
-/

noncomputable section
noncomputable section
open Filter Finset ArrayChowla.Law
namespace ArrayChowla.Swap

variable (u : Cut) (b : ℕ) {f : Obs}

lemma bdd_guard_dvd (d : ℕ) (hf : Bdd f) :
    Bdd fun X n => if d ∣ n then f X n else 0 := by
  simpa only [ite_mul, one_mul, zero_mul] using (bdd_dvd d).mul hf

lemma bdd_swap (p q : ℕ) (hf : Bdd f) :
    Bdd fun X n => if p ∣ n then f X (q*(n/p)) else 0 :=
  bdd_guard_dvd p (hf.comp (fun n => q*(n/p)))

lemma sum_dvd_mul (N d : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range N, if d ∣ i + 1 then g (i+1) else 0) =
      ∑ i ∈ range (N / d), g (d * (i + 1)) := by
  rw [← sum_dvd_div N d (fun n => g (d*n))]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : d ∣ i + 1
  · rw [ite_eq_left hi, ite_eq_left hi, Nat.mul_div_cancel' hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- Changing a divisor p into q at most twice as large, for a nonnegative
observation. This holds already on every finite grid. -/
theorem I_swap_le {p q : ℕ} (hf : Bdd f) (h0 : ∀ X n, 0 ≤ f X n)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ 2*p) :
    I u b (fun X n => if p ∣ n then f X (q*(n/p)) else 0) ≤
      I u (2*b) (fun X n => if q ∣ n then f X n else 0) := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b (bdd_swap p q hf))
    (tendsto_I u (2*b) (bdd_guard_dvd q hf))
  refine Eventually.of_forall fun X => ?_
  have hlen : b * X / p ≤ 2 * b * X / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      _ ≤ b * X / p * (2 * p) := Nat.mul_le_mul_left _ hqp
      _ = 2 * (b * X / p * p) := by ring
      _ ≤ 2 * (b * X) := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hp).mp le_rfl)
      _ = _ := by rw [Nat.mul_assoc]
  simp only [raw]
  rw [sum_dvd_div (b*X) p (fun n => f X (q*n)), sum_dvd_mul (2*b*X) q (f X)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono hlen) (fun i _ _ => h0 X _)

/-- Aggregate transport bound with the reciprocal mass of the second
coordinates in the main term and that of the first in the error. -/
theorem I_swap_sum_le {B : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2})
    {C : ℝ} (hf : ∀ X n, |f X n| ≤ C) (h0 : ∀ X n, 0 ≤ f X n) :
    I u b (fun X n => ∑ a ∈ s, if a.1 ∣ n then f X (a.2*(n/a.1)) else 0) ≤
      (∑ a ∈ s, (a.2 : ℝ)⁻¹) * I u (2*b) f +
      2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) * C := by
  let μ := ∑ a ∈ s, (a.2 : ℝ)⁻¹
  let w : Obs := fun _ n => ∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0
  have hw : Bdd w := bdd_sum s (fun a _ n => if a.2 ∣ n then (1 : ℝ) else 0)
    (fun a _ => bdd_dvd a.2)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0 0)
  have hb : Bdd f := ⟨C, hf⟩
  have herr := (hw.sub (bdd_const μ)).abs
  calc
    _ ≤ I u (2*b) (fun X n => ∑ a ∈ s, if a.2 ∣ n then f X n else 0) := by
      rw [I_sum u b s (fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
            (fun a _ => bdd_swap _ _ hb),
          I_sum u (2*b) s (fun a X n => if a.2 ∣ n then f X n else 0)
            (fun a _ => bdd_guard_dvd _ hb)]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hp, hq, _, _, hqp⟩ := hs a ha
      exact I_swap_le u b hb h0 hp.pos hq.pos hqp
    _ = I u (2*b) (fun X n => w X n * f X n) := by
      simp only [w, sum_mul, ite_mul, one_mul, zero_mul]
    _ ≤ I u (2*b) (fun X n => μ * f X n + |w X n - μ| * C) := by
      apply I_mono u _ (hw.mul hb) (((bdd_const μ).mul hb).add (herr.mul (bdd_const C)))
      intro X n
      have hk := mul_le_mul (le_abs_self (w X n - μ)) ((le_abs_self _).trans (hf X n))
        (h0 X n) (abs_nonneg _)
      rw [sub_mul] at hk
      exact sub_le_iff_le_add'.mp hk
    _ ≤ _ := by
      rw [I_add u _ ((bdd_const μ).mul hb) (herr.mul (bdd_const C)),
        I_const_mul u _ _ hb, I_mul_const u _ herr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pair_deviation_le u b s hs hd).2 hC)

end ArrayChowla.Swap
end
end

-- Chowla.Law.Swap
/-! # Replacing a prime divisor of the sampled integer -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

open ArrayChowla.Swap
variable {u : Cut} {a b B p q : ℕ} {f g : Obs} {δ ε : ℝ}

theorem I_prefix (u : Cut) (hab : a ≤ b) (hf : Bdd f) (h0 : ∀ X n, 0 ≤ f X n) :
    I u a f ≤ I u b f := by
  rw [← I_restrict u hab]
  have hh : Bdd (fun X n => if n ≤ a*X then f X n else 0) := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨C, fun X n => ?_⟩
    dsimp only
    split
    · exact hC _ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hC X n)
  apply I_mono _ _ hh hf
  intro X n
  split
  · exact le_rfl
  exact h0 _ _

theorem L_prime {p : ℕ} (hp : p.Prime) : L p = -1 := by
  simp [L, ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]

theorem Fit.dist_le (hf : Fit u b f δ) (hg : Fit u b g δ) (he : 0 ≤ ε)
    (hδ : 4 * b * δ ≤ ε^2) :
    I u b (fun X n => |f X n - g X n|) ≤ ε := by
  have h := I_dist_sq_le u b hf.bound.bdd hg.bound.bdd
  have hm := mul_le_mul_of_nonneg_left (hf.sqerr_le hg) (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  exact le_of_sq_le_sq (by linarith only [h, hm, hδ]) he

theorem Fit.weaken (hf : Fit u b f δ) (hd : δ ≤ ε) : Fit u b f ε :=
  ⟨hf.ext, hf.bound, fun k hk => (hf.near k hk).trans (by linarith)⟩

def swapDiff (f : Obs) (p q : ℕ) : Obs :=
  fun X n => if p ∣ n then |f X n - f X (q*(n/p))| else 0

theorem Bdd.swapDiff (hf : Bdd f) (p q : ℕ) : Bdd (Law.swapDiff f p q) :=
  bdd_guard_dvd p (hf.sub (hf.comp (fun n => q*(n/p)))).abs

theorem Fit.swapDiff_le (hf : Fit u B f δ) (hp : p.Prime) (hq : q.Prime)
    (hpb : p*b ≤ B) (hqb : q*b ≤ B) (he : 0 ≤ ε) (hδ : 4*b*δ ≤ ε^2) :
    I u b (swapDiff f p q) ≤ ε := by
  have h := ((hf.restrict hpb).dilate hp.pos).dist_le
    ((hf.restrict hqb).dilate hq.pos) he hδ
  have ha : b ≤ p*b := Nat.le_mul_of_pos_left b hp.pos
  refine (I_prefix u ha (hf.bound.bdd.swapDiff p q) fun X n => ?_).trans ?_
  · simp only [swapDiff]
    split
    · exact abs_nonneg _
    exact le_rfl
  unfold swapDiff
  rw [I_dilate u b (fun X n => |f X n - f X (q*(n/p))|) hp.pos]
  simp only [L_prime hp, L_prime hq, neg_one_mul, neg_sub_neg] at h
  simpa only [Nat.mul_div_cancel_left _ hp.pos, abs_sub_comm] using h

/-- The predictor obtained by moving each available divisor to its match. -/
def substitute (s : Finset (ℕ × ℕ)) (f : Obs) : Obs :=
  fun X n => ∑ a ∈ s, if a.1 ∣ n then f X (a.2*(n/a.1)) else 0

theorem Bdd.substitute (hf : Bdd f) (s : Finset (ℕ × ℕ)) :
    Bdd (Law.substitute s f) :=
  bdd_sum s (fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
      fun _ _ => bdd_swap _ _ hf

theorem substitute_avoids {J E : Finset ℚ} (hf : Reads J f) (s : Finset (ℕ × ℕ))
    (h : ∀ a ∈ s, 0 < a.1 ∧ 0 < a.2 ∧ ∀ r ∈ J, (a.1:ℚ)/a.2*r ∉ E) :
    Exterior E (substitute s f) := by
  apply Exterior.sum s (F := fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
  intro a ha
  obtain ⟨hp,hq,hav⟩ := h a ha
  apply (hf.swap hp hq).exterior
  rw [disjoint_left]
  intro x hx hk
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
  exact hav _ hr hk

def firstCount (s : Finset (ℕ × ℕ)) : Obs :=
  fun _ n => ∑ a ∈ s, if a.1 ∣ n then (1:ℝ) else 0

theorem bdd_firstCount (s : Finset (ℕ × ℕ)) : Bdd (firstCount s) :=
  bdd_sum s (fun a _ n => if a.1 ∣ n then (1:ℝ) else 0) (fun a _ => bdd_dvd a.1)

theorem substitute_point (s : Finset (ℕ × ℕ)) (f : Obs) (hg : UnitBound g)
    (μ : ℝ) (X n : ℕ) :
    |μ * g X n - substitute s f X n| ≤ |firstCount s X n - μ| +
      (∑ a ∈ s, swapDiff g a.1 a.2 X n) +
        substitute s (fun X n => |g X n - f X n|) X n := by
  have h₁ : |μ * g X n - firstCount s X n * g X n| ≤ |firstCount s X n - μ| := by
    rw [← sub_mul, abs_mul, abs_sub_comm μ]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg X n)
  apply (abs_sub_le _ (firstCount s X n * g X n) _).trans
  rw [add_assoc]
  apply add_le_add h₁
  simp only [firstCount, sum_mul, substitute, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  by_cases h : a.1 ∣ n
  · simp only [swapDiff, ite_eq_left h, one_mul]
    exact abs_sub_le _ _ _
  simp [swapDiff, h]

/-- No bound on the complexity of the predictor g is needed. -/
theorem I_substitute {A : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ A < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2*a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2})
    (hf : UnitBound f) (hg : Fit u B g δ) (hb : ∀ a ∈ s, a.2*b ≤ B)
    (he : 0 ≤ ε) (hδ : 4*b*δ ≤ ε^2) :
    let μ := ∑ a ∈ s, (a.1:ℝ)⁻¹
    I u b (fun X n => |μ * g X n - substitute s f X n|) ≤
      μ * I u (2*b) (fun X n => |g X n - f X n|) + 5*b*√μ + s.card*ε := by
  intro μ
  have h₁ := ((bdd_firstCount s).sub (bdd_const μ)).abs
  have h₂ := bdd_sum s (fun a => swapDiff g a.1 a.2) fun a _ =>
    hg.bound.bdd.swapDiff a.1 a.2
  have h₃ := (hg.bound.bdd.sub hf.bdd).abs.substitute s
  have h := I_mono u b (((bdd_const μ).mul hg.bound.bdd).sub (hf.bdd.substitute s)).abs
    ((h₁.add h₂).add h₃) (substitute_point s f hg.bound μ)
  rw [I_add _ _ (h₁.add h₂) h₃, I_add _ _ h₁ h₂,
    I_sum _ _ s (fun a => swapDiff g a.1 a.2) (fun a _ => hg.bound.bdd.swapDiff a.1 a.2)] at h
  have ha : I u b (fun X n => |firstCount s X n - μ|) ≤ b*√μ :=
    (pair_deviation_le u b s hs hd).1
  have hsum : (∑ a ∈ s, I u b (swapDiff g a.1 a.2)) ≤ s.card * ε := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro a hai
    obtain ⟨hp,hq,_,hpq,_⟩ := hs a hai
    exact hg.swapDiff_le hp hq
      ((Nat.mul_le_mul_right b hpq.le).trans (hb _ hai)) (hb _ hai) he hδ
  have hlen : ∀ X n, |(|g X n - f X n|)| ≤ 2 := by
    intro X n
    rw [abs_abs]
    exact (abs_sub _ _).trans (by linarith only [hf X n, hg.bound X n])
  have mass : (∑ a ∈ s, (a.2:ℝ)⁻¹) ≤ μ :=
    pair_mass_le s fun a hai => ⟨(hs a hai).1.pos, (hs a hai).2.2.2.1.le⟩
  have hnn := I_nonneg u (2*b) (hg.bound.bdd.sub hf.bdd).abs fun _ _ => abs_nonneg _
  have htr : I u b (substitute s (fun X n => |g X n - f X n|)) ≤
      μ * I u (2*b) (fun X n => |g X n - f X n|) + 2*b*√μ*2 :=
    (I_swap_sum_le (f := fun X n => |g X n - f X n|) u b s hs hd hlen fun _ _ => abs_nonneg _).trans
      (add_le_add (mul_le_mul_of_nonneg_right mass hnn) le_rfl)
  linarith only [h, ha, hsum, htr]

end ArrayChowla.Law
end
end

-- Chowla.Law.Omit
/-! # Omitting finitely many sites from a near-optimal prediction -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

open ArrayChowla.Swap

variable {u : Cut} {b : ℕ} {f g : Obs} {δ ε η : ℝ}

/-- Squared error is Lipschitz on the cube. -/
theorem loss_le_dist (u : Cut) (b : ℕ) (hf : UnitBound f) (hg : UnitBound g) :
    loss u b f ≤ loss u b g + 4 * I u b (fun X n => |g X n - f X n|) := by
  rw [← I_const_mul _ _ _ (hg.bdd.sub hf.bdd).abs]
  unfold loss sqerr
  have h := (bdd_const 4).mul (hg.bdd.sub hf.bdd).abs
  rw [← I_add _ _ (u.bdd_y.sub hg.bdd).sq h]
  apply I_mono _ _ (u.bdd_y.sub hf.bdd).sq ((u.bdd_y.sub hg.bdd).sq.add h)
  intro X n
  have t : |2 * u.y X n - f X n - g X n| ≤ 4 := by
    obtain ⟨x,y⟩ := abs_le.mp (u.unit X n)
    obtain ⟨a,c⟩ := abs_le.mp (hf X n)
    obtain ⟨p,q⟩ := abs_le.mp (hg X n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e := mul_le_mul_of_nonneg_right t (abs_nonneg (g X n - f X n))
  rw [← abs_mul] at e
  linarith only [(le_abs_self _).trans e]

theorem clip_scaled_le (u : Cut) (b : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hg : UnitBound g) (hf : Bdd f)
    (h : I u b (fun X n => |μ*g X n - f X n|) ≤ μ * η) :
    I u b (fun X n => |g X n - clip (f X n / μ)|) ≤ η := by
  apply le_of_mul_le_mul_left _ hμ
  have h₀ := (hg.bdd.sub (unit_clip (fun X n => f X n / μ)).bdd).abs
  rw [← I_const_mul _ _ _ h₀]
  refine (I_mono u b ((bdd_const μ).mul h₀) (((bdd_const μ).mul hg.bdd).sub hf).abs ?_).trans h
  intro X n
  apply (mul_le_mul_of_nonneg_left (clip_dist (hg X n) _) hμ.le).trans
  rw [← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ, mul_sub, mul_div_cancel₀ _ hμ.ne']

/-- A near-best fit can be chosen after any prescribed finite list of
signs has been hidden. Use one fixed fit first. The second fit can be
taken arbitrarily accurate once all prime pairs have been selected. -/
theorem exists_fit_away (u : Cut) (b : ℕ) (E : Finset ℚ) (hε : 0 < ε) :
    ∃ f : Obs, Fit u b f ε ∧ Exterior E f := by
  let η := ε/16
  have hη : 0 < η := by unfold η; positivity
  let δ := min η (η^2 / (4 * ((↑(2*b:ℕ):ℝ) + 1)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨f, hf⟩ := exists_fit u (2*b) hδ
  obtain ⟨J,hJ,hfJ⟩ := hf.ext
  have hJ' : 0 ∉ J := by simpa using hJ
  obtain ⟨A,hA⟩ := exists_swap_bound J (insert 0 E) hJ'
  obtain ⟨s,hs,hd,hK⟩ := exists_prime_pairs A ((1 + 5*b / η)^2)
  let μ := ∑ a ∈ s, (a.1 : ℝ)⁻¹
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) hK
  have hm : 5*b*√μ ≤ μ*η := by
    have h1 : 1 + 5*b / η ≤ √μ := le_of_sq_le_sq (by rw [Real.sq_sqrt hμ.le]; exact hK)
      (Real.sqrt_nonneg _)
    have h2 := (div_le_iff₀ hη).mp (show 5*b / η ≤ √μ by linarith)
    apply (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg μ)).trans
    rw [mul_right_comm, ← sq, Real.sq_sqrt hμ.le]
  let τ := μ*η / ((s.card:ℝ) + 1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hsτ : s.card * τ ≤ μ * η := by
    have ht : τ * ((s.card:ℝ)+1) = μ*η := div_mul_cancel₀ _ (by positivity)
    linarith only [hτ, ht]
  let ξ := min δ (τ^2 / (4*((b:ℝ)+1)))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξδ : ξ ≤ δ := min_le_left _ _
  have hδ' : 4*(↑(2*b:ℕ):ℝ)*δ ≤ η^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*((↑(2*b:ℕ):ℝ)+1))).mp
      (show δ ≤ _ from min_le_right _ (η^2 / (4*((↑(2*b:ℕ):ℝ)+1))))
    linarith only [h,hδ]
  have hξ' : 4*b*ξ ≤ τ^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*((b:ℝ)+1))).mp
      (show ξ ≤ _ from min_le_right _ (τ^2 / (4*((b:ℝ)+1))))
    linarith only [h,hξ]
  let B := 2*b + s.sup (fun a => a.2*b)
  have hb : 2*b ≤ B := Nat.le_add_right _ _
  have hb' : b ≤ B := by omega
  have hB : ∀ a ∈ s, a.2*b ≤ B := fun a ha =>
    (le_sup (f := fun a => a.2*b) ha).trans (Nat.le_add_left _ _)
  obtain ⟨g,hg⟩ := exists_fit u B hξ
  have hc := ((hg.restrict hb).weaken hξδ).dist_le hf hη.le hδ'
  have he := I_substitute s hs hd hf.bound hg hB hτ.le hξ'
  have hclose : I u b (fun X n => |μ*g X n - substitute s f X n|) ≤ μ * (3*η) := by
    have := mul_le_mul_of_nonneg_left hc hμ.le
    change _ ≤ μ * _ + 5*b*√μ + s.card*τ at he
    linarith only [this, he, hsτ, hm]
  have ho : Exterior (insert 0 E) (substitute s f) := by
    apply substitute_avoids hfJ s
    intro a ha
    obtain ⟨hp,hq,hpA,hpq,_⟩ := hs a ha
    exact ⟨hp.pos,hq.pos,fun r hr => (hA _ _ hp hq hpA (hpA.trans hpq) hpq.ne r hr).1⟩
  let w : Obs := fun X n => clip (substitute s f X n / μ)
  have hw : UnitBound w := unit_clip _
  have hw' : Exterior (insert 0 E) w := ho.map (fun x => clip (x/μ))
  refine ⟨w, ⟨hw'.mono (by simp), hw, ?_⟩, hw'.mono (subset_insert ..)⟩
  intro k hk
  have d : I u b (fun X n => |g X n - w X n|) ≤ 3*η :=
    clip_scaled_le u b hμ hg.bound (hf.bound.bdd.substitute s) hclose
  have loss_g := (hg.restrict hb').near k hk
  have bound := loss_le_dist u b hw hg.bound
  have hδη : δ ≤ η := min_le_left _ _
  have heη : 16*η = ε := by dsimp [η]; ring
  linarith only [hξδ,hδη,loss_g,bound,d,heη,hη]

end ArrayChowla.Law
end
end

-- Chowla.Law.Progression
/-! # Dilation to a common prime progression -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

open scoped BigOperators
variable {u : Cut} {P p : ℕ} {f C : Obs}

/-- Telescoping on the unit cube. -/
theorem prod_dist_le {α : Type*} (s : Finset α) (x y : α → ℝ)
    (hx : ∀ a, |x a| ≤ 1) (hy : ∀ a, |y a| ≤ 1) :
    |(∏ a ∈ s, x a) - (∏ a ∈ s, y a)| ≤ ∑ a ∈ s, |x a - y a| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    apply (abs_sub_le _ (y a * ∏ i ∈ s, x i) _).trans
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul (y a), abs_prod]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀
      (fun _ _ => abs_nonneg _) (fun i _ => hx i)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hy a)).trans ih)

/-- Each letter costs the same mean error, even though the dilating prime
is shared by all the letters. -/
theorem product_cost (u : Cut) (s : Finset ℕ) (p : ℕ) (hf : UnitBound f) (hC : UnitBound C) :
    |I u 1 (fun X n => ∏ h ∈ s, f X (n+h)) -
      I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h)))| ≤
        s.card * I u 2 (fun X n => |f X n - C X (p*n)|) := by
  let F : Obs := fun X n => |f X n - C X (p*n)|
  have hF : Bdd F := (hf.bdd.sub (hC.bdd.comp (p*·))).abs
  have hd : UnitBound (fun X n => C X (p*n)) := fun X _ => hC X _
  have h₁ := (hf.prod_shifts s).bdd
  have h₂ := (hd.prod_shifts s).bdd
  rw [← I_sub _ _ h₁ h₂]
  apply (abs_I_le _ _ (h₁.sub h₂)).trans
  let G := fun (h : ℕ) (X n : ℕ) => F X (n+h)
  have hG : ∀ h ∈ s, Bdd (G h) := fun h _ => hF.comp (· + h)
  apply (I_mono _ _ (h₁.sub h₂).abs (bdd_sum s G hG)
    (fun X n => prod_dist_le s _ _ (fun i => hf X (n+i)) (fun i => hC X (p*(n+i))))).trans
  rw [I_sum u 1 s G hG, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i _
  rw [show G i = (fun X n => F X (n+i)) from rfl, I_shift _ _ hF i]
  exact I_prefix _ (by decide : 1 ≤ 2) hF fun _ _ => abs_nonneg _

theorem marked_letter (u : Cut) (s : Finset ℕ) (hp : p ∈ primes P)
    (hC : UnitBound C) (v : ℕ) :
    I u (2*P) (fun X n => Erase.mark p (n+v) * (factor P p X n * step s C p v X n)) =
      (P:ℝ) * I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h))) := by
  obtain ⟨⟨_, hp'⟩, hp₀⟩ := mem_primes.mp hp
  let F : Obs := fun X n => (if p ∣ n then (P:ℝ) else 0) * ∏ h ∈ s, C X (n+p*h)
  have hF : Bdd F := by
    have h₁ := (Reads.const (J := ∅) (P:ℝ)).restrictDvd hp₀.pos
    simpa only [Law.step, add_zero] using h₁.bdd.mul (hC.step s p 0).bdd
  calc
    _ = I u (2*P) (fun X n => if n ≤ p*X then F X (n+v) else 0) := by
      apply I_congr
      intro X n _ _
      have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp₀.ne_zero
      dsimp only [step, factor, Erase.mark, F]
      by_cases ha : n ≤ p*X <;> by_cases hb : p ∣ n+v <;> simp [ha, hb, ← mul_assoc, mul_div_cancel₀ _ hp0]
    _ = I u p (fun X n => F X (n+v)) := I_restrict u hp'.le _
    _ = I u p F := I_shift _ _ hF _
    _ = I u (p*1) (fun X n => if p ∣ n then (P:ℝ) * ∏ h ∈ s, C X (n+p*h) else 0) := by
      simp only [F, mul_one, ite_mul, zero_mul]
    _ = I u 1 (fun X n => (P:ℝ) * ∏ h ∈ s, C X (p*n+p*h)) :=
      I_dilate _ _ (fun X n => (P:ℝ) * ∏ h ∈ s, C X (n+p*h)) hp₀.pos
    _ = _ := by
      have hd : UnitBound (fun X n => C X (p*n)) := fun X _ => hC X _
      rw [← I_const_mul _ _ _ (hd.prod_shifts s).bdd]
      simp only [Nat.mul_add]

theorem marked_identity (u : Cut) (s : Finset ℕ) (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (marked P s C) =
      (P:ℝ) * 𝔼 p ∈ primes P, I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h))) := by
  let T (p v : ℕ) : Obs := fun X n =>
    Erase.mark p (n+v) * (factor P p X n * step s C p v X n)
  have hb : ∀ p ∈ primes P, ∀ v ∈ range P, Bdd (T p v) := fun p hp v _ =>
    (bdd_mark _ _).mul ((unit_factor hp).mul (hC.step s p v)).bdd
  unfold marked
  rw [I_expect _ _ _ (fun p X n => 𝔼 v ∈ range P, T p v X n)
    (fun p hp => bdd_expect _ _ (hb p hp)), mul_expect]
  apply expect_congr rfl
  intro p hp
  rw [I_expect _ _ _ _ (hb p hp)]
  simp only [T, marked_letter u s hp hC, expect_const (nonempty_range_iff.mpr hP.ne')]

theorem product_recovery (u : Cut) (s : Finset ℕ) (hP : 0 < P) (hne : (primes P).Nonempty)
    (hf : UnitBound f) (hC : UnitBound C) :
    |I u 1 (fun X n => ∏ h ∈ s, f X (n+h)) -
      I u (2*P) (marked P s C) / (P:ℝ)| ≤ s.card * recoveryCost u P f C := by
  rw [marked_identity u s hP hC, mul_div_cancel_left₀ _ (by positivity : (P:ℝ) ≠ 0)]
  let F := I u 1 (fun X n => ∏ h ∈ s, f X (n+h))
  let G (p : ℕ) := I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h)))
  have eq : F - (𝔼 p ∈ primes P, G p) = 𝔼 p ∈ primes P, (F - G p) := by
    rw [expect_sub_distrib, expect_const hne]
  rw [eq, recoveryCost, mul_expect]
  exact (abs_expect_le _ _).trans (expect_le_expect fun p _ => product_cost u s p hf hC)

end ArrayChowla.Law
end
end

-- Chowla.Law.RecoverMean
/-! # Recovery of a signed prediction on the upper scale

For each prime in the band, extend the nonnegative integral up to twice
that prime and pass to the quotient grid. Covariance of the prediction
then leaves the recovery error on the lower scale. Translation invariance
gives the same estimate for a sliding average.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace ArrayChowla.Law

variable {u : Cut} {P p : ℕ} {f C : Obs} {t : ℝ}

private theorem Fit.recover_quotient (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hC : UnitBound C) (hp : p ∈ primes P) :
    I u 2 (fun X n => |C X (p*n) + f X (p*n)|) ≤
      I u 2 (fun X n => |f X n - C X (p*n)|) + 3*t := by
  obtain ⟨⟨_, hu⟩, hp'⟩ := mem_primes.mp hp
  have hF := hf.bound.bdd.comp (p * ·)
  have hG := (bdd_const (L p)).mul hf.bound.bdd
  have hC' := hC.bdd.comp (p * ·)
  have he : I u 2 (fun X n => |f X (p*n) - L p * f X n|) ≤ 3*t := by
    have hsq := I_dist_sq_le u 2 hF hG
    have hcov := hf.covariance (b := 2) hp'.pos (by omega)
    rw [Nat.cast_ofNat] at hsq
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hsq, hcov, sq_nonneg t]
  have ha := (hf.bound.bdd.sub hC').abs
  have hb := (hF.sub hG).abs
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← I_add u 2 ha hb]
  apply I_mono u 2 (hC'.add hF).abs (ha.add hb)
  intro X n
  rw [L_prime hp', neg_one_mul, sub_neg_eq_add, abs_sub_comm]
  calc
    _ = |(C X (p*n) - f X n) + (f X (p*n) + f X n)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _

/-- Bounding the mark mass by twice the band origin gives a uniform
coefficient for the lower-scale recovery and covariance errors. -/
theorem Fit.recover_prime (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hC : UnitBound C) (hp : p ∈ primes P) :
    I u (2*P) (fun X n => Erase.mark p n * |C X n + f X n|) ≤
      (2*P : ℝ) * (I u 2 (fun X n => |f X n - C X (p*n)|) + 3*t) := by
  obtain ⟨⟨hl, hu⟩, hp'⟩ := mem_primes.mp hp
  have hA := (hC.bdd.add hf.bound.bdd).abs
  have hB : Bdd (fun _ n => Erase.mark p n) := bdd_mark p 0
  refine (I_prefix u (show 2*P ≤ p*2 by omega) (hB.mul hA)
    (fun X n => mul_nonneg (Erase.mark_nonneg _ _) (abs_nonneg _))).trans ?_
  simp only [Erase.mark, ite_mul, zero_mul]
  rw [I_dilate u 2 (fun X n => (p : ℝ) * |C X n + f X n|) hp'.pos,
    I_const_mul u 2 _ (hA.comp (p * ·))]
  exact mul_le_mul (by exact_mod_cast hu.le) (hf.recover_quotient ht hC hp)
    (I_nonneg u 2 (hA.comp (p * ·)) (fun _ _ => abs_nonneg _)) (by positivity)

/-- Weighted upper-scale recovery, including the empty prime band. -/
theorem Fit.recoverMean (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (fun X n => markMean P X n * |C X n + f X n|) ≤
      (2*P : ℝ) * (recoveryCost u P f C + 3*t) := by
  let A (p : ℕ) : Obs := fun X n => Erase.mark p n * |C X n + f X n|
  have hA : ∀ p ∈ primes P, Bdd (A p) :=
    fun p _ => (bdd_mark p 0).mul (hC.bdd.add hf.bound.bdd).abs
  simp only [markMean, expect_mul]
  rw [I_expect u (2*P) (primes P) A hA]
  calc
    _ ≤ 𝔼 p ∈ primes P, (2*P : ℝ) * (I u 2 (fun X n => |f X n - C X (p*n)|) + 3*t) :=
      expect_le_expect (fun p hp => hf.recover_prime ht hC hp)
    _ ≤ _ := by
      rw [← mul_expect, expect_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (mul_pos zero_lt_two (Nat.cast_pos.mpr hP)).le
      refine add_le_add le_rfl ?_
      by_cases h : (primes P).Nonempty
      · rw [expect_const h]
      simp only [not_nonempty_iff_eq_empty.mp h, expect_empty]
      positivity

private theorem I_average_shift_eq {α : Type*} (u : Cut) (b : ℕ) {g : Obs}
    (hg : Bdd g) (s : Finset α) (hs : s.Nonempty) (v : α → ℕ) :
    I u b (fun X n => 𝔼 i ∈ s, g X (n + v i)) = I u b g := by
  rw [I_expect u b s (fun i X n => g X (n + v i)) (fun i _ => hg.comp (· + v i))]
  simp only [I_shift u b hg, expect_const hs]

/-- Sliding the marked error over a word of length P costs nothing. -/
theorem Fit.recoverMean_shift (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (fun X n => 𝔼 v ∈ range P,
      markMean P X (n+v) * |C X (n+v) + f X (n+v)|) ≤
      (2*P : ℝ) * (recoveryCost u P f C + 3*t) := by
  have h := (reads_markMean P).bdd.mul (hC.bdd.add hf.bound.bdd).abs
  rw [I_average_shift_eq u _ h (range P) ⟨0, mem_range.mpr hP⟩ (fun i => i)]
  exact hf.recoverMean ht hP hC

/-- The same sliding estimate with finite word coordinates. -/
theorem Fit.recoverMean_fin (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (fun X n => 𝔼 v : Fin P,
      markMean P X (n+v.val) * |C X (n+v.val) + f X (n+v.val)|) ≤
      (2*P : ℝ) * (recoveryCost u P f C + 3*t) := by
  have h := (reads_markMean P).bdd.mul (hC.bdd.add hf.bound.bdd).abs
  rw [I_average_shift_eq u _ h (univ : Finset (Fin P)) ⟨⟨0,hP⟩, mem_univ _⟩ Fin.val]
  exact hf.recoverMean ht hP hC

end ArrayChowla.Law
end
end

-- Chowla.Law.Reduction
/-! # Two estimates for the ordinary law -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

open scoped BigOperators

/-- A common prediction on prime progressions with a small sliding dictionary.
All costs are evaluated after taking the ordinary limit. -/
def Recovery (u : Cut) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ P : ℕ, N ≤ P ∧
    ∃ (C : Obs) (D : Finset (Fin P → ℝ)) (g : Obs),
      UnitBound C ∧ Slides P C D ∧
      Real.log D.card ≤ η * (primes P).card ∧
      Fit u 2 g (η^2) ∧ recoveryCost u P g C ≤ η

/-- At a fixed tolerance the prime progression average is detected by
a family of waves with small marked Liouville pairing. -/
def Detection (u : Cut) (s : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
      ∀ (C : Obs) (D : Finset (Fin P → ℝ)), UnitBound C → Slides P C D →
        ∃ (d : ℕ) (W : Fin (d+1) → Fin P → ℂ),
          (∀ i j, ‖W i j‖ ≤ 1) ∧
          I u (2*P) (waveMax W (markMean P) u.y) ≤ η * P^2 ∧
          ∀ X n, |unmarked P s C X n| ≤ ε + K/P * waveMax W (fun _ _ => 1) C X n

variable {u : Cut} {s : Finset ℕ} {P : ℕ} {f g C : Obs} {t η : ℝ}

theorem recovery_triangle (u : Cut) (P : ℕ)
    (hf : UnitBound f) (hg : UnitBound g) (hC : UnitBound C) :
    recoveryCost u P f C ≤ I u 2 (fun X n => |f X n - g X n|) + recoveryCost u P g C := by
  unfold recoveryCost
  by_cases hp : (primes P).Nonempty
  · rw [← expect_const hp (I _ _ _), ← expect_add_distrib]
    apply expect_le_expect
    intro p hp
    have h := hC.bdd.comp (p*·)
    rw [← I_add _ _ (hf.bdd.sub hg.bdd).abs (hg.bdd.sub h).abs]
    exact I_mono _ _ (hf.bdd.sub h).abs ((hf.bdd.sub hg.bdd).abs.add (hg.bdd.sub h).abs)
      fun X n => abs_sub_le _ _ _
  simp only [not_nonempty_iff_eq_empty.mp hp, expect_empty, add_zero]
  exact I_nonneg _ _ (hf.bdd.sub hg.bdd).abs fun X n => abs_nonneg _

def diffs (s : Finset ℕ) : Finset ℚ :=
  (s ×ˢ s).image (fun a => (a.1:ℚ) - a.2)

theorem refine_prediction (s : Finset ℕ) (hP : 0 < P) (ht : 0 < t)
    (htη : t ≤ η) (hg : Fit u 2 g (η^2)) (hC : UnitBound C)
    (hc : recoveryCost u P g C ≤ η) :
    ∃ f : Obs, Fit u (4*P) f (t^2) ∧ Exterior (diffs s) f ∧
        Exterior (diffs (range P)) f ∧ recoveryCost u P f C ≤ 4*η := by
  obtain ⟨f,hf,hE⟩ := exists_fit_away u (4*P) (diffs s ∪ diffs (range P)) (pow_pos ht 2)
  refine ⟨f,hf,hE.mono subset_union_left,hE.mono subset_union_right,?_⟩
  have h := ((hf.restrict (show 2 ≤ 4*P by omega)).weaken
    (pow_le_pow_left₀ ht.le htη 2)).dist_le hg
    (by linarith : 0 ≤ 3*η) (by push_cast; nlinarith [sq_nonneg η])
  linarith only [recovery_triangle u P hf.bound hg.bound hC,h,hc]

theorem test_cost_le (P : ℕ) (hP : 0 < P) (ht : 0 < t)
    (h : t * (8*(P:ℝ)^3+1) ≤ η) :
    (P:ℝ) * (t^2 * ((↑(2*P:ℕ):ℝ) * (2 * (P:ℝ))^2) + t^2) / (2*t) ≤
    η * P^2 := by
  push_cast
  calc
    _ = ((P:ℝ) / 2) * (t * (8*(P:ℝ)^3+1)) := by field_simp; ring
    _ ≤ ((P:ℝ) / 2) * η := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      have hη := (show 0 < t * (8*(P:ℝ)^3+1) by positivity).trans_le h
      have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
      rw [mul_comm η]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hη.le

theorem Fit.wave_prediction {D : Type*} [Fintype D] [Nonempty D]
    (hf : Fit u (4*P) f (t^2)) (hP : 0 < P) (ht : 0 < t)
    (htη : t ≤ η) (hb : t * (8*(P:ℝ)^3+1) ≤ η)
    (hE : Exterior (diffs (range P)) f)
    (hC : UnitBound C) (hc : recoveryCost u P f C ≤ 4*η)
    (W : D → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2*P) (waveMax W (markMean P) u.y) ≤ η * P^2) :
    I u (2*P) (waveMax W (markMean P) C) ≤ 16*η*P^2 := by
  have hj := (hf.restrict (show 2*P ≤ 4*P by omega)).wave_jensen ht W hW
    (reads_markMean P) (markMean_bound P) hE
  have h₀ : I u (2*P) (waveMax W (markMean P) f) ≤ 2*η*P^2 := by
    linarith only [hj, hw, test_cost_le P hP ht hb]
  have hn : Bdd (fun X n => -f X n) := by
    simpa only [neg_one_mul] using (bdd_const (-1)).mul hf.bound.bdd
  have hdiff := abs_I_waveMax_sub_le u (2*P) W hW (reads_markMean P).bdd hC.bdd hn
  simp only [waveMax_neg, abs_of_nonneg (markMean_nonneg P _ _), sub_neg_eq_add] at hdiff
  have h₁ := mul_le_mul_of_nonneg_left (hf.recoverMean ht hP hC) (Nat.cast_nonneg P : (0:ℝ) ≤ P)
  have h₂ := mul_le_mul_of_nonneg_left
    (show recoveryCost u P f C + 3*t ≤ 7*η by linarith only [hc, htη])
    (show 0 ≤ 2*(P:ℝ)^2 by positivity)
  linarith only [h₀, (le_abs_self _).trans hdiff, h₁, h₂]

end ArrayChowla.Law
end
end

-- Chowla.Prefix.Basic
/-! # Finite initial segment data

The outer label is the initial segment of bins. Its conditional label includes the
initial divisor and all the chosen primes. Different conditional labels may
have the same divisor. They will share their entire dictionary record.

The ordinary law is normalized by the original cutoff. For an initial segment with
time parameter `T`, errors up to `16 * T` are divided by `T`.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

/-- The arithmetic data prior to sampling the final prime. -/
structure Family (B : Type*) (ι : B → Type*) [Fintype B] [∀ b, Fintype (ι b)] (P : ℕ) where
  q : B → ℝ
  w : ∀ b, ι b → ℝ
  H : B → ℕ
  T : B → ℕ
  d : ∀ b, ι b → ℕ
  U : ∀ b, ι b → ℕ → ℝ
  W : B → ℕ → ℝ
  M : ℕ
  hM : 0 < M
  q_nonneg : ∀ b, 0 ≤ q b
  w_nonneg : ∀ b i, 0 ≤ w b i
  q_sum : ∑ b, q b = 1
  w_sum : ∀ b, ∑ i, w b i = 1
  T_pos : ∀ b, 0 < T b
  T_le : ∀ b, T b ≤ H b
  d_lo : ∀ b i, T b ≤ d b i
  d_hi : ∀ b i, d b i ≤ 3 * T b
  U_nonneg : ∀ b i n, 0 ≤ U b i n
  U_mod : ∀ b i x y, x ≡ y [MOD M] → U b i x = U b i y
  U_d : ∀ b i n, U b i (d b i * n) = U b i n
  U_p : ∀ p ∈ primes P, ∀ b i n, U b i (p * n) = U b i n
  W_nonneg : ∀ b n, 0 ≤ W b n
  W_le : ∀ b n, W b n ≤ ∑ i, w b i * (Erase.mark (d b i) n * U b i n)

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

/-- The full initial segment weight before truncating the initial divisor law. -/
def full (b : B) (n : ℕ) : ℝ :=
  ∑ i, A.w b i * (Erase.mark (A.d b i) n * A.U b i n)

/-- Mean weight after dividing out the chosen divisors. -/
def R (n : ℕ) : ℝ :=
  ∑ b, A.q b * ∑ i, A.w b i * A.U b i n

/-- Clamp the common prediction to the unit interval. The clipping error
is paid by the distance of `R` from one. -/
def prediction (C : B → Obs) : Obs := fun X n =>
  clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * (L (A.d b i) * C b X (A.d b i * n))))

/-- Ordinary error averaged over the initial segment and over the final prime. -/
def cost (u : Cut) (f : Obs) (C : B → Obs) : ℝ :=
  ∑ b, A.q b * ((𝔼 p ∈ primes P, I u (16*A.T b)
    (fun X n => A.W b n * |f X n - C b X (p*n)|)) / (A.T b : ℝ))

theorem prediction_unit (C : B → Obs) : UnitBound (A.prediction C) :=
  fun _ _ => abs_clip _

theorem d_pos (b : B) (i : ι b) : 0 < A.d b i :=
  (A.T_pos b).trans_le (A.d_lo b i)

theorem H_pos (b : B) : 0 < A.H b := (A.T_pos b).trans_le (A.T_le b)

theorem U_bdd (b : B) (i : ι b) : Bdd (fun _ n => A.U b i n) := by
  have h : Reads ∅ (fun _ n => A.U b i n) := by
    convert Reads.residue (J := ∅) A.M A.hM (A.U b i) using 1
    exact funext fun _ => funext fun n => A.U_mod b i _ _ (Nat.mod_modEq n A.M).symm
  exact h.bdd

theorem full_bdd (b : B) : Bdd (fun _ n => A.full b n) :=
  bdd_sum univ
    (fun i _ n => A.w b i * (Erase.mark (A.d b i) n * A.U b i n))
    fun i _ => (bdd_const _).mul ((bdd_mark _ 0).mul (A.U_bdd b i))

theorem W_bdd (b : B) : Bdd (fun _ n => A.W b n) := by
  obtain ⟨c, hc⟩ := A.full_bdd b
  refine ⟨c, fun X n => ?_⟩
  rw [abs_of_nonneg (A.W_nonneg b n)]
  exact (A.W_le b n).trans ((le_abs_self _).trans (hc X n))

theorem R_bdd : Bdd (fun _ n => A.R n) :=
  bdd_sum univ (fun b _ n => A.q b * ∑ i, A.w b i * A.U b i n)
    fun b _ => (bdd_const _).mul <|
      bdd_sum univ (fun i _ n => A.w b i * A.U b i n)
        fun i _ => (bdd_const _).mul (A.U_bdd b i)

end Family

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Slice
/-! # Pulling back one initial segment divisor

The marked cost on an initial segment of length `16 * T` dominates the cost on the
multiples of `d` through `2 * d`. After division the extra weight is unchanged.
Covariance of a finite-accuracy fit accounts for the remaining sign.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {u : Cut} {F : ℕ} {t c : ℝ} {f : Obs} {C : B → Obs}

/-- Error under a single upper prediction, before introducing the initial segment divisor. -/
def rowError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) : Obs :=
  fun X n => |f X n - C b X (p*n)|

/-- Error after pulling back by one initial segment divisor and correcting the sign. -/
def localError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) (i : ι b) : Obs := fun X n =>
  A.U b i n * |f X n - L (A.d b i) * C b X (A.d b i * (p*n))|

omit [Fintype B] in
theorem rowError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) :
    Bdd (rowError f C p b) :=
  (hf.bdd.sub ((hC b).bdd.comp (p * ·))).abs

theorem localError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ)
    (b : B) (i : ι b) : Bdd (A.localError f C p b i) :=
  (A.U_bdd b i).mul
    (hf.bdd.sub ((bdd_const _).mul ((hC b).bdd.comp (fun n => A.d b i * (p*n))))).abs

private theorem cov_bound (hf : Fit u F f (t^2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6*A.T b ≤ F) (b : B) (i : ι b) :
    I u 2 (fun X n => A.U b i n * |f X (A.d b i * n) - L (A.d b i) * f X n|) ≤
      c * (3*t) := by
  have hcov := hf.covariance (b := 2) (A.d_pos b i) (by
    have := A.d_hi b i
    have := hF b
    omega)
  have h₁ := hf.bound.bdd.comp (A.d b i * ·)
  have h₂ := (bdd_const (L (A.d b i))).mul hf.bound.bdd
  have hd := (h₁.sub h₂).abs
  refine (I_mono u 2 ((A.U_bdd b i).mul hd) ((bdd_const c).mul hd)
    (fun X n => mul_le_mul_of_nonneg_right (hcap b i n) (abs_nonneg _))).trans ?_
  rw [I_const_mul u 2 _ hd]
  apply mul_le_mul_of_nonneg_left _ hc
  have hs := I_dist_sq_le u 2 h₁ h₂
  rw [Nat.cast_ofNat] at hs
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hs, hcov, sq_nonneg t]

/-- Mark restriction and dilation, with the precise normalization cost. -/
theorem slice (u : Cut) (b : B) (i : ι b) {e : Obs} (he : Bdd e)
    (he₀ : ∀ X n, 0 ≤ e X n) :
    I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) ≤
      I u (16*A.T b) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) /
        (A.T b : ℝ) := by
  have hd := A.d_pos b i
  have hT : (0:ℝ) < A.T b := Nat.cast_pos.mpr (A.T_pos b)
  have h := I_prefix u (show A.d b i * 2 ≤ 16*A.T b from by have := A.d_hi b i; omega)
    (((bdd_mark (A.d b i) 0).mul (A.U_bdd b i)).mul he)
    (fun X n => mul_nonneg (mul_nonneg (Erase.mark_nonneg _ _) (A.U_nonneg b i n)) (he₀ X n))
  simp only [Nat.add_zero] at h
  have eq :
      I u (A.d b i * 2) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) =
        (A.d b i : ℝ) * I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) := by
    simp only [Erase.mark, ite_mul, zero_mul, mul_assoc]
    rw [I_dilate u 2 (fun X n => (A.d b i : ℝ) * (A.U b i n * e X n)) hd]
    simp only [A.U_d]
    exact I_const_mul _ _ _ ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
  rw [le_div_iff₀ hT, mul_comm]
  refine le_trans ?_ h
  rw [eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.d_lo b i))
    (I_nonneg u 2 ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
      (fun _ n => mul_nonneg (A.U_nonneg b i n) (he₀ _ _)))

private theorem sign_change {d : ℕ} (hd : 0 < d) (x y : ℝ) :
    |x - L d * y| = |L d * x - y| := by
  calc
    _ = |L d * (x - L d * y)| := by rw [abs_mul, abs_L_eq hd, one_mul]
    _ = _ := by rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul]

/-- The cost for one hidden label is paid by the corresponding marked
upper error and by a single covariance term. -/
theorem local_bound (hf : Fit u F f (t^2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6*A.T b ≤ F)
    (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) (i : ι b) :
    I u 2 (A.localError f C p b i) ≤ c * (3*t) +
      I u (16*A.T b) (fun X n =>
        (Erase.mark (A.d b i) n * A.U b i n) * rowError f C p b X n) / (A.T b : ℝ) := by
  have he := rowError_bdd hf.bound hC p b
  have h₁ := (A.U_bdd b i).mul ((hf.bound.bdd.comp (A.d b i * ·)).sub
    ((bdd_const (L (A.d b i))).mul hf.bound.bdd)).abs
  have h₂ := (A.U_bdd b i).mul (he.comp (A.d b i * ·))
  refine le_trans ?_ (add_le_add (A.cov_bound hf ht hc hcap hF b i)
    (A.slice u b i he (fun _ _ => abs_nonneg _)))
  rw [← I_add u 2 h₁ h₂]
  apply I_mono u 2 (A.localError_bdd hf.bound hC p b i) (h₁.add h₂)
  intro X n
  rw [localError, rowError, ← mul_add, sign_change (A.d_pos b i),
    abs_sub_comm (f X (A.d b i * n)), mul_left_comm p (A.d b i)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (A.U_nonneg b i n)

end Family

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Dictionary
/-! # Reading all initial segment dilations from a short dictionary

A record stores one common residue and three consecutive sliding words for
every bin initial segment and possible divisor. The cardinality of the conditional
label type does not enter the estimate.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {K : ℕ} {C : B → Obs} {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

private abbrev Record (K : ℕ) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) :=
  Fin A.M × ((b : B) → Fin (3*K) → Fin 3 → ↥(D b))

private def record (K : ℕ) (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (X n : ℕ) : A.Record K D :=
  (⟨n % A.M, Nat.mod_lt _ A.hM⟩, fun b d k =>
    ⟨word (P*A.H b) (C b) X ((d.val+1)*n + k.val*(P*A.H b)), hD b X _⟩)

private def divisorIndex (hK : ∀ b, A.H b ≤ K) (b : B) (i : ι b) : Fin (3*K) :=
  ⟨A.d b i - 1, by
    have := A.d_pos b i
    have := A.d_hi b i
    have := (A.T_le b).trans (hK b)
    omega⟩

private def blockIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin 3 :=
  ⟨(A.d b i * v.val) / (P * A.H b), by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP (A.H_pos b))]
    calc
      A.d b i * v.val < A.d b i * P := Nat.mul_lt_mul_of_pos_left v.isLt (A.d_pos b i)
      _ ≤ (3 * A.H b) * P := Nat.mul_le_mul_right P <|
        (A.d_hi b i).trans (Nat.mul_le_mul_left _ (A.T_le b))
      _ = 3 * (P * A.H b) := by ring⟩

private def slotIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin (P*A.H b) :=
  ⟨(A.d b i * v.val) % (P * A.H b), Nat.mod_lt _ (Nat.mul_pos hP (A.H_pos b))⟩

private def decode (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (z : A.Record K D) (v : Fin P) : ℝ :=
  clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i (z.1.val + v.val) *
    (L (A.d b i) * (z.2 b (A.divisorIndex hK b i) (A.blockIndex hP b i v)).val
      (A.slotIndex hP b i v))))

private theorem decode_record (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) (X n : ℕ) :
    A.decode hP hK (A.record K hD X n) = word P (A.prediction C) X n := by
  funext v
  unfold decode word prediction
  apply congrArg clip
  refine sum_congr rfl fun b _ => congrArg (A.q b * ·) (sum_congr rfl fun i _ => ?_)
  dsimp only [record, divisorIndex, blockIndex, slotIndex, word]
  rw [A.U_mod b i _ _ ((Nat.mod_modEq n A.M).add_right v.val), Nat.sub_add_cancel (A.d_pos b i),
    Nat.add_assoc, Nat.div_add_mod', ← Nat.mul_add]

/-- Three sliding words per possible dilation suffice. No factor involving
the number of choices of the hidden labels occurs. -/
theorem slides_count (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      S.card ≤ A.M * ∏ b, (D b).card ^ (9*K) := by
  classical
  let S := univ.image (A.decode (D := D) hP hK)
  refine ⟨S, fun X n => mem_image.mpr ⟨A.record K hD X n, mem_univ _,
    A.decode_record hP hK hD X n⟩, ?_⟩
  refine card_image_le.trans ?_
  rw [card_univ]
  change Fintype.card (Fin A.M × ((b : B) → Fin (3*K) → Fin 3 → ↥(D b))) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  exact le_of_eq (congrArg (A.M * ·) (prod_congr rfl fun b _ => by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, ← pow_mul, show 3 * (3*K) = 9*K by omega]))

theorem slides_log (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      Real.log S.card ≤ Real.log A.M + ∑ b, 9 * (K : ℝ) * Real.log (D b).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_count hP hK hD
  have hs₀ : 0 < (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_, hS 0 0⟩)
  have hM : 0 < (A.M : ℝ) := Nat.cast_pos.mpr A.hM
  have hd (b : B) : 0 < ((D b).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (D b).Nonempty from ⟨_, hD b 0 0⟩)
  have hn (b : B) (_ : b ∈ univ) : ((D b).card : ℝ) ^ (9*K) ≠ 0 :=
    (pow_pos (hd b) _).ne'
  refine ⟨S, hS, (Real.log_le_log hs₀ (Nat.cast_le (α := ℝ) |>.mpr hs)).trans_eq ?_⟩
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_mul hM.ne' (prod_ne_zero_iff.mpr hn), Real.log_prod hn]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- A numerical version of the initial segment budget. One power of the largest
initial segment length remains in reserve after the words are assembled. -/
theorem slides_budget (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (hK₀ : 0 < K) (hB : Fintype.card B ≤ K)
    (hM : Real.log A.M ≤ (K : ℝ)^3) (hN : (K : ℝ)^4 ≤ (primes P).card)
    (hL : ∀ b, (K : ℝ)^3 * Real.log (D b).card ≤ (primes P).card) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      (K : ℝ) * Real.log S.card ≤ 10 * (primes P).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_log hP hK hD
  refine ⟨S, hS, (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_⟩
  let N : ℝ := (primes P).card
  have hpos : (0:ℝ) < K := Nat.cast_pos.mpr hK₀
  have hm : (K:ℝ) * Real.log A.M ≤ N :=
    (mul_le_mul_of_nonneg_left hM hpos.le).trans ((by ring : (K:ℝ) * K^3 = K^4).le.trans hN)
  have hc : (K:ℝ) * (∑ b, 9 * (K:ℝ) * Real.log (D b).card) ≤ 9 * N := by
    apply le_of_mul_le_mul_left _ hpos
    simp only [mul_sum]
    calc
      _ ≤ ∑ _b : B, 9 * N := sum_le_sum fun b _ => by
        convert mul_le_mul_of_nonneg_left (hL b) (by norm_num : (0:ℝ) ≤ 9) using 1
        ring
      _ = Fintype.card B * (9 * N) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (K:ℝ) * (9 * N) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by unfold N; positivity)
  rw [mul_add]
  exact (add_le_add hm hc).trans_eq (by unfold N; ring)

end Family

end ArrayChowla.Prefix
end
end

-- Chowla.Ascent.Divide
/-! # The first multiple and the positions along a divisor row

On the positive integers the first multiple at or after n has quotient
one plus the integer quotient of n−1. Under an ordinary cutoff each
lower sample is therefore repeated d times exactly.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Erase
namespace ArrayChowla.Ascent

/-- Quotient at the first multiple in the upper block. -/
def base (d n : ℕ) := (n-1)/d + 1

variable {d n v H N : ℕ}

theorem hit_position (hd : 0 < d) (hn : 0 < n) (hh : d ∣ n+v) :
    n+v = d * (base d n + v/d) := by
  let r := (n-1) % d + 1 + v % d
  have hr : n+v = r + d*((n-1)/d + v/d) := by
    rw [mul_add]
    unfold r
    have h₁ := Nat.mod_add_div (n-1) d
    have h₂ := Nat.mod_add_div v d
    omega
  have hrd : d ∣ r := (Nat.dvd_add_left (dvd_mul_right d _)).mp (hr ▸ hh)
  have hrlo : d ≤ r := Nat.le_of_dvd (by unfold r; omega) hrd
  have hrhi : r < d+d := by
    unfold r
    have := Nat.mod_lt (n-1) hd
    have := Nat.mod_lt v hd
    omega
  have hr' : r = d := by
    by_contra h
    have hx := Nat.le_of_dvd (show 0 < r-d by omega) (Nat.dvd_sub hrd (dvd_refl _))
    omega
  rw [hr, hr', base]
  ring

/-- Position in the preceding word read at a hit. -/
def index (hd : 0 < d) (hsize : N ≤ d*H) (v : Fin N) : Fin H :=
  ⟨v.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [Nat.mul_comm]
    exact v.isLt.trans_le hsize)⟩

theorem sum_hits_le (hd : 0 < d) (hn : 0 < n) (hsize : N ≤ d*H)
    (w : Fin N → ℝ) (g : Fin H → ℝ)
    (hmiss : ∀ v : Fin N, ¬ d ∣ n + v.val → w v = 0)
    (hhit : ∀ v : Fin N, d ∣ n + v.val → w v = g (index hd hsize v))
    (hg : ∀ i, 0 ≤ g i) :
    ∑ v, w v ≤ ∑ i, g i := by
  let S := univ.filter fun v : Fin N => d ∣ n + v.val
  have hinj : Set.InjOn (index hd hsize) S := by
    intro v hv u hu he
    have h₁ := hit_position hd hn (mem_filter.mp hv).2
    have h₂ := hit_position hd hn (mem_filter.mp hu).2
    have he' : v.val / d = u.val / d := congrArg Fin.val he
    rw [he'] at h₁
    exact Fin.ext (Nat.add_left_cancel (h₁.trans h₂.symm))
  rw [← sum_subset (subset_univ S) (fun v hv h => hmiss v
    (fun hd' => h (mem_filter.mpr ⟨hv,hd'⟩)))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (index hd hsize))) (fun i _ _ => hg i))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl fun v hv => hhit v (mem_filter.mp hv).2)

theorem sum_base (hd : 0 < d) (g : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range (d*N), g (base d (i+1))) = d * ∑ j ∈ range N, g (j+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have he (i : ℕ) (hi : i ∈ range d) : g (base d (d*N+i+1)) = g (N+1) := by
      simp only [base, Nat.add_sub_cancel, Nat.mul_add_div hd,
        Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
    rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]

theorem I_base (u : Cut) (t : ℕ) (hd : 0 < d) {g : Obs} (hg : Bdd g) :
    I u (d*t) (fun X n => g X (base d n)) = d * I u t g := by
  rw [← I_const_mul u t _ hg]
  have he : raw (d*t) (fun X n => g X (base d n)) =
      raw t (fun X n => (d : ℝ) * g X n) := by
    funext X
    rw [raw, raw, Nat.mul_assoc, sum_base hd (g X), ← mul_sum]
  unfold I
  rw [he]

end ArrayChowla.Ascent
end
end

-- Chowla.Witness.Recursion
/-! # Two recursions for the local powers

The exact row expression and the box with sampled steps agree at order
zero. At higher orders their recursions differ only by the step weights
on the central window.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Join

namespace ArrayChowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

def rowPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  (p : ℝ) ^ s * ∑ a ∈ Finset.range p, (gowersMoment s (placed L (strand p a f))).re

def gridPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  box (List.replicate s (grid L p)) (placed L f)

theorem power_zero (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) :
    gridPower 0 L p f = rowPower 0 L p f := by
  rw [gridPower, rowPower, List.replicate_zero, box_nil, pow_zero, one_mul,
    ← placed_zero_moment hf hL hp, gowersMoment, expect_re]

theorem rowPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) (s : ℕ) :
    rowPower (s + 1) L p f = ∑ h ∈ short L N, ideal L p h *
      rowPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  simp only [ideal, ite_mul, zero_mul]
  rw [← Finset.sum_filter, sum_short_multiples hL hp (fun t =>
    (p : ℝ) / L * rowPower s L p (multiplicativeDerivative f t))]
  unfold rowPower
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := scaled L N p)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [strand_moment_succ hf hL (Finset.mem_range.mp ha), ← Finset.mul_sum, ← Finset.mul_sum, pow_succ]
  ring

theorem box_zero {G : Type*} [AddCommGroup G] [Fintype G] (A : List (Dir G)) :
    box A (fun _ => 0) = 0 := by
  induction A with
  | nil => simp
  | cons Q A ih =>
    rw [box_cons]
    simp [derivative_zero, ih]

theorem gridPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (p s : ℕ) :
    gridPower (s + 1) L p f = ∑ h ∈ short L N, mu L p h *
      gridPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  let A := List.replicate s (grid L p)
  let F := fun h => box A (multiplicativeDerivative (placed L f) h)
  unfold gridPower
  rw [List.replicate_succ, box_cons, pairs, Finset.expect_product]
  change (𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, F (b - a)) = _
  rw [mu_expect]
  have hzero (h : ZMod L) (_ : h ∈ Finset.univ) (hh : h ∉ short L N) :
      mu L p h * F h = 0 := by
    have hn : ¬ |h.valMinAbs| < (N : ℤ) := by simpa [short] using hh
    unfold F
    rw [placed_diff_zero hf hL hn, box_zero, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (short L N)) hzero]
  apply Finset.sum_congr rfl
  intro h hh
  unfold F
  rw [placed_derivative hf hL (Finset.mem_filter.mp hh).2]

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Error
/-! # Boundary error when transferring row powers

The distribution of differences of two multiples differs from the
constant density on centered multiples by O((N/L)^2) in total variation
on the short window. Keeping the support factor at each step supplies
an extra N/L in the final estimate.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Join

namespace ArrayChowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

theorem ideal_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |ideal L p h|) ≤ 3 * ((N : ℝ) / L) := by
  refine le_trans (le_of_eq ?_) (ideal_mass hp hpn hl)
  apply Finset.sum_congr rfl
  intro h _
  exact abs_of_nonneg (by unfold ideal; split <;> positivity)

theorem mu_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |mu L p h|) ≤ 103 * ((N : ℝ) / L) := by
  have hu : (N : ℝ) / L ≤ 1 := by
    rw [div_le_one (by exact_mod_cast NeZero.pos L)]
    exact_mod_cast (by omega : N ≤ L)
  calc
    _ ≤ ∑ h ∈ short L N, (|mu L p h - ideal L p h| + |ideal L p h|) := by
      apply Finset.sum_le_sum
      intro h _
      exact le_trans (le_of_eq (by rw [sub_add_cancel])) (abs_add_le _ _)
    _ ≤ 100 * ((N : ℝ) / L)^2 + 3 * ((N : ℝ) / L) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (mu_distance hp hpn hl) (ideal_abs_mass hp hpn hl)
    _ ≤ _ := by nlinarith [show 0 ≤ (N : ℝ) / L by positivity]

omit [NeZero L] in
theorem abs_sum_weights {X : Type*} (A : Finset X) (w v : X → ℝ) {a b : ℝ}
    (ha : (∑ i ∈ A, |w i|) ≤ a) (hb : 0 ≤ b) (hv : ∀ i ∈ A, |v i| ≤ b) :
    |∑ i ∈ A, w i * v i| ≤ a * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)

theorem grid_bound (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f| ≤ 103^s * ((N : ℝ) / L)^(s+1) := by
  induction s generalizing f with
  | zero =>
    rw [gridPower, List.replicate_zero, box_nil, Fintype.expect_eq_sum_div_card, ZMod.card,
      placed_sum hf hl, abs_div, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L), pow_zero, one_mul, pow_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm _).trans (hu i)
      _ = N := by simp
  | succ s ih =>
    rw [gridPower_succ hf hl]
    refine le_trans (abs_sum_weights _ _ _ (mu_abs_mass hp hpn hl)
      (b := 103^s * ((N : ℝ) / L)^(s+1)) (by positivity) (fun h _ =>
        ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))) ?_
    rw [pow_succ 103, pow_succ _ (s+1)]
    exact le_of_eq (by ring)

def leakage : ℕ → ℝ
  | 0 => 0
  | s + 1 => 100 * 103^s + 3 * leakage s

omit [NeZero L] in
theorem leakage_nonneg (s : ℕ) : 0 ≤ leakage s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => rw [leakage]; positivity

/-- Compare local row moments and the cyclic box at the same order. -/
theorem power_error (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f - rowPower s L p f| ≤ leakage s * ((N : ℝ) / L)^(s+2) := by
  induction s generalizing f with
  | zero => simp only [power_zero hf hl hp, sub_self, abs_zero, leakage, zero_mul, le_refl]
  | succ s ih =>
    let g : ZMod L → ℝ := fun h => gridPower s L p (multiplicativeDerivative f h.valMinAbs)
    let r : ZMod L → ℝ := fun h => rowPower s L p (multiplicativeDerivative f h.valMinAbs)
    have he : gridPower (s + 1) L p f - rowPower (s + 1) L p f =
        (∑ h ∈ short L N, (mu L p h - ideal L p h) * g h) +
        ∑ h ∈ short L N, ideal L p h * (g h - r h) := by
      rw [gridPower_succ hf hl, rowPower_succ hf hl hp, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      unfold g r
      ring
    rw [he]
    have hn := leakage_nonneg s
    have h₁ := abs_sum_weights (short L N) (fun h => mu L p h - ideal L p h) g
      (mu_distance hp hpn hl) (b := 103^s * ((N : ℝ) / L)^(s+1)) (by positivity)
      (fun h _ => grid_bound hp hpn hl (support_derivative hf _)
        (multiplicativeDerivative_norm_le_one f hu _) s)
    have h₂ := abs_sum_weights (short L N) (ideal L p) (fun h => g h - r h)
      (ideal_abs_mass hp hpn hl) (b := leakage s * ((N : ℝ) / L)^(s+2)) (by positivity)
      (fun h _ => ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [leakage]
    exact le_of_eq (by ring)

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Lower
/-! # Lower bounds from normalized row Gowers norms

The rows may have their exact lengths or any larger padding up to the
ambient word length. The cube-count bound is uniform in the choice of
padding.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse

namespace ArrayChowla.Witness

variable {L N p a M s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Average of normalized row energies with possibly varying lengths. -/
def rowEnergy (s : ℕ) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) : ℝ :=
  𝔼 p ∈ S, 𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2^s)

theorem window_gowers_nonneg (hs : 0 < s) (M : ℕ) (f : ℤ → ℂ) :
    0 ≤ finiteSupportGowersNorm s (window M) f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * M ≤ 10 * M + 1 by omega)
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  exact restrictedGowersNorm_nonneg _ _ _

theorem rowEnergy_nonneg (hs : 0 < s) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) :
    0 ≤ rowEnergy s m S f :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    pow_nonneg (window_gowers_nonneg hs _ _) _

theorem rowEnergy_le_one (hs : 0 < s) (m : ℕ → ℕ → ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p) (hu : ∀ x, ‖f x‖ ≤ 1) :
    rowEnergy s m S f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply Finset.expect_le hS
  intro p hp'
  apply Finset.expect_le ⟨0, Finset.mem_range.mpr (hp p hp')⟩
  intro a _
  have h := window_fits (show 10 * m p a ≤ 10 * m p a + 1 by omega)
  exact Direct.finiteSupportGowersNorm_pow_le_one_of_embedding h.reflects j
    (strand p a f) (fun _ _ => hu _)

/-- The cost of normalizing a single progression by the number of its cubes. -/
def cubeLoss (s : ℕ) : ℝ := (2 * ((s : ℝ) + 1)) ^ (s + 1)

theorem cubeLoss_pos (s : ℕ) : 0 < cubeLoss s := by
  unfold cubeLoss
  positivity

theorem cover_count (s : ℕ) (ha : a < p) (hM : 0 < M) (hm : N ≤ a + p * M) :
    (N : ℝ) ^ (s + 1) ≤ cubeLoss s * (p : ℝ) ^ (s + 1) * Nat.card (Cube s M) := by
  have hpm : p ≤ p * M := Nat.le_mul_of_pos_right p hM
  have h : N ≤ 2 * p * M := by rw [mul_assoc]; omega
  have hu : N ^ (s + 1) ≤ (2 * (s + 1)) ^ (s + 1) * p ^ (s + 1) * Nat.card (Cube s M) := by
    calc
      _ ≤ (2 * p * M) ^ (s + 1) := Nat.pow_le_pow_left h _
      _ = (2 * p) ^ (s + 1) * M ^ (s + 1) := mul_pow _ _ _
      _ ≤ (2 * p) ^ (s + 1) * ((s + 1) ^ (s + 1) * Nat.card (Cube s M)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hM)
      _ = _ := by rw [mul_pow, mul_pow]; ring
  unfold cubeLoss
  exact_mod_cast hu

variable [NeZero L]

theorem strand_moment (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    (gowersMoment s (placed L (strand p a f))).re =
      (Nat.card (Cube s M) : ℝ) * rowNorm s M f p a ^ (2^s) / (L : ℝ) ^ (s + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hl' : 10 * M ≤ L := by omega
  have he : (window M).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have h := (window_fits hl').reflects
  rw [placed_eq (support_strand hf ha hm) hl', gowersMoment_imageExtension_re h, ZMod.card,
      ← finiteSupportGowersNorm_pow_mul_count h he]
  rfl

theorem individual_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    ((N : ℝ) / L) ^ (s + 1) * rowNorm s M f p a ^ (2^s) ≤
      cubeLoss s * (p : ℝ) ^ (s + 1) * (gowersMoment s (placed L (strand p a f))).re := by
  have hrow : 0 ≤ rowNorm s M f p a := window_gowers_nonneg hs _ (strand p a f)
  rw [strand_moment hs hl hf ha hM hMN hm, div_pow, div_mul_eq_mul_div, ← mul_div_assoc,
    ← mul_assoc _ (Nat.card (Cube s M) : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (cover_count s ha hM hm)
    (pow_nonneg hrow _)) (by positivity)

theorem row_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (hp : 0 < p) (hm : ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) *
      (𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2^s)) ≤ cubeLoss s * rowPower s L p f := by
  rw [Finset.mul_expect]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ 𝔼 a ∈ Finset.range p, cubeLoss s * (p : ℝ) ^ (s + 1) *
          (gowersMoment s (placed L (strand p a f))).re := by
      apply Finset.expect_le_expect
      intro a ha
      obtain ⟨h₀, h₁, h₂⟩ := hm a (Finset.mem_range.mp ha)
      exact individual_lower hs hl hf (Finset.mem_range.mp ha) h₀ h₁ h₂
    _ = _ := by
      rw [← Finset.mul_expect, Finset.expect_eq_sum_div_card, Finset.card_range, rowPower, pow_succ]
      field_simp

/-- Lower bound for the cyclic mean before choosing the period. -/
theorem mean_lower (hs : 0 < s) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p ∧ p ≤ N)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) * rowEnergy s m S f ≤
      cubeLoss s * ((𝔼 p ∈ S, gridPower s L p f) + leakage s * ((N : ℝ) / L) ^ (s + 2)) := by
  rw [rowEnergy, Finset.mul_expect,
    ← Finset.expect_const hS (leakage s * ((N : ℝ) / L) ^ (s + 2)),
    ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro p hp'
  obtain ⟨hp₀, hpN⟩ := hp p hp'
  refine (row_lower hs hl hf hp₀ (hm p hp')).trans ?_
  apply mul_le_mul_of_nonneg_left _ (cubeLoss_pos _).le
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (by
    rw [abs_sub_comm]; exact power_error hp₀ hpN hl hf hu s))

end ArrayChowla.Witness
end
end
