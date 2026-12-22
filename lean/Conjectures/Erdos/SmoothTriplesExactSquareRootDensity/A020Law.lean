import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A004Basic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A006Entropy

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Law.Actions
/-! # Translations, divisibility slices and time restrictions of the ordinary law

Translation loses two bounded end sums. The other identities already hold
on each finite grid, including for observations without a uniform bound.
-/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

private theorem raw_shift_error (b : ℕ) {f : Obs} (hf : Bdd f) (a : ℕ) :
    Tendsto (fun X => raw b (fun Y n => f Y (n+a)) X - raw b f X) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf
  refine squeeze_zero_norm (fun X => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat ((a : ℝ) * C + a * C))
  let F (i : ℕ) := f X (i+1)
  have bound (k : ℕ) : |∑ i ∈ range a, F (k+i)| ≤ (a : ℝ) * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_range, nsmul_eq_mul] using
      sum_le_card_nsmul (range a) (fun i => |F (k+i)|) C (fun i _ => hC X _)
  have h := sum_range_add F a (b*X)
  rw [Nat.add_comm a (b*X), sum_range_add F (b*X) a] at h
  have hshift : (∑ i ∈ range (b*X), f X (i+1+a)) = ∑ i ∈ range (b*X), F (a+i) :=
    sum_congr rfl fun i _ => congrArg (f X) (by omega : i+1+a = a+i+1)
  have hend : (∑ i ∈ range (b*X), F (a+i)) - (∑ i ∈ range (b*X), F i) =
      (∑ i ∈ range a, F (b*X+i)) - (∑ i ∈ range a, F (0+i)) := by
    simp only [zero_add]
    linarith only [h]
  rw [Real.norm_eq_abs, raw, raw, ← sub_div, hshift, hend, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (bound (b*X)) (bound 0))) (Nat.cast_nonneg _)

/-- Every fixed forward shift preserves the integral of a bounded observation. -/
theorem I_shift (u : Cut) (b : ℕ) {f : Obs} (hf : Bdd f) (a : ℕ) :
    I u b (fun X n => f X (n+a)) = I u b f := by
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique
    ((tendsto_I u b (hf.comp (fun n => n+a))).sub (tendsto_I u b hf))
    ((raw_shift_error b hf a).mono_left u.large)

/-- Division by d identifies its divisibility slice with the shorter grid. -/
theorem I_slice (u : Cut) (b : ℕ) (f : Obs) {d : ℕ} (hd : 0 < d) :
    I u (d*b) (fun X n => if d ∣ n then f X (n/d) else 0) = I u b f := by
  have he : raw (d*b) (fun X n => if d ∣ n then f X (n/d) else 0) = raw b f := by
    funext X
    rw [raw, raw, Swap.sum_dvd_div, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]
  unfold I
  rw [he]

/-- Dilation pulls an observation back from a divisibility slice. -/
theorem I_dilate (u : Cut) (b : ℕ) (f : Obs) {d : ℕ} (hd : 0 < d) :
    I u (d*b) (fun X n => if d ∣ n then f X n else 0) =
      I u b (fun X n => f X (d*n)) := by
  rw [← I_slice u b (fun X n => f X (d*n)) hd]
  apply I_congr
  intro X n _ _
  by_cases hn : d ∣ n
  · rw [ite_eq_left hn, ite_eq_left hn, Nat.mul_div_cancel' hn]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- Restricting the time coordinate to (0,a] shortens the integral. -/
theorem I_restrict (u : Cut) {a b : ℕ} (hab : a ≤ b) (f : Obs) :
    I u b (fun X n => if n ≤ a*X then f X n else 0) = I u a f := by
  have he : raw b (fun X n => if n ≤ a*X then f X n else 0) = raw a f := by
    funext X
    have ht : (range (b*X)).filter (fun i => i+1 ≤ a*X) = range (a*X) := by
      ext i
      rw [mem_filter, mem_range, mem_range]
      have := Nat.mul_le_mul_right X hab
      omega
    rw [raw, raw, ← sum_filter, ht]
  unfold I
  rw [he]

end ArrayChowla.Law
end
end

-- Chowla.Law.Residual
/-! # Testing the exterior residual -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

variable {u : Cut} {a b : ℕ} {f g : Obs} {δ ε t : ℝ}

theorem Fit.resid_le (hf : Fit u b f δ) (hg : Exterior {0} g) (t : ℝ) :
    2*t*resid u b f g ≤ t^2 * I u b (fun X n => (g X n)^2) + δ := by
  have h := hf.near _ (hf.ext.add (hg.map fun x => t*x))
  rw [loss_variation u b hf.ext.bdd hg.bdd] at h
  linarith

theorem Fit.abs_resid_le (hf : Fit u b f δ) (hg : Exterior {0} g)
    {C : ℝ} (hC : ∀ X n, |g X n| ≤ C) (ht : 0 < t) :
    |resid u b f g| ≤ (t^2 * (b * C^2) + δ) / (2*t) := by
  have h := I_mono u b hg.bdd.sq (bdd_const (C^2)) (fun X n => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC X n) _)
  rw [I_const] at h
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [le_div_iff₀ (by positivity : 0 < 2*t), mul_comm, ← abs_of_pos (by positivity : 0 < 2*t),
    ← abs_mul, abs_le]
  have hn := hf.resid_le hg (-t)
  rw [neg_sq] at hn
  constructor <;> linarith only [hn, hm, hf.resid_le hg t]

/-- The prediction at site a may be tested against any observation omitting a. -/
theorem Fit.test (hf : Fit u b f δ) (a : ℕ) (hg : Exterior {↑a} g)
    {C : ℝ} (hC : ∀ X n, |g X n| ≤ C) (ht : 0 < t) :
    |I u b (fun X n => (u.y X (n+a) - f X (n+a)) * g X n)| ≤
    (t^2 * (b * C^2) + δ) / (2*t) := by
  let w : Obs := fun X n => if a ≤ n then g X (n-a) else 0
  have hw : Exterior {0} w := by simpa [w] using hg.shiftSub a
  have hwC : ∀ X n, |w X n| ≤ C := by
    intro X n
    dsimp [w]
    split
    · exact hC _ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hC X n)
  have h := hf.abs_resid_le hw hwC ht
  unfold resid at h
  rw [← I_shift _ _ ((u.bdd_y.sub hf.ext.bdd).mul hw.bdd) a] at h
  simpa [w] using h

theorem Fit.unit_test (hf : Fit u b f (t^2)) (a : ℕ) (hg : Exterior {↑a} g)
    (hC : UnitBound g) (ht : 0 < t) :
    |I u b (fun X n => (u.y X (n+a) - f X (n+a)) * g X n)| ≤
    t * (b + 1) / 2 := by
  apply (hf.test a hg (C := 1) hC ht).trans
  exact le_of_eq (by field_simp)

end ArrayChowla.Law
end
end

-- Chowla.Law.Rounding
/-! # Odd quantization for the exterior tests

Only competitors and finitely many tested sites are quantized. The
distinguished letter and the least-square objective keep their real values.
-/
noncomputable section
open Finset
namespace ArrayChowla.Law

def lowerRound (δ x : ℝ) : ℝ :=
  (if x < 0 then (-1:ℝ) else 1) * (⌊|x|/δ⌋₊ * δ)

theorem lowerRound_neg (δ x : ℝ) : lowerRound δ (-x) = -lowerRound δ x := by
  unfold lowerRound
  rcases lt_trichotomy x 0 with h|h|h
  · simp [h,show ¬ -x < 0 by linarith]
  · simp [h]
  · simp [h, show ¬ x < 0 by linarith]

theorem lowerRound_bound {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |lowerRound δ x| ≤ |x| ∧ |x - lowerRound δ x| ≤ δ := by
  have h₁ := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity : 0 ≤ |x|/δ))
  have h₂ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|x|/δ))
  have h₃ : 0 ≤ (⌊|x|/δ⌋₊:ℝ)*δ := by positivity
  unfold lowerRound
  split
  next h =>
    rw [neg_one_mul, abs_neg, abs_of_nonneg h₃, sub_neg_eq_add,abs_le]
    rw [abs_of_neg h] at *
    exact ⟨h₁, by constructor <;> linarith⟩
  next h =>
    rw [one_mul,abs_of_nonneg h₃,abs_le]
    rw [abs_of_nonneg (le_of_not_gt h)] at *
    exact ⟨h₁, by constructor <;> linarith⟩

theorem Cut.rounded (u : Cut) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Obs, Query q ∧ UnitBound q ∧ ∀ X n, |u.y X n - q X n| ≤ δ := by
  let q : Obs := fun X n => lowerRound δ (u.y X n)
  refine ⟨q,⟨?_,?_⟩, fun X n => (lowerRound_bound hδ _).1.trans (u.unit X n),
    fun _ _ => (lowerRound_bound hδ _).2⟩
  · let I := range (⌊1/δ⌋₊+1)
    let S : Finset ℝ := {-1,1}
    refine ((S ×ˢ I).finite_toSet.image
      (fun v : ℝ × ℕ => v.1 * (v.2 * δ))).subset ?_
    rintro _ ⟨⟨X,n⟩,rfl⟩
    refine ⟨(if u.y X n < 0 then (-1:ℝ) else 1,⌊|u.y X n|/δ⌋₊),?_,rfl⟩
    refine mem_product.mpr ⟨by split <;> simp [S],mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (u.unit _ _) hδ.le)
  · intro d hd
    filter_upwards [u.scale d hd] with X hX n
    dsimp only [q]
    rw [hX n]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_L_eq hd) with h|h
    · rw [h, one_mul, one_mul]
    · rw [h, neg_one_mul, neg_one_mul,lowerRound_neg]

theorem prod_approx {s : Finset ℕ} {x y : ℕ → ℝ} {δ : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (he : ∀ i, |x i-y i| ≤ δ) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hs : |∏ j ∈ s, y j| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hy j)
    refine (abs_sub_le _ (x i * ∏ j ∈ s, y j) _).trans ?_
    rw [← mul_sub, ← sub_mul, abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hx _)).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) hs).trans (he _))

end ArrayChowla.Law
end

-- Chowla.Law.Products
/-! # Replacing a product of real letters by a product of exterior predictions

At each step the factors still awaiting replacement are distinct from the
tested site. The already replaced factors omit it by the difference-set
condition. This lets us use a single residual test per factor.
-/

noncomputable section
open Finset
noncomputable section
namespace ArrayChowla.Law

variable {u : Cut} {b : ℕ} {f g : Obs} {t : ℝ}

/-- Omitting all differences suffices for each shifted observation to omit
every tested site. -/
theorem Exterior.shift_of_differences {s : Finset ℕ}
    (hf : Exterior ((s ×ˢ s).image (fun p => (p.1 : ℚ) - p.2)) f) :
    ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i)) := by
  intro a ha i hi
  apply (hf.shift i).mono
  refine singleton_subset_iff.mpr (mem_image.mpr ⟨(a : ℚ) - i, ?_, sub_add_cancel _ _⟩)
  exact mem_image.mpr ⟨(a, i), mem_product.mpr ⟨ha, hi⟩, rfl⟩

theorem UnitBound.prod_shifts (hf : UnitBound f) (s : Finset ℕ) :
    UnitBound (fun X n => ∏ i ∈ s, f X (n+i)) := by
  intro X n
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf X _)

private theorem unit_mul (hf : UnitBound f) (hg : UnitBound g) :
    UnitBound (fun X n => f X n * g X n) := by
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans (hf X n)

/-- The unquantized real letters outside the predicted site can be used as
test factors. The exterior weight is approximated uniformly by finite queries. -/
theorem Fit.test_with_product (hf : Fit u b f (t^2)) (ht : 0 < t) (a : ℕ) (s : Finset ℕ)
    (ha : a ∉ s) (hg : UnitBound g) (hG : Exterior {↑a} g) :
    |I u b (fun X n => (u.y X (n+a) - f X (n+a)) * ((∏ i ∈ s, u.y X (n+i)) * g X n))| ≤
    t * (b + 1) / 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε/(2*(b:ℝ)*s.card+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,hqu,hqe⟩ := u.rounded hδ
  let W : Obs := fun X n => (∏ i ∈ s, q X (n+i)) * g X n
  have hW : UnitBound W := unit_mul (hqu.prod_shifts s) hg
  have hWE : Exterior {↑a} W := by
    apply Exterior.mul _ hG
    refine Exterior.prod s (F := fun i X n => q X (n+i)) ?_
    intro i hi
    have hia : i ≠ a := by rintro rfl; exact ha hi
    exact Exterior.signNat hq i (by simp [hia])
  let R : Obs := fun X n => u.y X (n+a) - f X (n+a)
  have hR : Bdd R := (u.bdd_y.comp (· + a)).sub (hf.bound.bdd.comp (· + a))
  have hU := unit_mul (u.unit_y.prod_shifts s) hg
  have h := hf.unit_test a hWE hW ht
  refine le_trans (b := _ + |I u b (fun X n => R X n * ((∏ i ∈ s, u.y X (n+i)) * g X n))
      - I u b (fun X n => R X n * W X n)|) ?_ (add_le_add h ?_)
  · rw [add_comm]
    exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  rw [← I_sub u b (hR.mul hU.bdd) (hR.mul hW.bdd)]
  refine (I_abs_bound u b (C := 2 * (s.card * δ)) ?_).trans ?_
  · intro X n
    dsimp only [W]
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
    have h₂ : |R X n| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (u.unit X _) (hf.bound X _)).trans (by norm_num))
    exact mul_le_mul h₂ ((mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans
      (prod_approx (s := s) (x := fun i => u.y X (n+i)) (y := fun i => q X (n+i))
        (fun _ => u.unit _ _) (fun _ => hqu _ _) (fun _ => hqe _ _))) (by positivity) (by norm_num)
  · have hδ' : δ * (2*(b:ℝ)*s.card+1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith only [hδ',hδ]

/-- The weight records earlier replacements and omits all sites still to be tested. -/
theorem Fit.weighted_products (hf : Fit u b f (t^2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i)))
    (hg : UnitBound g) (hG : ∀ a ∈ s, Exterior {↑a} g) :
    |I u b (fun X n => ((∏ a ∈ s, u.y X (n+a)) - (∏ a ∈ s, f X (n+a))) * g X n)| ≤
      s.card * (t * (b + 1) / 2) := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    let W : Obs := fun X n => (∏ i ∈ s, u.y X (n+i)) * g X n
    let G : Obs := fun X n => f X (n+a) * g X n
    have hW : UnitBound W := unit_mul (u.unit_y.prod_shifts s) hg
    have hG' : UnitBound G := unit_mul (f := fun X n => f X (n+a)) (fun X _ => hf.bound X _) hg
    have hGE : ∀ i ∈ s, Exterior {↑i} G := fun i hi =>
      (hE i (mem_insert_of_mem hi) a (mem_insert_self ..)).mul (hG i (mem_insert_of_mem hi))
    have hsub := ih (fun i hi j hj => hE i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) hG' hGE
    have h₁ := ((u.bdd_y.comp (· + a)).sub (hf.bound.bdd.comp (· + a))).mul hW.bdd
    have h₂ := ((u.unit_y.prod_shifts s).bdd.sub (hf.bound.prod_shifts s).bdd).mul hG'.bdd
    have he :
        (fun X n => ((∏ i ∈ insert a s, u.y X (n+i)) - (∏ i ∈ insert a s, f X (n+i))) * g X n) =
        (fun X n => (u.y X (n+a) - f X (n+a)) * W X n +
          ((∏ i ∈ s, u.y X (n+i)) - (∏ i ∈ s, f X (n+i))) * G X n) := by
      funext X n
      simp only [prod_insert ha, W, G]
      ring
    rw [he, I_add u b h₁ h₂, card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul, add_comm
      ((s.card : ℝ) * _)]
    exact (abs_add_le _ _).trans (add_le_add (hf.test_with_product ht a s ha hg (hG a (mem_insert_self ..))) hsub)

/-- The product replacement error is at most the sum of the single-site errors. -/
theorem Fit.products (hf : Fit u b f (t^2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i))) :
    |I u b (fun X n => ∏ a ∈ s, u.y X (n+a)) - I u b (fun X n => ∏ a ∈ s, f X (n+a))| ≤
      s.card * (t * (b + 1) / 2) := by
  rw [← I_sub u b (u.unit_y.prod_shifts s).bdd (hf.bound.prod_shifts s).bdd]
  simpa only [mul_one] using hf.weighted_products ht s hE (g := fun _ _ => 1)
    (fun _ _ => by simp) (fun _ _ => Exterior.const 1)

end ArrayChowla.Law
end
end

-- Chowla.Law.Band
/-! # Prime bands and sliding words -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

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

end ArrayChowla.Law
end
end

-- Chowla.Law.Covariance
/-! # Covariance of near-optimal exterior predictions

A competitor on a initialSegment or a divisibility slice can be used on the whole
interval by leaving the original predictor unchanged elsewhere. The change
in squared loss is therefore exactly the change on the smaller grid.
-/

noncomputable section
noncomputable section
namespace ArrayChowla.Law

variable {u : Cut} {a d b B : ℕ} {f g : Obs} {δ : ℝ}

private theorem loss_sub_eq (u : Cut) (b : ℕ) (hf : Bdd f) (hg : Bdd g) :
    loss u b f - loss u b g =
      I u b (fun X n => (u.y X n - f X n)^2 - (u.y X n - g X n)^2) :=
  (I_sub u b (u.bdd_y.sub hf).sq (u.bdd_y.sub hg).sq).symm

/-- A shorter initialSegment inherits the same absolute loss tolerance. -/
theorem Fit.restrict (hf : Fit u b f δ) (hab : a ≤ b) : Fit u a f δ := by
  refine ⟨hf.ext, hf.bound, ?_⟩
  intro g hg
  let k : Obs := fun X n => f X n + if n ≤ a*X then g X n - f X n else 0
  have hk : Exterior {0} k := hf.ext.add ((hg.sub hf.ext).restrict a)
  have e : loss u b f - loss u b k = loss u a f - loss u a g := by
    rw [loss_sub_eq u b hf.bound.bdd hk.bdd, loss_sub_eq u a hf.bound.bdd hg.bdd,
      ← I_restrict u hab]
    apply I_congr
    intro X n _ _
    by_cases hn : n ≤ a*X <;> simp [k, hn]
  linarith only [e, hf.near k hk]

private theorem sq_move_L (hd : 0 < d) (x y : ℝ) :
    (L d * x - y)^2 = (x - L d * y)^2 := by
  have h : L d * (L d * x - y) = x - L d * y := by
    rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul]
  rw [← h, mul_pow, L_sq hd, one_mul]

/-- Pullback from multiples of d, corrected by the Liouville sign, is a fit. -/
theorem Fit.dilate (hf : Fit u (d*b) f δ) (hd : 0 < d) :
    Fit u b (fun X n => L d * f X (d*n)) δ := by
  let F : Obs := fun X n => L d * f X (d*n)
  have hF : Exterior {0} F := (Exterior.const (L d)).mul (hf.ext.dilate hd)
  refine ⟨hF, ?_, ?_⟩
  · intro X n
    rw [abs_mul, abs_L_eq hd, one_mul]
    exact hf.bound X _
  intro g hg
  let k : Obs := fun X n => f X n +
    ((if d ∣ n then L d * g X (n/d) else 0) - (if d ∣ n then f X n else 0))
  have hk : Exterior {0} k :=
    hf.ext.add ((((Exterior.const (L d)).mul hg).divide hd).sub (hf.ext.restrictDvd hd))
  let D : Obs := fun X n => (u.y X n - f X n)^2 - (u.y X n - k X n)^2
  have e : loss u (d*b) f - loss u (d*b) k = loss u b F - loss u b g := by
    rw [loss_sub_eq u (d*b) hf.bound.bdd hk.bdd, loss_sub_eq u b hF.bdd hg.bdd]
    calc
      I u (d*b) D = I u (d*b) (fun X n => if d ∣ n then D X n else 0) := by
        apply I_congr
        intro X n _ _
        by_cases hn : d ∣ n <;> simp [hn, D, k]
      _ = I u b (fun X n => D X (d*n)) := I_dilate u b D hd
      _ = _ := by
        apply I_eventually
        filter_upwards [u.scale d hd] with X hX n
        have hk' : k X (d*n) = L d * g X n := by
          simp [k, Nat.mul_div_cancel_left _ hd]
        dsimp only [D, F]
        rw [hk', hX n, sq_move_L hd, ← mul_sub, mul_pow, L_sq hd, one_mul]
  change loss u b F ≤ loss u b g + δ
  linarith only [e, hf.near k hk]

/-- The discrepancy between a dilated fit and its signed value has squared
integral at most four times the loss tolerance throughout the common initialSegment. -/
theorem Fit.covariance (hf : Fit u B f δ) (hd : 0 < d) (hdb : d*b ≤ B) :
    sqerr u b (fun X n => f X (d*n)) (fun X n => L d * f X n) ≤ 4*δ := by
  have hb : b ≤ B := (Nat.le_mul_of_pos_left b hd).trans hdb
  calc
    _ = sqerr u b (fun X n => L d * f X (d*n)) f :=
      I_congr u b fun X n _ _ => (sq_move_L hd (f X (d*n)) (f X n)).symm
    _ ≤ 2 * (δ + δ) := ((hf.restrict hdb).dilate hd).sqerr_le (hf.restrict hb)
    _ = 4 * δ := by linarith

end ArrayChowla.Law
end
end

-- Chowla.Law.Jensen
/-! # Weighted finite Jensen transfer

The maximizing wave for a predicted word gives real supporting coefficients.
The difference-set hypothesis makes each coefficient available for testing
the prediction at its own site. Summing the resulting residual tests pays
once per site, independently of the number of candidate waves.
-/

noncomputable section

open Finset
noncomputable section
namespace ArrayChowla.Law

variable {D : Type*} [Fintype D] [Nonempty D] {H : ℕ}
variable {u : Cut} {b : ℕ} {V f g : Obs} {C t : ℝ}

/-- A weighted word on the sites from zero through `H-1`. -/
def waveWord (V f : Obs) (X n : ℕ) (i : Fin H) : ℝ :=
  V X (n + i.val) * f X (n + i.val)

/-- The largest absolute weighted wave sum, without dividing by the length. -/
def waveMax (W : D → Fin H → ℂ) (V f : Obs) : Obs := fun X n =>
  ‖waveSum (W (waveIndex W (waveWord V f X n))) (waveWord V f X n)‖

theorem waveMax_nonneg (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) :
    0 ≤ waveMax W V f X n :=
  norm_nonneg _

theorem norm_waveSum_le_waveMax (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) (d : D) :
    ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ ≤ waveMax W V f X n :=
  norm_le_waveIndex W (waveWord V f X n) d

theorem waveMax_le_iff (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) (A : ℝ) :
    waveMax W V f X n ≤ A ↔
    ∀ d, ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ ≤ A :=
  ⟨fun h d => (norm_waveSum_le_waveMax W V f X n d).trans h,
    fun h => h (waveIndex W (waveWord V f X n))⟩

/-- Real supporting coefficients with the weight included. -/
def waveTest (W : D → Fin H → ℂ) (V f : Obs) (i : Fin H) : Obs := fun X n =>
  V X (n + i.val) * selectedWave W (waveWord V f X n) i

theorem abs_waveTest_le (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f : Obs) (i : Fin H) (X n : ℕ) :
    |waveTest W V f i X n| ≤ |V X (n + i.val)| := by
  rw [waveTest, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((abs_selectedWave_le W (waveWord V f X n) i).trans (hW _ i))

private theorem waveTest_sum (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    ∑ i : Fin H, g X (n + i.val) * waveTest W V f i X n =
    ∑ i : Fin H, waveWord V g X n i * selectedWave W (waveWord V f X n) i := by
  refine sum_congr rfl fun i _ => ?_
  rw [waveTest, mul_left_comm, ← mul_assoc]
  rfl

theorem waveMax_eq_sum (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) :
    waveMax W V f X n = ∑ i : Fin H, f X (n + i.val) * waveTest W V f i X n := by
  rw [waveTest_sum, sum_mul_selectedWave_self]
  rfl

theorem abs_sum_waveTest_le (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    |∑ i : Fin H, g X (n + i.val) * waveTest W V f i X n| ≤ waveMax W V g X n := by
  rw [waveTest_sum]
  exact (abs_sum_mul_selectedWave_le W (waveWord V f X n) (waveWord V g X n)).trans
    (norm_waveSum_le_waveMax W V g X n _)

/-- A pointwise supporting inequality, with the optimizer chosen using `f` alone. -/
theorem waveMax_sub_le (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    waveMax W V f X n - waveMax W V g X n ≤
      ∑ i : Fin H, (f X (n + i.val) - g X (n + i.val)) * waveTest W V f i X n := by
  simp only [sub_mul, sum_sub_distrib]
  rw [waveMax_eq_sum W V f]
  exact sub_le_sub_left ((le_abs_self _).trans (abs_sum_waveTest_le W V f g X n)) _

theorem Bdd.waveTest (hV : Bdd V) (W : D → Fin H → ℂ) (f : Obs) (i : Fin H) :
    Bdd (waveTest W V f i) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun d => ‖W d i‖)).bddAbove
  exact (hV.comp (· + i.val)).mul (g := fun X n => selectedWave W (waveWord V f X n) i)
    ⟨C, fun X n => (abs_selectedWave_le W (waveWord V f X n) i).trans (hC ⟨_, rfl⟩)⟩

theorem Bdd.waveMax (hV : Bdd V) (hf : Bdd f) (W : D → Fin H → ℂ) :
    Bdd (waveMax W V f) := by
  rw [show Law.waveMax W V f =
    (fun X n => ∑ i : Fin H, f X (n + i.val) * Law.waveTest W V f i X n) from
      funext fun X => funext (waveMax_eq_sum W V f X)]
  exact bdd_sum univ (fun i X n => f X (n + i.val) * Law.waveTest W V f i X n)
    (fun i _ => (hf.comp (· + i.val)).mul (hV.waveTest W f i))

theorem waveMax_le_sum (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f : Obs) (X n : ℕ) :
    waveMax W V f X n ≤ ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val)| := by
  rw [waveMax_eq_sum]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_waveTest_le W hW V f i X n) (abs_nonneg _)

private theorem waveMax_sub_le_sum (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f g : Obs) (X n : ℕ) :
    waveMax W V f X n - waveMax W V g X n ≤
      ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val) - g X (n + i.val)| := by
  refine (waveMax_sub_le W V f g X n).trans (sum_le_sum fun i _ => (le_abs_self _).trans ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_waveTest_le W hW V f i X n) (abs_nonneg _)

/-- Weighted ℓ¹ stability for finite wave maxima. -/
theorem abs_waveMax_sub_le (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f g : Obs) (X n : ℕ) :
    |waveMax W V f X n - waveMax W V g X n| ≤
      ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val) - g X (n + i.val)| := by
  refine abs_le.mpr ⟨?_, waveMax_sub_le_sum W hW V f g X n⟩
  rw [neg_le, neg_sub]
  simpa only [abs_sub_comm (g X _) (f X _)] using waveMax_sub_le_sum W hW V g f X n

/-- Flipping every sign of a word preserves its maximum. -/
theorem waveMax_neg (W : D → Fin H → ℂ) (V f : Obs) :
    waveMax W V (fun X n => -f X n) = waveMax W V f := by
  funext X n
  have h (d : D) :
      ‖waveSum (W d) (fun i => V X (n + i.val) * -f X (n + i.val))‖ =
      ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ := by
    simp only [waveSum, mul_neg, Complex.ofReal_neg, neg_mul, sum_neg_distrib, norm_neg]
  apply le_antisymm
  · refine (waveMax_le_iff _ _ _ _ _ _).mpr fun d => ?_
    rw [h]
    exact norm_waveSum_le_waveMax W V f X n d
  · refine (waveMax_le_iff _ _ _ _ _ _).mpr fun d => ?_
    rw [← h]
    exact norm_waveSum_le_waveMax W V (fun X n => -f X n) X n d

/-- Stationarity reduces the integrated stability cost to one site. -/
theorem abs_I_waveMax_sub_le (u : Cut) (b : ℕ) (W : D → Fin H → ℂ)
    (hW : ∀ d i, ‖W d i‖ ≤ 1) (hV : Bdd V) (hf : Bdd f) (hg : Bdd g) :
    |I u b (waveMax W V f) - I u b (waveMax W V g)| ≤
      H * I u b (fun X n => |V X n| * |f X n - g X n|) := by
  let A : Obs := fun X n => |V X n| * |f X n - g X n|
  let T : Fin H → Obs := fun i X n => A X (n + i.val)
  have hA : Bdd A := hV.abs.mul (hf.sub hg).abs
  have hT : ∀ i ∈ univ, Bdd (T i) := fun i _ => hA.comp (· + i.val)
  have hdiff := (hV.waveMax hf W).sub (hV.waveMax hg W)
  rw [← I_sub u b (hV.waveMax hf W) (hV.waveMax hg W)]
  refine (abs_I_le u b hdiff).trans ((I_mono u b hdiff.abs (bdd_sum univ T hT)
    (abs_waveMax_sub_le W hW V f g)).trans ?_)
  rw [I_sum u b univ T hT]
  simp only [T, I_shift u b hA, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_rfl

/-- If the prediction omits all differences of sites, its supporting
coefficient at site `i` omits the sign queried at `i`. -/
theorem exterior_waveTest (W : D → Fin H → ℂ) (hV : Reads ∅ V)
    (hE : Exterior (((range H) ×ˢ (range H)).image (fun p => (p.1 : ℚ) - p.2)) f)
    (i : Fin H) : Exterior {↑i.val} (waveTest W V f i) := by
  have hshift (j : Fin H) : Exterior {(i.val : ℚ)} (fun X n => V X (n + j.val)) := by
    have hbase : Reads ∅ (fun X n => V X (n + j.val)) := by simpa using hV.shift j.val
    exact hbase.base
  have hword : ∀ j : Fin H, Exterior {↑i.val} (fun X n => waveWord V f X n j) :=
    fun j => (hshift j).mul (hE.shift_of_differences i.val (mem_range.mpr i.isLt)
      j.val (mem_range.mpr j.isLt))
  exact (hshift i).mul (Exterior.selected_wave_real hword W i)

/-- Transfer a weighted maximum to the signs. The residual cost is independent
of the number of waves. No positivity assumption on the weight is required. -/
theorem Fit.wave_jensen (hf : Fit u b f (t^2)) (ht : 0 < t) (W : D → Fin H → ℂ)
    (hW : ∀ d i, ‖W d i‖ ≤ 1) (hV : Reads ∅ V) (hC : ∀ X n, |V X n| ≤ C)
    (hE : Exterior (((range H) ×ˢ (range H)).image (fun p => (p.1 : ℚ) - p.2)) f) :
    I u b (waveMax W V f) ≤ I u b (waveMax W V u.y) +
      H * (t^2 * (b * C^2) + t^2) / (2*t) := by
  let R : Fin H → Obs := fun i X n =>
    (f X (n + i.val) - u.y X (n + i.val)) * waveTest W V f i X n
  have hR : ∀ i ∈ univ, Bdd (R i) := fun i _ =>
    ((hf.bound.bdd.comp (· + i.val)).sub (u.bdd_y.comp (· + i.val))).mul (hV.bdd.waveTest W f i)
  have htest (i : Fin H) : I u b (R i) ≤ (t^2 * (b * C^2) + t^2) / (2*t) := by
    have h := hf.test i.val (exterior_waveTest W hV hE i)
      (fun X n => (abs_waveTest_le W hW V f i X n).trans (hC X _)) ht
    have he : (fun X n => (u.y X (n + i.val) - f X (n + i.val)) * waveTest W V f i X n) =
        (fun X n => (-1) * R i X n) := by
      funext X n
      simp only [R, neg_one_mul, ← neg_mul, neg_sub]
    rw [he, I_const_mul u b _ (hR i (mem_univ i)), neg_one_mul, abs_neg] at h
    exact (le_abs_self _).trans h
  rw [add_comm, ← sub_le_iff_le_add, ← I_sub u b (hV.bdd.waveMax hf.bound.bdd W)
    (hV.bdd.waveMax u.bdd_y W)]
  refine (I_mono u b ((hV.bdd.waveMax hf.bound.bdd W).sub (hV.bdd.waveMax u.bdd_y W))
    (bdd_sum univ R hR) (waveMax_sub_le W V f u.y)).trans ?_
  rw [I_sum u b univ R hR]
  refine (sum_le_card_nsmul univ (fun i => I u b (R i))
    ((t^2 * (b * C^2) + t^2) / (2*t)) (fun i _ => htest i)).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]

end ArrayChowla.Law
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

namespace ArrayChowla.Sieve
open ArrayChowla.Law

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

end ArrayChowla.Sieve
end

-- Chowla.Rows.Flags
/-! # Finite prime flags for row weights -/

noncomputable section
open Finset
namespace ArrayChowla.Rows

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

end ArrayChowla.Rows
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
namespace ArrayChowla.Rows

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

end ArrayChowla.Rows
end
end

-- Chowla.Combine.Basic
/-! # Input to the combination of prime rows -/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace ArrayChowla.Combine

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

end ArrayChowla.Combine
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
namespace ArrayChowla.Combine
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

end ArrayChowla.Combine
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
namespace ArrayChowla.Combine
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

end ArrayChowla.Combine
end
end

-- Chowla.Combine.Score
/-! # Centered prime marks tested against earlier prime residues -/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace ArrayChowla.Combine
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

end ArrayChowla.Combine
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
namespace ArrayChowla.Combine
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

end ArrayChowla.Combine
end
end
