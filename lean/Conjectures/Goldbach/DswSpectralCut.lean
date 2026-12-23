import Mathlib
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalComplete

/- SPDX-License-Identifier: Apache-2.0
   The directed argument adapts the decomposition of
   OddtwinDoubleCuspCell.PortalMean and PortalMeanMarks
   (Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.),
   building on xiao-qiu-qiu's OddtwinSignedSieveProducts.Even.
   The Euler-factor and labelled partition conventions are those of
   DswCubic.ModelDecay and Char3UnsignedClosure01 in goldbach-proofs.

   We retain the directed empirical expression, use differences of affine
   weights on separated subrectangles, and control singletons by an exact
   fixed-degree unsigned convolution. A lower bound for the truncated
   Euler product then gives the requested finite, shift-uniform scale. -/

section
open scoped Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open DswCubicOT.ExactIdentities DswCubicOT.PolynomialPrimeLower
open DswCubicOT.DoubleEmptyUnsharedPrime
open Conjectures.Goldbach.DswCubic.ModelDecay

open DswCubicOT.WeightedBox DswCubicOT.Char3UnsignedAndGrid
open OddtwinFourMarginCellProof PortalMean FruitG1
open Conjectures.Goldbach.DswProp26Bridge
noncomputable section
namespace SpectralTransfer
variable {F : Type} [Field F] [Fintype F]

lemma degree_mass {d A X : ℝ} (hd : 1 ≤ d) (hm : d*A ≤ X) (hx : d+2 ≤ X) :
    A * (X-1)⁻¹ ≤ d⁻¹ + (d⁻¹ - (d+1)⁻¹) := by
  have hd0 : 0 < d := by linarith
  have hx0 : 0 < X-1 := by linarith
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ hx0).2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ d+1)]

lemma telescoping (y : ℕ) :
    (∑ d ∈ Icc 1 y, ((d:ℝ)⁻¹ - ((d:ℝ)+1)⁻¹)) = 1 - ((y:ℝ)+1)⁻¹ := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
    ring

lemma cutoff_floor {d q : ℕ} (hq : 3 ≤ q) (hd : 0 < d) :
    (d:ℝ)+2 ≤ (q:ℝ)^d := by
  have h : 2^d < q^d := Nat.pow_lt_pow_left (by omega) hd.ne'
  have h₂ := Nat.lt_two_pow_self (n := d)
  exact_mod_cast (show d+2 ≤ q^d by omega)

lemma euler_factor {X : ℝ} (hX : 1 < X) :
    (1-X⁻¹)⁻¹ ≤ Real.exp ((X-1)⁻¹) := by
  have h : 0 < X := by linarith
  have h' : 0 < X - 1 := by linarith
  rw [show (1-X⁻¹)⁻¹ = (X-1)⁻¹ + 1 by
    rw [show 1-X⁻¹ = (X-1)/X by field_simp, inv_div]
    field_simp
    ring]
  exact Real.add_one_le_exp _

/- The normalization compares the same Euler factors as DswCubic.ModelDecay,
   but requires the reverse inequality. Use degree fibres and reserve one
   telescoping term per degree to absorb the denominator correction. -/
lemma underlying (F : Type) [Field F] [Fintype F] (y : ℕ) :
    (smallMonicPrimes F y).image Subtype.val = smallPrimes y := by
  ext A
  constructor
  · rintro h
    obtain ⟨π, hπ, rfl⟩ := mem_image.mp h
    obtain ⟨Q, _, rfl⟩ := mem_image.mp hπ
    exact Q.2
  · intro h
    let Q : {P // P ∈ smallPrimes (F := F) y} := ⟨A,h⟩
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨Q, mem_attach _ _, rfl⟩, rfl⟩

lemma prime_norm (hq : 3 ≤ Fintype.card F) (π : MonicPrime F) :
    1 < (polyNorm F π.1 : ℝ) := by
  rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
  have := cutoff_floor hq π.2.2.natDegree_pos
  linarith [Nat.cast_nonneg (α := ℝ) π.1.natDegree]

lemma degree_sum (hq : 3 ≤ Fintype.card F) (y : ℕ) :
    ∑ π ∈ smallMonicPrimes F y, ((polyNorm F π.1 : ℝ) - 1)⁻¹ ≤
      2 + Real.log ((y : ℝ) + 1) := by
  let f := fun P : F[X] => ((polyNorm F P : ℝ) - 1)⁻¹
  have hdeg : ∀ p ∈ smallPrimes (F := F) y, p.natDegree ∈ Icc 1 y :=
    fun _ hp => mem_Icc.mpr ⟨(mem_smallPrimes.mp hp).2.1.natDegree_pos,
      (mem_smallPrimes.mp hp).2.2⟩
  have ht : ∑ d ∈ Icc 1 y, (d:ℝ)⁻¹ ≤ 1 + Real.log ((y:ℝ)+1) := by
    have h := harmonic_tail_le_one_add_log (show 0 < y+1 by omega)
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_succ] at h
    apply le_trans _ h
    exact sum_le_sum_of_subset_of_nonneg
      (fun d hd => mem_Ioc.mpr (by have := mem_Icc.mp hd; omega)) (by intros; positivity)
  change ∑ π ∈ smallMonicPrimes F y, f π.val ≤ _
  rw [← sum_image (f := f) (g := Subtype.val) (fun _ _ _ _ he => Subtype.ext he),
    underlying, ← sum_fiberwise_of_maps_to hdeg f]
  refine le_trans (b := ∑ d ∈ Icc 1 y, ((d:ℝ)⁻¹ + ((d:ℝ)⁻¹ - ((d:ℝ)+1)⁻¹))) ?_ ?_
  · refine sum_le_sum fun d hd => ?_
    obtain ⟨hd1,hdy⟩ := mem_Icc.mp hd
    have hf : {p ∈ smallPrimes (F := F) y | p.natDegree = d} =
        primesAtDegree (F := F) d := by
      ext P
      simp only [mem_filter, mem_smallPrimes, mem_primesAtDegree_iff]
      grind
    rw [hf]
    have hconst : ∀ P ∈ primesAtDegree (F := F) d,
        f P = ((Fintype.card F:ℝ)^d - 1)⁻¹ := by
      intro P hp
      obtain ⟨hm, hD, _⟩ := mem_primesAtDegree_iff.mp hp
      simp only [f, polyNorm, ite_eq_right hm.ne_zero, Nat.cast_pow, hD]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, card_primesAtDegree_eq_card_P]
    exact degree_mass (by exact_mod_cast hd1)
      (by exact_mod_cast (card_P_mul_deg_bounds hq hd1).1) (cutoff_floor hq hd1)
  · rw [sum_add_distrib, telescoping]
    linarith [show 0 ≤ ((y:ℝ)+1)⁻¹ by positivity]

lemma lower_norm (hq : 3 ≤ Fintype.card F) (y : ℕ) :
    1 ≤ (Real.exp 2 * ((y:ℝ)+1)) *
      (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) := by
  have hp : ∀ π : MonicPrime F, 0 < 1 - (polyNorm F π.1 : ℝ)⁻¹ :=
    fun π => sub_pos.mpr (inv_lt_one_of_one_lt₀ (prime_norm hq π))
  apply (inv_le_iff_one_le_mul₀ (prod_pos (fun π _ => hp π))).mp
  rw [← prod_inv_distrib]
  refine le_trans (prod_le_prod₀ (fun π _ => (inv_pos.mpr (hp π)).le)
    (fun π _ => euler_factor (prime_norm hq π))) ?_
  rw [← Real.exp_sum]
  apply le_trans (Real.exp_le_exp.mpr (degree_sum hq y))
  rw [Real.exp_add, Real.exp_log (by positivity)]

lemma separate (hq : 3 ≤ Fintype.card F) (y : ℕ) (h : F[X]) :
    roughDensity F y h =
      (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) ^ 2 *
        ∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π := by
  unfold roughDensity
  rw [← underlying F y, prod_image (fun _ _ _ _ e => Subtype.ext e), ← prod_pow,
    ← prod_mul_distrib]
  refine prod_congr rfl fun π _ => ?_
  have hp := prime_norm hq π
  unfold singularLocalFactor
  simp only [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow] at hp ⊢
  have h0 : (Fintype.card F:ℝ)^π.1.natDegree ≠ 0 := by linarith
  have h1 : (Fintype.card F:ℝ)^π.1.natDegree - 1 ≠ 0 := by linarith
  split_ifs <;> field_simp <;> ring

set_option maxHeartbeats 700000 in
lemma small_tail (hq : 3 ≤ Fintype.card F) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∀ᶠ n : ℕ in atTop, (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1/4 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (16 + 2 / κ) / κ)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn0
  have hn' := (div_lt_iff₀ hκ).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hp := cutoff_floor hq (show 0 < roughCutoff κ n + 1 by omega)
  rw [Nat.cast_add, Nat.cast_one] at hp
  have hc : κ * n < (roughCutoff κ n : ℝ)+1 := by
    rw [roughCutoff_eq_floor hκ1 hn0]; exact Nat.lt_floor_add_one _
  apply (div_le_iff₀ (show (0:ℝ) < (Fintype.card F:ℝ) ^ (roughCutoff κ n + 1) by positivity)).2
  linarith

def transfer : ℝ := 2 * (Real.exp 2)^2

lemma normalization (hq : 3 ≤ Fintype.card F) {κ : ℝ} (hκ : 0 < κ) (hk : κ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Fˣ) (h : F[X]), h ∈ admissibleShift F n s →
      singularSeries F h ≤ transfer * ((roughCutoff κ n : ℝ)+1)^2 *
        roughDensity F (roughCutoff κ n) h := by
  filter_upwards [small_tail hq hκ hk, eventually_gt_atTop 0] with n ht hn s h hh
  let y := roughCutoff κ n
  let A := ∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π
  let B := ∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)
  have posS := singularSeries_pos F (by omega) hh.1
  have hr := singularSeries_trunc_ratio_sub_one_le hq hκ hk hn hh (ht.trans (by norm_num))
  rw [mul_div_assoc] at hr
  have hA : 1/2 ≤ A / singularSeries F h := by
    have hstep := (abs_le.mp (hr.trans
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)))).1
    change -(2*(1/4)) ≤ A / singularSeries F h - 1 at hstep
    linarith
  have hS : singularSeries F h ≤ 2 * A := by
    linarith only [(le_div_iff₀ posS).mp hA]
  have hB : (1:ℝ) ≤ (Real.exp 2 * ((y:ℝ)+1) * B)^2 :=
    one_le_pow₀ (lower_norm hq y)
  rw [separate hq]
  apply hS.trans
  calc
    2 * A ≤ (Real.exp 2 * ((y:ℝ)+1) * B)^2 * (2 * A) :=
      le_mul_of_one_le_left (posS.le.trans hS) hB
    _ = transfer * ((y:ℝ)+1)^2 * (B^2 * A) := by unfold transfer; ring

abbrev MarkFn := ℕ → Multiset ℕ → ℝ

def Emp (F : Type) [Field F] [Fintype F] (f g : MarkFn) :=
  VanishesUniformly (F := F) (fun κ n s h => empiricalPairMeasure F κ n s h (f n) (g n))

variable {f g p : MarkFn}

lemma Emp.swap (h : Emp F f g) : Emp F g f := by
  intro ε he
  obtain ⟨k,hk,H⟩ := h ε he
  refine ⟨k,hk, fun κ hp hl => ?_⟩
  filter_upwards [H κ hp hl] with n hn s a ha
  have hsw := directedRoughDiscrepancy_swap F (κ := κ) ha (f n) (g n)
  unfold directedRoughDiscrepancy at hsw
  rw [mul_comm (modelMeasure κ n (g n))] at hsw
  rw [sub_left_inj.mp hsw]
  exact hn s⁻¹ _ (invShift_admissible F ha)

lemma Emp.add (hf : Emp F f g) (hp : Emp F p g) : Emp F (f+p) g := by
  change Emp F (fun n m => f n m + p n m) g
  simp only [Emp, empiricalPairMeasure_add_left] at *
  exact vanishes_add' hf hp

lemma Emp.sub (hf : Emp F f g) (hp : Emp F p g) : Emp F (f-p) g := by
  have hneg : Emp F (-p) g := by
    intro ε he
    obtain ⟨k,hk,H⟩ := hp ε he
    refine ⟨k,hk, fun κ hκ hl => ?_⟩
    filter_upwards [H κ hκ hl] with n hn s a ha
    have eq : (-p) n = fun m => (-1:ℝ) * p n m := by ext; simp
    rw [eq, empiricalPairMeasure_const_mul_left, neg_one_mul, abs_neg]
    exact hn s a ha
  rw [sub_eq_add_neg]
  exact hf.add hneg

lemma Emp.of_discrepancy
    (h : VanishesUniformly (F := F) (fun κ n s a =>
      directedRoughDiscrepancy F κ n s a (f n) (g n)))
    (hm : VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (f n) * modelMeasure κ n (g n))) : Emp F f g := by
  simpa only [Emp, directedRoughDiscrepancy, sub_add_cancel] using vanishes_add' h hm

def box (a b c : ℝ) : MarkFn := fun n => ZcBox n a b c

lemma box_scaled (a b c : ℝ) (n : ℕ) : box a b c n = MinimalCell.scaledA a b c n := by
  funext m
  simp only [box, ZcBox, MinimalCell.scaledA, div_one]
  rfl

lemma box_bound {a b c : ℝ} (ha : 0 < a) (hb : b < 1/2) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (m : Multiset ℕ) : |box a b c n m| ≤ (2:ℝ)^m.card := by
  rw [box_scaled]
  exact MinimalCell.scaled_A_bound a b ha hb n c hc.1 hc.2 m

/- Use the unsigned head of PortalMean, keeping the second variable signed.
   Third-order decay in the cutoff suffices against either sign of the head. -/
lemma plain_emp (hq : 3 ≤ Fintype.card F) {a b l e c d : ℝ}
    (ha : 0 < a) (hb : b < 1/2) (hl : 0 < l) (hle : l < e) (he : e < 1/2)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    Emp F (plain l e c) (box a b d) := by
  apply Emp.of_discrepancy
  · have hhead (n : ℕ) : multiMark n e (signedHead l e c n) = plain l e c n :=
      funext (plain_expansion c l e n)
    simp only [← hhead]
    exact vanishes_weighted hq (B := 1) (C₁ := 0) (C₂ := 1) (hl.trans hle).le he
      zero_le_one le_rfl zero_le_one (fun _ => signedHead l e c)
      (fun _ n m => signedHead_bound c hc hl he n m _)
      (fun _ n m => signedHead_bound c hc hl he n m _) (box a b d)
      (fun n _ m _ _ => by simpa using box_bound ha hb hd n m)
  · intro ε hε
    obtain ⟨A,hA,k,hk,H⟩ := abs_modelMeasure_ZRawType_le (by norm_num : (0:ℝ) < 1/2)
      (Set.Ico a b) (MinimalCell.w d) (fun t ht => by linarith only [ht.2,hb])
      (fun _ ht => MinimalCell.w_le ha hb hd.1 hd.2 ht) 3
    refine ⟨min (min k (1/2)) (ε/(3*A)), by positivity, fun κ hp hu => ?_⟩
    simp only [le_min_iff] at hu
    have hκ : κ < 1 := by linarith only [hu.1.2]
    filter_upwards [H κ hp hu.1.1, eventually_gt_atTop 0] with n hn h0 s h _
    have ht := MovingLow.model_bound hp hκ h0 _ (plain_bound c hc hl he n)
    rw [abs_mul, box_scaled, MinimalCell.aeq]
    apply (mul_le_mul ht hn (abs_nonneg _) (by positivity)).trans
    rw [show 3 * (κ⁻¹)^2 * (A * κ^3) = κ*(3*A) by field_simp]
    exact (le_div_iff₀ (by positivity : 0 < 3*A)).mp hu.2

open FruitG1.Dispersion FruitG1.Average Conjectures.Goldbach.DswProp26Analytic

/- Directed version of the short rectangle. The extra unsigned term
   cancels before averaging over the two orientations of the affine pair. -/
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 6000 in
lemma short_box (hq : 3 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) {a b l e c d : ℝ}
    (ha : 1/3 ≤ a) (hab : a < b) (hgap : 2*b < a+l) (hle : l < e) (he : e ≤ 19/40)
    (hw : 3 < 2*a + 5*l) (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    Emp F (box l e c) (box a b d) := by
  let r := 1 - (a+l)/2 - b
  have hr : 0 < r := by unfold r; linarith
  have hm : 1-a-l < r := by unfold r; linarith
  have hl : 1/3 < l := by linarith
  have hbl : b < l := by linarith
  have he' : e < 1/2 := by linarith
  have ha' : 0 < a := by linarith
  have hb' : b < 1/2 := by linarith
  have hl' : 0 < l := by linarith
  have H : Emp F (dropped r l e c) (box a b d) := by
    simp only [Emp, box_scaled, ← MinimalCell.raw_bridge]
    exact FruitG1.Even.low_emp F ho a b r ha' hab hb' hr
      (by unfold r; linarith) (by unfold r; linarith) (dropped r l e c)
      (dropped_bound c hc hl' he' r) (dropped_zero c r l e) d hd.1 hd.2
  have J : Emp F (fun n => PortalMean.evenMark r n l e c) (box a b d) := by
    obtain ⟨ψ,hψ⟩ := exists_nontrivial_addChar (F := F) (ringChar F)
    have inp : FruitG1.Long.Input F := fun _ hx _ hz => LeftGain.left_bound hx hz
    have amp := FruitG1.Long.amplitude_of_left ho hψ inp hbl he hm hw
    have hb : b ≤ 19/40 := by linarith
    have ready := mean_ready hψ hb he (wave_ready hr (by linarith) hm amp)
    exact FruitG1.Even.normalize hq _ _ (fun _ hε => emp_bound F hq ha hb hl he hc hd ready hε)
  have eq : box l e c = dropped r l e c + ((fun n => PortalMean.evenMark r n l e c) +
      (fun n => PortalMean.evenMark r n l e c) : MarkFn) - plain l e c := by
    funext n m
    simp only [Pi.sub_apply, Pi.add_apply, box]
    linarith only [balance c he' r l n m]
  rw [eq]
  exact (H.add (J.add J)).sub (plain_emp hq ha' hb' hl' hle he' hc hd)

def signed (I : Set ℝ) : MarkFn := fun n => ZRawType n I (fun _ => 1)

lemma unit_weight (a b : ℝ) (hb : b < 1/2) :
    signed (Set.Ico a b) = box a b 0 - box a b 1 := by
  funext n m
  simp only [Pi.sub_apply, box_scaled, MinimalCell.aeq, signed, ZRawType, ZRaw]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  split
  next ht =>
    rw [MinimalCell.w, MinimalCell.w, ite_eq_right (ne_of_lt (ht.2.trans hb))]
    ring
  next => simp

lemma half_open (hq : 3 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) {a b l e : ℝ}
    (ha : 1/3 ≤ a) (hab : a < b) (hbl : b < l) (hle : l < e) (he : e ≤ 19/40)
    (hw : 3 < 2*a + 5*l) :
    Emp F (signed (Set.Ico l e)) (signed (Set.Ico a b)) := by
  apply Reduction.split_interval (fun x y => Emp F (signed (Set.Ico l e)) (signed (Set.Ico x y)))
    hab (show 0 < (l-b)/2 by linarith)
  · intro x y z hxy hyz H J
    have h : signed (Set.Ico x z) = signed (Set.Ico x y) + signed (Set.Ico y z) := by
      funext n m
      exact ZRaw_Ico_split (partWeight n m) (fun _ => 1) hxy.le hyz.le
    rw [h]
    exact (H.swap.add J.swap).swap
  · intro x y hx hxy hy hw'
    have step := fun {c d : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) =>
      short_box hq ho (ha.trans hx) hxy (by linarith) hle he (by linarith) hc hd
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    rw [unit_weight l e (by linarith), unit_weight x y (by linarith)]
    exact (((step h0 h0).sub (step h1 h0)).swap.sub
      ((step h0 h1).sub (step h1 h1)).swap).swap

/- A labelled subset of total degree k and its complement give an exact
   product of two rough partition masses. In particular the endpoints of
   the closed intervals cost only O(1/n) at each fixed cutoff ratio. -/
def degrees {m : Multiset ℕ} (S : Finset ↥(partLabels m)) : Multiset ℕ :=
  S.val.map fun x => x.1.1

lemma degrees_le {m : Multiset ℕ} (S : Finset ↥(partLabels m)) : degrees S ≤ m :=
  (Multiset.map_le_map (f := fun x : ↥(partLabels m) => x.1.1)
    (Finset.val_le_iff.mpr (Finset.subset_univ S))).trans_eq (mLabels_map_fst m)

lemma degrees_mass (n : ℕ) {m : Multiset ℕ} (S : Finset ↥(partLabels m)) :
    mass (partWeight n m) S = ((degrees S).sum : ℝ) / n := by
  change mass (partWeight n m) S = ((∑ x ∈ S, x.val.1 : ℕ) : ℝ) / n
  simp only [DswCubicOT.Mark.mass, partWeight, Nat.cast_sum, sum_div]

def countDeg (k : ℕ) (m : Multiset ℕ) : ℝ :=
  ((univ.filter fun S : Finset ↥(partLabels m) => (degrees S).sum = k).card : ℝ)

lemma count_disintegrate {n y : ℕ} {m : Nat.Partition n} (hm : m ∈ roughPartitions n y)
    (k : ℕ) :
    partitionWeight m.parts * countDeg k m.parts =
      ∑ p ∈ roughPartitions k y, if p.parts ≤ m.parts
        then partitionWeight p.parts * partitionWeight (m.parts - p.parts) else 0 := by
  let s := univ.filter fun S : Finset ↥(partLabels m.parts) => (degrees S).sum = k
  have hmap : Set.MapsTo (degrees (m := m.parts)) (↑s) (↑((roughPartitions k y).image Nat.Partition.parts)) := by
    intro S hS
    have he := degrees_le S
    let p : Nat.Partition k := ⟨degrees S, fun hi =>
      m.parts_pos (Multiset.mem_of_le he hi), (mem_filter.mp hS).2⟩
    exact mem_image.mpr ⟨p, mem_roughPartitions.mpr (fun j hj =>
      mem_roughPartitions.mp hm j (Multiset.mem_of_le he hj)), rfl⟩
  change partitionWeight m.parts * (s.card : ℝ) = _
  rw [card_eq_sum_card_fiberwise hmap, sum_image (fun _ _ _ _ h => Nat.Partition.ext h),
    Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hs : s.filter (fun S => degrees S = p.parts) =
      univ.filter (fun S : Finset ↥(partLabels m.parts) => degrees S = p.parts) := by
    ext S
    simp only [s,mem_filter,mem_univ,true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h,p.parts_sum], h⟩⟩
  rw [hs]
  split
  next hp =>
    unfold degrees
    rw [card_subsets_with_multiset _ _ hp, mul_comm]
    exact multisetChoose_mul_partitionWeight hp
  next hp =>
    have hzero : (univ.filter (fun S : Finset ↥(partLabels m.parts) =>
        degrees S = p.parts)) = ∅ := by
      refine eq_empty_of_forall_notMem fun S hS => hp ?_
      rw [← (mem_filter.mp hS).2]
      exact degrees_le S
    rw [hzero,card_empty,Nat.cast_zero,mul_zero]

lemma residual_sum {n k y : ℕ} (hk : k ≤ n) {p : Nat.Partition k}
    (hp : p ∈ roughPartitions k y) :
    (∑ m ∈ roughPartitions n y, if p.parts ≤ m.parts
        then partitionWeight p.parts * partitionWeight (m.parts - p.parts) else 0) =
      partitionWeight p.parts * roughMass (n-k) y := by
  unfold roughMass
  rw [mul_sum, ← sum_filter]
  let join : Nat.Partition (n-k) → Nat.Partition n := fun r =>
    ⟨r.parts + p.parts, fun hi => (Multiset.mem_add.mp hi).elim
      (fun hj => r.parts_pos hj) (fun hj => p.parts_pos hj),
      by rw [Multiset.sum_add, r.parts_sum, p.parts_sum, Nat.sub_add_cancel hk]⟩
  symm
  apply sum_bij (fun r _ => join r)
  · intro r hr
    refine mem_filter.mpr ⟨mem_roughPartitions.mpr ?_, Multiset.le_add_left _ _⟩
    exact fun j hj => (Multiset.mem_add.mp hj).elim
      (mem_roughPartitions.mp hr j) (mem_roughPartitions.mp hp j)
  · intro r _ t _ h
    exact Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts h :
      r.parts + p.parts = t.parts + p.parts))
  · intro m hm
    obtain ⟨hm',he⟩ := mem_filter.mp hm
    let d := m.parts - p.parts
    have hd : d.sum = n-k := by
      have eq := congrArg Multiset.sum (Multiset.sub_add_cancel he)
      rw [Multiset.sum_add,p.parts_sum,m.parts_sum] at eq
      unfold d
      omega
    have hl : d ≤ m.parts := Multiset.sub_le_self _ _
    let r : Nat.Partition (n-k) := ⟨d, fun hi => m.parts_pos (Multiset.mem_of_le hl hi), hd⟩
    exact ⟨r, mem_roughPartitions.mpr (fun j hj =>
      mem_roughPartitions.mp hm' j (Multiset.mem_of_le hl hj)),
      Nat.Partition.ext (Multiset.sub_add_cancel he)⟩
  · intro r _
    simp only [join, Multiset.add_sub_cancel_right]

lemma model_count {k n : ℕ} (hk : k ≤ n) (κ : ℝ) :
    modelMeasure κ n (countDeg k) = (n:ℝ) *
      (roughMass k (roughCutoff κ n) * roughMass (n-k) (roughCutoff κ n)) := by
  let y := roughCutoff κ n
  unfold modelMeasure
  simp only [lambdaWeight_eq_mul_partitionWeight, mul_assoc]
  rw [← mul_sum]
  congr 1
  rw [sum_congr rfl (fun m hm => count_disintegrate hm k), sum_comm]
  conv_rhs => lhs; unfold roughMass
  rw [sum_mul]
  exact sum_congr rfl (fun p hp => residual_sum hk hp)

def hit (x : ℝ) : MarkFn := fun n m =>
  ∑ S : Finset ↥(partLabels m), if mass (partWeight n m) S = x then (1:ℝ) else 0

lemma abs_signed (I : Set ℝ) (n : ℕ) (m : Multiset ℕ) :
    |signed I n m| ≤ (2:ℝ)^m.card := by
  unfold signed ZRawType ZRaw
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _S : Finset ↥(partLabels m), (1:ℝ))
  · refine sum_le_sum fun S _ => ?_
    split <;> simp [mobiusSign]
  · simp [Fintype.card_finset, card_partLabels]

lemma abs_point (x : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |signed {x} n m| ≤ hit x n m := by
  unfold signed ZRawType ZRaw hit
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun S _ => ?_
  simp only [Set.mem_singleton_iff]
  split <;> simp [mobiusSign]

def pointWeight (x : ℝ) (n : ℕ) (d : Multiset ℕ) : ℝ :=
  if (d.sum:ℝ) / n = x then (-1:ℝ)^d.card else 0

lemma weight_le (x : ℝ) (n : ℕ) (d : Multiset ℕ) (k : ℕ) :
    |pointWeight x n d| ≤ 1 * (8:ℝ)^k := by
  unfold pointWeight
  split
  · simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact one_le_pow₀ (by norm_num)
  · simp only [abs_zero]; positivity

lemma hit_weight (x : ℝ) (n : ℕ) : multiMark n x (pointWeight x n) = hit x n := by
  funext m
  refine sum_congr rfl fun S _ => ?_
  change (if mass (partWeight n m) S ≤ x then
    (-1:ℝ)^S.card * pointWeight x n (degrees S) else 0) = _
  have he : (degrees S).card = S.card := Multiset.card_map _ _
  simp only [pointWeight, degrees_mass, he]
  by_cases h : ((degrees S).sum : ℝ) / n = x
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h.le, ← mul_pow]
    norm_num
  · simp only [ite_eq_right h, mul_zero, ite_self]

lemma point_bound {x κ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hk : 0 < κ) (hk1 : κ < 1)
    {n : ℕ} (hn : 0 < n) :
    |modelMeasure κ n (hit x n)| ≤ 1 / (κ^2 * n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  by_cases he : ∃ k : ℕ, (k:ℝ)/n = x
  · obtain ⟨k,hk'⟩ := he
    have hk0 : 0 < k := by
      have : (0:ℝ) < k := (div_pos_iff_of_pos_right hn').mp (hx.trans_eq hk'.symm)
      exact_mod_cast this
    have hkn : k < n := by
      have hlt := (div_lt_iff₀ hn').mp (hk'.trans_lt hx1)
      rw [one_mul] at hlt
      exact_mod_cast hlt
    have heq : hit x n = countDeg k := by
      funext m
      simp only [hit, degrees_mass, ← hk', div_left_inj' hn'.ne', Nat.cast_inj,
        countDeg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [heq, model_count hkn.le, abs_of_nonneg (mul_nonneg hn'.le
      (mul_nonneg (roughMass_nonneg _ _) (roughMass_nonneg _ _)))]
    have hm (j : ℕ) (hj : 1 ≤ j) : roughMass j (roughCutoff κ n) ≤ (κ*n)⁻¹ := by
      apply (roughMass_le_inv_succ _ _ hj).trans
      rw [roughCutoff_eq_floor hk1 hn]
      exact inv_anti₀ (by positivity) (Nat.lt_floor_add_one (κ*n)).le
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul (hm k hk0) (hm (n-k) (by omega)) (roughMass_nonneg _ _) (by positivity)) hn'.le).trans
    exact le_of_eq (by field_simp)
  · push Not at he
    simp only [modelMeasure, hit, degrees_mass, ite_eq_right (he _), sum_const_zero, mul_zero, abs_zero]
    positivity

lemma dominated (hq : 3 ≤ Fintype.card F) (x : ℝ) (I : Set ℝ)
    (H : Emp F (hit x) (fun n m => |signed I n m|)) :
    Emp F (signed {x}) (signed I) := by
  intro ε he
  obtain ⟨k,hk,K⟩ := H ε he
  refine ⟨k,hk,fun κ hp hu => ?_⟩
  filter_upwards [K κ hp hu] with n hn s h hh
  apply le_trans _ (hn s h hh)
  apply le_trans _ (le_abs_self _)
  have hs : 0 < singularSeries F h := singularSeries_pos F (by omega) hh.1
  rw [empiricalPairMeasure, empiricalPairMeasure, abs_mul,
    abs_of_nonneg (show 0 ≤ (n:ℝ)^2 / ((Fintype.card F:ℝ)^n * singularSeries F h) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold pairSum
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun A _ => ?_
  dsimp only
  split
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_point _ _ _) (abs_nonneg _)
  · simp

lemma point_emp (hq : 3 ≤ Fintype.card F) {x : ℝ} (hx : 0 < x) (hx' : x < 1/2)
    (I : Set ℝ) : Emp F (signed {x}) (signed I) := by
  apply dominated hq
  apply Emp.of_discrepancy
  · have h := vanishes_weighted hq (B := 1) (C₁ := 0) (C₂ := 1) hx.le hx'
      zero_le_one le_rfl zero_le_one (fun _ => pointWeight x)
      (fun _ n m => weight_le x n m _) (fun _ n m => weight_le x n m _)
      (fun n m => |signed I n m|) (fun n _ m _ _ => by
        rw [abs_abs,zero_add,one_mul]; exact abs_signed I n m)
    simpa only [hit_weight] using h
  · intro ε he
    refine ⟨1/2, by norm_num, fun κ hp hu => ?_⟩
    have hk : κ < 1 := by linarith
    obtain ⟨N,hN⟩ := exists_nat_gt ((3*κ⁻¹^2)/(ε*κ^2))
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hN' hn s h _
    have hl := (div_le_iff₀ (by positivity : 0 < ε*κ^2)).mp
      (hN.le.trans (Nat.cast_le.mpr hN'))
    have hmodel := MovingLow.model_bound hp hk hn (fun m => |signed I n m|)
      (fun m => by rw [abs_abs]; exact abs_signed _ _ _)
    rw [abs_mul]
    apply (mul_le_mul (point_bound hx (by linarith) hp hk hn) hmodel
      (abs_nonneg _) (by positivity)).trans
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    convert hl using 1
    ring

lemma close_interval {a b : ℝ} (hab : a ≤ b) :
    signed (Set.Icc a b) = signed (Set.Ico a b) + signed {b} := by
  funext n m
  simp only [Pi.add_apply,signed,ZRawType,ZRaw,← sum_add_distrib,
    Set.mem_Icc, Set.mem_Ico, Set.mem_singleton_iff]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp_all only [zero_add,add_zero] <;> grind

lemma closed_emp (hq : 3 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) {a b l e : ℝ}
    (ha : 1/3 ≤ a) (hab : a < b) (hbl : b < l) (hle : l < e) (he : e ≤ 19/40)
    (hw : 3 < 2*a + 5*l) :
    Emp F (signed (Set.Icc l e)) (signed (Set.Icc a b)) := by
  rw [close_interval hle.le]
  apply Emp.add _ (point_emp hq (by linarith) (by linarith) _)
  rw [close_interval hab.le]
  exact ((half_open hq ho ha hab hbl hle he hw).swap.add
    (point_emp hq (by linarith) (by linarith) _)).swap

def cut (n : ℕ) (a b : ℝ) (A : F[X]) : ℂ :=
  ∑ D ∈ (dswUpto F n).filter (fun D => D ∣ A ∧
      a * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ b * n),
    (if 2 * D.natDegree = n then (1/2:ℂ) else 1) *
      (-1:ℂ) ^ (normalizedFactors (A / D)).card

lemma cut_eq {n : ℕ} (hn : 0 < n) {a b : ℝ} (hb : b < 1/2) {A : F[X]}
    (hm : A ∈ DswCubicOT.M F n) (hs : Squarefree A) :
    cut n a b A = (signed (Set.Icc a b) n (AsymmetricRough.factorDegreeType A) : ℂ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have eq : (dswUpto F n).filter (fun D => D ∣ A ∧
        a * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ b * n) =
      (squarefreeMonicDivisors A).filter
        (fun D => (D.natDegree:ℝ) / n ∈ Set.Icc a b) := by
    ext D
    simp only [mem_filter, mem_dswUpto_iff, mem_squarefreeMonicDivisors hs,
      Set.mem_Icc, le_div_iff₀ hn', div_le_iff₀ hn']
    constructor
    · exact fun h => ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩
    · rintro ⟨⟨hD,hdiv⟩,hx⟩
      exact ⟨⟨hD, (natDegree_le_of_dvd hdiv hm.1.ne_zero).trans_eq hm.2⟩,hdiv,hx⟩
  unfold cut signed
  rw [eq, ZRawType_factorDegreeType_eq hm.1 hs, sum_filter, Complex.ofReal_sum]
  refine sum_congr rfl fun D hD => ?_
  by_cases hx : (D.natDegree:ℝ) / n ∈ Set.Icc a b
  case neg => simp only [ite_eq_right hx, Complex.ofReal_zero]
  simp only [ite_eq_left hx]
  have hD' := hx.2
  have hne : 2 * D.natDegree ≠ n := by
    intro h
    have heq : (2:ℝ) * D.natDegree = n := by exact_mod_cast h
    linarith only [(div_le_iff₀ hn').mp hD', mul_lt_mul_of_pos_right hb hn', heq]
  simp only [ite_eq_right hne, one_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

lemma density_eq (F : Type) [Field F] [Fintype F] (y : ℕ) (h : F[X]) :
    roughDensity F y h = dswDensity F y h := by
  have eq : smallPrimes (F := F) y = (dswUpto F y).filter Irreducible := by
    ext P
    rw [mem_smallPrimes, mem_filter, mem_dswUpto_iff]
    tauto
  unfold roughDensity dswDensity
  rw [eq]

lemma inherits {n y : ℕ} {A B : F[X]} (hm : A ∈ DswCubicOT.M F n) (hd : A ∣ B)
    (h : dswRough F y B) : A ∈ DswCubicOT.Rough F n y := by
  refine ⟨hm, h.1.squarefree_of_dvd hd, ?_⟩
  intro P hp hPA
  exact lt_of_not_ge (fun le =>
    h.2 P (mem_dswUpto_iff.mpr ⟨hp.1,le⟩) hp.2 (hPA.trans hd))

lemma rough_iff {n y : ℕ} {A B : F[X]} (ha : A ∈ DswCubicOT.M F n)
    (hb : B ∈ DswCubicOT.M F n) :
    dswRough F y (A*B) ↔ A ∈ DswCubicOT.Rough F n y ∧
      B ∈ DswCubicOT.Rough F n y ∧ Squarefree (A*B) := by
  refine ⟨fun h => ⟨inherits ha (dvd_mul_right _ _) h,
    inherits hb (dvd_mul_left _ _) h,h.1⟩, ?_⟩
  rintro ⟨hx,hy,hs⟩
  refine ⟨hs,fun P hP hi hd => ?_⟩
  obtain ⟨hm,hl⟩ := mem_dswUpto_iff.mp hP
  exact hl.not_gt ((hi.prime.dvd_mul.mp hd).elim (hx.2.2 P ⟨hm,hi⟩) (hy.2.2 P ⟨hm,hi⟩))

def total (n y : ℕ) (s : Fˣ) (h : F[X]) (a b l e : ℝ) : ℂ :=
  ∑ A ∈ dswM F n,
    let B := C (s:F) * A + h
    if dswRough F y (A*B) then cut n l e A * cut n a b B else 0

set_option maxHeartbeats 800000 in
lemma total_eq {n y : ℕ} {s : Fˣ} {h : F[X]} {a b l e : ℝ} (hn : 0 < n)
    (hb : b < 1/2) (he : e < 1/2) (hh : h ∈ admissibleShift F n s) :
    total n y s h a b l e =
      (pairSum n y y s h (fun A B =>
        signed (Set.Icc l e) n (AsymmetricRough.factorDegreeType A) *
        signed (Set.Icc a b) n (AsymmetricRough.factorDegreeType B)) : ℂ) := by
  unfold total pairSum
  rw [Complex.ofReal_sum]
  symm
  refine sum_bij (fun (A : DswCubicOT.M F n) _ => A.val)
    (fun A _ => mem_dswM_iff.mpr A.2) (fun _ _ _ _ h => Subtype.ext h)
    (fun A hA => ⟨⟨A,mem_dswM_iff.mp hA⟩,mem_univ _,rfl⟩) ?_
  intro A _
  have hB := (DswCubicOT.affine_mem_M_iff F (f := A.val) hh).mpr A.2
  dsimp only
  simp only [← rough_iff A.2 hB, show C (s:F) * A.val + h = affine F s h A.val from rfl]
  by_cases hr : dswRough F y (A.val * affine F s h A.val)
  · simp only [ite_eq_left hr, Complex.ofReal_mul, cut_eq hn he A.2
      (hr.1.squarefree_of_dvd (dvd_mul_right _ _)), cut_eq hn hb hB
      (hr.1.squarefree_of_dvd (dvd_mul_left _ _))]
  · simp only [ite_eq_right hr, Complex.ofReal_zero]

lemma unscale {A E Q D S N T R : ℝ} (he : 0 < E) (hq : 0 < Q) (hn : 0 < N)
    (hs : 0 < S) (ht : 0 < T) (h : S ≤ T * R * D)
    (hA : |N / (Q * S) * A| ≤ E / T) :
    |A| ≤ E * Q * R * D / N := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < N / (Q * S)), div_mul_eq_mul_div] at hA
  rw [le_div_iff₀ hn, mul_comm]
  apply ((div_le_iff₀ (by positivity : 0 < Q*S)).mp hA).trans
  calc
    E / T * (Q*S) ≤ E / T * (Q*(T*R*D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hq.le) (by positivity)
    _ = E * Q * R * D := by field_simp

lemma finish (hq : 3 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) {a b l e : ℝ}
    (ha : 1/3 ≤ a) (hab : a < b) (hbl : b < l) (hle : l < e) (he : e ≤ 19/40)
    (hw : 3 < 2*a + 5*l) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (s : Fˣ) (h : F[X]), h ∈ admissibleShift F n s →
      ‖total n ⌊κ * n⌋₊ s h a b l e‖ ≤ ε * (Fintype.card F:ℝ)^n *
        ((⌊κ*n⌋₊:ℝ)+1)^2 * dswDensity F ⌊κ*n⌋₊ h / (n:ℝ)^2 := by
  have hp : 0 < transfer := by unfold transfer; positivity
  obtain ⟨k,hk,H⟩ := closed_emp hq ho ha hab hbl hle he hw (ε/transfer) (by positivity)
  refine ⟨min k 1, by positivity, fun κ hk0 hk' => ?_⟩
  obtain ⟨hκ,hκ1⟩ := lt_min_iff.mp hk'
  apply eventually_atTop.1
  filter_upwards [H κ hk0 hκ.le, normalization hq hk0 hκ1, eventually_gt_atTop 0]
    with n hbound hscale hn s h hh
  have hm := hscale s h hh
  have H' := hbound s h hh
  unfold empiricalPairMeasure at H'
  rw [roughCutoff_eq_floor hκ1 hn, density_eq] at hm
  rw [roughCutoff_eq_floor hκ1 hn] at H'
  rw [total_eq hn (by linarith) (by linarith) hh, Complex.norm_real, Real.norm_eq_abs]
  exact unscale hε (by positivity) (by positivity) (singularSeries_pos F (by omega) hh.1) hp hm H'

end SpectralTransfer
end
end

theorem Conjectures.Goldbach.DswSpectralCut : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], 3 ≤ p →
    let q : ℝ := Fintype.card K
    let V := fun d : ℕ => (Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun d : ℕ => (V d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)
    let upto := fun d : ℕ => (Finset.range (d + 1)).biUnion M
    let rough := fun (y : ℕ) (F : Polynomial K) => Squarefree F ∧
      ∀ P ∈ upto y, Irreducible P → ¬ P ∣ F
    let mu := fun F : Polynomial K => (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card
    let density := fun (y : ℕ) (h : Polynomial K) =>
      ∏ P ∈ (upto y).filter Irreducible, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    ∀ u U v W : ℝ,
    1 / 3 ≤ u → u < U → U < v → v < W → W ≤ 19 / 40 →
    5 * v + 2 * u > 3 →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
    let Z := fun (l r : ℝ) (F : Polynomial K) =>
      ∑ D ∈ (upto n).filter (fun D => D ∣ F ∧ l * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * n),
        (if 2 * D.natDegree = n then (1 / 2 : ℂ) else 1) * mu (F / D)
    ‖∑ F ∈ M n,
      let G := Polynomial.C a * F + h
      if rough y (F * G) then Z v W F * Z u U G else 0‖ ≤
      ε * q ^ n * ((y : ℝ) + 1) ^ 2 * density y h / (n : ℝ) ^ 2) := by
  classical
  intro K _ _ p _ hp q V M upto rough mu density u U v W hu huU hUv hvW hW hw ε hε
  have hp' : ringChar K ≠ 2 := by rw [ringChar.eq K p]; omega
  have ho : Odd (Fintype.card K) :=
    Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hp')
  have hq : 3 ≤ Fintype.card K := by
    have h := Nat.odd_iff.mp ho
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  obtain ⟨k,hk,H⟩ := SpectralTransfer.finish hq ho hu huU hUv hvW hW (by linarith) hε
  refine ⟨k,hk,fun κ hκ hx => ?_⟩
  obtain ⟨N,hN⟩ := H κ hκ hx
  refine ⟨N,fun n hn a ha h hh hs => ?_⟩
  intro Z
  convert hN n hn (Units.mk0 a ha) h
    ⟨hh, Conjectures.Goldbach.DswProp26Bridge.mem_dswV_iff.mp hs⟩ using 1
  all_goals try rfl
  congr 1
  unfold SpectralTransfer.total
  refine Finset.sum_congr rfl fun A _ => ?_
  dsimp only
  exact if_congr Iff.rfl rfl rfl
