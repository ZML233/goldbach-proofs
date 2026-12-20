import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.FourFormLocal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
import Mathlib.Data.Nat.Dist
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquareKernel

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/SieveProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma reciprocal_square_sum_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 := by
  have hsub : P ⊆ Ioo 1 (P.sup id + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨by have := hP p hp; omega,
      Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
  calc
    _ ≤ ∑ p ∈ Ioo 1 (P.sup id + 1), ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 := by
      have hh := sum_Ioo_inv_sq_le (α := ℝ) 1 (P.sup id + 1)
      norm_num at hh
      exact hh

lemma one_sub_product_le_exp {ι : Type*} [Fintype ι] (ν : ι → ℝ)
    (hν : ∀ i, ν i ≤ 1) :
    (∏ i, (1 - ν i)) ≤ Real.exp (-(∑ i, ν i)) := by
  calc
    _ ≤ ∏ i, Real.exp (-ν i) := by
      apply prod_le_prod₀
      · intro i _
        exact sub_nonneg.mpr (hν i)
      · intro i _
        have hh := Real.add_one_le_exp (-ν i)
        linarith
    _ = Real.exp (∑ i, -ν i) := (Real.exp_sum univ _).symm
    _ = _ := by rw [sum_neg_distrib]


theorem fourForm_product_bound (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p : P, (1 - fourFormBadDensity (p : ℕ))) ≤
      Real.exp 6 * Real.exp (-4 * ∑ p ∈ P, 1 / (p : ℝ)) := by
  have hν (p : P) : fourFormBadDensity (p : ℕ) ≤ 1 :=
    (uniformResidueCubeLaw (p : ℕ)).probability_le_one fourFormBad
  have hlower : 4 * (∑ p ∈ P, 1 / (p : ℝ)) - 6 ≤
      ∑ p : P, fourFormBadDensity (p : ℕ) := by
    have hs := sum_le_sum (fun (p : P) (_ : p ∈ (univ : Finset P)) =>
      (fourFormBadDensity_bounds (p : ℕ)).1)
    have he₁ : (∑ p : P, 4 / (p : ℝ)) = 4 * ∑ p ∈ P, 1 / (p : ℝ) := by
      rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
        (fun p => 4 / (p : ℝ))]
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
    have he₂ : (∑ p : P, 6 / (p : ℝ) ^ 2) = 6 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
      rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
        (fun p => 6 / (p : ℝ) ^ 2)]
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
    rw [sum_sub_distrib, he₁, he₂] at hs
    have hsq := reciprocal_square_sum_le_one P hP
    linarith
  calc
    _ ≤ Real.exp (-(∑ p : P, fourFormBadDensity (p : ℕ))) :=
      one_sub_product_le_exp _ hν
    _ ≤ Real.exp (6 - 4 * ∑ p ∈ P, 1 / (p : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring

theorem oneForm_product_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) := by
  have hp (p : P) : 1 / (p : ℝ) ≤ 1 := by
    have hpr : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hP p p.property
    exact (div_le_one (by linarith : (0 : ℝ) < (p : ℕ))).mpr (by linarith)
  have hh := one_sub_product_le_exp (fun p : P => 1 / (p : ℝ)) hp
  rw [← prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 - 1 / (p : ℝ)),
    ← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 / (p : ℝ))] at hh
  exact hh


theorem oneForm_product_scale (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (L C : ℝ) (hL : 0 < L)
    (hprime : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ)) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp C * L ^ (-99 / 100 : ℝ) := by
  apply (oneForm_product_bound P hP).trans
  calc
    _ ≤ Real.exp (C - (99 / 100 : ℝ) * Real.log L) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.rpow_def_of_pos hL, ← Real.exp_add]; congr 1; ring

theorem fourForm_product_scale (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, 2 ≤ p) (L C : ℝ) (hL : 0 < L)
    (hprime : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ)) :
    (∏ p : P, (1 - fourFormBadDensity (p : ℕ))) ≤
      Real.exp (4 * C + 6) * L ^ (-99 / 25 : ℝ) := by
  apply (fourForm_product_bound P hP).trans
  calc
    _ ≤ Real.exp 6 * Real.exp (4 * C - (99 / 25 : ℝ) * Real.log L) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    _ = _ := by
      rw [Real.rpow_def_of_pos hL, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MertensScale.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime


def PrimeReciprocalInput : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C

lemma sievePrimesUpTo_prime (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2

lemma sievePrimesUpTo_le (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)

lemma sievePrimesUpTo_card_le (y : ℝ) (hy : 0 ≤ y) :
    ((sievePrimesUpTo y).card : ℝ) ≤ y := by
  have hs : sievePrimesUpTo y ⊆ Icc 1 ⌊y⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(sievePrimesUpTo_prime y p hp).pos,
      mem_Iic.mp (mem_filter.mp hp).1⟩
  have hc : (sievePrimesUpTo y).card ≤ ⌊y⌋₊ := by
    simpa using card_le_card hs
  exact (show ((sievePrimesUpTo y).card : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hc).trans
    (Nat.floor_le hy)


theorem PrimeReciprocalInput.rough_scale (hM : PrimeReciprocalInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      (99 / 100 : ℝ) * Real.log L - C ≤
        ∑ p ∈ sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))), 1 / (p : ℝ) ∧
      (∑ p ∈ sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))), 1 / (p : ℝ)) ≤
        (5 / 4 : ℝ) * Real.log L := by
  obtain ⟨C, hC⟩ := hM
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨C, hC₀, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (4 * C + 1))] with L hL
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by linarith)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hlog : 4 * C + 1 ≤ Real.log L := by
    rw [← Real.log_exp (4 * C + 1)]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hX : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL₁ (by norm_num)
  have hy : 2 ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
    linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ))]
  have hm := abs_le.mp (hC (Real.exp (L ^ (99 / 100 : ℝ))) hy)
  rw [Real.log_exp, Real.log_rpow hLp] at hm
  constructor <;> linarith [Real.log_nonneg hL₁]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFivePrimes.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Filter
open scoped Classical Topology

def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1

noncomputable def modFiveDensity (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4

noncomputable def modFivePrimesUpTo (one : Bool) (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)

noncomputable def modFiveLogWeight (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0

noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, modFiveLogWeight one p

noncomputable def deletedModFivePrimes (E : Finset ℕ) (one : Bool) (x : ℝ) : Finset ℕ :=
  modFivePrimesUpTo one x \ E

noncomputable def deletedModFiveTheta (E : Finset ℕ) (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ deletedModFivePrimes E one x, Real.log p


def ModFiveThetaInput : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |modFiveTheta one x - modFiveDensity one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))

lemma modFiveTheta_eq_sum (one : Bool) (x : ℝ) :
    modFiveTheta one x = ∑ p ∈ modFivePrimesUpTo one x, Real.log p := by
  simp [modFiveTheta, modFivePrimesUpTo, modFiveLogWeight, sum_filter]

lemma modFivePrimesUpTo_prime {one : Bool} {x : ℝ} {p : ℕ}
    (hp : p ∈ modFivePrimesUpTo one x) : p.Prime :=
  (mem_filter.mp hp).2.1

lemma modFivePrimesUpTo_le {one : Bool} {x : ℝ} (hx : 0 ≤ x) {p : ℕ}
    (hp : p ∈ modFivePrimesUpTo one x) : (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (mem_Icc.mp (mem_filter.mp hp).1).2

lemma modFivePrimesUpTo_mono (one : Bool) {x y : ℝ} (hxy : x ≤ y) :
    modFivePrimesUpTo one x ⊆ modFivePrimesUpTo one y := by
  intro p hp
  obtain ⟨hp, hsel⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp).1,
    (mem_Icc.mp hp).2.trans (Nat.floor_le_floor hxy)⟩, hsel⟩

lemma modFivePrimesUpTo_disjoint (x y : ℝ) :
    Disjoint (modFivePrimesUpTo true x) (modFivePrimesUpTo false y) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hp' := (mem_filter.mp hp).2.2
  have hq' := (mem_filter.mp hq).2.2
  change p % 5 = 1 at hp'
  change p % 5 ≠ 1 at hq'
  exact hq' hp'

lemma log_nat_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)

lemma deletedModFiveTheta_error (E : Finset ℕ) (one : Bool) (x : ℝ) :
    |deletedModFiveTheta E one x - modFiveTheta one x| ≤
      ∑ p ∈ E, Real.log p := by
  rw [modFiveTheta_eq_sum]
  have he : deletedModFiveTheta E one x -
      (∑ p ∈ modFivePrimesUpTo one x, Real.log p) =
      -(∑ p ∈ modFivePrimesUpTo one x ∩ E, Real.log p) := by
    unfold deletedModFiveTheta deletedModFivePrimes
    have hs := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ))
      (inter_subset_left : modFivePrimesUpTo one x ∩ E ⊆ modFivePrimesUpTo one x)
    rw [sdiff_inter_self_left] at hs
    linarith
  rw [he, abs_neg, abs_of_nonneg (sum_nonneg (fun p _ => log_nat_nonneg p))]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => log_nat_nonneg p)

theorem ModFiveThetaInput.deleted_error (hP : ModFiveThetaInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (E : Finset ℕ) (one : Bool) (x : ℝ), 2 ≤ x →
      |deletedModFiveTheta E one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) + ∑ p ∈ E, Real.log p := by
  obtain ⟨c, C, hc, hC, h⟩ := hP
  refine ⟨c, C, hc, hC, fun E one x hx => ?_⟩
  calc
    _ = |(modFiveTheta one x - modFiveDensity one * x) +
        (deletedModFiveTheta E one x - modFiveTheta one x)| := by congr 1; ring
    _ ≤ |modFiveTheta one x - modFiveDensity one * x| +
        |deletedModFiveTheta E one x - modFiveTheta one x| := abs_add_le _ _
    _ ≤ _ := add_le_add (h one x hx) (deletedModFiveTheta_error E one x)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveMangoldt.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped BigOperators Classical

def modFiveResidue (one : Bool) (n : ℕ) : Prop :=
  if one then n % 5 = 1 else n % 5 ≠ 1

noncomputable def modFiveMangoldtWeight (one : Bool) (n : ℕ) : ℝ :=
  if modFiveResidue one n then ArithmeticFunction.vonMangoldt n else 0

noncomputable def modFivePsi (one : Bool) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, modFiveMangoldtWeight one n

noncomputable def modFiveTwistedPsi (χ : DirichletCharacter ℂ 5) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod 5)

lemma modFivePrime_iff (one : Bool) (n : ℕ) :
    ModFivePrime one n ↔ n.Prime ∧ modFiveResidue one n := by
  rfl

lemma modFive_logWeight_eq (one : Bool) (n : ℕ) :
    modFiveLogWeight one n =
      if modFiveResidue one n then (if n.Prime then Real.log n else 0) else 0 := by
  by_cases hp : n.Prime <;> by_cases hr : modFiveResidue one n <;>
    simp [modFiveLogWeight, modFivePrime_iff, hp, hr]

lemma modFive_weight_difference (one : Bool) (n : ℕ) :
    modFiveMangoldtWeight one n - modFiveLogWeight one n =
      if modFiveResidue one n ∧ ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
  rw [modFive_logWeight_eq]
  by_cases hp : n.Prime
  · simp [modFiveMangoldtWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · by_cases hr : modFiveResidue one n <;> simp [modFiveMangoldtWeight, hp, hr]

lemma modFive_weight_difference_nonneg (one : Bool) (n : ℕ) :
    0 ≤ modFiveMangoldtWeight one n - modFiveLogWeight one n := by
  rw [modFive_weight_difference]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · rfl

lemma modFive_weight_difference_le (one : Bool) (n : ℕ) :
    modFiveMangoldtWeight one n - modFiveLogWeight one n ≤
      ArithmeticFunction.vonMangoldt n - (if n.Prime then Real.log n else 0) := by
  rw [modFive_weight_difference]
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [hp, ↓reduceIte, sub_zero]
    split_ifs
    · rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg

theorem modFivePsi_sub_theta_bounds (one : Bool) (x : ℝ) :
    0 ≤ modFivePsi one x - modFiveTheta one x ∧
      modFivePsi one x - modFiveTheta one x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have hsum : modFivePsi one x - modFiveTheta one x =
      ∑ n ∈ Icc 0 ⌊x⌋₊,
        (modFiveMangoldtWeight one n - modFiveLogWeight one n) := by
    simp only [modFivePsi, modFiveTheta, sum_sub_distrib]
  rw [hsum]
  constructor
  · exact sum_nonneg fun n _ => modFive_weight_difference_nonneg one n
  · rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, sum_filter,
      ← sum_sub_distrib]
    exact sum_le_sum fun n _ => modFive_weight_difference_le one n

theorem modFivePsi_sub_theta_abs_le (one : Bool) {x : ℝ} (hx : 1 ≤ x) :
    |modFivePsi one x - modFiveTheta one x| ≤ 2 * Real.sqrt x * Real.log x := by
  rw [abs_of_nonneg (modFivePsi_sub_theta_bounds one x).1]
  exact (modFivePsi_sub_theta_bounds one x).2.trans (Chebyshev.psi_sub_theta_le hx)

lemma modFiveMangoldtWeight_complement (n : ℕ) :
    modFiveMangoldtWeight false n + modFiveMangoldtWeight true n =
      ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n % 5 = 1 <;> simp [modFiveMangoldtWeight, modFiveResidue, hn]

lemma modFivePsi_complement (x : ℝ) :
    modFivePsi false x + modFivePsi true x = Chebyshev.psi x := by
  rw [modFivePsi, modFivePsi, ← sum_add_distrib, Chebyshev.psi_eq_sum_Icc]
  exact sum_congr rfl fun n _ => modFiveMangoldtWeight_complement n

lemma modFive_character_sum (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ 5, χ (n : ZMod 5)) =
      if n % 5 = 1 then (4 : ℂ) else 0 := by
  have heq : (n : ZMod 5) = 1 ↔ n % 5 = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt (by decide : 1 < 5)] using
      (ZMod.natCast_eq_natCast_iff' n 1 5)
  simp only [DirichletCharacter.sum_characters_eq, heq]
  norm_num [Nat.totient_prime (by decide : Nat.Prime 5)]

theorem modFivePsi_true_character_sum (x : ℝ) :
    (4 : ℂ) * (modFivePsi true x : ℂ) =
      ∑ χ : DirichletCharacter ℂ 5, modFiveTwistedPsi χ x := by
  simp only [modFivePsi, modFiveTwistedPsi, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← mul_sum, modFive_character_sum]
  by_cases h : n % 5 = 1 <;>
    simp [modFiveMangoldtWeight, modFiveResidue, h, mul_comm]

lemma sqrt_mul_log_le_exp_sqrt (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x * Real.log x ≤
      4 * Real.exp (c ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hy : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsquare := sq_nonneg (Real.sqrt (Real.log x) / 2 - c)
  have hsqrt := Real.sq_sqrt hy
  have hcs : c * Real.sqrt (Real.log x) ≤ Real.log x / 4 + c ^ 2 := by
    nlinarith
  have hlog : Real.log x ≤ 4 * Real.exp (Real.log x / 4) := by
    have he := Real.add_one_le_exp (Real.log x / 4)
    linarith
  have hexp : Real.exp (-Real.log x / 4) ≤
      Real.exp (c ^ 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hid : Real.sqrt x * Real.exp (Real.log x / 4) =
      x * Real.exp (-Real.log x / 4) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxp]
    conv_rhs => lhs; rw [← Real.exp_log hxp]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    Real.sqrt x * Real.log x ≤ Real.sqrt x * (4 * Real.exp (Real.log x / 4)) :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
    _ = 4 * (x * Real.exp (-Real.log x / 4)) := by rw [← hid]; ring
    _ ≤ 4 * (x * (Real.exp (c ^ 2) *
        Real.exp (-c * Real.sqrt (Real.log x)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp hxp.le) (by norm_num)
    _ = _ := by ring


theorem modFiveThetaInput_of_psi (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hpsi : ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |modFivePsi one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    ModFiveThetaInput := by
  refine ⟨c, C + 8 * Real.exp (c ^ 2), hc, by positivity, ?_⟩
  intro one x hx
  have herr := modFivePsi_sub_theta_abs_le one (show 1 ≤ x by linarith)
  have habsorb := sqrt_mul_log_le_exp_sqrt c (show 1 ≤ x by linarith)
  calc
    |modFiveTheta one x - modFiveDensity one * x| =
        |(modFivePsi one x - modFiveDensity one * x) -
          (modFivePsi one x - modFiveTheta one x)| := by congr 1; ring
    _ ≤ |modFivePsi one x - modFiveDensity one * x| +
        |modFivePsi one x - modFiveTheta one x| := abs_sub _ _
    _ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) +
        2 * (Real.sqrt x * Real.log x) := by
      exact add_le_add (hpsi one x hx) (by simpa [mul_assoc] using herr)
    _ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) +
        2 * (4 * Real.exp (c ^ 2) * x *
          Real.exp (-c * Real.sqrt (Real.log x))) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left habsorb (show (0 : ℝ) ≤ 2 by norm_num))
    _ = _ := by ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveLFunctions.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Complex HurwitzZeta
open scoped BigOperators Classical

local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩

lemma sum_zmod_five (f : ZMod 5 → ℂ) :
    (∑ a : ZMod 5, f a) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [hu, sum_insert (by decide : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5))),
    sum_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
    sum_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
    sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))), sum_singleton]
  ring_nf

lemma modFive_character_four (χ : DirichletCharacter ℂ 5) :
    χ (4 : ZMod 5) = χ (2 : ZMod 5) ^ 2 := by
  rw [← map_pow]
  congr 1

lemma modFive_character_three (χ : DirichletCharacter ℂ 5) :
    χ (3 : ZMod 5) = χ (2 : ZMod 5) ^ 3 := by
  rw [← map_pow]
  congr 1

lemma modFive_character_fourth_pow (χ : DirichletCharacter ℂ 5) :
    χ (2 : ZMod 5) ^ 4 = 1 := by
  rw [← map_pow, show (2 : ZMod 5) ^ 4 = 1 by decide, map_one]

lemma modFive_character_sum_values (χ : DirichletCharacter ℂ 5) :
    (∑ a : ZMod 5, χ a) =
      1 + χ (2 : ZMod 5) + χ (2 : ZMod 5) ^ 3 + χ (2 : ZMod 5) ^ 2 := by
  rw [sum_zmod_five, MulChar.map_zero χ, map_one,
    modFive_character_three, modFive_character_four]
  ring_nf

lemma modFive_nonprincipal_at_two (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    χ (2 : ZMod 5) ≠ 1 := by
  intro heq
  have hzero := χ.sum_eq_zero_of_ne_one hχ
  rw [modFive_character_sum_values, heq] at hzero
  norm_num at hzero

theorem modFive_nonprincipal_parameter (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = Complex.I ∨
      χ (2 : ZMod 5) = -Complex.I := by
  let z := χ (2 : ZMod 5)
  have hz4 : z ^ 4 = 1 := modFive_character_fourth_pow χ
  have hz2 : (z ^ 2) ^ 2 = (1 : ℂ) ^ 2 := by simpa only [← pow_mul, one_pow] using hz4
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with h | h
  · have hsq : z ^ 2 = (1 : ℂ) ^ 2 := by simpa only [one_pow] using h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact False.elim (modFive_nonprincipal_at_two χ hχ h)
    · exact Or.inl h
  · have hsq : z ^ 2 = Complex.I ^ 2 := by simpa only [Complex.I_sq] using h
    exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)

noncomputable def modFiveHurwitzCombination (z s : ℂ) : ℂ :=
  (5 : ℂ) ^ (-s) *
    (hurwitzZeta (ZMod.toAddCircle (1 : ZMod 5)) s +
      z * hurwitzZeta (ZMod.toAddCircle (2 : ZMod 5)) s +
      z ^ 3 * hurwitzZeta (ZMod.toAddCircle (3 : ZMod 5)) s +
      z ^ 2 * hurwitzZeta (ZMod.toAddCircle (4 : ZMod 5)) s)

theorem modFive_LFunction_eq (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    DirichletCharacter.LFunction χ s =
      modFiveHurwitzCombination (χ (2 : ZMod 5)) s := by
  unfold DirichletCharacter.LFunction ZMod.LFunction modFiveHurwitzCombination
  rw [sum_zmod_five]
  rw [MulChar.map_zero χ, map_one, modFive_character_three, modFive_character_four]
  ring_nf

noncomputable def modFiveMangoldtTwist (χ : DirichletCharacter ℂ 5) (n : ℕ) : ℂ :=
  χ (n : ZMod 5) * (ArithmeticFunction.vonMangoldt n : ℂ)

lemma modFiveTwistedPsi_eq (χ : DirichletCharacter ℂ 5) (x : ℝ) :
    modFiveTwistedPsi χ x = ∑ n ∈ Icc 0 ⌊x⌋₊, modFiveMangoldtTwist χ n := by
  unfold modFiveTwistedPsi modFiveMangoldtTwist
  exact sum_congr rfl fun n _ => mul_comm _ _

theorem modFive_twisted_LSeries_eq (χ : DirichletCharacter ℂ 5) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (modFiveMangoldtTwist χ) s =
      -deriv (modFiveHurwitzCombination (χ (2 : ZMod 5))) s /
        modFiveHurwitzCombination (χ (2 : ZMod 5)) s := by
  have heq : DirichletCharacter.LFunction χ =
      modFiveHurwitzCombination (χ (2 : ZMod 5)) := funext (modFive_LFunction_eq χ)
  rw [← heq, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs

theorem modFive_nonprincipal_differentiable (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) :
    Differentiable ℂ (modFiveHurwitzCombination (χ (2 : ZMod 5))) := by
  have heq : DirichletCharacter.LFunction χ =
      modFiveHurwitzCombination (χ (2 : ZMod 5)) := funext (modFive_LFunction_eq χ)
  rw [← heq]
  exact DirichletCharacter.differentiable_LFunction hχ

theorem modFive_nonprincipal_nonzero (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    modFiveHurwitzCombination (χ (2 : ZMod 5)) s ≠ 0 := by
  rw [← modFive_LFunction_eq]
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveCharacterSums.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Classical Topology

local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩

lemma modFive_character_shift (χ : DirichletCharacter ℂ 5) (k n : ℕ) :
    χ ((5 * k + n : ℕ) : ZMod 5) = χ (n : ZMod 5) := by
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

lemma modFive_character_period_sum (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    (∑ n ∈ range 5, χ (n : ZMod 5)) = 0 := by
  have hs := χ.sum_eq_zero_of_ne_one hχ
  rw [sum_zmod_five] at hs
  simpa only [sum_range_succ, sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using hs

lemma modFive_character_full_periods (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (k : ℕ) : (∑ n ∈ range (5 * k), χ (n : ZMod 5)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add]
      simp_rw [modFive_character_shift]
      exact modFive_character_period_sum χ hχ

lemma modFive_character_prefix_remainder (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (N : ℕ) :
    (∑ n ∈ range N, χ (n : ZMod 5)) =
      ∑ n ∈ range (N % 5), χ (n : ZMod 5) := by
  have hN : N = 5 * (N / 5) + N % 5 := by omega
  conv_lhs => rw [hN, sum_range_add, modFive_character_full_periods χ hχ, zero_add]
  exact sum_congr rfl fun n _ => modFive_character_shift χ (N / 5) n

theorem modFive_character_prefix_norm (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ (n : ZMod 5)‖ ≤ 4 := by
  rw [modFive_character_prefix_remainder χ hχ]
  calc
    _ ≤ ∑ n ∈ range (N % 5), ‖χ (n : ZMod 5)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range (N % 5), (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one _
    _ = (N % 5 : ℕ) := by simp
    _ ≤ 4 := by exact_mod_cast (show N % 5 ≤ 4 by omega)

lemma modFive_character_Icc_eq (χ : DirichletCharacter ℂ 5) (N : ℕ) :
    (∑ n ∈ Icc 1 N, χ (n : ZMod 5)) = ∑ n ∈ range (N + 1), χ (n : ZMod 5) := by
  rw [Nat.range_succ_eq_Icc_zero]
  have hset : Icc 1 N = Ioc 0 N := by ext n; simp; omega
  rw [hset, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), Nat.cast_zero,
    MulChar.map_zero χ, zero_add]

theorem modFive_character_Icc_norm (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : ZMod 5)‖ ≤ 4 := by
  rw [modFive_character_Icc_eq]
  exact modFive_character_prefix_norm χ hχ (N + 1)

lemma modFive_character_sum_bigO (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, χ (n : ZMod 5)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (0 : ℝ)) := by
  refine isBigO_iff.mpr ⟨4, Eventually.of_forall fun N => ?_⟩
  simpa only [Real.rpow_zero, norm_one, mul_one] using modFive_character_Icc_norm χ hχ N


theorem modFive_LFunction_Abel (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Set.Ioi (1 : ℝ),
        (∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod 5)) * (t : ℂ) ^ (-(s + 1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact LSeries_eq_mul_integral (fun n => χ (n : ZMod 5)) (by norm_num : (0 : ℝ) ≤ 0)
    (by linarith : (0 : ℝ) < s.re) (χ.LSeriesSummable_of_one_lt_re hs)
    (modFive_character_sum_bigO χ hχ)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveAbelBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

noncomputable def modFiveSummatory (χ : DirichletCharacter ℂ 5) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod 5)

noncomputable def modFiveAbelKernel (χ : DirichletCharacter ℂ 5) (s : ℂ) (t : ℝ) : ℂ :=
  modFiveSummatory χ t * (t : ℂ) ^ (-(s + 1))

noncomputable def modFiveAbelIntegral (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), modFiveAbelKernel χ s t

lemma modFiveSummatory_measurable (χ : DirichletCharacter ℂ 5) :
    Measurable (modFiveSummatory χ) := by
  exact (measurable_from_nat (f := fun N => ∑ n ∈ Icc 1 N, χ (n : ZMod 5))).comp
    Nat.measurable_floor

lemma modFiveSummatory_norm (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (t : ℝ) :
    ‖modFiveSummatory χ t‖ ≤ 4 :=
  modFive_character_Icc_norm χ hχ ⌊t⌋₊

lemma modFiveAbelKernel_measurable (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    AEStronglyMeasurable (modFiveAbelKernel χ s) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
  exact (modFiveSummatory_measurable χ).aestronglyMeasurable.mul
    (hpow.aestronglyMeasurable measurableSet_Ioi)

lemma modFiveAbelKernel_norm_le (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖modFiveAbelKernel χ s t‖ ≤ 4 * t ^ (-(s.re + 1)) := by
  rw [modFiveAbelKernel, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
    Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (modFiveSummatory_norm χ hχ t)
    (Real.rpow_nonneg (zero_lt_one.trans ht).le _)

theorem modFiveAbelKernel_integrable (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (modFiveAbelKernel χ s) (Set.Ioi (1 : ℝ)) := by
  have hmajor : IntegrableOn (fun t : ℝ => 4 * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one).const_mul 4
  refine hmajor.mono' (modFiveAbelKernel_measurable χ s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact modFiveAbelKernel_norm_le χ hχ s ht

lemma modFiveAbelKernel_integral_norm (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1 : ℝ), modFiveAbelKernel χ s t‖ ≤ 4 / s.re := by
  have hexp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), 4 * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul 4)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact modFiveAbelKernel_norm_le χ hχ s ht
    _ = 4 / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
      field_simp [ne_of_gt hs]
      ring

theorem modFiveAbelIntegral_norm (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖modFiveAbelIntegral χ s‖ ≤ 4 * ‖s‖ / s.re := by
  rw [modFiveAbelIntegral, norm_mul]
  calc
    _ ≤ ‖s‖ * (4 / s.re) :=
      mul_le_mul_of_nonneg_left (modFiveAbelKernel_integral_norm χ hχ hs) (norm_nonneg s)
    _ = _ := by ring

theorem modFiveAbelIntegral_eq_LFunction (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    modFiveAbelIntegral χ s = DirichletCharacter.LFunction χ s :=
  (modFive_LFunction_Abel χ hχ hs).symm

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveAbelContinuation.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Filter MeasureTheory Asymptotics
open scoped BigOperators Classical Topology

noncomputable def modFiveAbelInput (χ : DirichletCharacter ℂ 5) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (modFiveSummatory χ)

lemma modFiveAbelInput_measurable (χ : DirichletCharacter ℂ 5) :
    Measurable (modFiveAbelInput χ) :=
  (modFiveSummatory_measurable χ).indicator measurableSet_Ioi

lemma modFiveAbelInput_norm (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (t : ℝ) :
    ‖modFiveAbelInput χ t‖ ≤ 4 := by
  by_cases ht : 1 < t
  · simpa only [modFiveAbelInput, Set.mem_Ioi, Set.indicator_apply, ite_eq_left ht] using
      modFiveSummatory_norm χ hχ t
  · simp only [modFiveAbelInput, Set.mem_Ioi, Set.indicator_apply, ite_eq_right ht, norm_zero]
    norm_num

lemma modFiveAbelInput_locallyIntegrable (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    LocallyIntegrableOn (modFiveAbelInput χ) (Set.Ioi (0 : ℝ)) := by
  refine (locallyIntegrableOn_const (s := Set.Ioi (0 : ℝ)) (4 : ℝ)).mono
    (modFiveAbelInput_measurable χ).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using modFiveAbelInput_norm χ hχ t

lemma modFiveAbelInput_bigO_atTop (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    modFiveAbelInput χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound 4 (Eventually.of_forall fun t => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using modFiveAbelInput_norm χ hχ t

lemma modFiveAbelInput_bigO_zero (χ : DirichletCharacter ℂ 5) (b : ℝ) :
    modFiveAbelInput χ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  have hnot : t ∉ Set.Ioi (1 : ℝ) := by change ¬1 < t; linarith
  simp only [modFiveAbelInput, Set.indicator_of_notMem hnot, norm_zero, zero_mul, le_refl]

lemma modFiveAbelIntegral_eq_mellin (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    modFiveAbelIntegral χ s = s * mellin (modFiveAbelInput χ) (-s) := by
  unfold modFiveAbelIntegral mellin
  congr 1
  have heq : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • modFiveAbelInput χ t) =
      (Set.Ioi (1 : ℝ)).indicator (modFiveAbelKernel χ s) := by
    funext t
    by_cases ht : 1 < t
    · simp only [modFiveAbelInput, Set.indicator_apply, Set.mem_Ioi, ite_eq_left ht,
        smul_eq_mul, modFiveAbelKernel]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · have hn : t ∉ Set.Ioi (1 : ℝ) := ht
      simp only [modFiveAbelInput, Set.indicator_of_notMem hn, smul_zero]
  rw [heq, setIntegral_indicator measurableSet_Ioi]
  rw [Set.inter_eq_right.mpr (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) from
    fun t ht => lt_trans (show (0 : ℝ) < 1 from zero_lt_one) ht)]

theorem modFiveAbelIntegral_differentiableAt (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (modFiveAbelIntegral χ) s := by
  have hm : DifferentiableAt ℂ (mellin (modFiveAbelInput χ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      (modFiveAbelInput_locallyIntegrable χ hχ) (modFiveAbelInput_bigO_atTop χ hχ)
      (b := -s.re - 1)
    · simpa only [Complex.neg_re] using neg_neg_of_pos hs
    · exact modFiveAbelInput_bigO_zero χ _
    · simp only [Complex.neg_re]
      linarith
  have heq : modFiveAbelIntegral χ = fun z => z * mellin (modFiveAbelInput χ) (-z) :=
    funext (modFiveAbelIntegral_eq_mellin χ)
  rw [heq]
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)


theorem modFiveAbelIntegral_eq_LFunction_of_pos (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    modFiveAbelIntegral χ s = DirichletCharacter.LFunction χ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ (modFiveAbelIntegral χ) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (modFiveAbelIntegral_differentiableAt χ hχ hz).differentiableWithinAt
  have heq : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] modFiveAbelIntegral χ := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have htwo : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds htwo] with z hz
    exact (modFiveAbelIntegral_eq_LFunction χ hχ (show 1 < z.re from hz)).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) heq hs).symm

theorem modFive_LFunction_norm_le (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 4 * ‖s‖ / s.re := by
  rw [← modFiveAbelIntegral_eq_LFunction_of_pos χ hχ hs]
  exact modFiveAbelIntegral_norm χ hχ hs

theorem modFive_LFunction_norm_halfPlane (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 8 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  apply (modFive_LFunction_norm_le χ hχ hs0).trans
  apply (div_le_iff₀ hs0).mpr
  nlinarith [norm_nonneg s]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveCenterBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable def modFiveInverseConstant : ℝ :=
  1 + ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖

lemma modFiveInverseConstant_pos : 0 < modFiveInverseConstant := by
  unfold modFiveInverseConstant
  have : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
    tsum_nonneg fun _ => norm_nonneg _
  linarith

lemma modFive_twisted_moebius_norm (χ : DirichletCharacter ℂ 5) (n : ℕ) :
    ‖χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
  exact (mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma modFive_inverse_series_norm_le (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : s.re = 2) :
    ‖LSeries (fun n => χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)) s‖ ≤
      modFiveInverseConstant := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hσ)
  have hbase : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖) :=
    (LSeriesSummable_one_iff.mpr (by norm_num : 1 < (2 : ℂ).re)).norm
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hbase
      simp only [LSeries.norm_term_eq, hs, Complex.re_ofNat, Pi.one_apply, norm_one]
      split_ifs with hn
      · rfl
      · exact div_le_div_of_nonneg_right (modFive_twisted_moebius_norm χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
    _ ≤ modFiveInverseConstant := by unfold modFiveInverseConstant; linarith

theorem modFive_LFunction_inv_norm (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : s.re = 2) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ modFiveInverseConstant := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hσ
  have hn := χ.LSeries_ne_zero_of_one_lt_re hσ
  have hi : (LSeries (fun n => χ (n : ZMod 5)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)) s := by
    apply (mul_left_cancel₀ hn)
    simpa only [mul_inv_cancel₀ hn, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hσ, hi]
  exact modFive_inverse_series_norm_le χ hs

noncomputable def modFiveNormalizedLFunction (χ : DirichletCharacter ℂ 5) (t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) /
    DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ))

lemma modFiveNormalizedLFunction_zero (χ : DirichletCharacter ℂ 5) (t : ℝ) :
    modFiveNormalizedLFunction χ t 0 = 1 := by
  simp only [modFiveNormalizedLFunction, mul_zero, add_zero]
  exact div_self (χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
    intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num))

lemma modFiveNormalizedLFunction_differentiable (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (modFiveNormalizedLFunction χ t) := by
  unfold modFiveNormalizedLFunction
  have ha : Differentiable ℂ (fun z : ℂ => (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) := by
    fun_prop
  exact ((DirichletCharacter.differentiable_LFunction hχ).comp ha).div_const _

lemma modFiveNormalizedLFunction_norm (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖modFiveNormalizedLFunction χ t z‖ ≤
      8 * modFiveInverseConstant * (|t| + 4) := by
  let s : ℂ := (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z
  have hr : -(1 : ℝ) ≤ z.re := by
    have h := (abs_re_le_norm z).trans hz
    exact (abs_le.mp h).1
  have hs : (1 / 2 : ℝ) ≤ s.re := by
    norm_num [s, Complex.mul_re]
    linarith
  have hsbound : ‖s‖ ≤ |t| + 4 := by
    calc
      ‖s‖ ≤ ‖(2 : ℂ) + Complex.I * (t : ℂ)‖ + ‖(3 / 2 : ℂ) * z‖ := norm_add_le _ _
      _ ≤ (‖(2 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖) + ‖(3 / 2 : ℂ) * z‖ :=
        (add_le_add) (norm_add_le _ _) le_rfl
      _ = 2 + |t| + (3 / 2 : ℝ) * ‖z‖ := by
        norm_num [norm_mul]
      _ ≤ |t| + 4 := by linarith
  have hn := modFive_LFunction_norm_halfPlane χ hχ hs
  have hi := modFive_LFunction_inv_norm χ (s := (2 : ℂ) + Complex.I * (t : ℂ))
    (by simp)
  unfold modFiveNormalizedLFunction
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul hn hi (norm_nonneg _) (by positivity)).trans (by
    nlinarith [modFiveInverseConstant_pos])

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFivePositivity.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex ArithmeticFunction
open scoped BigOperators Classical

lemma modFive_three_four_one_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (norm_nonneg z) zero_le_one |>.mpr hz
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, one_pow] using this
  have hs := sq_nonneg (z.re + 1)
  simp only [pow_two, Complex.mul_re]
  nlinarith

lemma modFive_phase_norm (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

lemma modFive_twisted_phase_norm (χ : DirichletCharacter ℂ 5)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖χ (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
  rw [norm_mul, modFive_phase_norm n hn t, mul_one]
  exact χ.norm_le_one _

lemma modFive_real_mangoldt_term (σ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_mul]

lemma modFive_twisted_mangoldt_term (χ : DirichletCharacter ℂ 5)
    (σ t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (modFiveMangoldtTwist χ) ((σ : ℂ) + Complex.I * (t : ℂ)) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg]
  simp only [modFiveMangoldtTwist, Complex.ofReal_mul]
  ring

lemma modFive_double_phase (χ : DirichletCharacter ℂ 5) (n : ℕ) (t : ℝ) :
    (χ ^ 2) (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) =
      (χ (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2 := by
  rw [χ.pow_apply' (by decide : 2 ≠ 0)]
  rw [show -(Complex.I * ((2 * t : ℝ) : ℂ)) =
      (2 : ℕ) * (-(Complex.I * (t : ℂ))) by push_cast; ring,
    Complex.cpow_nat_mul, mul_pow]

lemma modFive_mangoldt_term_positivity (χ : DirichletCharacter ℂ 5)
    (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (modFiveMangoldtTwist χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) n).re +
      (LSeries.term (modFiveMangoldtTwist (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, mul_zero, add_zero, le_refl]
  rw [modFive_real_mangoldt_term σ n hn,
    modFive_twisted_mangoldt_term χ σ t n hn,
    modFive_twisted_mangoldt_term (χ ^ 2) σ (2 * t) n hn,
    modFive_double_phase]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpoly := modFive_three_four_one_nonneg (modFive_twisted_phase_norm χ n hn t)
  simp only [Complex.mul_re] at hpoly
  have ha : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)
  nlinarith [mul_nonneg ha hpoly]

theorem modFive_mangoldt_series_positivity (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (fun m => (vonMangoldt m : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (modFiveMangoldtTwist χ) ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (LSeries (modFiveMangoldtTwist (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := hσ
  have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
  have h0 := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs0).LSeriesHasSum
  have h1 := Complex.hasSum_re (χ.LSeriesSummable_twist_vonMangoldt hs1).LSeriesHasSum
  have h2 := Complex.hasSum_re ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).LSeriesHasSum
  exact (((h0.mul_left 3).add (h1.mul_left 4)).add h2).nonneg
    (modFive_mangoldt_term_positivity χ σ t)

lemma modFive_twisted_series_logderiv (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (modFiveMangoldtTwist χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs


theorem modFive_logderiv_positivity (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have h := modFive_mangoldt_series_positivity χ hσ t
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ,
    modFive_twisted_series_logderiv χ (by simpa using hσ),
    modFive_twisted_series_logderiv (χ ^ 2) (by simpa using hσ)] at h
  exact h

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFivePrincipalCorrection.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex Filter
open scoped Classical Topology

noncomputable def modFiveEulerFactor (s : ℂ) : ℂ := 1 - (5 : ℂ) ^ (-s)

lemma modFive_principal_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s =
      modFiveEulerFactor s * riemannZeta s := by
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 5) hs
  have hp : (5 : ℕ).primeFactors = {5} := (show Nat.Prime 5 by decide).primeFactors
  simpa only [DirichletCharacter.LFunctionTrivChar, hp, Finset.prod_singleton,
    Nat.cast_ofNat, modFiveEulerFactor] using h

lemma modFiveEulerFactor_cpow_norm {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(5 : ℂ) ^ (-s)‖ ≤ 1 / 5 := by
  change ‖((5 : ℝ) : ℂ) ^ (-s)‖ ≤ 1 / 5
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 5)]
  have he : -s.re ≤ -(1 : ℝ) := by linarith
  have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) he
  norm_num at hb ⊢
  exact hb

lemma modFiveEulerFactor_norm_ge {s : ℂ} (hs : 1 ≤ s.re) :
    4 / 5 ≤ ‖modFiveEulerFactor s‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((5 : ℂ) ^ (-s))
  have hp := modFiveEulerFactor_cpow_norm hs
  simp only [norm_one] at h
  unfold modFiveEulerFactor
  linarith

lemma modFiveEulerFactor_ne_zero {s : ℂ} (hs : 1 ≤ s.re) :
    modFiveEulerFactor s ≠ 0 := by
  have h := modFiveEulerFactor_norm_ge hs
  intro heq
  rw [heq, norm_zero] at h
  norm_num at h

lemma modFiveEulerFactor_hasDeriv (s : ℂ) :
    HasDerivAt modFiveEulerFactor ((5 : ℂ) ^ (-s) * Complex.log 5) s := by
  have hp := (hasDerivAt_id s).neg.const_cpow (c := (5 : ℂ)) (Or.inl (by norm_num))
  change HasDerivAt (fun z => 1 - (5 : ℂ) ^ (-z)) _ s
  convert hp.const_sub (1 : ℂ) using 1 <;> simp

lemma modFiveEulerFactor_logderiv_norm {s : ℂ} (hs : 1 ≤ s.re) :
    ‖deriv modFiveEulerFactor s / modFiveEulerFactor s‖ ≤ Real.log 5 / 4 := by
  rw [(modFiveEulerFactor_hasDeriv s).deriv, norm_div, norm_mul]
  have hl : ‖Complex.log (5 : ℂ)‖ = Real.log 5 := by
    change ‖Complex.log ((5 : ℝ) : ℂ)‖ = Real.log 5
    rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num))]
  rw [hl]
  have hd := modFiveEulerFactor_norm_ge hs
  have hp := modFiveEulerFactor_cpow_norm hs
  have hlog : 0 ≤ Real.log 5 := (Real.log_pos (by norm_num)).le
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) hd)).mpr
  nlinarith

theorem modFive_principal_logderiv {s : ℂ} (hs : 1 < s.re) :
    deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s =
      deriv modFiveEulerFactor s / modFiveEulerFactor s +
        deriv riemannZeta s / riemannZeta s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have heq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) =ᶠ[𝓝 s]
      fun z => modFiveEulerFactor z * riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact modFive_principal_eq hz
  have h := (logDeriv_congr_nhds heq).eq_of_nhds
  rw [logDeriv_fun_mul s (modFiveEulerFactor_ne_zero hs.le)
    (riemannZeta_ne_zero_of_one_le_re hs.le)
    (modFiveEulerFactor_hasDeriv s).differentiableAt
    (differentiableAt_riemannZeta hs1)] at h
  exact h

theorem modFive_principal_logderiv_error {s : ℂ} (hs : 1 < s.re) :
    ‖(-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s) -
      (-deriv riemannZeta s / riemannZeta s)‖ ≤ Real.log 5 / 4 := by
  simp only [neg_div]
  rw [modFive_principal_logderiv hs]
  have he : -(deriv modFiveEulerFactor s / modFiveEulerFactor s +
        deriv riemannZeta s / riemannZeta s) - -(deriv riemannZeta s / riemannZeta s) =
      -(deriv modFiveEulerFactor s / modFiveEulerFactor s) := by ring
  rw [he, norm_neg]
  exact modFiveEulerFactor_logderiv_norm hs.le

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTMeanSquareRows.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped BigOperators

lemma mrt_log_gap {x y N : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyN : y ≤ N) :
    (y - x) / N ≤ Real.log y - Real.log x := by
  have hy : 0 < y := hx.trans_le hxy
  have hN : 0 < N := hy.trans_le hyN
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', inv_div] at hlog
  calc
    (y - x) / N ≤ (y - x) / y :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy hyN
    _ = 1 - x / y := by field_simp
    _ ≤ _ := hlog

lemma mrt_quadratic_gap_sum {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (∑ k ∈ Ioc 0 N, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ 2 * R + 1 := by
  let K := Nat.ceil R
  let M := max K N
  have hK : 0 < K := Nat.ceil_pos.mpr hR
  have hRK : R ≤ (K : ℝ) := Nat.le_ceil R
  have hKR : (K : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKM : K ≤ M := le_max_left _ _
  have hsplit : Ioc 0 M = Ioc 0 K ∪ Ioc K M := by
    ext k
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 K) (Ioc K M) := by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hnear : (∑ k ∈ Ioc 0 K, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ (K : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Ioc 0 K, (1 : ℝ) := by
        apply sum_le_sum
        intro k _
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((k : ℝ) / R)])
      _ = _ := by simp
  have hfar : (∑ k ∈ Ioc K M, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ R := by
    calc
      _ ≤ ∑ k ∈ Ioc K M, R ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro k hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (hK.trans (mem_Ioc.mp hk).1)
        calc
          _ ≤ (((k : ℝ) / R) ^ 2)⁻¹ := by
            apply inv_anti₀ (sq_pos_of_pos (div_pos hk0 hR))
            linarith
          _ = _ := by field_simp
      _ = R ^ 2 * ∑ k ∈ Ioc K M, ((k : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ R ^ 2 * ((K : ℝ)⁻¹ - (M : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α := ℝ) hK.ne' hKM)
          (sq_nonneg R)
      _ ≤ R ^ 2 * (K : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ ≤ R := by
        rw [← div_eq_mul_inv, div_le_iff₀ hK0]
        nlinarith
  calc
    _ ≤ ∑ k ∈ Ioc 0 M, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_Ioc] at hk ⊢
        exact ⟨hk.1, hk.2.trans (le_max_right _ _)⟩
      · intro k _ _
        positivity
    _ = (∑ k ∈ Ioc 0 K, (1 + ((k : ℝ) / R) ^ 2)⁻¹) +
        ∑ k ∈ Ioc K M, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by rw [hsplit, sum_union hd]
    _ ≤ (K : ℝ) + R := add_le_add hnear hfar
    _ ≤ 2 * R + 1 := by linarith

lemma mrt_nat_distance_sum (φ : ℕ → ℝ) (hφ : ∀ k, 0 ≤ φ k)
    {m N : ℕ} (hm : m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N, φ (Nat.dist n m)) ≤
      φ 0 + 2 * ∑ k ∈ Ioc 0 N, φ k := by
  have hm' := mem_Ioc.mp hm
  have hsplit : Ioc 0 N = Ioc 0 m ∪ Ioc m N := by
    ext n
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 m) (Ioc m N) := by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hleft : (∑ n ∈ Ioc 0 m, φ (Nat.dist n m)) = ∑ k ∈ range m, φ k := by
    apply sum_bij (fun n _ => m - n)
    · intro n hn
      have hn' := mem_Ioc.mp hn
      simp only [mem_range]
      omega
    · intro n hn n' hn' he
      have h1 := mem_Ioc.mp hn
      have h2 := mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk' := mem_range.mp hk
      refine ⟨m - k, mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le (mem_Ioc.mp hn).2]
  have hright : (∑ n ∈ Ioc m N, φ (Nat.dist n m)) = ∑ k ∈ Ioc 0 (N - m), φ k := by
    apply sum_bij (fun n _ => n - m)
    · intro n hn
      have hn' := mem_Ioc.mp hn
      simp only [mem_Ioc]
      omega
    · intro n hn n' hn' he
      have h1 := mem_Ioc.mp hn
      have h2 := mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk' := mem_Ioc.mp hk
      refine ⟨m + k, mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le_right (mem_Ioc.mp hn).1.le]
  have hrange : range m = insert 0 (Ioc 0 (m - 1)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  have hzero : 0 ∉ Ioc 0 (m - 1) := by simp
  conv_lhs => rw [hsplit, sum_union hd, hleft, hright, hrange, sum_insert hzero]
  have hL : (∑ k ∈ Ioc 0 (m - 1), φ k) ≤ ∑ k ∈ Ioc 0 N, φ k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk' := mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1, by omega⟩
    · intro k _ _
      exact hφ k
  have hR : (∑ k ∈ Ioc 0 (N - m), φ k) ≤ ∑ k ∈ Ioc 0 N, φ k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk' := mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1, by omega⟩
    · intro k _ _
      exact hφ k
  linarith

lemma mrt_log_nat_gap {m n N : ℕ} (hm : m ∈ Ioc 0 N) (hn : n ∈ Ioc 0 N) :
    (Nat.dist m n : ℝ) / (N : ℝ) ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
  have hm' := mem_Ioc.mp hm
  have hn' := mem_Ioc.mp hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm'.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'.1
  rcases le_total m n with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm0 (by exact_mod_cast h)))]
    exact mrt_log_gap hm0 (by exact_mod_cast h) (by exact_mod_cast hn'.2)
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast h)))]
    exact mrt_log_gap hn0 (by exact_mod_cast h) (by exact_mod_cast hm'.2)

theorem mrt_logarithmic_kernel_row {T : ℝ} (hT : 0 < T) {N m : ℕ}
    (hm : m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N,
      2 * T / (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)) ≤
      8 * (T + (N : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (mem_Ioc.mp hm).1.trans_le (mem_Ioc.mp hm).2
  let R := (N : ℝ) / T
  have hR : 0 < R := div_pos hN hT
  have hterm (n : ℕ) (hn : n ∈ Ioc 0 N) :
      2 * T / (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) ≤
      2 * T * (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ := by
    have hgap := mrt_log_nat_gap hn hm
    rw [abs_sub_comm] at hgap
    have hsq : ((Nat.dist n m : ℝ) / (N : ℝ)) ^ 2 ≤
        (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hgap 2
    have he : ((Nat.dist n m : ℝ) / R) ^ 2 =
        T ^ 2 * ((Nat.dist n m : ℝ) / (N : ℝ)) ^ 2 := by
      dsimp only [R]
      field_simp
    rw [he, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (sq_nonneg T))
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, 2 * T * (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ :=
      sum_le_sum hterm
    _ = 2 * T * ∑ n ∈ Ioc 0 N, (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ :=
      (mul_sum _ _ _).symm
    _ ≤ 2 * T * (1 + 2 * (2 * R + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd := mrt_nat_distance_sum (fun k => (1 + ((k : ℝ) / R) ^ 2)⁻¹)
        (fun _ => by positivity) hm
      have hd' : (∑ n ∈ Ioc 0 N, (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹) ≤
          1 + 2 * ∑ k ∈ Ioc 0 N, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by
        simpa only [Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0), add_zero,
          inv_one] using hd
      exact hd'.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mrt_quadratic_gap_sum hR N)
          (by norm_num : (0 : ℝ) ≤ 2)))
    _ ≤ 8 * (T + (N : ℝ)) := by
      dsimp only [R]
      have hc : T * ((N : ℝ) / T) = N := mul_div_cancel₀ _ hT.ne'
      nlinarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTMeanSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate

noncomputable def mrtExponentialPolynomial {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, a i * Complex.exp ((freq i * t : ℝ) * Complex.I)

lemma mrt_phase_pair (x y : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) *
        conj (Complex.exp ((y : ℂ) * Complex.I)) =
      Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, ofReal_sub]
  ring

lemma mrt_weighted_square_expansion {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (T t : ℝ) :
    ((Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S,
        (a i * conj (a j)) * mrtMeanSquareKernel T (freq i - freq j) t := by
  rw [ofReal_mul, ofReal_pow, ← Complex.mul_conj']
  simp only [mrtExponentialPolynomial, map_sum, sum_mul, mul_sum]
  rw [sum_comm (s := S) (t := S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  have hp := mrt_phase_pair (freq i * t) (freq j * t)
  have he : (((freq i - freq j) * t : ℝ) : ℂ) * Complex.I =
      ((freq i * t - freq j * t : ℝ) : ℂ) * Complex.I := by congr 1; push_cast; ring
  dsimp only [mrtMeanSquareKernel]
  rw [he, ← hp]
  ring

lemma mrt_weighted_square_integrable {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => Real.exp (-|t| / T) *
      ‖mrtExponentialPolynomial S a freq t‖ ^ 2) := by
  have hi : Integrable (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * mrtMeanSquareKernel T (freq i - freq j) t) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (mrtMeanSquareKernel_integrable hT (freq i - freq j)).const_mul _
  have he : (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
      (a i * conj (a j)) * mrtMeanSquareKernel T (freq i - freq j) t) =
      fun t => ((Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    exact (mrt_weighted_square_expansion S a freq T t).symm
  rw [he] at hi
  simpa only [RCLike.re_to_complex, ofReal_re] using hi.re


theorem mrt_weighted_mean_square {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)).re *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  have he : (∫ t : ℝ, ((Real.exp (-|t| / T) *
      ‖mrtExponentialPolynomial S a freq t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)) *
        ((2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2) : ℝ) : ℂ) := by
    simp_rw [mrt_weighted_square_expansion]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul, integral_mrtMeanSquareKernel hT]
      · intro j _
        exact (mrtMeanSquareKernel_integrable hT (freq i - freq j)).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact (mrtMeanSquareKernel_integrable hT (freq i - freq j)).const_mul _
  rw [integral_complex_ofReal] at he
  have hr := congrArg Complex.re he
  simpa only [ofReal_re, Complex.re_sum, mul_re, ofReal_im, mul_zero, sub_zero] using hr

lemma mrt_weighted_mean_square_le {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ * ‖a j‖ *
        (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
  rw [mrt_weighted_mean_square S a freq hT]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul, norm_conj] using Complex.re_le_norm (a i * conj (a j))


lemma mrt_symmetric_row_bound {ι : Type*} (S : Finset ι) (K : ι → ι → ℝ)
    (v : ι → ℝ) (C : ℝ) (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ C) :
    (∑ i ∈ S, ∑ j ∈ S, v i * v j * K i j) ≤ C * ∑ i ∈ S, (v i) ^ 2 := by
  have he : (∑ i ∈ S, ∑ j ∈ S, ((v i) ^ 2 + (v j) ^ 2) / 2 * K i j) =
      ∑ i ∈ S, (v i) ^ 2 * ∑ j ∈ S, K i j := by
    simp only [add_div, add_mul, sum_add_distrib]
    rw [sum_comm (s := S) (t := S) (f := fun i j => (v j) ^ 2 / 2 * K i j)]
    simp only [← mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hk : (∑ j ∈ S, K j i) = ∑ j ∈ S, K i j :=
      sum_congr rfl fun j hj => hsymm j hj i hi
    rw [hk]
    ring
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((v i) ^ 2 + (v j) ^ 2) / 2 * K i j := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (hK i hi j hj)
      nlinarith [sq_nonneg (v i - v j)]
    _ = _ := he
    _ ≤ ∑ i ∈ S, (v i) ^ 2 * C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, mul_comm]

theorem mrt_weighted_mean_square_of_rows {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hrow : ∀ i ∈ S, (∑ j ∈ S, 2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t : ℝ, Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2) ≤
      C * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  apply (mrt_weighted_mean_square_le S a freq hT).trans
  apply mrt_symmetric_row_bound S _ (fun i => ‖a i‖) C
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]

lemma mrtExponentialPolynomial_continuous {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) : Continuous (mrtExponentialPolynomial S a freq) := by
  unfold mrtExponentialPolynomial
  fun_prop

lemma mrt_unweighted_mean_square_le {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtExponentialPolynomial S a freq t‖ ^ 2) ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2 := by
  have hf := (mrtExponentialPolynomial_continuous S a freq).norm.pow 2
  have hi := mrt_weighted_square_integrable S a freq hT
  have hc : Continuous (fun t : ℝ => Real.exp (-|t| / T) *
      ‖mrtExponentialPolynomial S a freq t‖ ^ 2) := by
    exact (Real.continuous_exp.comp (continuous_abs.neg.div_const T)).mul hf
  have hb : -T ≤ T := by linarith
  calc
    _ ≤ ∫ t in -T..T, Real.exp 1 * (Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2) := by
      apply intervalIntegral.integral_mono_on hb (hf.intervalIntegrable (-T) T)
        ((continuous_const.mul hc).intervalIntegrable (-T) T)
      intro t ht
      have hat : |t| ≤ T := abs_le.mpr ht
      have hh : 0 ≤ 1 + -|t| / T := by
        have := (div_le_one hT).mpr hat
        rw [neg_div]
        linarith
      have he : 1 ≤ Real.exp 1 * Real.exp (-|t| / T) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp hh
      change ‖mrtExponentialPolynomial S a freq t‖ ^ 2 ≤
        Real.exp 1 * (Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2)
      nlinarith [sq_nonneg ‖mrtExponentialPolynomial S a freq t‖]
    _ = Real.exp 1 * ∫ t in -T..T, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by positivity)


theorem mrt_dirichlet_mean_square (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖mrtExponentialPolynomial (Finset.Ioc 0 N) a (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + (N : ℝ)) * ∑ n ∈ Finset.Ioc 0 N, ‖a n‖ ^ 2 := by
  have hrow : ∀ m ∈ Finset.Ioc 0 N,
      (∑ n ∈ Finset.Ioc 0 N, 2 * T /
        (1 + T ^ 2 * (-Real.log (m : ℝ) - -Real.log (n : ℝ)) ^ 2)) ≤
          8 * (T + (N : ℝ)) := by
    intro m hm
    convert mrt_logarithmic_kernel_row hT hm using 1
    apply sum_congr rfl
    intro n _
    congr 2
    ring
  calc
    _ ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial (Finset.Ioc 0 N) a (fun n => -Real.log (n : ℝ)) t‖ ^ 2 :=
      mrt_unweighted_mean_square_le _ _ _ hT
    _ ≤ Real.exp 1 * (8 * (T + (N : ℝ)) * ∑ n ∈ Finset.Ioc 0 N, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mrt_weighted_mean_square_of_rows _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _ := by ring

end TwoPointCorrelations

end OAI

end
