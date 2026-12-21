import Conjectures.Goldbach.AlreadZetaCompositumC4.Block013
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block009
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.PrimeCounting

section FileCycVariance
/-!
SPDX-License-Identifier: Apache-2.0

# 等频接触在 M 处的方差界与极化

只放大同一底域标签内的非对角项。不要求原矩阵对角为零。
用 GBContact 的 fiber_polar 计算放大后的极化。
-/
noncomputable section

open NumberField Module
open scoped Classical Pointwise
open Goldbach.Arithmetic.Contact

namespace Goldbach.Cyclotomic

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable {K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ}

section Vanishing
variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

theorem spread_label_zero (hne : p ≠ M) (h : Tested P p 0 K)
    (a : (ZMod M)ˣ → ℝ) (w : Gal(E/ℚ) → ℝ) :
    spread K (labelPull F E M a) w = 0 := by
  refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : K g k = 0
  · rw [hk, zero_mul]
  simp only [labelPull, same_label F E M p P hne (h.support hk), sub_self, zero_mul, mul_zero]

theorem spread_base_zero (hu : ¬ (p : ℤ) ∣ discr F) (h : Tested P p 0 K)
    (x : Gal(F/ℚ) → ℝ) (w : Gal(E/ℚ) → ℝ) :
    spread K (basePull F E M x) w = 0 := by
  obtain ⟨τ, _, ht⟩ := base_support F E M p P hu
  refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : K g k = 0
  · rw [hk, zero_mul]
  simp only [basePull, ht 0 g k (h.support hk), pow_zero, one_mul, sub_self, zero_mul, mul_zero]

end Vanishing

variable (hd : ¬ (M : ℤ) ∣ discr F)

def capKernel (g k : Gal(E/ℚ)) : ℝ :=
  fiber (Real.log M) (tags F E M g) (tags F E M k)

def rowMean (x : Gal(E/ℚ) → ℝ) (b : Gal(F/ℚ)) : ℝ :=
  mean (fun i : Gal(F/ℚ) × (ZMod M)ˣ => x (lift F E M hd i.1 i.2)) b

theorem cap_polar (x y : Gal(E/ℚ) → ℝ) :
    spread (capKernel F E M) x y / 2 =
      Real.log M * ∑ g, y g * (x g - rowMean F E M hd x (tags F E M g).1) := by
  let u (w : Gal(E/ℚ) → ℝ) (i : Gal(F/ℚ) × (ZMod M)ˣ) := w (lift F E M hd i.1 i.2)
  have he := fiber_polar (Real.log M) (u x) (u y)
  unfold spread at he ⊢
  simp_rw [Fintype.sum_prod_type] at he
  simp_rw [sum_lifts F E M hd]
  simp only [capKernel, tags_lift]
  exact he

include hd in
theorem cap_label (a : (ZMod M)ˣ → ℝ) (w : Gal(E/ℚ) → ℝ) :
    spread (capKernel F E M) (labelPull F E M a) w / 2 =
      Real.log M * ∑ g, w g * (a (tags F E M g).2 - labelMean M a) := by
  rw [cap_polar F E M hd]
  simp only [rowMean, mean, labelPull, tags_lift, units_cast, labelMean]

theorem cap_variance (x : Gal(E/ℚ) → ℝ) :
    spread (capKernel F E M) x x / 4 =
      Real.log M / 2 * ∑ g, (x g - rowMean F E M hd x (tags F E M g).1)^2 := by
  let y (g : Gal(E/ℚ)) := x g - rowMean F E M hd x (tags F E M g).1
  have he : spread (capKernel F E M) x x = spread (capKernel F E M) x y := by
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hb : (tags F E M g).1 = (tags F E M k).1
    · simp only [y, hb, sub_sub_sub_cancel_right]
    · simp only [capKernel, fiber, if_neg hb, zero_mul]
  rw [he]
  have ha := cap_polar F E M hd x y
  simp only [y, ← sq] at ha
  linarith only [ha]

section Special

variable (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M : ℤ)})]

include hd in
theorem cap_off_diag (h : Tested P M 0 K) {g k : Gal(E/ℚ)} (hg : g ≠ k) :
    K g k ≤ capKernel F E M g k := by
  unfold capKernel fiber
  split
  · rename_i hb
    have hr : (tags F E M g).2 ≠ (tags F E M k).2 :=
      fun he => hg (tags_injective F E M (Prod.ext hb he))
    rw [units_cast]
    exact root_cap F E M P h g k (.inr hr)
  · rename_i hb
    by_contra! hp
    obtain ⟨τ, _, ht⟩ := base_support F E M M P hd
    exact hb (by simpa only [pow_zero, one_mul] using ht 0 g k (h.support hp.ne'))

include hd in
theorem cap_spread_le (h : Tested P M 0 K) (x : Gal(E/ℚ) → ℝ) :
    spread K x x ≤ spread (capKernel F E M) x x := by
  refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun k _ => ?_
  by_cases he : g = k
  · simp [he]
  exact mul_le_mul_of_nonneg_right (cap_off_diag F E M hd P h he) (mul_self_nonneg _)

theorem special_variance (h : Tested P M 0 K) (x : Gal(E/ℚ) → ℝ) :
    spread K x x / 4 ≤ Real.log M / 2 * ∑ b : Gal(F/ℚ), ∑ r : (ZMod M)ˣ,
      (x (lift F E M hd b r) - rowMean F E M hd x b)^2 := by
  refine (div_le_div_of_nonneg_right (cap_spread_le F E M hd P h x)
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  rw [cap_variance F E M hd, sum_lifts F E M hd]
  simp only [tags_lift]

theorem special_discr_bound (h : Tested P M 0 K) (hs : ∀ g k, K g k = K k g)
    {δ : ℝ} (hδ : δ ≤ density K) (x : Gal(E/ℚ) → ℝ) :
    δ / 2 * (∑ g, (x g)^2) - mixed (shifted K) x x / 2 ≤
      Real.log M / 2 * ∑ b : Gal(F/ℚ), ∑ r : (ZMod M)ˣ,
        (x (lift F E M hd b r) - rowMean F E M hd x b)^2 :=
  (discr_upper K (shifted K) hs (fun _ _ => le_rfl) hδ x).trans
    (special_variance F E M hd P h.average x)

end Special
end Goldbach.Cyclotomic
end
end FileCycVariance

section FileCycBad
/-!
SPDX-License-Identifier: Apache-2.0

# 底域坏素数的统一代价

分离整数 D 在选择辅助扩张前固定。每个 p 只花 v_p(D) log p。
同频只在相同圆分标签间有贡献。先对底域整行差平方求和，
最后才使用二次矩上界，因此辅助扩张的次数完全约掉。
-/
noncomputable section

open NumberField Module
open scoped Classical Pointwise
open Goldbach.Arithmetic.Contact

namespace Goldbach.Cyclotomic

def badCost (D p : ℕ) : ℝ := (D.factorization p : ℝ) * Real.log p

theorem badCost_nonneg (D p : ℕ) : 0 ≤ badCost D p := by
  by_cases hp : p = 0
  · simp [badCost, hp]
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))

theorem badCost_total {D : ℕ} (hD : D ≠ 0) :
    ∑ p ∈ D.primeFactors, badCost D p = Real.log D := by
  have he : (D : ℝ) = ∏ p ∈ D.primeFactors, (p : ℝ) ^ D.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hD
  have hn (p : ℕ) (hp : p ∈ D.primeFactors) : (p : ℝ) ^ D.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  calc
    _ = ∑ p ∈ D.primeFactors, Real.log ((p : ℝ) ^ D.factorization p) :=
      Finset.sum_congr rfl fun p _ => (Real.log_pow (p : ℝ) (D.factorization p)).symm
    _ = _ := (Real.log_prod hn).symm.trans (congrArg Real.log he.symm)

theorem badCost_sum {D : ℕ} (hD : D ≠ 0) (S : Finset ℕ) :
    ∑ p ∈ S, badCost D p ≤ Real.log D := by
  rw [← badCost_total hD]
  have he : ∑ p ∈ S ∩ D.primeFactors, badCost D p = ∑ p ∈ S, badCost D p := by
    refine Finset.sum_subset Finset.inter_subset_left fun p hp hn => ?_
    have ho : p ∉ D.primeFactors := fun hd => hn (Finset.mem_inter.mpr ⟨hp, hd⟩)
    rw [badCost, D.factorization.notMem_support_iff.mp ho, Nat.cast_zero, zero_mul]
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun p _ _ => badCost_nonneg D p)

def variation {F : Type} [Field F] [NumberField F] (x : Gal(F/ℚ) → ℝ) : ℝ :=
  (∑ b, ∑ t, (x b - x t)^2) / 4

theorem variation_nonneg {F : Type} [Field F] [NumberField F] (x : Gal(F/ℚ) → ℝ) :
    0 ≤ variation x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem variation_bound {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (x : Gal(F/ℚ) → ℝ) : variation x ≤ (finrank ℚ F : ℝ) / 2 * ∑ b, (x b)^2 := by
  let A : Gal(F/ℚ) → Gal(F/ℚ) → ℝ := fun _ _ => 1
  have ha (b : Gal(F/ℚ)) : ∑ t, A b t = (finrank ℚ F : ℝ) := by
    simp only [A, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hm : mixed A x x = (∑ b, x b)^2 := by
    simp only [mixed, A, one_mul, sq, Finset.sum_mul_sum]
  have hv : variation x = spread A x x / 4 := by simp only [variation, spread, A, one_mul, sq]
  rw [hv, spread_identity A (fun _ _ => rfl) ha, hm]
  linarith only [sq_nonneg (∑ b, x b)]

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
  [P.LiesOver (Ideal.span {(p : ℤ)})]
variable {K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ} {D : ℕ}

theorem bad_entry (hne : p ≠ M) (hD : D ≠ 0) (hs : Separates F D)
    (h : Tested P p 0 K) {g k : Gal(E/ℚ)} (hg : g ≠ k) :
    K g k ≤ badCost D p := by
  by_cases hk : K g k = 0
  · rw [hk]
    exact badCost_nonneg _ _
  obtain ⟨y, hy⟩ := off_diagonal_metric F E M p P hne (h.support hk) hg hD hs
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hx := pow_pos (inv_pos.mpr hp) (D.factorization p)
  have ht := h.test g k y (by simpa only [pow_zero, pow_one] using hx.trans_le hy)
  rw [pow_zero, pow_one] at ht
  refine ht.trans ((neg_le_neg (Real.log_le_log hx hy)).trans_eq ?_)
  rw [Real.log_pow, Real.log_inv, mul_neg, neg_neg, badCost]

def sameRootCap (C : ℝ) (g k : Gal(E/ℚ)) : ℝ :=
  if (tags F E M g).2 = (tags F E M k).2 then C else 0

theorem sameRoot_spread (hd : ¬ (M : ℤ) ∣ discr F) (C : ℝ) (x : Gal(F/ℚ) → ℝ) :
    spread (sameRootCap F E M C) (basePull F E M x) (basePull F E M x) / 4 =
      (M - 1 : ℝ) * (C * variation x) := by
  unfold spread
  simp_rw [sum_lifts F E M hd]
  simp only [sameRootCap, basePull, tags_lift, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, units_cast,
    ← Finset.mul_sum, ← sq, variation]
  ring

theorem bad_spread (hd : ¬ (M : ℤ) ∣ discr F) (hne : p ≠ M)
    (hD : D ≠ 0) (hs : Separates F D) (h : Tested P p 0 K) (x : Gal(F/ℚ) → ℝ) :
    spread K (basePull F E M x) (basePull F E M x) / 4 ≤
      (M - 1 : ℝ) * (badCost D p * variation x) := by
  rw [← sameRoot_spread F E M hd]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun k _ => ?_
  by_cases he : g = k
  · simp [he]
  apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
  unfold sameRootCap
  split
  · exact bad_entry F E M p P hne hD hs h he
  · rename_i hr
    by_contra! hk
    exact hr (same_label F E M p P hne (h.support hk.ne'))

theorem base_spread_bound (hd : ¬ (M : ℤ) ∣ discr F) (hD : D ≠ 0) (hs : Separates F D)
    (h : Tested P p 0 K) (x : Gal(F/ℚ) → ℝ) :
    spread K (basePull F E M x) (basePull F E M x) / 4 / (M - 1 : ℝ) ≤
      badCost D p * variation x := by
  by_cases hu : (p : ℤ) ∣ discr F
  · have hne : p ≠ M := fun he => hd (he ▸ hu)
    rw [div_le_iff₀ (width_pos M), mul_comm _ (M - 1 : ℝ)]
    exact bad_spread F E M p P hd hne hD hs h x
  · rw [spread_base_zero F E M p P hu h, zero_div, zero_div]
    exact mul_nonneg (badCost_nonneg D p) (variation_nonneg x)

end Goldbach.Cyclotomic
end
end FileCycBad

section FileCycBill
/-!
SPDX-License-Identifier: Apache-2.0

# 有限批次的实际局部读数

允许矩阵随素位、位移及槽改变。正位移按任意实标量相加，
可在权非负时删去带负号的小素数项。等频项沿用 GBContact.discr_upper。
-/
noncomputable section

open NumberField Module
open scoped Classical Pointwise
open Goldbach.Arithmetic.Contact

namespace Goldbach.Cyclotomic

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- 共轭平均也等于不同底域 Frobenius 元素的等权平均。 -/
theorem distinct_class_pair {L : Type} [Field L] [NumberField L]
    (τ : Gal(L/ℚ)) (d : ℕ) (x y : Gal(L/ℚ) → ℝ) :
    classPair τ d x y =
      (∑ t : {s : Gal(L/ℚ) // IsConj τ s}, frobPair t.val d x y) /
        (Fintype.card {s : Gal(L/ℚ) // IsConj τ s} : ℝ) := by
  let C := {s : Gal(L/ℚ) // IsConj τ s}
  let f (s : Gal(L/ℚ)) := frobPair s d x y
  have : Nonempty C := ⟨⟨τ, IsConj.refl τ⟩⟩
  have hc : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hg : (Fintype.card Gal(L/ℚ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht (t : C) : (∑ a : Gal(L/ℚ), f (a * t.val * a⁻¹)) =
      ∑ a : Gal(L/ℚ), f (a * τ * a⁻¹) := by
    obtain ⟨b, hb⟩ := isConj_iff.mp t.property
    rw [← Equiv.sum_comp (Equiv.mulRight b) (fun a => f (a * τ * a⁻¹))]
    refine Finset.sum_congr rfl fun a _ => ?_
    change f (a * t.val * a⁻¹) = f (a*b * τ * (a*b)⁻¹)
    rw [← hb, mul_inv_rev]
    simp only [mul_assoc]
  have ha (a : Gal(L/ℚ)) : (∑ t : C, f (a * t.val * a⁻¹)) = ∑ t : C, f t.val := by
    let e := (Equiv.mulLeft a).trans (Equiv.mulRight a⁻¹)
    have h (s : Gal(L/ℚ)) : IsConj τ s ↔ IsConj τ (e s) := by
      have he : IsConj s (e s) := isConj_iff.mpr ⟨a, rfl⟩
      exact ⟨fun h => h.trans he, fun h => h.trans he.symm⟩
    exact Equiv.sum_comp (Equiv.subtypeEquiv e h) (fun t : C => f t.val)
  have hv : (∑ _t : C, ∑ a : Gal(L/ℚ), f (a * τ * a⁻¹)) =
      ∑ _a : Gal(L/ℚ), ∑ t : C, f t.val := by
    calc
      _ = ∑ t : C, ∑ a : Gal(L/ℚ), f (a * t.val * a⁻¹) :=
        Finset.sum_congr rfl fun t _ => (ht t).symm
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => ha a
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hv
  rw [classPair, div_eq_div_iff hg hc, mul_comm, mul_comm _ (Fintype.card Gal(L/ℚ) : ℝ)]
  exact hv

def separator (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] : ℕ :=
  (positive_separator F).choose

theorem separator_spec (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    separator F ≠ 0 ∧ Separates F (separator F) := (positive_separator F).choose_spec

def badConstant (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] : ℝ :=
  Real.log (separator F) * ((finrank ℚ F : ℝ) / 2)

def diagonalRead (L : Type) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime]
    (K : Above L p → Gal(L/ℚ) → Gal(L/ℚ) → ℝ)
    (δ : Above L p → ℝ) (x : Gal(L/ℚ) → ℝ) : ℝ :=
  placeAvg L p fun v => δ v / 2 * (∑ g, (x g)^2) - mixed (shifted (K v)) x x / 2

def crossRead (L : Type) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime]
    (K : Above L p → Gal(L/ℚ) → Gal(L/ℚ) → ℝ)
    (x y : Gal(L/ℚ) → ℝ) : ℝ :=
  placeAvg L p fun v => mixed (shifted (K v)) x y

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M : ℤ) ∣ discr F)

include hd in
theorem diagonal_bound (p : ℕ) [Fact p.Prime]
    (K : Above E p → Gal(E/ℚ) → Gal(E/ℚ) → ℝ) (δ : Above E p → ℝ)
    (h : ∀ v : Above E p, Tested v.val p 0 (K v))
    (hs : ∀ v g k, K v g k = K v k g)
    (hδ : ∀ v, δ v ≤ density (K v)) (x : Gal(F/ℚ) → ℝ) :
    diagonalRead E p K δ (basePull F E M x) / (M - 1 : ℝ) ≤
      badCost (separator F) p * variation x := by
  have : IsGalois ℚ E := galois F E M
  obtain ⟨hn, ht⟩ := separator_spec F
  rw [diagonalRead, placeAvg_div, ← placeAvg_const E p (badCost (separator F) p * variation x)]
  refine placeAvg_mono E p fun v => ?_
  exact (div_le_div_of_nonneg_right
    (discr_upper (K v) (shifted (K v)) (hs v) (fun _ _ => le_rfl) (hδ v) (basePull F E M x))
    (width_pos M).le).trans (base_spread_bound F E M p v.val hd hn ht (h v).average x)

theorem prime_cost (S : Finset Nat.Primes) {D : ℕ} (hD : D ≠ 0) :
    ∑ p : S, badCost D p.val.val ≤ Real.log D := by
  have he := badCost_sum hD (S.image (fun p : Nat.Primes => p.val))
  have hi : Function.Injective (fun p : Nat.Primes => p.val) := fun _ _ h => Subtype.ext h
  rw [Finset.sum_image hi.injOn] at he
  rw [Finset.sum_coe_sort S (fun p : Nat.Primes => badCost D p.val)]
  exact he

include hd in
theorem diagonal_bill (S : Finset Nat.Primes)
    (K : ∀ p : S, Above E p.val.val → Gal(E/ℚ) → Gal(E/ℚ) → ℝ)
    (δ : ∀ p : S, Above E p.val.val → ℝ)
    (h : ∀ (p : S) (v : Above E p.val.val), Tested v.val p.val.val 0 (K p v))
    (hs : ∀ p v g k, K p v g k = K p v k g)
    (hδ : ∀ p v, δ p v ≤ density (K p v)) (x : Gal(F/ℚ) → ℝ) :
    (∑ p : S, diagonalRead E p.val.val (K p) (δ p) (basePull F E M x)) / (M - 1 : ℝ) ≤
      badConstant F * ∑ b, (x b)^2 := by
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (s := Finset.univ) fun (p : S) _ =>
    diagonal_bound F E M hd p.val.val (K p) (δ p) (h p) (hs p) (hδ p) x).trans ?_
  have hn := (separator_spec F).1
  rw [← Finset.sum_mul, badConstant, mul_assoc]
  exact mul_le_mul (prime_cost S hn) (variation_bound x) (variation_nonneg x)
    (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))

section CrossTerms
variable {I : Type} (p : I → Nat.Primes) (d : I → ℕ)
variable (K : ∀ i, Above E (p i).val → Gal(E/ℚ) → Gal(E/ℚ) → ℝ)
variable (h : ∀ i (v : Above E (p i).val), Tested v.val (p i).val (d i) (K i v))
variable (hpos : ∀ i, 0 < d i) (hr : ∀ i v g, (∑ k, K i v g k) = Real.log (p i).val)
variable (x y : I → Gal(F/ℚ) → ℝ) (w : I → ℝ)

include hd h hpos hr in
theorem cross_sum (S : Finset I) (hu : ∀ i ∈ S, ¬ ((p i).val : ℤ) ∣ discr F)
    (q : ∀ i, Above F (p i).val) :
    (∑ i ∈ S, w i * crossRead E (p i).val (K i) (basePull F E M (x i)) (basePull F E M (y i))) /
        (M - 1 : ℝ) =
      ∑ i ∈ S, w i * (Real.log (p i).val *
        classPair (chosenFrob F (p i).val (q i)) (d i) (x i) (y i)) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_div_assoc]
  exact congrArg (fun z : ℝ => w i * z)
    (class_read F E M (p i).val hd (hu i hi) (q i) (chosenFrob_spec F (p i).val (q i))
      (K := fun v => shifted (K i v))
      (fun v => Cross.of_rows (h i v) (hpos i) (hr i v)) (x i) (y i))

variable [Fintype I]

include hd h hpos hr in
theorem cross_keep (S : Finset I) (hu : ∀ i ∈ S, ¬ ((p i).val : ℤ) ∣ discr F)
    (q : ∀ i, Above F (p i).val)
    (hw : ∀ i ∉ S, 0 ≤ w i) (hx : ∀ i ∉ S, ∀ b, 0 ≤ x i b) (hy : ∀ i ∉ S, ∀ b, 0 ≤ y i b) :
    -((∑ i, w i * crossRead E (p i).val (K i) (basePull F E M (x i)) (basePull F E M (y i))) /
        (M - 1 : ℝ)) ≤
      -(∑ i ∈ S, w i * (Real.log (p i).val *
        classPair (chosenFrob F (p i).val (q i)) (d i) (x i) (y i))) := by
  rw [← cross_sum F E M hd p d K h hpos hr x y w S hu q]
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (width_pos M).le
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ hi => ?_
  apply mul_nonneg (hw i hi)
  unfold crossRead placeAvg
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) ?_
  exact neg_nonpos.mp ((Cross.of_rows (h i v) (hpos i) (hr i v)).discard
    (x := basePull F E M (x i)) (y := basePull F E M (y i))
    (fun g => hx i hi (tags F E M g).1) (fun g => hy i hi (tags F E M g).1))

include hd h hpos hr in
/-- 同频与跨频合成的有限处上界。只要求删去的项权非负，保留项可以带符号。 -/
theorem finite_reading (S : Finset I) (hu : ∀ i ∈ S, ¬ ((p i).val : ℤ) ∣ discr F)
    (q : ∀ i, Above F (p i).val)
    (hw : ∀ i ∉ S, 0 ≤ w i) (hx : ∀ i ∉ S, ∀ b, 0 ≤ x i b) (hy : ∀ i ∉ S, ∀ b, 0 ≤ y i b)
    (T : Finset Nat.Primes)
    (A : ∀ r : T, Above E r.val.val → Gal(E/ℚ) → Gal(E/ℚ) → ℝ)
    (δ : ∀ r : T, Above E r.val.val → ℝ)
    (ha : ∀ (r : T) (v : Above E r.val.val), Tested v.val r.val.val 0 (A r v))
    (hs : ∀ r v g k, A r v g k = A r v k g)
    (hδ : ∀ r v, δ r v ≤ density (A r v)) (z : Gal(F/ℚ) → ℝ) :
    ((∑ r : T, diagonalRead E r.val.val (A r) (δ r) (basePull F E M z)) -
      (∑ i, w i * crossRead E (p i).val (K i) (basePull F E M (x i)) (basePull F E M (y i)))) /
        (M - 1 : ℝ) ≤
      badConstant F * (∑ b, (z b)^2) -
      ∑ i ∈ S, w i * (Real.log (p i).val *
        classPair (chosenFrob F (p i).val (q i)) (d i) (x i) (y i)) := by
  rw [sub_div]
  exact sub_le_sub (diagonal_bill F E M hd T A δ ha hs hδ z)
    (neg_le_neg_iff.mp (cross_keep F E M hd p d K h hpos hr x y w S hu q hw hx hy))

end CrossTerms
end Goldbach.Cyclotomic
end
end FileCycBill

section FileCYBase
/-!
# 圆分单位标签的实进位与有限支撑

计数的右端点包含在内。实数上的 N 只在非负自变量上解释为计数。
不涉及任何数域扩张的选择。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt

variable {M : ℕ} [Fact M.Prime]

def r (j : (ZMod M)ˣ) : ℝ := (j.val.val : ℝ) / M
def N (a x : ℝ) : ℝ := (⌊x+1-a⌋₊ : ℝ)
def G (a x : ℝ) : ℝ := ∑ k ∈ range ⌊x+1-a⌋₊, log (k+a)
def rho (x : ℝ) := 1/2 - Int.fract x

def D (j : (ZMod M)ˣ) (α β u : ℝ) :=
  N (r j) (α*u) - N (r j) (β*u) - N 1 ((α-β)*u)

def avg (f : (ZMod M)ˣ → ℝ) : ℝ := (∑ j, f j) / ((M:ℝ)-1)

def unit (n : ℕ) (hn : ¬M ∣ n) : (ZMod M)ˣ :=
  Units.mk0 (n : ZMod M) (mt (ZMod.natCast_eq_zero_iff n M).mp hn)

def down (j : (ZMod M)ˣ) (n : ℕ) (f : (ZMod M)ˣ → ℝ) :=
  if h : M ∣ n then avg f else f (j / unit n h)

def up (j : (ZMod M)ˣ) (n : ℕ) (f : (ZMod M)ˣ → ℝ) :=
  if h : M ∣ n then avg f else f (j * unit n h)

def low (j : (ZMod M)ˣ) (α β u : ℝ) (m : ℕ) :=
  ∑ n ∈ Icc 1 m, Λ n * down j n (fun i => D i α β (u/n))

def A (R : ℝ) := ∑ n ∈ Icc 1 ⌊R⌋₊, Λ n / n
def S (R v : ℝ) := ∑ n ∈ Icc 1 ⌊R⌋₊, Λ n / n * rho (n*v)

def high (j : (ZMod M)ˣ) (α β u R : ℝ) :=
  ∑ n ∈ Icc 1 ⌊R⌋₊, Λ n / n * up j n (fun i => D i α β (n*u))

theorem mod_gt_one (M : ℕ) [Fact M.Prime] : 1 < (M : ℝ) := by
  exact_mod_cast (Fact.out : M.Prime).one_lt

theorem mod_pos (M : ℕ) [Fact M.Prime] : 0 < (M : ℝ) := by
  linarith [mod_gt_one M]

theorem rep_pos (j : (ZMod M)ˣ) : 0 < j.val.val :=
  Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp j.ne_zero)

theorem r_pos (j : (ZMod M)ˣ) : 0 < r j :=
  div_pos (by exact_mod_cast rep_pos j) (mod_pos M)

theorem r_lt (j : (ZMod M)ˣ) : r j < 1 :=
  (div_lt_one (mod_pos M)).mpr (by exact_mod_cast ZMod.val_lt j.val)

theorem mul_r (j : (ZMod M)ˣ) : (M:ℝ)*r j = j.val.val :=
  mul_div_cancel₀ _ (mod_pos M).ne'

theorem r_neg (j : (ZMod M)ˣ) : r (-j) = 1-r j := by
  have hx : (-j).val = -j.val := rfl
  unfold r
  rw [hx,ZMod.neg_val,ite_eq_right j.ne_zero,Nat.cast_sub (ZMod.val_lt _).le]
  field_simp [(mod_pos M).ne']

theorem N_one (x : ℝ) : N 1 x = ⌊x⌋₊ := by simp [N]

theorem N_rho {a x : ℝ} (ha : a ≤ 1) (hx : 0 ≤ x) :
    N a x = x + (1/2-a) + rho (x-a) := by
  rw [N,natCast_floor_eq_intCast_floor (by linarith : 0 ≤ x+1-a)]
  have h := Int.fract_add_one (x-a)
  rw [show x+1-a=x-a+1 by ring]
  unfold rho
  rw [← h,Int.fract]
  ring

theorem N_first {a x : ℝ} (hx : x < a) : N a x = 0 := by
  have h : ⌊x+1-a⌋₊ < 1 := (Nat.floor_lt' (by decide : 1 ≠ 0)).mpr (by norm_num; linarith)
  rw [N,show ⌊x+1-a⌋₊ = 0 by omega,Nat.cast_zero]

theorem N_step {a x : ℝ} (h₀ : a ≤ x) (h₁ : x < a+1) : N a x = 1 := by
  have h : 1 ≤ ⌊x+1-a⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  have ht : ⌊x+1-a⌋₊ < 2 := (Nat.floor_lt' (by decide : 2 ≠ 0)).mpr (by norm_num; linarith)
  rw [N,show ⌊x+1-a⌋₊ = 1 by omega,Nat.cast_one]

theorem D_rho (j : (ZMod M)ˣ) {α β u : ℝ} (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u) :
    D j α β u = 1/2 + rho (α*u-r j) - rho (β*u-r j) - rho ((α-β)*u) := by
  rw [D,N_rho (r_lt j).le (mul_nonneg (hb.trans ha) hu),
    N_rho (r_lt j).le (mul_nonneg hb hu),N_rho le_rfl (mul_nonneg (sub_nonneg.mpr ha) hu)]
  have he (x : ℝ) : rho (x-1) = rho x := by simp [rho]
  rw [he]
  ring

theorem rho_bound (x : ℝ) : |rho x| ≤ 1/2 := by
  rw [rho,abs_le]
  constructor <;> linarith [Int.fract_nonneg x,Int.fract_lt_one x]

theorem D_values (j : (ZMod M)ˣ) {α β u : ℝ} (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u) :
    D j α β u = 0 ∨ D j α β u = 1 := by
  let x := β*u+1-r j
  let y := (α-β)*u
  have hx : 0 ≤ x := by unfold x; linarith [mul_nonneg hb hu,r_lt j]
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr ha) hu
  have hl : ⌊x⌋₊ + ⌊y⌋₊ ≤ ⌊x+y⌋₊ := by
    rw [Nat.le_floor_iff (add_nonneg hx hy),Nat.cast_add]
    exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)
  have ht : ⌊x+y⌋₊ < ⌊x⌋₊ + ⌊y⌋₊ + 2 := by
    rw [Nat.floor_lt (add_nonneg hx hy)]
    push_cast
    linarith [Nat.lt_floor_add_one x,Nat.lt_floor_add_one y]
  rw [D,N_one,N,N,show α*u+1-r j = x+y by unfold x y; ring]
  change (⌊x+y⌋₊ : ℝ) - ⌊x⌋₊ - ⌊y⌋₊ = 0 ∨ (⌊x+y⌋₊ : ℝ) - ⌊x⌋₊ - ⌊y⌋₊ = 1
  rcases (show ⌊x+y⌋₊ = ⌊x⌋₊+⌊y⌋₊ ∨ ⌊x+y⌋₊ = ⌊x⌋₊+⌊y⌋₊+1 by omega) with h|h
  · left; rw [h,Nat.cast_add]; ring
  · right; rw [h,Nat.cast_add,Nat.cast_add,Nat.cast_one]; ring

theorem D_small (j : (ZMod M)ˣ) {α β u : ℝ} (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 ≤ u) (h : α*u < r j) : D j α β u = 0 := by
  have hz := (mul_le_mul_of_nonneg_right ha hu).trans_lt h
  have ht : (α-β)*u < 1 := by linarith [r_lt j,mul_nonneg hb hu]
  rw [D,N_first h,N_first hz,N_first ht]
  ring

theorem zero_beyond {n : ℕ} {α β u : ℝ} (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u)
    (hn : ⌊(M:ℝ)*(α*u)⌋₊ < n) (j : (ZMod M)ˣ) : D j α β (u/n) = 0 := by
  have hx := Nat.lt_of_floor_lt hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hn
  have hj : (1:ℝ) ≤ j.val.val := by exact_mod_cast rep_pos j
  apply D_small j hb ha (div_nonneg hu hp.le)
  rw [← mul_div_assoc,r,div_lt_div_iff₀ hp (mod_pos M),mul_comm _ (M:ℝ)]
  exact hx.trans_le (by simpa using mul_le_mul_of_nonneg_right hj hp.le)

theorem down_zero_beyond (j : (ZMod M)ˣ) {n : ℕ} {α β u : ℝ} (hb : 0 ≤ β)
    (ha : β ≤ α) (hu : 0 ≤ u) (hn : ⌊(M:ℝ)*(α*u)⌋₊ < n) :
    down j n (fun i => D i α β (u/n)) = 0 := by
  unfold down
  split
  · simp only [avg,zero_beyond hb ha hu hn,sum_const_zero,zero_div]
  · exact zero_beyond hb ha hu hn _

theorem low_stable (j : (ZMod M)ˣ) {m : ℕ} {α β u : ℝ} (hb : 0 ≤ β)
    (ha : β ≤ α) (hu : 0 ≤ u) (h : ⌊(M:ℝ)*(α*u)⌋₊ ≤ m) :
    low j α β u m = low j α β u ⌊(M:ℝ)*(α*u)⌋₊ := by
  symm
  apply sum_subset (Icc_subset_Icc_right h)
  intro n hn hnot
  have hh : ⌊(M:ℝ)*(α*u)⌋₊ < n := lt_of_not_ge fun he => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,he⟩)
  rw [down_zero_beyond j hb ha hu hh,mul_zero]

end Goldbach.Carry.Cyc
end
end FileCYBase

section FileCYAP
/-!
# 等差数列的计数、对数和与单位标签平均

格点 j₀ + M k 直接与 k+r≤x 对应。保留等号的端点，
故不必在跳点上使用几乎处处相等。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Real Finset
open scoped Classical
variable {M : ℕ} [Fact M.Prime]

def grid (j : (ZMod M)ˣ) (k : ℕ) := j.val.val + M*k
def points (j : (ZMod M)ˣ) (x : ℝ) :=
  (Icc 1 ⌊(M:ℝ)*x⌋₊).filter (fun a : ℕ => (a : ZMod M) = j.val)

theorem mem_points (j : (ZMod M)ˣ) {x : ℝ} (hx : 0 ≤ x) {a : ℕ} :
    a ∈ points j x ↔ 0 < a ∧ (a:ℝ) ≤ M*x ∧ (a : ZMod M) = j.val := by
  change a ∈ points j x ↔ 1 ≤ a ∧ (a:ℝ) ≤ M*x ∧ (a : ZMod M) = j.val
  rw [points,mem_filter,mem_Icc,Nat.le_floor_iff (mul_nonneg (mod_pos M).le hx),and_assoc]

theorem grid_inj (j : (ZMod M)ˣ) : Function.Injective (grid j) := by
  intro i k h
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : M.Prime).pos (Nat.add_left_cancel h)

theorem grid_cast (j : (ZMod M)ˣ) (k : ℕ) :
    (grid j k : ℝ) = M*((k:ℝ)+r j) := by
  rw [grid,Nat.cast_add,Nat.cast_mul,mul_add,mul_r,add_comm]

theorem grid_le (j : (ZMod M)ˣ) (k : ℕ) (x : ℝ) :
    (grid j k : ℝ) ≤ M*x ↔ k < ⌊x+1-r j⌋₊ := by
  rw [grid_cast,mul_le_mul_iff_right₀ (mod_pos M),← Nat.succ_le_iff,
    Nat.le_floor_iff' (Nat.succ_ne_zero _),Nat.cast_succ]
  constructor <;> intro h <;> linarith

theorem points_eq (j : (ZMod M)ˣ) {x : ℝ} (hx : 0 ≤ x) :
    points j x = (range ⌊x+1-r j⌋₊).image (grid j) := by
  ext a
  rw [mem_points j hx,mem_image]
  constructor
  · rintro ⟨_,hi,hj⟩
    have hr : a % M = j.val.val := by rw [← ZMod.val_natCast,hj]
    have he : grid j (a/M) = a := by rw [grid,← hr,Nat.mod_add_div]
    exact ⟨a/M,mem_range.mpr ((grid_le j _ x).mp (by rw [he]; exact hi)),he⟩
  · rintro ⟨k,hk,rfl⟩
    refine ⟨(rep_pos j).trans_le (Nat.le_add_right _ _),(grid_le j k x).mpr (mem_range.mp hk),?_⟩
    simp [grid]

theorem N_card (j : (ZMod M)ˣ) {x : ℝ} (hx : 0 ≤ x) :
    N (r j) x = ((points j x).card : ℝ) := by
  rw [N,points_eq j hx,card_image_of_injective _ (grid_inj j),card_range]

theorem log_points (j : (ZMod M)ˣ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ a ∈ points j x, log a = G (r j) x + N (r j) x * log M := by
  rw [points_eq j hx,sum_image (grid_inj j).injOn]
  have he (k : ℕ) : log (grid j k) = log ((k:ℝ) + r j) + log M := by
    rw [grid_cast,log_mul (mod_pos M).ne' (by have := r_pos j; positivity),add_comm]
  simp only [he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,G,N]

theorem one_label (M a : ℕ) [Fact M.Prime] :
    (∑ j : (ZMod M)ˣ, if (a : ZMod M) = j.val then (1:ℝ) else 0) =
      if M ∣ a then 0 else 1 := by
  by_cases h : M ∣ a
  · have he : (a : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff a M).mpr h
    rw [ite_eq_left h]
    exact sum_eq_zero fun j _ => ite_eq_right (fun h' => j.ne_zero (h'.symm.trans he))
  · have he (j : (ZMod M)ˣ) : (a : ZMod M) = j.val ↔ unit a h = j :=
      ⟨fun hh => Units.ext hh,fun hh => congrArg Units.val hh⟩
    simp only [he,ite_eq_right h]
    simp

theorem mult_image (M : ℕ) [Fact M.Prime] {x : ℝ} (hx : 0 ≤ x) :
    (Icc 1 ⌊(M:ℝ)*x⌋₊).filter (fun a => M ∣ a) = (Icc 1 ⌊x⌋₊).image (M*·) := by
  have hm := (Fact.out : M.Prime).pos
  ext a
  rw [mem_filter,mem_Icc,mem_image]
  have he (k : ℕ) : M*k ≤ ⌊(M:ℝ)*x⌋₊ ↔ k ≤ ⌊x⌋₊ := by
    rw [Nat.le_floor_iff (mul_nonneg (mod_pos M).le hx),Nat.cast_mul,
      mul_le_mul_iff_right₀ (mod_pos M),Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨hp,hb⟩,k,rfl⟩
    exact ⟨k,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left k M) hp,(he k).mp hb⟩,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨hp,hb⟩ := mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hm hp,(he k).mpr hb⟩,dvd_mul_right M k⟩

theorem sum_N (M : ℕ) [Fact M.Prime] {x : ℝ} (hx : 0 ≤ x) :
    ∑ j : (ZMod M)ˣ, N (r j) x = (⌊(M:ℝ)*x⌋₊:ℝ) - ⌊x⌋₊ := by
  let T := Icc 1 ⌊(M:ℝ)*x⌋₊
  have hj (j : (ZMod M)ˣ) :
      N (r j) x = ∑ a ∈ T, if (a : ZMod M) = j.val then (1:ℝ) else 0 := by
    rw [N_card j hx,points,natCast_card_filter]
  have he : ((T.filter (fun a => M ∣ a)).card : ℝ) = ⌊x⌋₊ := by
    unfold T
    rw [mult_image M hx,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (Fact.out : M.Prime).pos h)]
    simp
  simp_rw [hj]
  rw [sum_comm]
  simp_rw [one_label]
  have hv (a : ℕ) : (if M ∣ a then (0:ℝ) else 1) = 1 - (if M ∣ a then 1 else 0) := by
    by_cases ha : M ∣ a <;> simp [ha]
  simp_rw [hv]
  rw [sum_sub_distrib,← natCast_card_filter,he]
  simp [T]

theorem avg_N (M : ℕ) [Fact M.Prime] {x : ℝ} (hx : 0 ≤ x) :
    avg (fun j : (ZMod M)ˣ => N (r j) x) = ((⌊(M:ℝ)*x⌋₊:ℝ) - ⌊x⌋₊) / ((M:ℝ)-1) := by
  rw [avg,sum_N M hx]

theorem sum_one (M : ℕ) [Fact M.Prime] : (∑ _j : (ZMod M)ˣ, (1:ℝ)) = (M:ℝ)-1 := by
  have h (j : (ZMod M)ˣ) : N (r j) 1 = 1 := N_step (r_lt j).le (by linarith [r_pos j])
  simpa only [h,mul_one,Nat.floor_natCast,Nat.floor_one,Nat.cast_one] using
    (sum_N M (show (0:ℝ) ≤ 1 by norm_num))

theorem avg_const (M : ℕ) [Fact M.Prime] (v : ℝ) :
    avg (fun _ : (ZMod M)ˣ => v) = v := by
  have hn : (M:ℝ)-1 ≠ 0 := (sub_pos.mpr (mod_gt_one M)).ne'
  have he : (∑ _ : (ZMod M)ˣ, v) = ((M:ℝ)-1)*v := by
    rw [← sum_one M,sum_mul]
    simp
  rw [avg,he,mul_div_cancel_left₀ _ hn]

theorem avg_sub (f g : (ZMod M)ˣ → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

theorem avg_D (M : ℕ) [Fact M.Prime] {α β u : ℝ} (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u) :
    avg (fun j : (ZMod M)ˣ => D j α β u) =
      ((⌊(M:ℝ)*(α*u)⌋₊:ℝ) - ⌊α*u⌋₊) / ((M:ℝ)-1) -
      ((⌊(M:ℝ)*(β*u)⌋₊:ℝ) - ⌊β*u⌋₊) / ((M:ℝ)-1) - ⌊(α-β)*u⌋₊ := by
  unfold D
  rw [avg_sub,avg_sub,avg_const,avg_N M (mul_nonneg (hb.trans ha) hu),
    avg_N M (mul_nonneg hb hu),N_one]

end Goldbach.Carry.Cyc
end
end FileCYAP

section FileCYIntegral
/-!
# 两个带权取整积分

在 (0,X] 内逐个台阶积分。积分区间的左端点 k/a 严格为正，
故整个论证不需要在 0 附近假定 1/u 或 1/u² 可积。
-/

noncomputable section
namespace Goldbach.Carry.Cyc
open Real Finset MeasureTheory
open scoped Classical Interval

def floorWave (a u : ℝ) : ℝ := ⌊a*u⌋₊
def moment (X : ℝ) (q : ℕ) (f : ℝ → ℝ) : ℝ := ∫ u in Set.Ioc 0 X, f u / u^q
def jump (a : ℝ) (q k : ℕ) : ℝ → ℝ :=
  (Set.Ici ((k:ℝ)/a)).indicator (fun u : ℝ => (1:ℝ) / u^q)

theorem wave_eq_sum {a X u : ℝ} (ha : 0 < a) (hu : u ∈ Set.Ioc 0 X) (q : ℕ) :
    floorWave a u / u^q = ∑ k ∈ Icc 1 ⌊a*X⌋₊, jump a q k u := by
  have hh := Nat.floor_mono (mul_le_mul_of_nonneg_left hu.2 ha.le)
  have he : (Icc 1 ⌊a*X⌋₊).filter (fun k : ℕ => (k:ℝ)/a ≤ u) = Icc 1 ⌊a*u⌋₊ := by
    ext k
    rw [mem_filter, mem_Icc, mem_Icc, div_le_iff₀ ha, mul_comm u a,
      ← Nat.le_floor_iff (mul_nonneg ha.le hu.1.le)]
    omega
  simp only [jump, Set.indicator, Set.mem_Ici, ← sum_filter, he, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, floorWave, mul_one_div]

private theorem jump_inter {a X : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    Set.Ici ((k:ℝ)/a) ∩ Set.Ioc 0 X = Set.Icc ((k:ℝ)/a) X := by
  have hp : 0 < (k:ℝ)/a := by positivity
  ext u
  simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hp.trans_le h.1,h.2⟩⟩

theorem jump_integrable {a X : ℝ} (ha : 0 < a) (q : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (jump a q k) (Set.Ioc 0 X) := by
  rw [jump, integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet, jump_inter ha hk]
  have hp : 0 < (k:ℝ)/a := by positivity
  have hc : ContinuousOn (fun u : ℝ => (1:ℝ)/u^q) (Set.Icc ((k:ℝ)/a) X) := by
    refine continuousOn_const.div (continuousOn_id.pow q) ?_
    intro u hu
    exact pow_ne_zero q (hp.trans_le hu.1).ne'
  exact hc.integrableOn_Icc

theorem wave_integrable {a : ℝ} (ha : 0 < a) (X : ℝ) (q : ℕ) :
    IntegrableOn (fun u => floorWave a u / u^q) (Set.Ioc 0 X) := by
  have hs : IntegrableOn (fun u => ∑ k ∈ Icc 1 ⌊a*X⌋₊, jump a q k u) (Set.Ioc 0 X) :=
    integrable_finsetSum _ (f := jump a q) (fun _ hk => jump_integrable ha q (mem_Icc.mp hk).1)
  exact hs.congr_fun (fun _ hu => (wave_eq_sum ha hu q).symm) measurableSet_Ioc

theorem wave_moment {a X : ℝ} (ha : 0 < a) (hX : 0 < X) (q : ℕ) :
    moment X q (floorWave a) =
      ∑ k ∈ Icc 1 ⌊a*X⌋₊, ∫ u in (k:ℝ)/a..X, (1:ℝ) / u^q := by
  rw [moment, setIntegral_congr_fun measurableSet_Ioc
    (g := fun u => ∑ k ∈ Icc 1 ⌊a*X⌋₊, jump a q k u) (fun _ hu => wave_eq_sum ha hu q),
    integral_finsetSum _ (f := jump a q) (fun _ hk => jump_integrable ha q (mem_Icc.mp hk).1)]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
  have hle : (k:ℝ)/a ≤ X := (div_le_iff₀ ha).mpr (by
    rw [mul_comm]
    exact (Nat.le_floor_iff (mul_pos ha hX).le).mp hk')
  rw [jump, setIntegral_indicator measurableSet_Ici, Set.inter_comm, jump_inter ha hk,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hle]

theorem sum_log_nat (n : ℕ) :
    (∑ k ∈ Icc 1 n, log (k:ℝ)) = log (Nat.factorial n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), ih, Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by exact_mod_cast (Nat.factorial_ne_zero n)), add_comm]

def Braw (y : ℝ) := (⌊y⌋₊:ℝ) * log y - log (Nat.factorial ⌊y⌋₊)
def Rraw (a X : ℝ) := a * (harmonic ⌊a*X⌋₊ : ℝ) - (⌊a*X⌋₊:ℝ) / X

theorem wave_B {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    moment X 1 (floorWave a) = Braw (a*X) := by
  rw [wave_moment ha hX]
  calc
    _ = ∑ k ∈ Icc 1 ⌊a*X⌋₊, (log (a*X) - log (k:ℝ)) := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := (mem_Icc.mp hk).1
      have hp : 0 < (k:ℝ) := by positivity
      simp_rw [pow_one, integral_one_div_of_pos (div_pos hp ha) hX, div_div_eq_mul_div,
        mul_comm X a, log_div (mul_pos ha hX).ne' hp.ne']
    _ = _ := by
      rw [sum_sub_distrib, sum_log_nat, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, Braw]

theorem integral_two {y X : ℝ} (hy : 0 < y) (hle : y ≤ X) :
    (∫ u in y..X, (1:ℝ)/u^2) = 1/y - 1/X := by
  have hz : (0:ℝ) ∉ [[y,X]] := by
    rw [Set.uIcc_of_le hle]
    exact fun h => hy.not_ge h.1
  have h := integral_zpow (a := y) (b := X) (n := (-2:ℤ)) (Or.inr ⟨by decide,hz⟩)
  have he (u : ℝ) : (1:ℝ)/u^2 = u^(-2:ℤ) := by
    rw [one_div, show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]
  simp_rw [he]
  rw [h]
  norm_num
  ring

theorem wave_R {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    moment X 2 (floorWave a) = Rraw a X := by
  rw [wave_moment ha hX]
  calc
    _ = ∑ k ∈ Icc 1 ⌊a*X⌋₊, (a * (k:ℝ)⁻¹ - 1/X) := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
      have hle : (k:ℝ)/a ≤ X := (div_le_iff₀ ha).mpr (by
        rw [mul_comm]
        exact (Nat.le_floor_iff (mul_pos ha hX).le).mp hk')
      rw [integral_two (by positivity) hle, div_div_eq_mul_div, one_mul, div_eq_mul_inv a]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one_div, Rraw, harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast]

end Goldbach.Carry.Cyc
end
end FileCYIntegral

section FileCYMeans
/-!
# 单位标签的平均进位与两个精确矩

平均后的五个取整项分别可积。此模块只用单位标签平均与有限和积分，
不依赖于 Stirling 余项或高低频卷积。
-/

noncomputable section
namespace Goldbach.Carry.Cyc
open Real MeasureTheory

def Dbar (M : ℕ) [Fact M.Prime] (α β u : ℝ) :=
  avg (fun j : (ZMod M)ˣ => D j α β u)

def Bbar (M : ℕ) [Fact M.Prime] (α β X : ℝ) := moment X 1 (Dbar M α β)
def Rbar (M : ℕ) [Fact M.Prime] (α β X : ℝ) := moment X 2 (Dbar M α β)

def blend (M : ℕ) (α β : ℝ) (f : ℝ → ℝ) :=
  (f (M*α) - f α) / ((M:ℝ)-1) - (f (M*β) - f β) / ((M:ℝ)-1) - f (α-β)

theorem Dbar_weight (M : ℕ) [Fact M.Prime] {α β u : ℝ}
    (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u) (q : ℕ) :
    Dbar M α β u / u^q = blend M α β (fun a => floorWave a u / u^q) := by
  rw [Dbar,avg_D M hb ha hu]
  simp only [blend, floorWave, mul_assoc]
  ring

/-- Integrability and the full change of order for the five terms. -/
theorem Dbar_moment (M : ℕ) [Fact M.Prime] {α β : ℝ}
    (hb : 0 < β) (ha : β < α) (X : ℝ) (q : ℕ) :
    IntegrableOn (fun u => Dbar M α β u / u^q) (Set.Ioc 0 X) ∧
    moment X q (Dbar M α β) = blend M α β (fun a => moment X q (floorWave a)) := by
  let F (a u : ℝ) := floorWave a u / u^q
  let g (u : ℝ) := blend M α β (fun a => F a u)
  have he : Set.EqOn (fun u => Dbar M α β u / u^q) g (Set.Ioc 0 X) :=
    fun _ hu => Dbar_weight M hb.le ha.le hu.1.le q
  have hp := mod_pos M
  have h₀ := hb.trans ha
  have hF (a : ℝ) (h : 0 < a) : Integrable (F a) (volume.restrict (Set.Ioc 0 X)) :=
    wave_integrable h X q
  have h₁ := hF (M*α) (mul_pos hp h₀)
  have h₂ := hF α h₀
  have h₃ := hF (M*β) (mul_pos hp hb)
  have h₄ := hF β hb
  have h₅ := hF (α-β) (sub_pos.mpr ha)
  have hx := (h₁.sub' h₂).div_const ((M:ℝ)-1)
  have hz := (h₃.sub' h₄).div_const ((M:ℝ)-1)
  constructor
  · exact (integrableOn_congr_fun he measurableSet_Ioc).mpr ((hx.sub' hz).sub' h₅)
  · rw [moment, setIntegral_congr_fun measurableSet_Ioc he]
    unfold g blend
    rw [integral_sub (hx.sub' hz) h₅, integral_sub hx hz, integral_div, integral_div,
      integral_sub h₁ h₂, integral_sub h₃ h₄]
    rfl

theorem Bbar_eq (M : ℕ) [Fact M.Prime] {α β X : ℝ}
    (hb : 0 < β) (ha : β < α) (hX : 0 < X) :
    Bbar M α β X = blend M α β (fun a => Braw (a*X)) := by
  have hp := mod_pos M
  have h₀ := hb.trans ha
  rw [Bbar,(Dbar_moment M hb ha X 1).2]
  simp only [blend,wave_B (mul_pos hp h₀) hX,wave_B h₀ hX,wave_B (mul_pos hp hb) hX,
    wave_B hb hX,wave_B (sub_pos.mpr ha) hX]

theorem Rbar_eq (M : ℕ) [Fact M.Prime] {α β X : ℝ}
    (hb : 0 < β) (ha : β < α) (hX : 0 < X) :
    Rbar M α β X = blend M α β (fun a => Rraw a X) := by
  have hp := mod_pos M
  have h₀ := hb.trans ha
  rw [Rbar,(Dbar_moment M hb ha X 2).2]
  simp only [blend,wave_R (mul_pos hp h₀) hX,wave_R h₀ hX,wave_R (mul_pos hp hb) hX,
    wave_R hb hX,wave_R (sub_pos.mpr ha) hX]

end Goldbach.Carry.Cyc
end
end FileCYMeans

section FileCYError
/-!
# 两个带权取整积分的显式误差

利用 Stirling 序列的相邻差上界与极限给出尾界。
普通取整造成的偏移由 log 的上下切线界抵消。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Real Stirling Filter
open scoped Real Topology

theorem stirling_tail {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ log (stirlingSeq n) - log (√π) ∧
    log (stirlingSeq n) - log (√π) ≤ 1 / (12*(n:ℝ)) := by
  have hp : 0 < √π := by positivity
  refine ⟨sub_nonneg.mpr (log_le_log hp (sqrt_pi_le_stirlingSeq (by omega))), ?_⟩
  have hb (k : ℕ) (hk : n ≤ k) :
      log (stirlingSeq n) - 1/(12*(n:ℝ)) ≤ log (stirlingSeq k) - 1/(12*(k:ℝ)) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      have ht : 1 / (12 * (k:ℝ) * (k+1)) =
          1/(12*(k:ℝ)) - 1/(12*((k+1:ℕ):ℝ)) := by
        rw [Nat.cast_add,Nat.cast_one]
        field_simp
        <;> ring
      have hd := log_stirlingSeq_sdiff_le k
      rw [ht] at hd
      exact ih.trans (by linarith only [hd])
  have hlim : log (stirlingSeq n) - 1/(12*(n:ℝ)) ≤ log (√π) := by
    apply ge_of_tendsto (tendsto_stirlingSeq_sqrt_pi.log hp.ne')
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (hb k hk).trans (sub_le_self _ (by positivity))
  linarith only [hlim]

theorem log_ratio_bounds {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * (log y - log x) ≤ y - x ∧ y - x ≤ y * (log y - log x) := by
  have hy := hx.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  have h' := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at h
  rw [log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at h'
  constructor <;> linarith only [h,h']

theorem log_unit_bound {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ 1/x := by
  rw [le_div_iff₀ hx]
  linarith only [(log_ratio_bounds hx (by linarith : x ≤ x+1)).1]

def Bmodel (y : ℝ) := y - (1/2)*log (2*π*y)
def Rmodel (a X : ℝ) := a * (log (a*X) + eulerMascheroniConstant - 1)

private theorem floor_scale {y : ℝ} (hy : 1 ≤ y) :
    1 / (⌊y⌋₊:ℝ) ≤ 2 / y := by
  have hn : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff _).mpr hy
  have hn' : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hn',Nat.lt_floor_add_one y]

theorem Braw_bound {y : ℝ} (hy : 1 ≤ y) : |Braw y - Bmodel y| ≤ 2/y := by
  let n := ⌊y⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff _).mpr hy
  have hn' : 0 < (n:ℝ) := by positivity
  have hy' : 0 < y := by linarith
  have hl : (n:ℝ) ≤ y := Nat.floor_le hy'.le
  have hu : y < (n:ℝ)+1 := Nat.lt_floor_add_one y
  obtain ⟨hl₁,hu₁⟩ := log_ratio_bounds hn' hl
  have hd := sub_nonneg.mpr (log_le_log hn' hl)
  have hp := mul_le_mul_of_nonneg_right (show y ≤ (n:ℝ)+1 from hu.le) hd
  have hq := log_le_log hy' hu.le
  have hd' := log_unit_bound hn'
  obtain ⟨he₁, he₂⟩ := stirling_tail hn
  rw [show 1 / (12*(n:ℝ)) = 1/(n:ℝ)/12 by ring] at he₂
  have hf := log_stirlingSeq_formula n
  rw [log_div hn'.ne' (exp_pos 1).ne', log_exp, log_mul (by norm_num) hn'.ne'] at hf
  rw [log_sqrt pi_pos.le] at he₁ he₂
  refine le_trans ?_ (floor_scale hy)
  change |(n:ℝ)*log y - log (Nat.factorial n) - Bmodel y| ≤ 1/(n:ℝ)
  rw [Bmodel, log_mul (by positivity) hy'.ne', log_mul (by norm_num) pi_pos.ne', abs_le]
  constructor <;> linarith only [hl₁,hu₁,hp,hq,hd',hf,he₁,he₂,hd]

theorem harmonic_bound {y : ℝ} (hy : 1 ≤ y) :
    |(harmonic ⌊y⌋₊:ℝ) - log y - eulerMascheroniConstant| ≤ 2/y := by
  let n := ⌊y⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff _).mpr hy
  have hn' : 0 < (n:ℝ) := by positivity
  have hy' : 0 < y := by linarith
  have hl := log_le_log hn' (show (n:ℝ) ≤ y from Nat.floor_le hy'.le)
  have hu := log_le_log hy' (show y ≤ (n:ℝ)+1 from (Nat.lt_floor_add_one y).le)
  have he := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have he' := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq] at he
  rw [eulerMascheroniSeq', if_neg (show n ≠ 0 by omega)] at he'
  refine le_trans ?_ (floor_scale hy)
  rw [abs_le]
  constructor <;> linarith only [hl,hu,he,he',log_unit_bound hn']

theorem Rraw_bound {a X : ℝ} (ha : 0 < a) (hX : 0 < X) (hy : 1 ≤ a*X) :
    |Rraw a X - Rmodel a X| ≤ 3/X := by
  have he := mul_le_mul_of_nonneg_left (harmonic_bound hy) ha.le
  have habs (x : ℝ) : a * |x| = |a*x| := by rw [abs_mul,abs_of_pos ha]
  rw [habs, abs_le] at he
  have hdiv : a * (2 / (a*X)) = 2/X := by field_simp
  rw [hdiv] at he
  have hf := div_le_div_of_nonneg_right (Nat.floor_le (mul_pos ha hX).le) hX.le
  have hg := div_le_div_of_nonneg_right (Nat.lt_floor_add_one (a*X)).le hX.le
  rw [mul_div_cancel_right₀ _ hX.ne'] at hf
  rw [mul_div_cancel_right₀ _ hX.ne', add_div] at hg
  rw [Rraw, Rmodel, abs_le]
  simp only [div_eq_mul_inv] at he hf hg ⊢
  constructor <;> linarith only [hf,hg,he.1,he.2,inv_pos.mpr hX]

end Goldbach.Carry.Cyc
end
end FileCYError

section FileCYBounds
/-!
# 两个均值的有效形式

只要求 β 和 α−β 的较小者在截止频率 X 处达到 1。
常数对全体素数 M 统一，包含 M=2。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Real
open scoped Real

def width (α β : ℝ) := min β (α-β)
def delta (α β : ℝ) := α * log α - β * log β - (α-β) * log (α-β)
def Bmain (α β X : ℝ) := (1/2) * log (2*π*((α-β)*X))
def Rmain (M : ℕ) (α β : ℝ) := delta α β + M * (α-β) * log M / ((M:ℝ)-1)

theorem width_pos {α β : ℝ} (hb : 0 < β) (ha : β < α) : 0 < width α β :=
  lt_min hb (sub_pos.mpr ha)

theorem blend_error (M : ℕ) [Fact M.Prime] {α β E : ℝ} (hb : 0 < β) (ha : β < α)
    {f g : ℝ → ℝ} (h : ∀ a, width α β ≤ a → |f a - g a| ≤ E) :
    |blend M α β f - blend M α β g| ≤ 5*E := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast (Fact.out : M.Prime).two_le
  have hd : 1 ≤ (M:ℝ)-1 := by linarith
  let e (x : ℝ) := f x - g x
  let b (x : ℝ) := (e (M*x) - e x) / ((M:ℝ)-1)
  have he (x : ℝ) (hx : width α β ≤ x) : |b x| ≤ E+E := by
    have hp := (width_pos hb ha).trans_le hx
    have hmx := hx.trans (le_mul_of_one_le_left hp.le (mod_gt_one M).le)
    rw [show b x = (e (M*x) - e x) / ((M:ℝ)-1) from rfl, abs_div,
      abs_of_pos (show 0 < (M:ℝ)-1 by linarith)]
    exact (div_le_self (abs_nonneg _) hd).trans
      ((abs_sub _ _).trans (add_le_add (h _ hmx) (h _ hx)))
  have ht : blend M α β f - blend M α β g = b α - b β - e (α-β) := by
    unfold blend b e
    ring
  have hx : width α β ≤ β := min_le_left _ _
  have hz : width α β ≤ α-β := min_le_right _ _
  rw [ht]
  calc
    _ ≤ |b α - b β| + |e (α-β)| := abs_sub _ _
    _ ≤ (E+E)+(E+E) + E := add_le_add ((abs_sub _ _).trans
      (add_le_add (he α (hx.trans ha.le)) (he β hx))) (h _ hz)
    _ = _ := by ring

theorem blend_Bmodel (M : ℕ) [Fact M.Prime] {α β X : ℝ}
    (hb : 0 < β) (ha : β < α) (hX : 0 < X) :
    blend M α β (fun a => Bmodel (a*X)) = Bmain α β X := by
  have hp := mod_pos M
  have hn := (sub_pos.mpr (mod_gt_one M)).ne'
  have he (a : ℝ) (h : 0 < a) :
      Bmodel (M*a*X) - Bmodel (a*X) = ((M:ℝ)-1)*a*X - (1/2)*log M := by
    unfold Bmodel
    rw [show 2*π*(M*a*X) = (M:ℝ)*(2*π*(a*X)) by ring,log_mul hp.ne' (by positivity)]
    ring
  simp only [blend,he α (hb.trans ha),he β hb]
  unfold Bmodel Bmain
  field_simp
  <;> ring

theorem blend_Rmodel (M : ℕ) [Fact M.Prime] {α β X : ℝ}
    (hb : 0 < β) (ha : β < α) (hX : 0 < X) :
    blend M α β (fun a => Rmodel a X) = Rmain M α β := by
  have hp := mod_pos M
  have hn := (sub_pos.mpr (mod_gt_one M)).ne'
  have he (a : ℝ) (h : 0 < a) :
      Rmodel (M*a) X - Rmodel a X =
        ((M:ℝ)-1)*Rmodel a X + M*a*log M := by
    unfold Rmodel
    rw [mul_assoc (M:ℝ) a X, log_mul hp.ne' (mul_pos h hX).ne']
    ring
  simp only [blend,he α (hb.trans ha),he β hb]
  unfold Rmodel Rmain delta
  rw [log_mul (hb.trans ha).ne' hX.ne',log_mul hb.ne' hX.ne',
    log_mul (sub_pos.mpr ha).ne' hX.ne']
  field_simp
  <;> ring

theorem Bbar_bound (M : ℕ) [Fact M.Prime] {α β X : ℝ}
    (hb : 0 < β) (ha : β < α) (hX : 0 < X) (hc : 1 ≤ width α β * X) :
    |Bbar M α β X - Bmain α β X| ≤ 10/(width α β * X) := by
  rw [Bbar_eq M hb ha hX, ← blend_Bmodel M hb ha hX,
    show 10/(width α β * X) = 5*(2/(width α β * X)) by ring]
  apply blend_error M hb ha
  intro a h
  have he := mul_le_mul_of_nonneg_right h hX.le
  exact (Braw_bound (hc.trans he)).trans
    (div_le_div_of_nonneg_left (by norm_num) (mul_pos (width_pos hb ha) hX) he)

theorem Rbar_bound (M : ℕ) [Fact M.Prime] {α β X : ℝ}
    (hb : 0 < β) (ha : β < α) (hX : 0 < X) (hc : 1 ≤ width α β * X) :
    |Rbar M α β X - Rmain M α β| ≤ 15/X := by
  rw [Rbar_eq M hb ha hX, ← blend_Rmodel M hb ha hX, show 15/X = 5*(3/X) by ring]
  apply blend_error M hb ha
  intro a h
  exact Rraw_bound ((width_pos hb ha).trans_le h) hX
    (hc.trans (mul_le_mul_of_nonneg_right h hX.le))

end Goldbach.Carry.Cyc
end
end FileCYBounds

section FileCYPowers
/-!
# 唯一特殊素数 M 的幂与双向望远镜

有限和的非零项恰由 M 的正整数次幂给出。
低频保留完全消失的尾项的证明，高频保留有符号的最后一项。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt

def special (M m : ℕ) (f : ℕ → ℝ) :=
  ∑ d ∈ Icc 1 m, Λ d * (if M ∣ d then f d else 0)

def spike (M : ℕ) (x : ℝ) (n : ℕ) :=
  (rho ((M:ℝ)*(n*x)) - M*rho (n*x)) / ((M:ℝ)-1)

def tail (M k : ℕ) (x : ℝ) := rho ((M:ℝ)^(k+1)*x) / (M:ℝ)^k

theorem power_support {M d : ℕ} [Fact M.Prime] (hd : M ∣ d) (hne : Λ d ≠ 0) :
    ∃ i : ℕ, M^(i+1) = d := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
  have hM := (Fact.out : M.Prime)
  have he := (Nat.prime_dvd_prime_iff_eq hM hp).mp (hM.dvd_of_dvd_pow hd)
  exact ⟨k-1,by rw [he,Nat.sub_add_cancel hk]⟩

theorem special_eq (M m : ℕ) [Fact M.Prime] (f : ℕ → ℝ) :
    special M m f = log M * ∑ i ∈ range (Nat.log M m), f (M^(i+1)) := by
  have hp := (Fact.out : M.Prime)
  let g := fun i : ℕ => M^(i+1)
  have hin : Function.Injective g := by
    intro a b h
    have he := congrArg (Nat.log M) h
    simp only [g,Nat.log_pow hp.one_lt] at he
    exact Nat.succ.inj he
  have hs : (range (Nat.log M m)).image g ⊆ Icc 1 m := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have ht := mem_range.mp hi
    have hm : m ≠ 0 := by rintro rfl; simp at ht
    exact mem_Icc.mpr ⟨pow_pos hp.pos _,
      (Nat.pow_le_pow_right hp.pos ht).trans (Nat.pow_log_le_self M hm)⟩
  unfold special
  rw [← sum_subset hs]
  · rw [sum_image hin.injOn,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold g
    rw [ite_eq_left (dvd_pow_self M (Nat.succ_ne_zero i)),
      ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero i),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · intro d hd hout
    by_cases h : M ∣ d
    · have hz : Λ d = 0 := by
        by_contra hne
        obtain ⟨i,rfl⟩ := power_support h hne
        have ht := Nat.log_mono_right (b := M) (mem_Icc.mp hd).2
        rw [Nat.log_pow hp.one_lt] at ht
        exact hout (mem_image.mpr ⟨i,mem_range.mpr ht,rfl⟩)
      rw [hz,zero_mul]
    · simp [h]

theorem lower_last (M m : ℕ) [Fact M.Prime] {x : ℝ} (h : ⌊(M:ℝ)*x⌋₊ ≤ m) :
    ⌊x / (M:ℝ)^Nat.log M m⌋₊ = 0 := by
  have hm := mod_pos M
  have ht : (M:ℝ)*x < (M:ℝ)^(Nat.log M m + 1) := by
    have he := Nat.lt_of_floor_lt (h.trans_lt (Nat.lt_pow_succ_log_self
      (Fact.out : M.Prime).one_lt m))
    simpa only [Nat.cast_pow] using he
  rw [pow_succ',mul_lt_mul_iff_right₀ hm] at ht
  have hl : ⌊x / (M:ℝ)^Nat.log M m⌋₊ < 1 :=
    (Nat.floor_lt' (by decide : 1 ≠ 0)).mpr (by rw [Nat.cast_one,div_lt_one (by positivity)]; exact ht)
  omega

theorem special_low (M m : ℕ) [Fact M.Prime] {x : ℝ} (h : ⌊(M:ℝ)*x⌋₊ ≤ m) :
    special M m (fun d => ((⌊(M:ℝ)*(x/d)⌋₊ : ℝ) - ⌊x/d⌋₊) / ((M:ℝ)-1)) =
      log M * (⌊x⌋₊ : ℝ) / ((M:ℝ)-1) := by
  let a := fun i : ℕ => (⌊x / (M:ℝ)^i⌋₊ : ℝ)
  have he (i : ℕ) : (M:ℝ)*(x/(↑(M^(i+1) : ℕ) : ℝ)) = x / (M:ℝ)^i := by
    rw [Nat.cast_pow,pow_succ]
    have hm := mod_pos M
    field_simp
  have ht : (∑ i ∈ range (Nat.log M m), (a i - a (i+1))) = (⌊x⌋₊ : ℝ) := by
    have hs := sum_range_sub a (Nat.log M m)
    rw [sum_sub_distrib] at hs ⊢
    have h₀ : a 0 = (⌊x⌋₊ : ℝ) := by simp [a]
    have h₁ : a (Nat.log M m) = 0 := by simp only [a,lower_last M m h,Nat.cast_zero]
    linarith only [hs,h₀,h₁]
  rw [special_eq,← sum_div,← mul_div_assoc]
  refine congrArg (fun y : ℝ => log M * y / ((M:ℝ)-1)) ?_
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun i _ => ?_
  unfold a
  rw [he,Nat.cast_pow]

theorem special_high (M m : ℕ) [Fact M.Prime] (x : ℝ) :
    special M m (fun d => spike M x d / d) =
      log M / ((M:ℝ)-1) * (tail M (Nat.log M m) x - rho (M*x)) := by
  have hm := mod_pos M
  have hm' := sub_pos.mpr (mod_gt_one M)
  have he (i : ℕ) : spike M x (M^(i+1)) / (↑(M^(i+1) : ℕ) : ℝ) =
      (tail M (i+1) x - tail M i x) / ((M:ℝ)-1) := by
    unfold spike tail
    rw [Nat.cast_pow,pow_succ (M:ℝ) (i+1),show
      (M:ℝ)^(i+1)*M*x = M*((M:ℝ)^(i+1)*x) by ring,pow_succ]
    field_simp <;> ring
  rw [special_eq]
  simp_rw [he]
  rw [← sum_div,sum_range_sub (fun i => tail M i x)]
  have h₀ : tail M 0 x = rho (M*x) := by simp [tail]
  rw [h₀]
  ring

theorem log_cut (M k : ℕ) [Fact M.Prime] {R : ℝ}
    (hl : (M:ℝ)^k ≤ R) (hr : R < (M:ℝ)^(k+1)) : Nat.log M ⌊R⌋₊ = k := by
  have hR : 0 ≤ R := (by positivity : 0 ≤ (M:ℝ)^k).trans hl
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [Nat.le_floor_iff hR,Nat.cast_pow]
    exact hl
  · rw [Nat.floor_lt hR,Nat.cast_pow]
    exact hr

end Goldbach.Carry.Cyc
end
end FileCYPowers

section FileCYLow
/-!
# 低频的等差数列冯芒戈尔特卷积

对每个 d 先确定整除纤维，然后逐格点求完整的除数和。
最后单独加入 M 的平均分支及等频修正。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt
variable {M : ℕ} [Fact M.Prime]

theorem div_residue (j : (ZMod M)ˣ) {d : ℕ} (hn : ¬M ∣ d) (b : ℕ) :
    ((d*b : ℕ) : ZMod M) = j.val ↔ (b : ZMod M) = (j / unit d hn).val := by
  have hd : (d : ZMod M) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d M).mp hn
  rw [Nat.cast_mul,Units.val_div_eq_div_val]
  change (d : ZMod M)*b = j.val ↔ (b : ZMod M) = j.val / d
  rw [eq_div_iff hd,mul_comm]

theorem fiber_image (j : (ZMod M)ˣ) {d : ℕ} (hd : 0 < d) (hn : ¬M ∣ d)
    {x : ℝ} (hx : 0 ≤ x) :
    (points j x).filter (fun a => d ∣ a) =
      (points (j / unit d hn) (x/d)).image (d*·) := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have he (b : ℕ) : ((d*b : ℕ) : ℝ) ≤ M*x ↔ (b:ℝ) ≤ M*(x/d) := by
    rw [Nat.cast_mul,← mul_div_assoc,le_div_iff₀ hp,mul_comm (b:ℝ) (d:ℝ)]
  ext a
  rw [mem_filter,mem_points j hx,mem_image]
  constructor
  · rintro ⟨⟨ha,hb,hc⟩,b,rfl⟩
    refine ⟨b,?_,rfl⟩
    rw [mem_points _ (div_nonneg hx hp.le)]
    exact ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left b d) ha,(he b).mp hb,(div_residue j hn b).mp hc⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨ha,hx',hc⟩ := (mem_points _ (div_nonneg hx hp.le)).mp hb
    exact ⟨⟨Nat.mul_pos hd ha,(he b).mpr hx',(div_residue j hn b).mpr hc⟩,dvd_mul_right d b⟩

theorem fiber_empty (j : (ZMod M)ˣ) (x : ℝ) {d : ℕ} (hn : M ∣ d) :
    (points j x).filter (fun a => d ∣ a) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hx,hd⟩ := mem_filter.mp ha
  have he := (ZMod.natCast_eq_zero_iff a M).mpr (hn.trans hd)
  exact j.ne_zero ((mem_filter.mp hx).2.symm.trans he)

theorem down_N (j : (ZMod M)ˣ) {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    down j d (fun i => N (r i) (x/d)) =
      (((points j x).filter (fun a => d ∣ a)).card : ℝ) +
      if M ∣ d then ((⌊(M:ℝ)*(x/d)⌋₊:ℝ)-⌊x/d⌋₊) / ((M:ℝ)-1) else 0 := by
  have ht : 0 ≤ x/d := div_nonneg hx (by positivity)
  unfold down
  by_cases h : M ∣ d
  · rw [dite_eq_left h,ite_eq_left h,fiber_empty j x h,card_empty,Nat.cast_zero,zero_add,avg_N M ht]
  · rw [dite_eq_right h,ite_eq_right h,add_zero,fiber_image j hd h hx,
      card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hd he)]
    exact N_card _ ht

/-- Swapping divisors and points loses no factor, including the grid point 1. -/
theorem divisor_sum (j : (ZMod M)ˣ) {x : ℝ} {m : ℕ} (hm : ⌊(M:ℝ)*x⌋₊ ≤ m) :
    (∑ d ∈ Icc 1 m, Λ d * (((points j x).filter (fun a => d ∣ a)).card : ℝ)) =
      ∑ a ∈ points j x, log a := by
  simp only [natCast_card_filter,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hp,hb⟩ := mem_Icc.mp (mem_filter.mp ha).1
  have hdiv : (Icc 1 m).filter (fun d => d ∣ a) = a.divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,Nat.ne_of_gt hp⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans (hb.trans hm)⟩,h.1⟩⟩
  rw [← sum_filter,hdiv,ArithmeticFunction.vonMangoldt_sum]

def lowN (j : (ZMod M)ˣ) (x : ℝ) (m : ℕ) :=
  ∑ d ∈ Icc 1 m, Λ d * down j d (fun i => N (r i) (x/d))

theorem lowN_eq (j : (ZMod M)ˣ) {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : ⌊(M:ℝ)*x⌋₊ ≤ m) :
    lowN j x m =
      G (r j) x + N (r j) x * log M + log M * (⌊x⌋₊ : ℝ) / ((M:ℝ)-1) := by
  rw [← log_points j hx,← divisor_sum j hm,← special_low M m hm]
  unfold lowN special
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [down_N j hx (mem_Icc.mp hd).1,mul_add]

theorem down_sub (j : (ZMod M)ˣ) (d : ℕ) (f g : (ZMod M)ˣ → ℝ) :
    down j d (fun i => f i - g i) = down j d f - down j d g := by
  unfold down
  by_cases h : M ∣ d
  · simp only [h,dite_true,avg_sub]
  · simp only [h,dite_false]

theorem down_const (j : (ZMod M)ˣ) (d : ℕ) (a : ℝ) :
    down j d (fun _ => a) = a := by
  unfold down
  split
  · exact avg_const M a
  · rfl

theorem low_split (j : (ZMod M)ˣ) (α β u : ℝ) {m : ℕ} (ht : ⌊(α-β)*u⌋₊ ≤ m) :
    low j α β u m = lowN j (α*u) m - lowN j (β*u) m - log (Nat.factorial ⌊(α-β)*u⌋₊) := by
  rw [← Goldbach.Arithmetic.Carry.weighted_floor ht,low,lowN,lowN,
    ← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [D,← mul_div_assoc,down_sub,down_const,N_one,Nat.floor_div_natCast,mul_sub]

/-- Section 4, (6). The left side keeps the equal-frequency correction. -/
theorem low_eq (j : (ZMod M)ˣ) {α β u : ℝ} (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u)
    {m : ℕ} (hm : ⌊(M:ℝ)*(α*u)⌋₊ ≤ m) :
    log M * (D j α β u - avg (fun i : (ZMod M)ˣ => D i α β u)) - low j α β u m =
    -G (r j) (α*u) + G (r j) (β*u) + log (Nat.factorial ⌊(α-β)*u⌋₊) -
      log M / ((M:ℝ)-1) * ((⌊(M:ℝ)*(α*u)⌋₊ : ℝ) - ⌊(M:ℝ)*(β*u)⌋₊) := by
  have hx := mul_nonneg (hb.trans ha) hu
  have hz := mul_nonneg hb hu
  have hmz : ⌊(M:ℝ)*(β*u)⌋₊ ≤ m :=
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hu)
      (mod_pos M).le)).trans hm
  have ht : ⌊(α-β)*u⌋₊ ≤ m := by
    refine (Nat.floor_mono ?_).trans hm
    linarith only [hz,mul_le_mul_of_nonneg_right (mod_gt_one M).le hx]
  rw [low_split j α β u ht,lowN_eq j hx hm,lowN_eq j hz hmz,avg_D M hb ha hu,D,N_one]
  ring

end Goldbach.Carry.Cyc
end
end FileCYLow

section FileCYHigh
/-!
# 高频的有限余项

标签乘 n 后相位只相差整数。若 M ∣ n，原标签被平均替换，
未移位的相位保持不变。此修正将精确望远镜求和。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt
variable {M : ℕ} [Fact M.Prime]

theorem rho_sub_nat (x : ℝ) (k : ℕ) : rho (x-k) = rho x := by
  rw [rho,rho,Int.fract_sub_natCast]

theorem rho_fract (n : ℕ) (x : ℝ) : rho (n*Int.fract x) = rho (n*x) := by
  have he : (n:ℝ)*Int.fract x = (n:ℝ)*x - (↑((n:ℤ)*⌊x⌋) : ℝ) := by
    rw [Int.fract,mul_sub,Int.cast_mul,Int.cast_natCast]
  rw [he,rho,rho,Int.fract_sub_intCast]

theorem scaled_r (j : (ZMod M)ˣ) {n : ℕ} (h : ¬M ∣ n) :
    (n:ℝ)*r j = r (j * unit n h) + (↑(j.val.val*n/M : ℕ) : ℝ) := by
  have hcast : ((j.val.val*n : ℕ) : ZMod M) = (j * unit n h).val := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,Units.val_mul]
    rfl
  have hrep : (j * unit n h).val.val = (j.val.val*n) % M := by
    rw [← hcast,ZMod.val_natCast]
  have hc : (↑((j.val.val*n) % M + M*(j.val.val*n/M) : ℕ) : ℝ) =
      (↑(j.val.val*n : ℕ) : ℝ) := by rw [Nat.mod_add_div]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at hc
  apply mul_left_cancel₀ (mod_pos M).ne'
  rw [mul_left_comm (M:ℝ) (n:ℝ),mul_r,mul_add,mul_r,hrep,mul_comm (n:ℝ)]
  exact hc.symm

theorem shifted_unit (j : (ZMod M)ˣ) {n : ℕ} (h : ¬M ∣ n) (x : ℝ) :
    rho (n*(x-r j)) = rho (n*x-r (j * unit n h)) := by
  rw [mul_sub,scaled_r j h,← sub_sub,rho_sub_nat]

theorem shifted_special (j : (ZMod M)ˣ) {n : ℕ} (h : M ∣ n) (x : ℝ) :
    rho (n*(x-r j)) = rho (n*x) := by
  obtain ⟨k,rfl⟩ := h
  rw [mul_sub,Nat.cast_mul,mul_comm (M:ℝ) (k:ℝ),mul_assoc (k:ℝ) (M:ℝ) (r j),
    mul_r,← Nat.cast_mul k j.val.val,rho_sub_nat]

theorem floor_rho {x : ℝ} (hx : 0 ≤ x) : (⌊x⌋₊ : ℝ) = x-1/2+rho x := by
  rw [natCast_floor_eq_intCast_floor hx,rho,Int.fract]
  ring

theorem avg_scaled (M n : ℕ) [Fact M.Prime] {x : ℝ} (hx : 0 ≤ x) :
    avg (fun i : (ZMod M)ˣ => N (r i) (n*x)) = n*x + rho (n*x) + spike M x n := by
  have ht : 0 ≤ (n:ℝ)*x := by positivity
  rw [avg_N M ht,floor_rho (mul_nonneg (mod_pos M).le ht),floor_rho ht,spike]
  have hm := sub_pos.mpr (mod_gt_one M)
  field_simp
  ring

theorem up_D (j : (ZMod M)ˣ) (n : ℕ) {α β u : ℝ}
    (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u) :
    up j n (fun i => D i α β (n*u)) =
      1/2 + rho (n*Int.fract (α*u-r j)) - rho (n*Int.fract (β*u-r j)) -
        rho (n*Int.fract ((α-β)*u)) +
        (if M ∣ n then spike M (α*u) n - spike M (β*u) n else 0) := by
  have hn : 0 ≤ (n:ℝ)*u := by positivity
  rw [rho_fract,rho_fract,rho_fract,up]
  by_cases h : M ∣ n
  · rw [dite_eq_left h,ite_eq_left h,shifted_special j h,shifted_special j h]
    unfold D
    rw [avg_sub,avg_sub,avg_const,N_one,
      mul_left_comm α (n:ℝ),mul_left_comm β (n:ℝ),mul_left_comm (α-β) (n:ℝ),
      avg_scaled M n (mul_nonneg (hb.trans ha) hu),avg_scaled M n (mul_nonneg hb hu),
      floor_rho (mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr ha) hu))]
    ring
  · rw [dite_eq_right h,ite_eq_right h,shifted_unit j h,shifted_unit j h]
    change D (j * unit n h) α β (n*u) = _
    rw [D_rho _ hb ha hn,mul_left_comm α (n:ℝ),mul_left_comm β (n:ℝ),
      mul_left_comm (α-β) (n:ℝ),add_zero]

/-- The finite uncorrected Fourier expression. -/
def mainHigh (j : (ZMod M)ˣ) (α β u R : ℝ) :=
  A R / 2 + S R (Int.fract (α*u-r j)) - S R (Int.fract (β*u-r j)) -
    S R (Int.fract ((α-β)*u))

theorem high_split (j : (ZMod M)ˣ) {α β u : ℝ} (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 ≤ u) (R : ℝ) :
    high j α β u R = mainHigh j α β u R +
      special M ⌊R⌋₊ (fun n => spike M (α*u) n / n) -
      special M ⌊R⌋₊ (fun n => spike M (β*u) n / n) := by
  unfold high mainHigh A S special
  rw [sum_div,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [up_D j n hb ha hu]
  by_cases h : M ∣ n <;> simp only [h,if_true,if_false,not_false_eq_true] <;> ring

def edge (M : ℕ) (x z : ℝ) :=
  log M / ((M:ℝ)-1) * (rho (M*x) - rho (M*z))

def remnant (M k : ℕ) (x z : ℝ) :=
  log M / ((M:ℝ)-1) * (tail M k x - tail M k z)

/-- Exact for any real cutoff, even if the sum is empty. -/
theorem high_log (j : (ZMod M)ˣ) {α β u : ℝ} (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 ≤ u) (R : ℝ) :
    high j α β u R = mainHigh j α β u R - edge M (α*u) (β*u) +
      remnant M (Nat.log M ⌊R⌋₊) (α*u) (β*u) := by
  rw [high_split j hb ha hu,special_high,special_high,edge,remnant]
  ring

/-- Section 5, (7), with its signed remainder. -/
theorem high_eq (j : (ZMod M)ˣ) {α β u R : ℝ} (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 ≤ u) {k : ℕ} (hl : (M:ℝ)^k ≤ R) (hr : R < (M:ℝ)^(k+1)) :
    high j α β u R = mainHigh j α β u R - edge M (α*u) (β*u) +
      remnant M k (α*u) (β*u) := by
  rw [high_log j hb ha hu,log_cut M k hl hr]

theorem high_zero_level (j : (ZMod M)ˣ) {α β u R : ℝ} (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 ≤ u) (hR : R < (M:ℝ)) :
    high j α β u R = mainHigh j α β u R := by
  have h : Nat.log M ⌊R⌋₊ = 0 := by
    have hm := (Fact.out : M.Prime)
    have hn : ⌊R⌋₊ < M := (Nat.floor_lt' hm.ne_zero).mpr hR
    have ht : Nat.log M ⌊R⌋₊ < 1 := Nat.log_lt_of_lt_pow' (by decide) (by simpa using hn)
    omega
  rw [high_log j hb ha hu,h]
  simp [remnant,tail,edge]

theorem remnant_bound (M k : ℕ) [Fact M.Prime] (x z : ℝ) {R : ℝ}
    (hR : 0 < R) (hr : R < (M:ℝ)^(k+1)) :
    |remnant M k x z| ≤ log M / ((M:ℝ)-1) * (M/R) := by
  have hm := mod_pos M
  have hL := log_pos (mod_gt_one M)
  have hP := sub_pos.mpr (mod_gt_one M)
  rw [remnant,abs_mul,abs_of_pos (div_pos hL hP),tail,tail,← sub_div,
    abs_div,abs_of_pos (pow_pos hm k)]
  apply mul_le_mul_of_nonneg_left _ (div_pos hL hP).le
  have he (a b : ℝ) : |rho a - rho b| ≤ 1 :=
    (abs_sub _ _).trans (by linarith [rho_bound a,rho_bound b])
  refine (div_le_div_of_nonneg_right (he _ _) (pow_pos hm k).le).trans ?_
  rw [div_le_div_iff₀ (pow_pos hm k) hR,one_mul,← pow_succ']
  exact hr.le

theorem high_error (j : (ZMod M)ˣ) {α β u R : ℝ} (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 ≤ u) (hR : 0 < R) :
    |high j α β u R - (mainHigh j α β u R - edge M (α*u) (β*u))| ≤
      log M / ((M:ℝ)-1) * (M/R) := by
  rw [high_log j hb ha hu,add_sub_cancel_left]
  apply remnant_bound M _ _ _ hR
  have ht := Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (Fact.out : M.Prime).one_lt ⌊R⌋₊)
  simpa only [Nat.cast_pow] using ht

end Goldbach.Carry.Cyc
end
end FileCYHigh

section FileCYJoin
/-!
# 低高频合并后的线性项及首个标签区间

有限处的主表达式与截断余项分开保留。首个区间的左端点取值为 1，
右端点取值为 0。未作任何跳点零测假设。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Real Finset
open scoped Classical
variable {M : ℕ} [Fact M.Prime]

def core (j : (ZMod M)ˣ) (α β u R : ℝ) :=
  -G (r j) (α*u) + G (r j) (β*u) + log (Nat.factorial ⌊(α-β)*u⌋₊) -
    mainHigh j α β u R - M*((α-β)*u)*log M / ((M:ℝ)-1)

def contact (j : (ZMod M)ˣ) (α β u R : ℝ) (m : ℕ) :=
  log M * (D j α β u - avg (fun i : (ZMod M)ˣ => D i α β u)) - low j α β u m - high j α β u R

theorem contact_eq (j : (ZMod M)ˣ) {α β u : ℝ} (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u)
    {m : ℕ} (hm : ⌊(M:ℝ)*(α*u)⌋₊ ≤ m) (R : ℝ) :
    contact j α β u R m =
      core j α β u R - remnant M (Nat.log M ⌊R⌋₊) (α*u) (β*u) := by
  rw [contact,low_eq j hb ha hu hm,high_log j hb ha hu,core,edge,
    floor_rho (mul_nonneg (mod_pos M).le (mul_nonneg (hb.trans ha) hu)),
    floor_rho (mul_nonneg (mod_pos M).le (mul_nonneg hb hu))]
  ring

theorem contact_error (j : (ZMod M)ˣ) {α β u X : ℝ} (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 < u) (hX : 0 < X) {m : ℕ} (hm : ⌊(M:ℝ)*(α*u)⌋₊ ≤ m) :
    |contact j α β u (X/u) m - core j α β u (X/u)| ≤
      log M / ((M:ℝ)-1) * (M*u/X) := by
  rw [contact_eq j hb ha hu.le hm,sub_right_comm,sub_self,zero_sub,abs_neg,
    ← div_div_eq_mul_div]
  apply remnant_bound M _ _ _ (div_pos hX hu)
  have ht := Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (Fact.out : M.Prime).one_lt ⌊X/u⌋₊)
  simpa only [Nat.cast_pow] using ht

theorem r_one (M : ℕ) [Fact M.Prime] : r (1 : (ZMod M)ˣ) = 1/(M:ℝ) := by
  haveI : Fact (1 < M) := ⟨(Fact.out : M.Prime).one_lt⟩
  change ((1 : ZMod M).val : ℝ) / M = _
  rw [ZMod.val_one,Nat.cast_one]

/-- The conjugate threshold is (M−1)·a. -/
theorem first_cut (M : ℕ) [Fact M.Prime] {a u : ℝ} (ha : 0 < a)
    (hu : u < ((M:ℝ)-1)*a) :
    1/(M*a)*u < r (-1 : (ZMod M)ˣ) := by
  have hp := mod_pos M
  rw [r_neg,r_one,one_div_mul_eq_div,div_lt_iff₀ (by positivity : 0 < (M:ℝ)*a)]
  have he : (1-1/(M:ℝ))*(M*a) = ((M:ℝ)-1)*a := by
    field_simp <;> ring
  rw [he]
  exact hu

theorem first_N (M : ℕ) [Fact M.Prime] {a u : ℝ} (ha : 0 < a)
    (hu : u < ((M:ℝ)-1)*a) :
    N (r (1 : (ZMod M)ˣ)) (1/(M*a)*u) = if a ≤ u then 1 else 0 := by
  have hp := mod_pos M
  have he : r (1 : (ZMod M)ˣ) ≤ 1/(M*a)*u ↔ a ≤ u := by
    rw [r_one,one_div_mul_eq_div,div_le_div_iff₀ hp (by positivity),one_mul,
      mul_comm u (M:ℝ),mul_le_mul_iff_right₀ hp]
  split
  · rename_i h
    exact N_step (he.mpr h) ((first_cut M ha hu).trans
      (by linarith [r_lt (-1 : (ZMod M)ˣ),r_pos (1 : (ZMod M)ˣ)]))
  · rename_i h
    exact N_first (lt_of_not_ge (mt he.mp h))

/-- Section 8 at the first and conjugate labels, with a genuine half-open interval. -/
theorem first_pair (M : ℕ) [Fact M.Prime] {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hu : 0 ≤ u) (ht : u < ((M:ℝ)-1)*a) :
    D (1 : (ZMod M)ˣ) (1/(M*a)) (1/(M*b)) u = (if u ∈ Set.Ico a b then 1 else 0) ∧
    D (-1 : (ZMod M)ˣ) (1/(M*a)) (1/(M*b)) u = 0 := by
  have hp := mod_pos M
  have hb := ha.trans_le hab
  have ht' := ht.trans_le (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr (mod_gt_one M).le))
  have hx := first_cut M ha ht
  have hz := first_cut M hb ht'
  have hs : (1/((M:ℝ)*a)-1/((M:ℝ)*b))*u < 1 := by
    have hy : 0 ≤ 1/((M:ℝ)*b)*u := by positivity
    linarith [r_lt (-1 : (ZMod M)ˣ)]
  constructor
  · rw [D,first_N M ha ht,first_N M hb ht',N_first hs]
    by_cases h : a ≤ u
    · by_cases h' : u < b
      · simp [Set.mem_Ico,h,h',not_le.mpr h']
      · simp [Set.mem_Ico,h,h',le_of_not_gt h']
    · have h' : ¬ b ≤ u := fun hx => h (hab.trans hx)
      simp [Set.mem_Ico,h,h']
  · rw [D,N_first hx,N_first hz,N_first hs]
    ring

end Goldbach.Carry.Cyc
end
end FileCYJoin

section FileCYFinite
/-!
# 圆分进位有限处的合并估计

finitePart 为两个实际积分加等频差、低频与高频。先消去特殊底 M 的线性项，
再对任意实函数 F 作恒等变形，保留每个频率的周期差。
archForm 仅表示研究笔记 (5) 的右端，不对无穷处作等式或极限假设。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Real
open scoped Real
variable {M : ℕ} [Fact M.Prime]

def finitePart (j : (ZMod M)ˣ) (α β u X : ℝ) (m : ℕ) :=
  Bbar M α β X + u * Rbar M α β X + contact j α β u (X/u) m

def principal (j : (ZMod M)ˣ) (α β u X : ℝ) :=
  Bmain α β X + u * delta α β - G (r j) (α*u) + G (r j) (β*u) +
    log (Nat.factorial ⌊(α-β)*u⌋₊) - mainHigh j α β u (X/u)

def budget (M : ℕ) (α β u X : ℝ) :=
  10/(width α β * X) + u*(15/X) + log M / ((M:ℝ)-1) * (M*u/X)

theorem principal_eq (j : (ZMod M)ˣ) (α β u X : ℝ) :
    principal j α β u X =
      Bmain α β X + u * Rmain M α β + core j α β u (X/u) := by
  unfold principal Rmain core
  ring

theorem finitePart_bound (j : (ZMod M)ˣ) {α β u X : ℝ}
    (hb : 0 < β) (ha : β < α) (hu : 0 < u) (hX : 0 < X) (hc : 1 ≤ width α β * X)
    {m : ℕ} (hm : ⌊(M:ℝ)*(α*u)⌋₊ ≤ m) :
    |finitePart j α β u X m - principal j α β u X| ≤ budget M α β u X := by
  rw [principal_eq,finitePart,budget]
  have he := mul_le_mul_of_nonneg_left (Rbar_bound M hb ha hX hc) hu.le
  have hu' (y : ℝ) : u*|y| = |u*y| := by rw [abs_mul,abs_of_pos hu]
  rw [hu'] at he
  have hf (a b c d e f : ℝ) :
      a + u*b + c - (d + u*e + f) = (a-d) + u*(b-e) + (c-f) := by ring
  rw [hf]
  refine (abs_add_le _ _).trans (add_le_add ?_ (contact_error j hb.le ha.le hu hX hm))
  exact (abs_add_le _ _).trans (add_le_add (Bbar_bound M hb ha hX hc) he)

def dConst := eulerMascheroniConstant + log (2*π)
def phases (j : (ZMod M)ˣ) (α β u : ℝ) (F : ℝ → ℝ) :=
  F (Int.fract (α*u-r j)) - F (Int.fract (β*u-r j)) - F (Int.fract ((α-β)*u))

def archForm (F : ℝ → ℝ) (j : (ZMod M)ˣ) (α β u : ℝ) :=
  -dConst * D j α β u - u*delta α β + G (r j) (α*u) - G (r j) (β*u) -
    log (Nat.factorial ⌊(α-β)*u⌋₊) - (1/2)*log ((α-β)*u) + phases j α β u F

def periodicDiff (F : ℝ → ℝ) (R v : ℝ) := F v - dConst*rho v - S R v
def scalarRest (R : ℝ) := -(1/2)*(A R - log R + eulerMascheroniConstant)

theorem phases_rho (j : (ZMod M)ˣ) {α β u : ℝ}
    (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u) :
    D j α β u = 1/2 + phases j α β u rho := by
  have he (v : ℝ) : rho (Int.fract v) = rho v := by simpa using rho_fract 1 v
  rw [D_rho _ hb ha hu]
  simp only [phases, he]
  ring

/-- Identity (9), with all three phase differences still explicit. -/
theorem reduce_eq (F : ℝ → ℝ) (j : (ZMod M)ˣ) {α β u X : ℝ}
    (hb : 0 ≤ β) (ha : β < α) (hu : 0 < u) (hX : 0 < X) :
    archForm F j α β u + principal j α β u X =
      scalarRest (X/u) + phases j α β u (periodicDiff F (X/u)) := by
  have hp := sub_pos.mpr ha
  unfold archForm principal Bmain mainHigh scalarRest
  rw [phases_rho j hb ha.le hu.le,log_mul (by positivity : 2*π ≠ 0) (mul_pos hp hX).ne',
    log_mul hp.ne' hX.ne',log_mul hp.ne' hu.ne',log_div hX.ne' hu.ne']
  unfold phases periodicDiff dConst
  ring

theorem reduce_bound (F : ℝ → ℝ) (j : (ZMod M)ˣ) {α β u X : ℝ}
    (hb : 0 < β) (ha : β < α) (hu : 0 < u) (hX : 0 < X) (hc : 1 ≤ width α β * X)
    {m : ℕ} (hm : ⌊(M:ℝ)*(α*u)⌋₊ ≤ m) :
    |archForm F j α β u + finitePart j α β u X m -
      (scalarRest (X/u) + phases j α β u (periodicDiff F (X/u)))| ≤ budget M α β u X := by
  rw [← reduce_eq F j hb.le ha hu hX, add_sub_add_left_eq_sub]
  exact finitePart_bound j hb ha hu hX hc hm

end Goldbach.Carry.Cyc
end
end FileCYFinite

section FileCYCut
/-!
# 非恒等惯性标签、严格截断与原始的两侧级数

对 0<u<X，低端的 X 截断没有作用。高端单独保留 nu=X 这一项，
其权重和其余项一样使用 up，包括 M 的正幂。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Real Finset
open scoped Classical ArithmeticFunction.vonMangoldt
variable {M : ℕ} [Fact M.Prime]

def inertia (j : (ZMod M)ˣ) (f : (ZMod M)ˣ → ℝ) :=
  ∑ g ∈ univ.erase (1 : (ZMod M)ˣ), log M / ((M:ℝ)-1) * (f j - f (g*j))

theorem inertia_eq (j : (ZMod M)ˣ) (f : (ZMod M)ˣ → ℝ) :
    inertia j f = log M * (f j - avg f) := by
  have he : (∑ g : (ZMod M)ˣ, f (g*j)) = ∑ g : (ZMod M)ˣ, f g :=
    Equiv.sum_comp (Equiv.mulRight j) f
  have hh := sum_erase_add univ (fun g : (ZMod M)ˣ => f j - f (g*j)) (mem_univ 1)
  rw [one_mul,sub_self,add_zero] at hh
  rw [inertia,← mul_sum,hh,sum_sub_distrib,he]
  calc
    _ = log M * (avg (fun _ : (ZMod M)ˣ => f j) - avg f) := by unfold avg; ring
    _ = _ := by rw [avg_const]

def Dcut (j : (ZMod M)ˣ) (α β X u : ℝ) :=
  if u < X then D j α β u else 0

def lowTerm (j : (ZMod M)ˣ) (α β u X : ℝ) (n : ℕ) :=
  Λ n * down j n (fun i => Dcut i α β X (u/n))

def highTerm (j : (ZMod M)ˣ) (α β u X : ℝ) (n : ℕ) :=
  Λ n / n * up j n (fun i => Dcut i α β X (n*u))

def boundary (j : (ZMod M)ˣ) (α β u X : ℝ) :=
  let n := ⌊X/u⌋₊
  if (n:ℝ)*u = X then Λ n / n * up j n (fun i => D i α β (n*u)) else 0

theorem lowTerm_eq (j : (ZMod M)ˣ) (α β : ℝ) {u X : ℝ} (hu : 0 < u) (hx : u < X)
    (n : ℕ) : lowTerm j α β u X n = Λ n * down j n (fun i => D i α β (u/n)) := by
  have ht : u/(n:ℝ) < X := by
    by_cases h : n = 0
    · simpa [h] using hu.trans hx
    · exact (div_le_self hu.le (by exact_mod_cast (show 1 ≤ n by omega))).trans_lt hx
  simp only [lowTerm,Dcut,ite_eq_left ht]

theorem lowTerm_hasSum (j : (ZMod M)ˣ) {α β u X : ℝ} (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 < u) (hx : u < X) {m : ℕ} (hm : ⌊(M:ℝ)*(α*u)⌋₊ ≤ m) :
    HasSum (lowTerm j α β u X) (low j α β u m) := by
  have he : low j α β u m = ∑ n ∈ Icc 1 m, lowTerm j α β u X n := by
    simp only [low,lowTerm_eq j α β hu hx]
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [lowTerm_eq j α β hu hx]
  by_cases hz : n = 0
  · simp [hz]
  · rw [mem_Icc] at hn
    rw [down_zero_beyond j hb ha hu.le (by omega : ⌊(M:ℝ)*(α*u)⌋₊ < n),mul_zero]

private theorem highTerm_zero (j : (ZMod M)ˣ) (α β : ℝ) {u X : ℝ} {n : ℕ}
    (h : X ≤ n*u) : highTerm j α β u X n = 0 := by
  have hh : up j n (fun _ => (0:ℝ)) = 0 := by
    unfold up
    split
    · exact avg_const M _
    · rfl
  simp only [highTerm,Dcut,ite_eq_right (not_lt.mpr h),hh,mul_zero]

theorem highTerm_sum (j : (ZMod M)ˣ) (α β : ℝ) {u X : ℝ}
    (hu : 0 < u) (hx : u < X) :
    ∑ n ∈ Icc 1 ⌊X/u⌋₊, highTerm j α β u X n =
      high j α β u (X/u) - boundary j α β u X := by
  let N := ⌊X/u⌋₊
  let f (n : ℕ) := Λ n / n * up j n (fun i => D i α β (n*u))
  have hn : N ∈ Icc 1 N :=
    mem_Icc.mpr ⟨(Nat.one_le_floor_iff _).mpr ((one_le_div hu).mpr hx.le),le_rfl⟩
  have hN : (N:ℝ) ≤ X/u := Nat.floor_le (div_pos (hu.trans hx) hu).le
  have h₁ : ∑ n ∈ (Icc 1 N).erase N, highTerm j α β u X n =
      ∑ n ∈ (Icc 1 N).erase N, f n := by
    refine sum_congr rfl fun n h => ?_
    obtain ⟨hn',hs⟩ := mem_erase.mp h
    have ht : (n:ℝ) < X/u :=
      (Nat.cast_lt.mpr (lt_of_le_of_ne (mem_Icc.mp hs).2 hn')).trans_le hN
    simp only [highTerm,Dcut,ite_eq_left ((lt_div_iff₀ hu).mp ht),f]
  have h₂ : highTerm j α β u X N = f N - boundary j α β u X := by
    change highTerm j α β u X N = f N - (if (N:ℝ)*u = X then f N else 0)
    by_cases h : (N:ℝ)*u = X
    · rw [highTerm_zero j α β h.ge,ite_eq_left h,sub_self]
    · have ht := lt_of_le_of_ne ((le_div_iff₀ hu).mp hN) h
      rw [ite_eq_right h,sub_zero]
      simp only [f,highTerm,Dcut,ite_eq_left ht]
  change (∑ n ∈ Icc 1 N, highTerm j α β u X n) =
    (∑ n ∈ Icc 1 N, f n) - boundary j α β u X
  rw [← sum_erase_add _ (highTerm j α β u X) hn,← sum_erase_add _ f hn,h₁,h₂,add_sub_assoc]

theorem highTerm_hasSum (j : (ZMod M)ˣ) (α β : ℝ) {u X : ℝ}
    (hu : 0 < u) (hx : u < X) :
    HasSum (highTerm j α β u X) (high j α β u (X/u) - boundary j α β u X) := by
  rw [← highTerm_sum j α β hu hx]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  by_cases hz : n = 0
  · simp [highTerm,hz]
  · apply highTerm_zero j α β
    by_contra! hl
    exact hn (mem_Icc.mpr ⟨by omega,(Nat.le_floor_iff (div_pos (hu.trans hx) hu).le).mpr
      ((le_div_iff₀ hu).mpr hl.le)⟩)

/-- Formula (6) from all nonidentity contacts and the strictly cut series. -/
theorem raw_low_eq (j : (ZMod M)ˣ) {α β u X : ℝ}
    (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 < u) (hx : u < X) :
    inertia j (fun i => Dcut i α β X u) - (∑' n, lowTerm j α β u X n) =
      -G (r j) (α*u) + G (r j) (β*u) + log (Nat.factorial ⌊(α-β)*u⌋₊) -
        log M / ((M:ℝ)-1) * ((⌊(M:ℝ)*(α*u)⌋₊:ℝ) - ⌊(M:ℝ)*(β*u)⌋₊) := by
  rw [inertia_eq,(lowTerm_hasSum j hb ha hu hx le_rfl).tsum_eq]
  simp only [Dcut,ite_eq_left hx]
  exact low_eq j hb ha hu.le le_rfl

def rawPart (j : (ZMod M)ˣ) (α β u X : ℝ) :=
  Bbar M α β X + u * Rbar M α β X +
    (inertia j (fun i => Dcut i α β X u) -
      (∑' n, lowTerm j α β u X n) - (∑' n, highTerm j α β u X n))

theorem raw_eq (j : (ZMod M)ˣ) {α β u X : ℝ}
    (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 < u) (hx : u < X)
    {m : ℕ} (hm : ⌊(M:ℝ)*(α*u)⌋₊ ≤ m) :
    rawPart j α β u X = finitePart j α β u X m + boundary j α β u X := by
  rw [rawPart,finitePart,contact,inertia_eq,(lowTerm_hasSum j hb ha hu hx hm).tsum_eq,
    (highTerm_hasSum j α β hu hx).tsum_eq]
  simp only [Dcut,ite_eq_left hx]
  ring

open MeasureTheory

theorem boundary_ae (j : (ZMod M)ˣ) (α β : ℝ) {X : ℝ} (hX : 0 < X) :
    ∀ᵐ u : ℝ, boundary j α β u X = 0 := by
  filter_upwards [(Set.countable_range (fun n : ℕ => X/n)).ae_notMem volume] with u hu
  simp only [boundary]
  split
  · rename_i h
    have hn : (⌊X/u⌋₊:ℝ) ≠ 0 := by
      intro he
      rw [he,zero_mul] at h
      exact hX.ne h
    exact (hu ⟨⌊X/u⌋₊,(div_eq_iff hn).mpr (by rw [mul_comm]; exact h.symm)⟩).elim
  · rfl

theorem raw_reduce_ae (F : ℝ → ℝ) (j : (ZMod M)ˣ) {α β X : ℝ}
    (hb : 0 < β) (ha : β < α) (hX : 0 < X) (hc : 1 ≤ width α β * X) :
    ∀ᵐ u : ℝ, 0 < u → u < X →
      |archForm F j α β u + rawPart j α β u X -
        (scalarRest (X/u) + phases j α β u (periodicDiff F (X/u)))| ≤ budget M α β u X := by
  filter_upwards [boundary_ae j α β hX] with u h
  intro hu hx
  rw [raw_eq j hb.le ha.le hu hx le_rfl,h,add_zero]
  exact reduce_bound F j hb ha hu hX hc le_rfl

end Goldbach.Carry.Cyc
end
end FileCYCut

section FileRieszFiber
/-!
SPDX-License-Identifier: Apache-2.0

# 从实际有限素位到有方向的两个进位和

任取一个主标签，把它的根坐标变为一。保留其余标签和测试权的
全部信息。高读低和低读高分别证明。后者需用变元替换，因而有
额外的 1/n。局部矩阵可随原始频率改变。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Fiber

open Goldbach.Arithmetic.Contact Goldbach.Cyclotomic
open NumberField MeasureTheory Real Finset
open scoped Classical ArithmeticFunction.vonMangoldt

variable {G : Type*} [Fintype G]

section Abstract
variable {M : ℕ} [Fact M.Prime]

abbrev Kernel (G : Type*) := (G → ℝ) → (G → ℝ) → ℝ

/-- n records the ratio of two positive frequencies. -/
structure Reads (j : G → (ZMod M)ˣ) (n : ℕ) (Q : Kernel G) : Prop where
  row : ∀ (w : G → ℝ) (a : (ZMod M)ˣ → ℝ), Q w (fun g => a (j g)) =
    Λ n * ∑ g, w g * down (j g) n a
  col : ∀ (w : G → ℝ) (a : (ZMod M)ˣ → ℝ), Q (fun g => a (j g)) w =
    Λ n * ∑ g, up (j g) n a * w g

def Same (j : G → (ZMod M)ˣ) (Q : Kernel G) : Prop :=
  ∀ (w : G → ℝ) (a : (ZMod M)ˣ → ℝ), Q (fun g => a (j g)) w =
    ∑ g, w g * inertia (j g) a

theorem absent (j : G → (ZMod M)ˣ) {n : ℕ} (hn : Λ n = 0) :
    Reads j n (fun _ _ => 0) := by
  constructor <;> intros <;> rw [hn,zero_mul]

theorem rotate_mean (t : (ZMod M)ˣ) (a : (ZMod M)ˣ → ℝ) :
    labelMean M (fun u => a (t*u)) = avg a := by
  have h : (∑ u, a (t*u)) = ∑ u, a u := Equiv.sum_comp (Equiv.mulLeft t) a
  rw [labelMean,avg,h]

end Abstract

section Extension
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable (hd : ¬ (M : ℤ) ∣ discr F) (t : (ZMod M)ˣ)
variable {K : Gal(E/ℚ) → Gal(E/ℚ) → ℝ} {d : ℕ}

def mark (g : Gal(E/ℚ)) := t * (tags F E M g).2

theorem principal (g : Gal(E/ℚ)) : mark F E M (tags F E M g).2⁻¹ g = 1 := by
  rw [mark,inv_mul_cancel]

theorem opposite (φ : E →+* ℂ) (g : Gal(E/ℚ)) :
    mark F E M t (conjugation F E M φ * g) = -mark F E M t g := by
  rw [mark,conjugate_tags,mark,mul_neg]

include hd in
theorem uniform (a : (ZMod M)ˣ → ℝ) :
    (∑ g, a (mark F E M t g)) / (Fintype.card Gal(E/ℚ) : ℝ) = avg a := by
  have he : (Fintype.card Gal(E/ℚ) : ℝ) =
      (Fintype.card Gal(F/ℚ) : ℝ) * ((M:ℝ)-1) := by
    rw [Fintype.card_congr (galEquiv F E M hd).toEquiv,Fintype.card_prod,
      Nat.cast_mul,units_cast]
  have hp : 0 < (Fintype.card Gal(F/ℚ) : ℝ) := by positivity
  have h : (∑ r, a (t*r)) = ∑ r, a r := Equiv.sum_comp (Equiv.mulLeft t) a
  rw [he,sum_lifts F E M hd]
  simp only [mark,tags_lift,h,sum_const,card_univ,nsmul_eq_mul,avg]
  rw [mul_div_mul_left _ _ hp.ne']

include hd in
theorem ramified (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M:ℤ)})]
    (h : Cross P M d K) : Reads (mark F E M t) (M^d) (mixed K) := by
  have hm := dvd_pow_self M h.pos.ne'
  have hv := ArithmeticFunction.vonMangoldt_apply_prime (Fact.out : M.Prime)
  constructor
  · intro w a
    have e := average_high F E M P hd h w (fun i => a (t*i))
    rw [rotate_mean] at e
    simp only [ArithmeticFunction.vonMangoldt_apply_pow h.pos.ne',hv,down,dite_eq_left hm]
    exact e
  · intro w a
    have e := average_low F E M P hd h w (fun i => a (t*i))
    rw [rotate_mean] at e
    simp only [ArithmeticFunction.vonMangoldt_apply_pow h.pos.ne',hv,up,dite_eq_left hm]
    exact e

theorem ordinary (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] (hne : p ≠ M)
    (h : Cross P p d K) : Reads (mark F E M t) (p^d) (mixed K) := by
  have hp := (Fact.out : p.Prime)
  have hM := (Fact.out : M.Prime)
  have hn : ¬M ∣ p^d := fun h' =>
    hne ((Nat.prime_dvd_prime_iff_eq hM hp).mp (hM.dvd_of_dvd_pow h')).symm
  have hc := (Nat.coprime_primes hp hM).mpr hne
  have hu : unit (p^d) hn = ZMod.unitOfCoprime p hc ^ d := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime]
    change ((p^d:ℕ) : ZMod M) = (p:ZMod M)^d
    exact Nat.cast_pow p d
  constructor
  · intro w a
    have e := rotate_high F E M p P hne h w (fun i => a (t*i))
    simp only [ArithmeticFunction.vonMangoldt_apply_pow h.pos.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp,down,dite_eq_right hn,hu,mark]
    simpa only [mul_div_assoc] using e
  · intro w a
    have e := rotate_low F E M p P hne h w (fun i => a (t*i))
    simp only [ArithmeticFunction.vonMangoldt_apply_pow h.pos.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp,up,dite_eq_right hn,hu,mark]
    simpa only [mul_assoc] using e

include hd in
theorem read_power (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] (h : Cross P p d K) :
    Reads (mark F E M t) (p^d) (mixed K) := by
  by_cases he : p = M
  · subst p
    exact ramified F E M hd t P h
  · exact ordinary F E M t p P he h

include hd in
theorem across (p : ℕ) [Fact p.Prime] (L : Above E p → Gal(E/ℚ) → Gal(E/ℚ) → ℝ)
    (h : ∀ v : Above E p, Cross v.val p d (shifted (L v))) :
    Reads (mark F E M t) (p^d) (crossRead E p L) := by
  have : IsGalois ℚ E := galois F E M
  have hr (v : Above E p) := read_power F E M hd t p v.val (h v)
  constructor
  · intro w a
    unfold crossRead
    simp_rw [fun v => (hr v).row w a]
    exact placeAvg_const E p _
  · intro w a
    unfold crossRead
    simp_rw [fun v => (hr v).col w a]
    exact placeAvg_const E p _

include hd in
theorem special_cap :
    Same (mark F E M t) (fun x y => spread (capKernel F E M) x y / 2) := by
  intro w a
  have h := cap_label F E M hd (fun i => a (t*i)) w
  rw [rotate_mean] at h
  change spread (capKernel F E M) (labelPull F E M (fun i => a (t*i))) w / 2 = _
  rw [h,Finset.mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [inertia_eq,mark]
  ring

theorem away_zero (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] (hne : p ≠ M) (h : Tested P p 0 K)
    (w : Gal(E/ℚ) → ℝ) (a : (ZMod M)ˣ → ℝ) :
    spread K (fun g => a (mark F E M t g)) w = 0 :=
  spread_label_zero F E M p P hne h (fun i => a (t*i)) w

end Extension

variable {M : ℕ} [Fact M.Prime]

def digits (j : G → (ZMod M)ˣ) (α β X u : ℝ) (g : G) :=
  Dcut (j g) α β X u

def contact (n : ℕ) (Q : ℝ → Kernel G) (x y : ℝ → G → ℝ) :=
  ∫ u : ℝ, Q u (x u) (y (u/n)) / u^2

def equal (Q : ℝ → Kernel G) (x y : ℝ → G → ℝ) :=
  ∫ u : ℝ, Q u (x u) (y u) / u^2

theorem low_contact {j : G → (ZMod M)ˣ} {n : ℕ} {Q : ℝ → Kernel G}
    (h : ∀ u, Reads j n (Q u)) (α β X : ℝ) (w : ℝ → G → ℝ) :
    contact n Q w (digits j α β X) =
      ∫ u : ℝ, (∑ g, w u g * lowTerm (j g) α β u X n) / u^2 := by
  unfold contact
  congr 1
  funext u
  have he := (h u).row (w u) (fun i => Dcut i α β X (u/n))
  change Q u (w u) (digits j α β X (u/n)) = _ at he
  rw [he,Finset.mul_sum]
  simp only [lowTerm,mul_left_comm (Λ n)]

theorem high_contact {j : G → (ZMod M)ˣ} {n : ℕ} (hn : 0 < n) {Q : ℝ → Kernel G}
    (h : ∀ u, Reads j n (Q u)) (α β X : ℝ) (w : ℝ → G → ℝ) :
    contact n Q (digits j α β X) w =
      ∫ u : ℝ, (∑ g, w u g * highTerm (j g) α β u X n) / u^2 := by
  let L := fun u : ℝ => Q u (digits j α β X u) (w (u/n)) / u^2
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht : (∫ u, L u) = ∫ u : ℝ, (n:ℝ) * L (n*u) := by
    rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hn'),
      smul_eq_mul,mul_inv_cancel_left₀ hn'.ne']
  refine ht.trans ?_
  congr 1
  funext u
  dsimp only [L]
  rw [mul_div_cancel_left₀ u hn'.ne']
  have hq := (h (n*u)).col (w u) (fun i => Dcut i α β X (n*u))
  change Q (n*u) (digits j α β X (n*u)) (w u) = _ at hq
  rw [hq,Finset.mul_sum,Finset.sum_div,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun g _ => ?_
  rw [highTerm,mul_pow]
  by_cases hu : u = 0
  · simp [hu]
  field_simp

theorem same_contact {j : G → (ZMod M)ˣ} {Q : ℝ → Kernel G}
    (h : ∀ u, Same j (Q u)) (α β X : ℝ) (w : ℝ → G → ℝ) :
    equal Q (digits j α β X) w = ∫ u : ℝ,
      (∑ g, w u g * inertia (j g) (fun i => Dcut i α β X u)) / u^2 := by
  unfold equal
  congr 1
  funext u
  have he := h u (w u) (fun i => Dcut i α β X u)
  exact congrArg (fun x : ℝ => x / u^2) he

end Goldbach.Carry.Cyc.Fiber
end
end FileRieszFiber

section FileCPRaw
/-!
# 严格截断的有限处逐项积分桥

对称使用 CYCut 的 down 和 up，不把惯性分支改作单位标签。
上下界在整个闭区间成立，故 b=X 和 X/u 恰为整数都不需要修改。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Raw
open Real Finset MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt Interval

variable {M : ℕ} [Fact M.Prime] {w : ℝ → ℝ} {a b α β X u : ℝ} {m k n : ℕ}

def lower (j : (ZMod M)ˣ) (α β X : ℝ) (n : ℕ) (u : ℝ) :=
  down j n (fun i => Dcut i α β X (u/n))

def upper (j : (ZMod M)ˣ) (α β X : ℝ) (n : ℕ) (u : ℝ) :=
  up j n (fun i => Dcut i α β X (n*u))

def same (j : (ZMod M)ˣ) (α β X u : ℝ) :=
  inertia j (fun i => Dcut i α β X u)

def entry (w : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :=
  ∫ u in a..b, w u * (f u / u^2)

structure Data (w : ℝ → ℝ) (α β a b : ℝ) : Prop where
  hb : 0 ≤ β
  ha : β ≤ α
  left : 0 < a
  ord : a ≤ b
  meas : Measurable w
  bound : ∀ u ∈ Set.Icc a b, |w u| ≤ 1

theorem lower_zero (j : (ZMod M)ˣ) (X : ℝ) (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 ≤ u) (hub : u ≤ b) (hn : ⌊(M:ℝ)*(α*b)⌋₊ < n) :
    lower j α β X n u = 0 := by
  have ht : ⌊(M:ℝ)*(α*u)⌋₊ < n :=
    lt_of_le_of_lt (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hub (hb.trans ha)) (mod_pos M).le)) hn
  have he (i : (ZMod M)ˣ) : Dcut i α β X (u/n) = 0 := by
    simp [Dcut,zero_beyond hb ha hu ht i]
  unfold lower down
  split
  · simp only [he,avg_const]
  · exact he _

theorem upper_zero (j : (ZMod M)ˣ) (α β : ℝ) (hl : 0 < a) (hu : a ≤ u)
    (hn : ⌊X/a⌋₊ < n) : upper j α β X n u = 0 := by
  have ht := (Nat.floor_lt' (show n ≠ 0 by omega)).mp hn
  have he : X ≤ n*u := ((div_lt_iff₀ hl).mp ht).le.trans
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))
  unfold upper up
  split
  · simp only [Dcut,ite_eq_right he.not_gt,avg_const]
  · simp only [Dcut,ite_eq_right he.not_gt]

theorem low_finite (j : (ZMod M)ˣ) (X : ℝ) (hb : 0 ≤ β) (ha : β ≤ α)
    (hu : 0 ≤ u) (hub : u ≤ b) (hm : ⌊(M:ℝ)*(α*b)⌋₊ ≤ m) :
    (∑' n, lowTerm j α β u X n) = ∑ n ∈ Icc 1 m, Λ n * lower j α β X n u := by
  change (∑' n, lowTerm j α β u X n) = ∑ n ∈ Icc 1 m, lowTerm j α β u X n
  apply tsum_eq_sum
  · intro n hn
    by_cases hz : n = 0
    · simp [lowTerm,hz]
    rw [mem_Icc] at hn
    change Λ n * lower j α β X n u = 0
    rw [lower_zero j X hb ha hu hub (by omega),mul_zero]

theorem high_finite (j : (ZMod M)ˣ) (α β : ℝ) (hl : 0 < a) (hu : a ≤ u)
    (hk : ⌊X/a⌋₊ ≤ k) :
    (∑' n, highTerm j α β u X n) = ∑ n ∈ Icc 1 k, Λ n / n * upper j α β X n u := by
  change (∑' n, highTerm j α β u X n) = ∑ n ∈ Icc 1 k, highTerm j α β u X n
  apply tsum_eq_sum
  · intro n hn
    by_cases hz : n = 0
    · simp [highTerm,hz]
    rw [mem_Icc] at hn
    change Λ n / n * upper j α β X n u = 0
    rw [upper_zero j α β hl hu (by omega),mul_zero]

theorem N_measurable (s : ℝ) : Measurable (N s) := by
  have hh : Measurable (fun x : ℝ => ⌊x+1-s⌋₊) :=
    ((measurable_id.add measurable_const).sub measurable_const).nat_floor
  exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hh

theorem Dcut_measurable (j : (ZMod M)ˣ) (α β X : ℝ) : Measurable (Dcut j α β X) := by
  have he (s v : ℝ) : Measurable (fun u => N s (v*u)) :=
    (N_measurable s).comp (measurable_const.mul measurable_id)
  have hd : Measurable (D j α β) :=
    ((he (r j) α).sub (he (r j) β)).sub (he 1 (α-β))
  unfold Dcut
  exact Measurable.ite (p := fun u : ℝ => u < X) measurableSet_Iio hd measurable_const

theorem Dcut_bound (j : (ZMod M)ˣ) (X : ℝ)
    (hb : 0 ≤ β) (ha : β ≤ α) (hu : 0 ≤ u) : |Dcut j α β X u| ≤ 1 := by
  unfold Dcut
  split
  · rcases D_values j hb ha hu with h | h <;> simp [h]
  · simp

private structure Atom (a b : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ u ∈ Set.Icc a b, |f u| ≤ 1

private theorem Atom.mean {f : (ZMod M)ˣ → ℝ → ℝ} (h : ∀ i, Atom a b (f i)) :
    Atom a b (fun u => avg (fun i => f i u)) := by
  constructor
  · have hsum : Measurable (fun u => ∑ i, f i u) :=
      Finset.measurable_fun_sum univ (fun i _ => (h i).meas)
    exact hsum.div_const ((M:ℝ)-1)
  · intro u hu
    have hp := sub_pos.mpr (mod_gt_one M)
    rw [avg,abs_div,abs_of_pos hp]
    refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => (h i).bound u hu)) hp.le).trans ?_
    exact le_of_eq (avg_const M 1)

private theorem Data.atom (h : Data w α β a b) (X : ℝ)
    {v : ℝ → ℝ} (hv : Measurable v) (hp : ∀ u ∈ Set.Icc a b, 0 ≤ v u) (i : (ZMod M)ˣ) :
    Atom a b (fun u => Dcut i α β X (v u)) :=
  ⟨(Dcut_measurable i α β X).comp hv, fun u hu => Dcut_bound i X h.hb h.ha (hp u hu)⟩

theorem Data.weight_int (h : Data w α β a b) (p : ℕ) :
    IntervalIntegrable (fun u => w u / u^p) volume a b := by
  have hc : ContinuousOn (fun u : ℝ => (1:ℝ) / u^p) (Set.Icc a b) := by
    refine continuousOn_const.div (continuousOn_id.pow p) ?_
    intro u hu
    exact pow_ne_zero p (h.left.trans_le hu.1).ne'
  have hw : ∀ᵐ u ∂volume.restrict (Set.Icc a b), ‖w u‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs]
    exact h.bound u hu
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.ord]
  unfold IntegrableOn
  simpa only [mul_one_div] using
    hc.integrableOn_Icc.bdd_mul h.meas.aestronglyMeasurable hw

private theorem Data.test_int (h : Data w α β a b) {f : ℝ → ℝ} (hf : Atom a b f) :
    IntervalIntegrable (fun u => w u * (f u / u^2)) volume a b := by
  have hi := h.weight_int 2
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.ord] at hi ⊢
  have hb : ∀ᵐ u ∂volume.restrict (Set.Icc a b), ‖f u‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs]
    exact hf.bound u hu
  have he : (fun u => w u * (f u / u^2)) = fun u => f u * (w u / u^2) := by
    ext u
    ring
  rw [he]
  exact hi.bdd_mul hf.meas.aestronglyMeasurable hb

theorem Data.lower_int (h : Data w α β a b) (j : (ZMod M)ˣ) (X : ℝ) (n : ℕ) :
    IntervalIntegrable (fun u => w u * (lower j α β X n u / u^2)) volume a b := by
  have hi (i : (ZMod M)ˣ) : Atom a b (fun u => Dcut i α β X (u/n)) :=
    h.atom X (v := fun u => u/n) (measurable_id.div_const _) (fun u hu =>
      div_nonneg (h.left.le.trans hu.1) (Nat.cast_nonneg n)) i
  apply h.test_int (f := lower j α β X n)
  unfold lower down
  by_cases hn : M ∣ n
  · simp only [dite_eq_left hn]
    exact Atom.mean hi
  · simp only [dite_eq_right hn]
    exact hi _

theorem Data.upper_int (h : Data w α β a b) (j : (ZMod M)ˣ) (X : ℝ) (n : ℕ) :
    IntervalIntegrable (fun u => w u * (upper j α β X n u / u^2)) volume a b := by
  have hi (i : (ZMod M)ˣ) : Atom a b (fun u => Dcut i α β X (n*u)) :=
    h.atom X (v := fun u => n*u) (measurable_const.mul measurable_id) (fun u hu =>
      mul_nonneg (Nat.cast_nonneg n) (h.left.le.trans hu.1)) i
  apply h.test_int (f := upper j α β X n)
  unfold upper up
  by_cases hn : M ∣ n
  · simp only [dite_eq_left hn]
    exact Atom.mean hi
  · simp only [dite_eq_right hn]
    exact hi _

theorem Data.same_int (h : Data w α β a b) (j : (ZMod M)ˣ) (X : ℝ) :
    IntervalIntegrable (fun u => w u * (same j α β X u / u^2)) volume a b := by
  have hi (i : (ZMod M)ˣ) : Atom a b (Dcut i α β X) :=
    h.atom X (v := id) measurable_id (fun u hu => h.left.le.trans hu.1) i
  have he : (fun u => w u * (same j α β X u / u^2)) =
      fun u => log M * (w u * (Dcut j α β X u / u^2) -
        w u * (avg (fun i : (ZMod M)ˣ => Dcut i α β X u) / u^2)) := by
    ext u
    rw [same,inertia_eq]
    ring
  rw [he]
  exact ((h.test_int (hi j)).sub (h.test_int (Atom.mean hi))).const_mul _

theorem Data.lower_entry_zero (h : Data w α β a b) (j : (ZMod M)ˣ) (X : ℝ)
    (hn : ⌊(M:ℝ)*(α*b)⌋₊ < n) : entry w a b (lower j α β X n) = 0 := by
  unfold entry
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
    intervalIntegral.integral_zero
  rw [Set.uIcc_of_le h.ord]
  intro u hu
  change w u * (lower j α β X n u / u^2) = 0
  rw [lower_zero j X h.hb h.ha (h.left.le.trans hu.1) hu.2 hn,zero_div,mul_zero]

theorem Data.upper_entry_zero (h : Data w α β a b) (j : (ZMod M)ˣ)
    (hn : ⌊X/a⌋₊ < n) : entry w a b (upper j α β X n) = 0 := by
  unfold entry
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
    intervalIntegral.integral_zero
  rw [Set.uIcc_of_le h.ord]
  intro u hu
  change w u * (upper j α β X n u / u^2) = 0
  rw [upper_zero j α β h.left hu.1 hn,zero_div,mul_zero]

private def block (w : ℝ → ℝ) (d : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (m : ℕ) (u : ℝ) :=
  ∑ n ∈ Icc 1 m, d n * (w u * (F n u / u^2))

private theorem block_eq (w : ℝ → ℝ) (d : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (m : ℕ) (u : ℝ) :
    w u * ((∑ n ∈ Icc 1 m, d n * F n u) / u^2) = block w d F m u := by
  rw [sum_div,mul_sum,block]
  refine sum_congr rfl fun _ _ => ?_
  ring

private theorem block_int (d : ℕ → ℝ) (m : ℕ) {F : ℕ → ℝ → ℝ}
    (h : ∀ n, IntervalIntegrable (fun u => w u * (F n u / u^2)) volume a b) :
    IntervalIntegrable (block w d F m) volume a b := by
  have he : block w d F m =
      ∑ n ∈ Icc 1 m, (fun u => d n * (w u * (F n u / u^2))) := by
    ext u
    rw [Finset.sum_apply,block]
  rw [he]
  exact IntervalIntegrable.sum (Icc 1 m)
    (f := fun n u => d n * (w u * (F n u / u^2)))
    (fun n _ => (h n).const_mul (d n))

private theorem block_eval (d : ℕ → ℝ) (m : ℕ) {F : ℕ → ℝ → ℝ}
    (h : ∀ n, IntervalIntegrable (fun u => w u * (F n u / u^2)) volume a b) :
    (∫ u in a..b, block w d F m u) = ∑ n ∈ Icc 1 m, d n * entry w a b (F n) := by
  unfold block
  rw [intervalIntegral.integral_finsetSum
    (f := fun n u => d n * (w u * (F n u / u^2))) (s := Icc 1 m)
    (fun n _ => (h n).const_mul (d n))]
  simp only [intervalIntegral.integral_const_mul,entry]

private def expanded (j : (ZMod M)ˣ) (w : ℝ → ℝ) (α β X : ℝ) (m k : ℕ) (u : ℝ) :=
  Bbar M α β X * (w u / u^2) + Rbar M α β X * (w u / u) +
    (w u * (same j α β X u / u^2) -
      block w (fun n => Λ n) (lower j α β X) m u -
      block w (fun n => Λ n / n) (upper j α β X) k u)

private theorem Data.expands (h : Data w α β a b) (j : (ZMod M)ˣ)
    (hm : ⌊(M:ℝ)*(α*b)⌋₊ ≤ m) (hk : ⌊X/a⌋₊ ≤ k) :
    Set.EqOn (fun u => w u * (rawPart j α β u X / u^2))
      (expanded j w α β X m k) (Set.Icc a b) := by
  intro u hu
  have hp := h.left.trans_le hu.1
  have hr : w u * (u * Rbar M α β X / u^2) = Rbar M α β X * (w u / u) := by
    field_simp
    <;> ring
  have ht : w u * (Bbar M α β X / u^2) = Bbar M α β X * (w u / u^2) := by ring
  change w u * (rawPart j α β u X / u^2) = expanded j w α β X m k u
  rw [rawPart,low_finite j X h.hb h.ha hp.le hu.2 hm,high_finite j α β h.left hu.1 hk]
  simp only [add_div,sub_div,mul_add,mul_sub,hr,ht]
  rw [block_eq w (fun n => Λ n) (lower j α β X) m u,
    block_eq w (fun n => Λ n / n) (upper j α β X) k u]
  rfl

theorem Data.weight_one (h : Data w α β a b) :
    IntervalIntegrable (fun u => w u / u) volume a b := by
  simpa only [pow_one] using h.weight_int 1

private theorem Data.expanded_int (h : Data w α β a b) (j : (ZMod M)ˣ)
    (X : ℝ) (m k : ℕ) :
    IntervalIntegrable (expanded j w α β X m k) volume a b := by
  have h₁ := (h.weight_int 2).const_mul (Bbar M α β X)
  have h₂ := h.weight_one.const_mul (Rbar M α β X)
  have h₃ := block_int (fun n => Λ n) m (F := lower j α β X) (h.lower_int j X)
  have h₄ := block_int (fun n => Λ n / n) k (F := upper j α β X) (h.upper_int j X)
  exact (h₁.add h₂).add (((h.same_int j X).sub h₃).sub h₄)

theorem Data.raw_int (h : Data w α β a b) (j : (ZMod M)ˣ) (X : ℝ) :
    IntervalIntegrable (fun u => w u * (rawPart j α β u X / u^2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.ord,
    integrableOn_congr_fun (h.expands (X := X) j le_rfl le_rfl) measurableSet_Icc]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le h.ord).mp (h.expanded_int j X _ _)

/-- Two independent finite ceilings. No restriction b<X is needed. -/
theorem Data.raw_integral (h : Data w α β a b) (j : (ZMod M)ˣ)
    (hm : ⌊(M:ℝ)*(α*b)⌋₊ ≤ m) (hk : ⌊X/a⌋₊ ≤ k) :
    (∫ u in a..b, w u * (rawPart j α β u X / u^2)) =
      Bbar M α β X * (∫ u in a..b, w u / u^2) +
      Rbar M α β X * (∫ u in a..b, w u / u) +
      (entry w a b (same j α β X) -
        (∑ n ∈ Icc 1 m, Λ n * entry w a b (lower j α β X n)) -
        (∑ n ∈ Icc 1 k, Λ n / n * entry w a b (upper j α β X n))) := by
  have he := h.expands j hm hk
  rw [← Set.uIcc_of_le h.ord] at he
  have h₁ := (h.weight_int 2).const_mul (Bbar M α β X)
  have h₂ := h.weight_one.const_mul (Rbar M α β X)
  have h₃ := block_int (fun n => Λ n) m (F := lower j α β X) (h.lower_int j X)
  have h₄ := block_int (fun n => Λ n / n) k (F := upper j α β X) (h.upper_int j X)
  have hi := h.same_int j X
  rw [intervalIntegral.integral_congr he]
  unfold expanded
  rw [intervalIntegral.integral_add (h₁.add h₂) ((hi.sub h₃).sub h₄),
    intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_sub (hi.sub h₃) h₄,intervalIntegral.integral_sub hi h₃,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    block_eval (fun n => Λ n) m (F := lower j α β X) (h.lower_int j X),
    block_eval (fun n => Λ n / n) k (F := upper j α β X) (h.upper_int j X),entry]

/-- It is enough to include each prime power below the relevant ceiling. -/
def Covers (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ n ∈ Icc 1 m, IsPrimePow n → n ∈ S

theorem covers_Icc (h : m ≤ k) : Covers m (Icc 1 k) :=
  fun _ hn _ => Icc_subset_Icc_right h hn

theorem covers_powers (m : ℕ) : Covers m ((Icc 1 m).filter IsPrimePow) :=
  fun _ hn hp => mem_filter.mpr ⟨hn,hp⟩

theorem Covers.sum_eq {S : Finset ℕ} (h : Covers m S) (f : ℕ → ℝ)
    (hf : ∀ n, f n ≠ 0 → n ∈ Icc 1 m ∧ IsPrimePow n) :
    ∑ n ∈ Icc 1 m, f n = ∑ n ∈ S, f n := by
  have h₁ : (∑' n, f n) = ∑ n ∈ Icc 1 m, f n :=
    tsum_eq_sum (fun n hn => Classical.byContradiction fun he => hn (hf n he).1)
  have h₂ : (∑' n, f n) = ∑ n ∈ S, f n :=
    tsum_eq_sum (fun n hn => Classical.byContradiction fun he => hn (h n (hf n he).1 (hf n he).2))
  exact h₁.symm.trans h₂

theorem Data.lower_support (h : Data w α β a b) (j : (ZMod M)ˣ) (X : ℝ) (n : ℕ)
    (hne : Λ n * entry w a b (lower j α β X n) ≠ 0) :
    n ∈ Icc 1 ⌊(M:ℝ)*(α*b)⌋₊ ∧ IsPrimePow n := by
  have hl : Λ n ≠ 0 := fun he => hne (by rw [he,zero_mul])
  refine ⟨mem_Icc.mpr ⟨?_,?_⟩,ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hl⟩
  · by_contra! hn
    have he : n = 0 := by omega
    simp [he] at hl
  · by_contra! hn
    exact hne (by rw [h.lower_entry_zero j X hn,mul_zero])

theorem Data.upper_support (h : Data w α β a b) (j : (ZMod M)ˣ) (X : ℝ) (n : ℕ)
    (hne : Λ n / n * entry w a b (upper j α β X n) ≠ 0) :
    n ∈ Icc 1 ⌊X/a⌋₊ ∧ IsPrimePow n := by
  have hl : Λ n ≠ 0 := fun he => hne (by rw [he,zero_div,zero_mul])
  refine ⟨mem_Icc.mpr ⟨?_,?_⟩,ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hl⟩
  · by_contra! hn
    have he : n = 0 := by omega
    simp [he] at hl
  · by_contra! hn
    exact hne (by rw [h.upper_entry_zero j hn,mul_zero])

theorem Data.raw_on (h : Data w α β a b) (j : (ZMod M)ˣ)
    {L H : Finset ℕ} (hL : Covers ⌊(M:ℝ)*(α*b)⌋₊ L) (hH : Covers ⌊X/a⌋₊ H) :
    (∫ u in a..b, w u * (rawPart j α β u X / u^2)) =
      Bbar M α β X * (∫ u in a..b, w u / u^2) +
      Rbar M α β X * (∫ u in a..b, w u / u) +
      (entry w a b (same j α β X) -
        (∑ n ∈ L, Λ n * entry w a b (lower j α β X n)) -
        (∑ n ∈ H, Λ n / n * entry w a b (upper j α β X n))) := by
  rw [h.raw_integral j le_rfl le_rfl,
    hL.sum_eq (fun n => Λ n * entry w a b (lower j α β X n)) (h.lower_support j X),
    hH.sum_eq (fun n => Λ n / n * entry w a b (upper j α β X n)) (h.upper_support j X)]

end Goldbach.Carry.Cyc.Raw

/-!
# 原始配对的素数底和等级

先逐底调用 special_eq，后用积分项的实际支撑补齐任意扩大后的矩形。
每个底的等级可以单独取上界，首级为 p^(0+1)。
-/
namespace Goldbach.Carry.Cyc.Raw
open Real Finset MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt

variable {M : ℕ} [Fact M.Prime] {w : ℝ → ℝ} {a b α β X : ℝ} {m p : ℕ}

theorem split_levels (m : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 m, Λ n * f n) =
      ∑ p ∈ Nat.primesLE m, log p * ∑ i ∈ range (Nat.log p m), f (p^(i+1)) := by
  calc
    _ = ∑ p ∈ Nat.primesLE m, special p m f := by
      unfold special
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      by_cases hz : Λ n = 0
      · simp [hz]
      obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz)
      have hd : p ∣ p^k := dvd_pow_self p hk.ne'
      have hmem : p ∈ Nat.primesLE m := Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans (mem_Icc.mp hn).2, hp⟩
      rw [sum_eq_single_of_mem p hmem,ite_eq_left hd]
      intro q hq hne
      have hq' := (Nat.mem_primesLE.mp hq).2
      have he : ¬ q ∣ p^k := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq' hp).mp
        (hq'.dvd_of_dvd_pow h))
      rw [ite_eq_right he,mul_zero]
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      letI : Fact p.Prime := ⟨(Nat.mem_primesLE.mp hp).2⟩
      exact special_eq p m f

theorem split_levels_on (m : ℕ) (f : ℕ → ℝ) (hf : ∀ n, m < n → f n = 0)
    (P : Finset ℕ) (L : ℕ → ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hP : Nat.primesLE m ⊆ P) (hL : ∀ p ∈ P, Nat.log p m ≤ L p) :
    (∑ n ∈ Icc 1 m, Λ n * f n) =
      ∑ p ∈ P, log p * ∑ i ∈ range (L p), f (p^(i+1)) := by
  rw [split_levels]
  calc
    _ = ∑ p ∈ P, log p * ∑ i ∈ range (Nat.log p m), f (p^(i+1)) := by
      apply sum_subset hP
      intro p hmem hnot
      have hlt : m < p := lt_of_not_ge fun h => hnot (Nat.mem_primesLE.mpr ⟨h,hp p hmem⟩)
      simp [Nat.log_of_lt hlt]
    _ = _ := by
      refine sum_congr rfl fun p hmem => congrArg (log (p:ℝ) * ·) ?_
      apply sum_subset (range_mono (hL p hmem))
      intro i _ hnot
      rw [mem_range] at hnot
      exact hf _ (Nat.lt_pow_of_log_lt (hp p hmem).one_lt (by omega))

theorem unit_pow {p : ℕ} (hn : ¬ M ∣ p) (k : ℕ) (hd : ¬ M ∣ p^k) :
    unit (p^k) hd = (unit p hn)^k := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact Nat.cast_pow p k

theorem down_power (j : (ZMod M)ˣ) (p i : ℕ) (f : (ZMod M)ˣ → ℝ) :
    down j (p^(i+1)) f =
      if h : M ∣ p then avg f else f (j / (unit p h)^(i+1)) := by
  unfold down
  by_cases h : M ∣ p
  · rw [dite_eq_left h,dite_eq_left (dvd_pow h (Nat.succ_ne_zero i))]
  · have hd : ¬ M ∣ p^(i+1) := fun he => h ((Fact.out : M.Prime).dvd_of_dvd_pow he)
    rw [dite_eq_right h,dite_eq_right hd,unit_pow h _ hd]

theorem up_power (j : (ZMod M)ˣ) (p i : ℕ) (f : (ZMod M)ˣ → ℝ) :
    up j (p^(i+1)) f =
      if h : M ∣ p then avg f else f (j * (unit p h)^(i+1)) := by
  unfold up
  by_cases h : M ∣ p
  · rw [dite_eq_left h,dite_eq_left (dvd_pow h (Nat.succ_ne_zero i))]
  · have hd : ¬ M ∣ p^(i+1) := fun he => h ((Fact.out : M.Prime).dvd_of_dvd_pow he)
    rw [dite_eq_right h,dite_eq_right hd,unit_pow h _ hd]

/-- The reciprocal of the full prime power belongs only to the upper term. -/
def level (j : (ZMod M)ˣ) (w : ℝ → ℝ) (α β X a b : ℝ) (n : ℕ) :=
  entry w a b (lower j α β X n) + entry w a b (upper j α β X n) / n

theorem Data.level_zero (h : Data w α β a b) (j : (ZMod M)ˣ)
    (hm : ⌊(M:ℝ)*(α*b)⌋₊ ≤ m) (hk : ⌊X/a⌋₊ ≤ m)
    (n : ℕ) (hn : m < n) : level j w α β X a b n = 0 := by
  rw [level,h.lower_entry_zero j X (hm.trans_lt hn),h.upper_entry_zero j (hk.trans_lt hn)]
  simp

theorem Data.raw_common (h : Data w α β a b) (j : (ZMod M)ˣ)
    (hm : ⌊(M:ℝ)*(α*b)⌋₊ ≤ m) (hk : ⌊X/a⌋₊ ≤ m) :
    (∫ u in a..b, w u * (rawPart j α β u X / u^2)) =
      Bbar M α β X * (∫ u in a..b, w u / u^2) +
      Rbar M α β X * (∫ u in a..b, w u / u) +
      (entry w a b (same j α β X) -
        ∑ n ∈ Icc 1 m, Λ n * level j w α β X a b n) := by
  have he :
      (∑ n ∈ Icc 1 m, Λ n * entry w a b (lower j α β X n)) +
      (∑ n ∈ Icc 1 m, Λ n / n * entry w a b (upper j α β X n)) =
      ∑ n ∈ Icc 1 m, Λ n * level j w α β X a b n := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [level]
    ring
  rw [h.raw_integral j hm hk,← he,sub_add_eq_sub_sub]

theorem Data.raw_levels (h : Data w α β a b) (j : (ZMod M)ˣ)
    (hm : ⌊(M:ℝ)*(α*b)⌋₊ ≤ m) (hk : ⌊X/a⌋₊ ≤ m) :
    (∫ u in a..b, w u * (rawPart j α β u X / u^2)) =
      Bbar M α β X * (∫ u in a..b, w u / u^2) +
      Rbar M α β X * (∫ u in a..b, w u / u) +
      (entry w a b (same j α β X) -
        ∑ p ∈ Nat.primesLE m, log p *
          ∑ i ∈ range (Nat.log p m), level j w α β X a b (p^(i+1))) := by
  rw [h.raw_common j hm hk,split_levels]

theorem Data.raw_levels_on (h : Data w α β a b) (j : (ZMod M)ˣ)
    (hm : ⌊(M:ℝ)*(α*b)⌋₊ ≤ m) (hk : ⌊X/a⌋₊ ≤ m)
    (P : Finset ℕ) (L : ℕ → ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hP : Nat.primesLE m ⊆ P) (hL : ∀ p ∈ P, Nat.log p m ≤ L p) :
    (∫ u in a..b, w u * (rawPart j α β u X / u^2)) =
      Bbar M α β X * (∫ u in a..b, w u / u^2) +
      Rbar M α β X * (∫ u in a..b, w u / u) +
      (entry w a b (same j α β X) -
        ∑ p ∈ P, log p * ∑ i ∈ range (L p), level j w α β X a b (p^(i+1))) := by
  rw [h.raw_common j hm hk,
    split_levels_on m (level j w α β X a b) (h.level_zero j hm hk) P L hp hP hL]

end Goldbach.Carry.Cyc.Raw
end
end FileCPRaw
