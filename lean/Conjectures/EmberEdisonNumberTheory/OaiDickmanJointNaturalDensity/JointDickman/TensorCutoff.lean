import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ProductComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/TwoSplitLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

noncomputable def finitePushMass {A B : Type*} [Fintype A]
    (a : A → ℝ) (f : A → B) (y : B) : ℝ := by
  classical
  exact ∑ x, if f x = y then a x else 0

theorem finitePushMass_test {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℝ) (f : A → B) (F : B → ℂ) :
    (∑ y, (finitePushMass a f y : ℂ) * F y) = ∑ x, (a x : ℂ) * F (f x) := by
  classical
  calc
    _ = ∑ y, ∑ x, if f x = y then (a x : ℂ) * F y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [finitePushMass, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = ∑ x, ∑ y, if f x = y then (a x : ℂ) * F y else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp

theorem finiteProductMass_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : ∀ i, A i → ℝ) (f : ∀ i, A i → B i) (y : ∀ i, B i) :
    finiteProductMass (fun i => finitePushMass (a i) (f i)) y =
      finitePushMass (finiteProductMass a) (fun x i => f i (x i)) y := by
  classical
  unfold finiteProductMass finitePushMass
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => f i (x i)) = y
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    rw [ite_eq_left (congrFun h i)]
  · rw [ite_eq_right h]
    have hne : ∃ i, f i (x i) ≠ y i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem finiteProductMass_pushforward_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : ∀ i, A i → ℝ) (f : ∀ i, A i → B i) (F : (∀ i, B i) → ℂ) :
    (∑ y, (finiteProductMass (fun i => finitePushMass (a i) (f i)) y : ℂ) * F y) =
      ∑ x, (finiteProductMass a x : ℂ) * F (fun i => f i (x i)) := by
  simp_rw [finiteProductMass_pushforward]
  exact finitePushMass_test _ _ _


noncomputable def conditionalFairSplitMass (hit : Bool) (b : Bool × Bool) : ℝ :=
  if hit then bernoulliBitMass (1 / 2) b.1 * bernoulliBitMass (1 / 2) b.2
  else if b = (false, false) then 1 else 0

noncomputable def sameSiteTwoSplitMass (q : ℝ) (b : Bool × Bool) : ℝ :=
  ∑ hit, bernoulliBitMass q hit * conditionalFairSplitMass hit b

theorem conditionalFairSplitMass_sum (hit : Bool) : ∑ b, conditionalFairSplitMass hit b = 1 := by
  cases hit <;> norm_num [conditionalFairSplitMass, bernoulliBitMass,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem sameSiteTwoSplitMass_formula (q : ℝ) (b : Bool × Bool) :
    sameSiteTwoSplitMass q b = if b = (false, false) then 1 - 3 * q / 4 else q / 4 := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [sameSiteTwoSplitMass, conditionalFairSplitMass, bernoulliBitMass] <;> ring

theorem sameSiteTwoSplitMass_sum (q : ℝ) : ∑ b, sameSiteTwoSplitMass q b = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sameSiteTwoSplitMass_formula]
  norm_num
  ring

theorem sameSiteTwoSplitMass_nonneg {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (b : Bool × Bool) :
    0 ≤ sameSiteTwoSplitMass q b := by
  rw [sameSiteTwoSplitMass_formula]
  split_ifs <;> linarith [hq.1, hq.2]

abbrev SplitCategories := ((Finset.univ : Finset (Fin 3)).powerset : Type)

def splitCategory (b : Bool × Bool) : SplitCategories :=
  ⟨match b with
    | (true, true) => {0}
    | (true, false) => {1}
    | (false, true) => {2}
    | (false, false) => ∅,
    Finset.mem_powerset.mpr (Finset.subset_univ _)⟩


theorem sameSiteTwoSplitMass_categories (q : ℝ) (S : SplitCategories) :
    finitePushMass (sameSiteTwoSplitMass q) splitCategory S =
      categoricalSubsetMass Finset.univ (fun _ : Fin 3 => q / 4) S.val := by
  simp [finitePushMass, sameSiteTwoSplitMass_formula, splitCategory,
    categoricalSubsetMass, Fintype.sum_prod_type, Fin.sum_univ_succ, Subtype.ext_iff, eq_comm]
  ring_nf

theorem threeCategoryBernoulli_factor (q : ℝ) (S : SplitCategories) :
    bernoulliSubsetMass Finset.univ (fun _ : Fin 3 => q) S.val =
      bernoulliBitMass q (decide ((0 : Fin 3) ∈ S.val)) *
      bernoulliBitMass q (decide ((1 : Fin 3) ∈ S.val)) *
      bernoulliBitMass q (decide ((2 : Fin 3) ∈ S.val)) := by
  have h := bernoulliSubsetMass_eq_product (Finset.univ : Finset (Fin 3)) (fun _ => q) S
  change (∏ i : (Finset.univ : Finset (Fin 3)),
    bernoulliBitMass q (decide (i.val ∈ S.val))) = _ at h
  rw [show (∏ i : (Finset.univ : Finset (Fin 3)),
      bernoulliBitMass q (decide (i.val ∈ S.val))) =
        ∏ i : Fin 3, bernoulliBitMass q (decide (i ∈ S.val)) from
          Finset.prod_coe_sort (Finset.univ : Finset (Fin 3))
            (fun i => bernoulliBitMass q (decide (i ∈ S.val))), Fin.prod_univ_three] at h
  exact h.symm


theorem independentCategoryProductMass_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (y : ι → SplitCategories) :
    bernoulliProductMass Finset.univ (fun i (_ : Fin 3) => q i) y =
      finiteProductMass (fun i => bernoulliBitMass (q i)) (fun i => decide ((0 : Fin 3) ∈ (y i).val)) *
      finiteProductMass (fun i => bernoulliBitMass (q i)) (fun i => decide ((1 : Fin 3) ∈ (y i).val)) *
      finiteProductMass (fun i => bernoulliBitMass (q i)) (fun i => decide ((2 : Fin 3) ∈ (y i).val)) := by
  unfold bernoulliProductMass finiteProductMass
  simp_rw [threeCategoryBernoulli_factor]
  simp only [Finset.prod_mul_distrib]

noncomputable def sameSiteTwoSplitProductMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Bool × Bool) : ℝ :=
  finiteProductMass (fun i => sameSiteTwoSplitMass (q i)) x

theorem sameSiteTwoSplitProductMass_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) : ∑ x, sameSiteTwoSplitProductMass q x = 1 :=
  finiteProductMass_sum _ (fun i => sameSiteTwoSplitMass_sum (q i))

theorem sameSiteTwoSplitProductMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (x : ι → Bool × Bool) :
    0 ≤ sameSiteTwoSplitProductMass q x :=
  finiteProductMass_nonneg _ (fun i b => sameSiteTwoSplitMass_nonneg (hq i) b) x

theorem sameSiteTwoSplitProduct_categories {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (F : (ι → SplitCategories) → ℂ) :
    (∑ x, (sameSiteTwoSplitProductMass q x : ℂ) * F (fun i => splitCategory (x i))) =
      ∑ y, (categoricalProductMass Finset.univ (fun i (_ : Fin 3) => q i / 4) y : ℂ) * F y := by
  have h := finiteProductMass_pushforward_test (fun i => sameSiteTwoSplitMass (q i))
    (fun _ => splitCategory) F
  unfold finiteProductMass at h
  simp_rw [sameSiteTwoSplitMass_categories] at h
  exact h.symm

theorem sameSiteTwoSplitProduct_test_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (F : (ι → SplitCategories) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ y, ‖F y‖ ≤ L) :
    ‖(∑ x, (sameSiteTwoSplitProductMass q x : ℂ) * F (fun i => splitCategory (x i))) -
      (∑ y, (bernoulliProductMass Finset.univ (fun i (_ : Fin 3) => q i / 4) y : ℂ) * F y)‖ ≤
      (9 / 8 : ℝ) * L * ∑ i, (q i) ^ 2 := by
  rw [sameSiteTwoSplitProduct_categories]
  have hq' (i : ι) (j : Fin 3) (_hj : j ∈ (Finset.univ : Finset (Fin 3))) :
      0 ≤ q i / 4 ∧ q i / 4 ≤ 1 := by
    constructor <;> linarith [(hq i).1, (hq i).2]
  have hs (i : ι) : (∑ _j ∈ (Finset.univ : Finset (Fin 3)), q i / 4) ≤ 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith [(hq i).2]
  have h := categoricalProduct_test_bound Finset.univ (fun i (_ : Fin 3) => q i / 4)
    hq' hs F hL hF
  have he (i : ι) : (∑ _j ∈ (Finset.univ : Finset (Fin 3)), q i / 4) ^ 2 =
      (9 / 16 : ℝ) * (q i) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  simp_rw [he] at h
  rw [← Finset.mul_sum] at h
  convert h using 1
  ring

theorem sameSiteTwoSplitPrime_test_bound (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (F : (Q → SplitCategories) → ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hF : ∀ y, ‖F y‖ ≤ L) :
    ‖(∑ x, (sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x : ℂ) *
        F (fun p => splitCategory (x p))) -
      (∑ y, (bernoulliProductMass Finset.univ
        (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y : ℂ) * F y)‖ ≤
      (9 / 8 : ℝ) * L * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  have hq (p : Q) : 0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 := by
    have hp := hQ p.val p.property
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  have h := sameSiteTwoSplitProduct_test_bound (fun p : Q => 1 / (p.val : ℝ)) hq F hL hF
  have hs : (∑ p : Q, (1 / (p.val : ℝ)) ^ 2) = ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
    simp only [div_pow, one_pow]
    exact Finset.sum_coe_sort Q (fun p => 1 / (p : ℝ) ^ 2)
  rw [hs] at h
  simpa only [div_div, mul_comm _ (4 : ℝ)] using h

noncomputable def categoryPrimeProduct (Q : Finset ℕ) (k : Fin 3)
    (y : Q → SplitCategories) : ℕ :=
  ∏ p, if k ∈ (y p).val then p.val else 1


noncomputable def independentSplitProducts (Q : Finset ℕ) (y : Q → SplitCategories) : ℕ × ℕ :=
  (categoryPrimeProduct Q 0 y * categoryPrimeProduct Q 1 y,
    categoryPrimeProduct Q 0 y * categoryPrimeProduct Q 2 y)

noncomputable def actualSplitProducts (Q : Finset ℕ) (x : Q → Bool × Bool) : ℕ × ℕ :=
  (∏ p, if (x p).1 then p.val else 1, ∏ p, if (x p).2 then p.val else 1)

theorem independentSplitProducts_of_actual (Q : Finset ℕ) (x : Q → Bool × Bool) :
    independentSplitProducts Q (fun p => splitCategory (x p)) = actualSplitProducts Q x := by
  apply Prod.ext
  · change (∏ p : Q, if (0 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) *
        (∏ p : Q, if (1 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rcases x p with ⟨a, b⟩
    cases a <;> cases b <;> simp [splitCategory]
  · change (∏ p : Q, if (0 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) *
        (∏ p : Q, if (2 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rcases x p with ⟨a, b⟩
    cases a <;> cases b <;> simp [splitCategory]


theorem twoSplitPrimeProducts_test_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (F : ℕ × ℕ → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ z, ‖F z‖ ≤ L) :
    ‖(∑ x, (sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x : ℂ) *
        F (actualSplitProducts Q x)) -
      (∑ y, (bernoulliProductMass Finset.univ
        (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y : ℂ) *
          F (independentSplitProducts Q y))‖ ≤
      (9 / 8 : ℝ) * L * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  have h := sameSiteTwoSplitPrime_test_bound Q hQ (fun y => F (independentSplitProducts Q y))
    hL (fun y => hF _)
  simpa only [independentSplitProducts_of_actual] using h

open Classical in

theorem twoSplitPrimeProducts_cell_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (A B : Set ℕ) :
    |(∑ x, if (actualSplitProducts Q x).1 ∈ A ∧ (actualSplitProducts Q x).2 ∈ B then
        sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x else 0) -
      (∑ y, if (independentSplitProducts Q y).1 ∈ A ∧ (independentSplitProducts Q y).2 ∈ B then
        bernoulliProductMass Finset.univ
          (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y else 0)| ≤
      (9 / 8 : ℝ) * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  let F : ℕ × ℕ → ℂ := fun z => if z.1 ∈ A ∧ z.2 ∈ B then 1 else 0
  have hF (z : ℕ × ℕ) : ‖F z‖ ≤ (1 : ℝ) := by
    dsimp [F]
    split_ifs <;> norm_num
  have h := twoSplitPrimeProducts_test_bound Q hQ F (by norm_num : (0 : ℝ) ≤ 1) hF
  simp only [F, mul_ite, mul_one, mul_zero] at h
  have hc (P : Prop) [Decidable P] (a : ℝ) :
      (if P then (a : ℂ) else 0) = ((if P then a else 0 : ℝ) : ℂ) := by
    split_ifs <;> rfl
  simp_rw [hc] at h
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [mul_one] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueFourierParseval.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped ComplexConjugate

theorem stdAddChar_conj {q : ℕ} [NeZero q] (r : ZMod q) :
    conj (ZMod.stdAddChar r) = ZMod.stdAddChar (-r) := by
  rw [← Complex.inv_eq_conj (norm_stdAddChar r),AddChar.map_neg_eq_inv]

theorem unitResidue_fourier_pair {q : ℕ} [NeZero q]
    (r s : (ZMod q)ˣ) (v w : ℂ) :
    (∑ h : ZMod q, (ZMod.stdAddChar (h*(r : ZMod q))*v)*
      conj (ZMod.stdAddChar (h*(s : ZMod q))*w)) =
      if r = s then (q : ℂ)*v*conj w else 0 := by
  have he (h : ZMod q) : (ZMod.stdAddChar (h*(r : ZMod q))*v)*
      conj (ZMod.stdAddChar (h*(s : ZMod q))*w) =
      (v*conj w)*ZMod.stdAddChar (h*((r : ZMod q)-(s : ZMod q))) := by
    rw [map_mul (starRingEnd ℂ),stdAddChar_conj,mul_sub,AddChar.map_sub_eq_div,AddChar.map_neg_eq_inv]
    ring
  simp_rw [he]
  rw [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  have hz : (r : ZMod q)-(s : ZMod q) = 0 ↔ r = s := by
    rw [sub_eq_zero]
    exact Units.val_injective.eq_iff
  simp only [hz,ZMod.card]
  by_cases hrs : r = s
  · simp [hrs]
    ring
  · simp [hrs]

noncomputable def unitResidueFourier {q : ℕ} [NeZero q]
    (v : (ZMod q)ˣ → ℂ) (h : ZMod q) : ℂ :=
  ∑ r : (ZMod q)ˣ, ZMod.stdAddChar (h*(r : ZMod q))*v r

theorem unitResidue_fourier_parseval {q : ℕ} [NeZero q]
    (v : (ZMod q)ˣ → ℂ) :
    (∑ h : ZMod q, ‖unitResidueFourier v h‖^2) =
      (q : ℝ)*∑ r : (ZMod q)ˣ, ‖v r‖^2 := by
  have he : (∑ h : ZMod q, unitResidueFourier v h*conj (unitResidueFourier v h)) =
      ∑ r : (ZMod q)ˣ, ∑ s : (ZMod q)ˣ, ∑ h : ZMod q,
        (ZMod.stdAddChar (h*(r : ZMod q))*v r)*conj (ZMod.stdAddChar (h*(s : ZMod q))*v s) := by
    simp only [unitResidueFourier,map_sum,mul_sum,sum_mul]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_comm]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  simp_rw [← Complex.mul_conj']
  rw [he]
  simp_rw [unitResidue_fourier_pair]
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  rw [sum_eq_single r]
  · simp [mul_assoc]
  · intro s _ hsr
    simp [Ne.symm hsr]
  · simp

theorem normalizedUnitResidue_fourier_parseval {q : ℕ} [NeZero q]
    (v : (ZMod q)ˣ → ℂ) :
    (∑ h : ZMod q, ‖unitResidueFourier v h/(q.totient : ℂ)‖^2) =
      ((q : ℝ)/(q.totient : ℝ))*((1/(q.totient : ℝ))*∑ r : (ZMod q)ˣ, ‖v r‖^2) := by
  simp only [norm_div,Complex.norm_natCast,div_pow,← sum_div,unitResidue_fourier_parseval]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FiniteHistogramFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset


theorem finite_histogram_fourier_bound {ι : Type*} [DecidableEq ι]
    {q : ℕ} [NeZero q] (J : Finset ι) {δ M : ℝ}
    (_hδ : 0 ≤ δ) (_hM : 0 ≤ M) (U : ι → (ZMod q)ˣ → ℝ)
    (v : (ZMod q)ˣ → ℂ)
    (hv : ∀ r, ‖v r‖ ≤ δ*M*(∑ i ∈ J, U i r)) :
    (∑ h : ZMod q, ‖unitResidueFourier v h/(q.totient : ℂ)‖^2) ≤
      ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*δ)*M^2*
        (∑ i ∈ J, ∑ r : (ZMod q)ˣ, (δ/(q.totient : ℝ))*U i r^2) := by
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hper (r : (ZMod q)ˣ) : ‖v r‖^2 ≤
      δ^2*M^2*(J.card : ℝ)*(∑ i ∈ J, U i r^2) := by
    have hupper : 0 ≤ δ*M*(∑ i ∈ J, U i r) := (norm_nonneg _).trans (hv r)
    have hsq := (sq_le_sq₀ (norm_nonneg _) hupper).mpr (hv r)
    have hc : (∑ i ∈ J, U i r)^2 ≤ (J.card : ℝ)*(∑ i ∈ J, U i r^2) := by
      simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun i => U i r)
    calc
      ‖v r‖^2 ≤ (δ*M)^2*(∑ i ∈ J, U i r)^2 := by simpa only [mul_pow] using hsq
      _ ≤ (δ*M)^2*((J.card : ℝ)*(∑ i ∈ J, U i r^2)) :=
        mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = _ := by ring
  rw [normalizedUnitResidue_fourier_parseval]
  calc
    _ ≤ ((q : ℝ)/(q.totient : ℝ))*((1/(q.totient : ℝ))*
        ∑ r : (ZMod q)ˣ, δ^2*M^2*(J.card : ℝ)*(∑ i ∈ J, U i r^2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_le_sum (fun r _ => hper r)) (by positivity))
        (by positivity)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro r _
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FiniteKernelOrthogonality.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem integral_additive_triple (a b c j : ℕ) (u v w : ℂ) :
    (∫ θ in (0 : ℝ)..1,
      (u*additivePhase ((a : ℝ)*θ)) * (v*additivePhase ((b : ℝ)*(-θ))) *
        (w*additivePhase ((c : ℝ)*(-(j : ℝ)*θ)))) =
      if a = b+j*c then u*v*w else 0 := by
  have he : (fun θ : ℝ =>
      (u*additivePhase ((a : ℝ)*θ)) * (v*additivePhase ((b : ℝ)*(-θ))) *
        (w*additivePhase ((c : ℝ)*(-(j : ℝ)*θ)))) =
      (fun θ : ℝ => (u*v*w)*additivePhase (((a : ℤ)-b-(j : ℤ)*c : ℤ)*θ)) := by
    funext θ
    have hp : additivePhase (((a : ℤ)-b-(j : ℤ)*c : ℤ)*θ) =
        additivePhase ((a : ℝ)*θ)*additivePhase ((b : ℝ)*(-θ))*
          additivePhase ((c : ℝ)*(-(j : ℝ)*θ)) := by
      rw [← additivePhase_add,← additivePhase_add]
      congr 1
      push_cast
      ring
    rw [hp]
    ring
  rw [he,intervalIntegral.integral_const_mul,integral_additivePhase_int]
  have hz : (a : ℤ)-b-(j : ℤ)*c = 0 ↔ a = b+j*c := by
    rw [← Int.natCast_mul]
    omega
  by_cases h : a = b+j*c
  · simp [h]
  · simp [h,mt hz.mp h]

theorem finiteKernel_orthogonality (A B C : Finset ℕ) (u v w : ℕ → ℂ) (j : ℕ) :
    (∫ θ in (0 : ℝ)..1,
      finiteAdditiveSum A u θ * finiteAdditiveSum B v (-θ) *
        finiteAdditiveSum C w (-(j : ℝ)*θ)) =
      ∑ c ∈ C, ∑ b ∈ B, ∑ a ∈ A, if a = b+j*c then u a*v b*w c else 0 := by
  have hc (a b c : ℕ) : Continuous (fun θ : ℝ =>
      (u a*additivePhase ((a : ℝ)*θ))*(v b*additivePhase ((b : ℝ)*(-θ)))*
        (w c*additivePhase ((c : ℝ)*(-(j : ℝ)*θ)))) := by
    apply Continuous.mul
    · apply Continuous.mul
      · exact continuous_const.mul (continuous_additivePhase.comp (continuous_const.mul continuous_id))
      · exact continuous_const.mul (continuous_additivePhase.comp (continuous_const.mul continuous_neg))
    · exact continuous_const.mul (continuous_additivePhase.comp
        (continuous_const.mul (continuous_const.mul continuous_id)))
  simp only [finiteAdditiveSum,mul_sum,sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro c _
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro b _
      rw [intervalIntegral.integral_finsetSum]
      · apply sum_congr rfl
        intro a _
        exact integral_additive_triple a b c j (u a) (v b) (w c)
      · intro a _
        exact (hc a b c).intervalIntegrable 0 1
    · intro b _
      apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro a _
      exact hc a b c
  · intro c _
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro b _
    apply continuous_finsetSum
    intro a _
    exact hc a b c

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CompactTensorApproximation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open scoped Topology

noncomputable def supportPolynomialMap (K : Set (Fin 4 → ℝ)) :
    MvPolynomial (Fin 4) ℝ →ₐ[ℝ] C(K,ℝ) :=
  MvPolynomial.aeval (fun i => ⟨fun x => (x : Fin 4 → ℝ) i,
    (continuous_apply i).comp continuous_subtype_val⟩)

theorem supportPolynomialMap_apply (K : Set (Fin 4 → ℝ))
    (P : MvPolynomial (Fin 4) ℝ) (x : K) :
    supportPolynomialMap K P x = MvPolynomial.eval (x : Fin 4 → ℝ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [supportPolynomialMap]
  | add p q hp hq => simp [map_add,hp,hq]
  | mul_X p i hp =>
    have hp' := hp
    unfold supportPolynomialMap at hp'
    simp [supportPolynomialMap,map_mul,hp']

theorem supportPolynomialMap_separates (K : Set (Fin 4 → ℝ)) :
    (supportPolynomialMap K).range.SeparatesPoints := by
  intro x y hxy
  have hne : (x : Fin 4 → ℝ) ≠ (y : Fin 4 → ℝ) := fun he => hxy (Subtype.ext he)
  have hex : ∃ i : Fin 4, (x : Fin 4 → ℝ) i ≠ (y : Fin 4 → ℝ) i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := hex
  refine ⟨fun x => supportPolynomialMap K (MvPolynomial.X i) x,
    ⟨supportPolynomialMap K (MvPolynomial.X i),
      (supportPolynomialMap K).mem_range_self (MvPolynomial.X i),rfl⟩,?_⟩
  simpa only [supportPolynomialMap_apply,MvPolynomial.eval_X] using hi


theorem compact_support_polynomial_approximation (K : Set (Fin 4 → ℝ))
    (hK : IsCompact K) (f : C(K,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 4) ℝ, ∀ x : K,
      |MvPolynomial.eval (x : Fin 4 → ℝ) P-f x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (supportPolynomialMap K).range (supportPolynomialMap_separates K) f f.continuous ε hε
  obtain ⟨P,hP⟩ := g.property
  refine ⟨P,?_⟩
  intro x
  have hh := hg x
  rw [← hP] at hh
  change ‖supportPolynomialMap K P x-f x‖ < ε at hh
  simpa only [supportPolynomialMap_apply,Real.norm_eq_abs] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/TensorCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped SchwartzMap

noncomputable def tensorBoxBump : ContDiffBump (9/4 : ℝ) where
  rIn := 7/4
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem tensorBoxBump_one {x : ℝ} (hx : x ∈ Set.Icc (1/2) 4) : tensorBoxBump x = 1 := by
  apply tensorBoxBump.one_of_mem_closedBall
  change dist x (9/4 : ℝ) ≤ (7/4 : ℝ)
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem tensorBoxBump_zero {x : ℝ} (hx : x ≤ 1/4 ∨ 17/4 < x) : tensorBoxBump x = 0 := by
  apply tensorBoxBump.zero_of_le_dist
  change (2 : ℝ) ≤ dist x (9/4 : ℝ)
  rw [Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

noncomputable def tensorPowerFactor (n : ℕ) : 𝓢(ℝ,ℝ) :=
  (tensorBoxBump.hasCompactSupport.mul_left (f := fun x : ℝ => x^n)).toSchwartzMap
    ((contDiff_id.pow n).mul tensorBoxBump.contDiff)

theorem tensorPowerFactor_apply (n : ℕ) (x : ℝ) :
    tensorPowerFactor n x = x^n*tensorBoxBump x := rfl

theorem tensorPowerFactor_support (n : ℕ) (x : ℝ) (hx : x ≤ 1/4 ∨ 17/4 < x) :
    tensorPowerFactor n x = 0 := by rw [tensorPowerFactor_apply,tensorBoxBump_zero hx,mul_zero]

theorem schwartz_value_derivative_bounds (w : 𝓢(ℝ,ℝ)) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ (∀ x, |w x| ≤ M) ∧
      (∀ x, |deriv w x| ≤ D) ∧ Continuous (deriv w) := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 w,
    SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ w),
    apply_nonneg _ _,apply_nonneg _ _,?_,?_,?_⟩
  · intro x
    simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ w x
  · intro x
    simpa only [Real.norm_eq_abs,SchwartzMap.derivCLM_apply] using
      SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ w) x
  · exact (SchwartzMap.derivCLM ℝ ℝ w).continuous

theorem tensor_polynomial_expansion (P : MvPolynomial (Fin 4) ℝ) (x y z s : ℝ) :
    MvPolynomial.eval ![x,y,z,s] P*tensorBoxBump x*tensorBoxBump y*tensorBoxBump z =
      ∑ d ∈ P.support, (P.coeff d*s^(d 3))*
        tensorPowerFactor (d 0) x*tensorPowerFactor (d 1) y*tensorPowerFactor (d 2) z := by
  rw [MvPolynomial.eval_eq']
  simp only [sum_mul]
  apply sum_congr rfl
  intro d _
  simp only [tensorPowerFactor_apply]
  simp [Fin.prod_univ_succ]
  ring

end JointDickman

end OAI

end
