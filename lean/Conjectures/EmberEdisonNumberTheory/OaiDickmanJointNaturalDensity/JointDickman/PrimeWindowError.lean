import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticFirstMoment
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TotientProductTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseChannel
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimePairCorrelations
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeDivisorReciprocals
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LowAdditionGeometry
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogErrorAllCutoffs
import Mathlib.Analysis.SpecificLimits.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SmoothAmplificationMoments.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem smooth_arithmetic_first_lower
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T : ℕ), C₀ ≤ C →
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
        d ≤ arithmeticAmplificationMoment B L τ C (amplificationSmoothWeight B T) 1 := by
  obtain ⟨d,hd,hl⟩ := arithmeticWeighted_first_lower hFord hSD hM hMP
  refine ⟨d,hd,?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hb⟩ := hl L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with B hB hB0
  intro C T hC hT hTsize
  exact hB C T (amplificationSmoothWeight B T) hC hT hTsize
    (amplificationSmoothWeight_bounds B T)
    (fun a c hac => (amplificationSmoothWeight_one_on_interior hB0 hT hac).ge)

theorem smooth_arithmetic_second_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∀ (L : ℕ) (τ C : ℝ), ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T : ℕ, 0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
        arithmeticAmplificationMoment B L τ C (amplificationSmoothWeight B T) 2 ≤ K := by
  intro L τ C
  obtain ⟨K,hK,hb⟩ := arithmeticAmplification_second_bound hFord hM L τ C
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with B hB hB0
  intro T hT hTsize
  exact hB T (amplificationSmoothWeight B T) hT hTsize
    (amplificationSmoothWeight_bounds B T)
    (amplificationSmoothWeight_support hB0 hT)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/MovingPrimeIndependence.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem auxiliarySquarePeriod_eventually_coprime (q : ℕ) (hq : 0 < q) :
    ∀ᶠ B : ℕ in atTop, (auxiliarySquarePeriod B).Coprime q := by
  filter_upwards [auxiliaryCutoff_tendsto.eventually_ge_atTop q] with B hB
  unfold auxiliarySquarePeriod
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_left
  intro p hp
  apply (auxiliaryPrimes_prime B p hp).coprime_iff_not_dvd.mpr
  intro hd
  have hpq := Nat.le_of_dvd hq hd
  have hcut : auxiliaryCutoff B < p := by exact_mod_cast (mem_filter.mp hp).2
  omega

theorem residueAmplification_mean (B L : ℕ) (τ C : ℝ) (w : ℕ → ℕ → ℝ) :
    residueMean (fun a => (residueAmplification B L τ C w a : ℂ)) =
      (arithmeticAmplificationMoment B L τ C w 1 : ℂ) := by
  unfold residueMean arithmeticAmplificationMoment residueAmplification
  simp only [pow_one, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

theorem fixed_residue_amplification_average {q B L : ℕ} [NeZero q] (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (f : ZMod q → ℂ) (hcop : (auxiliarySquarePeriod B).Coprime q) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      f (n : ZMod q) * (arithmeticSubsetAmplification B L τ C w n : ℂ)) / (N : ℂ))
      atTop (nhds (residueMean f * (arithmeticAmplificationMoment B L τ C w 1 : ℂ))) := by
  have h := coprime_residue_average_tendsto (m := q) (q := auxiliarySquarePeriod B) hcop.symm f
    (fun a => (residueAmplification B L τ C w a : ℂ))
  rw [residueAmplification_mean B L τ C w] at h
  have he : (fun N : ℕ => (∑ n ∈ range N, f (n : ZMod q) *
      (residueAmplification B L τ C w (n : ZMod (auxiliarySquarePeriod B)) : ℂ)) / (N : ℂ)) =
      (fun N : ℕ => (∑ n ∈ range N, f (n : ZMod q) *
        (arithmeticSubsetAmplification B L τ C w n : ℂ)) / (N : ℂ)) := by
    funext N
    exact congrArg (fun z : ℂ => z / (N : ℂ)) (sum_congr rfl (fun n _ =>
      congrArg (fun x : ℝ => f (n : ZMod q) * (x : ℂ))
        (residueAmplification_natCast B L n τ C w)))
  rw [he] at h
  exact h

theorem eventually_fixed_residue_amplification_average (q : ℕ) [NeZero q] :
    ∀ᶠ B : ℕ in atTop, ∀ (L : ℕ) (τ C : ℝ) (w : ℕ → ℕ → ℝ) (f : ZMod q → ℂ),
      Tendsto (fun N : ℕ => (∑ n ∈ range N,
        f (n : ZMod q) * (arithmeticSubsetAmplification B L τ C w n : ℂ)) / (N : ℂ))
        atTop (nhds (residueMean f * (arithmeticAmplificationMoment B L τ C w 1 : ℂ))) := by
  filter_upwards [auxiliarySquarePeriod_eventually_coprime q (NeZero.pos q)] with B hB
  intro L τ C w f
  exact fixed_residue_amplification_average τ C w f hB

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeResidueChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

noncomputable def fullPrimeMass (Q : Finset ℕ) : (Q → Bool) → ℝ :=
  bernoulliSiteMass (fun p : Q => 1 / (p.val : ℝ))

noncomputable def quarterPrimeMass (Q : Finset ℕ) : (Q → Bool) → ℝ :=
  bernoulliSiteMass (fun p : Q => 1 / (4 * (p.val : ℝ)))

noncomputable def fairPrimeTransition {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (cell : ℕ → A) : (Q → Bool) → A → ℝ :=
  fairSplitTransition (fun x => cell (retainedPrimeProduct Q x))

noncomputable def primeOutputCell {A : Type*} (Q : Finset ℕ) (cell : ℕ → A) :
    (Q → Bool) → (Q → Bool) → Option A :=
  primeProductCell Q (fun n => some (cell n))

theorem fullPrimeMass_nonneg (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (x : Q → Bool) :
    0 ≤ fullPrimeMass Q x := by
  apply bernoulliSiteMass_nonneg
  intro p
  have hp := hQ p.val p.property
  have hp₀ : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
  have hp₁ : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
  exact ⟨by positivity, (div_le_one hp₀).mpr hp₁⟩

theorem quarterPrimeMass_nonneg (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (x : Q → Bool) :
    0 ≤ quarterPrimeMass Q x := by
  apply bernoulliSiteMass_nonneg
  intro p
  have hp := hQ p.val p.property
  have hp₀ : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
  have hp₁ : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
  refine ⟨by positivity, (div_le_one (mul_pos (by norm_num) hp₀)).mpr ?_⟩
  linarith

theorem quarterPrimeMass_sum (Q : Finset ℕ) : ∑ x, quarterPrimeMass Q x = 1 :=
  bernoulliSiteMass_sum _


theorem fairPrimeKernel_independent_error {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → A) {m : ℝ} (hm : 0 < m) (a b : A) :
    |finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell) a b -
      independentPairMass (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeOutputCell Q cell) a b / (m * m)| ≤ (9 / (8 * N : ℝ)) / (m * m) := by
  classical
  have hprob := twoSplitPrimeProducts_cell_tail_bound Q hQ hN hcut
    {n | cell n = a} {n | cell n = b}
  simp only [Set.mem_ofPred_eq] at hprob
  have hi : (∑ y, if cell (independentSplitProducts Q y).1 = a ∧
        cell (independentSplitProducts Q y).2 = b then
      bernoulliProductMass Finset.univ
        (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y else 0) =
      independentPairMass (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeOutputCell Q cell) a b := by
    simpa only [Option.some.injEq, quarterPrimeMass, primeOutputCell] using independentPrimeCellMass_eq_pair Q
      (fun p : Q => 1 / (4 * (p.val : ℝ))) (fun n => some (cell n)) a b
  change |finiteTwoSplitKernel
      (bernoulliSiteMass (fun p : Q => 1 / (p.val : ℝ))) (fun _ => m)
      (fairSplitTransition (fun x => cell (retainedPrimeProduct Q x))) a b - _| ≤ _
  rw [fairPrimeTransition_twoSplitKernel, ← hi, ← sub_div, abs_div,
    abs_of_pos (mul_pos hm hm)]
  apply div_le_div_of_nonneg_right _ (mul_pos hm hm).le
  convert hprob using 1
  apply congrArg abs
  apply congrArg₂ (fun x y : ℝ => x - y)
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp_all
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp_all

noncomputable def primeLowUnionKernel {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (cell : ℕ → A) (low : (Q → Bool) → Prop) [DecidablePred low]
    (m : ℝ) : A → A → ℝ :=
  lowUnionExclusiveKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
    (primeOutputCell Q cell) low (fun _ => m)

noncomputable def primeHighExclusiveCell {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (cell : ℕ → A) (low : (Q → Bool) → Prop) [DecidablePred low] :
    (Q → Bool) → A → ℝ :=
  highExclusiveCell (quarterPrimeMass Q) (primeOutputCell Q cell) low


theorem fairPrimeKernel_discarded_flat_error {D R : Type*}
    [DecidableEq D] [DecidableEq R]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → D × R)
    (low : (Q → Bool) → Prop) [DecidablePred low] (profile : (Q → Bool) → D → ℝ)
    {m η : ℝ} (hm : 0 < m) (hη : 0 ≤ η)
    (hlocal : ∀ c d r, |primeHighExclusiveCell Q cell low c (d, r) - profile c d| ≤ η)
    (d e : D) (r s : R) :
    |(finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell)
          (d, r) (e, s) - primeLowUnionKernel Q cell low m (d, r) (e, s)) -
        flatExclusiveKernel (quarterPrimeMass Q) (fun _ => m) profile d e| ≤
      (2 * η + η ^ 2) / (m * m) + (9 / (8 * N : ℝ)) / (m * m) := by
  have hquarter := quarterPrimeMass_nonneg Q hQ
  have hind := independentPairKernel_cutoff (quarterPrimeMass Q) (quarterPrimeMass Q)
    (primeOutputCell Q cell) low (fun _ : D => m) (d, r) (e, s)
  have herr := fairPrimeKernel_independent_error Q hQ hN hcut cell hm (d, r) (e, s)
  have hhigh := exclusiveProductKernel_flat_error (quarterPrimeMass Q) (fun _ : D => m)
    (primeHighExclusiveCell Q cell low) profile hquarter (quarterPrimeMass_sum Q) (fun _ => hm)
    (fun c a => highExclusiveCell_nonneg _ _ _ hquarter c a)
    (fun c a => highExclusiveCell_le_one _ _ _ hquarter (quarterPrimeMass_sum Q) c a)
    hη hlocal d e r s
  change independentPairMass _ _ _ _ _ / (m * m) =
    primeLowUnionKernel Q cell low m (d, r) (e, s) +
      exclusiveProductKernel (quarterPrimeMass Q) (fun _ : D => m)
        (primeHighExclusiveCell Q cell low) (d, r) (e, s) at hind
  rw [hind] at herr
  have heq : (finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m)
      (fairPrimeTransition Q cell) (d, r) (e, s) - primeLowUnionKernel Q cell low m (d, r) (e, s)) -
      flatExclusiveKernel (quarterPrimeMass Q) (fun _ => m) profile d e =
    (finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m)
      (fairPrimeTransition Q cell) (d, r) (e, s) -
        (primeLowUnionKernel Q cell low m (d, r) (e, s) +
          exclusiveProductKernel (quarterPrimeMass Q) (fun _ : D => m)
            (primeHighExclusiveCell Q cell low) (d, r) (e, s))) +
    (exclusiveProductKernel (quarterPrimeMass Q) (fun _ : D => m)
      (primeHighExclusiveCell Q cell low) (d, r) (e, s) -
        flatExclusiveKernel (quarterPrimeMass Q) (fun _ => m) profile d e) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add herr hhigh).trans_eq (add_comm _ _))


theorem fairPrimeResidueChannel_square_bound {D R : Type*}
    [Fintype D] [Fintype R] [Nonempty R] [DecidableEq D] [DecidableEq R]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → D × R)
    (low : (Q → Bool) → Prop) [DecidablePred low] (profile : (Q → Bool) → D → ℝ)
    {m H η : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hmarginal : ∀ a, independentCellMarginal (quarterPrimeMass Q) (quarterPrimeMass Q)
      (primeOutputCell Q cell) a ≤ H * m)
    (hcommon : ∀ e, low e → ∀ a,
      optionCellMass (quarterPrimeMass Q) (fun c => primeOutputCell Q cell c e) a ≤ H * m)
    (hlocal : ∀ c d r, |primeHighExclusiveCell Q cell low c (d, r) - profile c d| ≤ η)
    (f : (Q → Bool) → ℝ) :
    (∑ a : D × R, m *
      (finiteChannel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell) f a -
        finiteResidueAverage (fun r =>
          finiteChannel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell) f (a.1, r))) ^ 2) ≤
      (8 * lowExclusiveProbability (quarterPrimeMass Q) low * H +
        4 * ((2 * η + η ^ 2 + 9 / (8 * N : ℝ)) / (m * m)) * ∑ _a : D × R, m) *
          ∑ x, fullPrimeMass Q x * f x ^ 2 := by
  have hquarter := quarterPrimeMass_nonneg Q hQ
  have hσ := lowExclusiveProbability_nonneg (quarterPrimeMass Q) low hquarter
  let K := finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell)
  let L := primeLowUnionKernel Q cell low m
  have hL (a b : D × R) : 0 ≤ L a b :=
    lowUnionExclusiveKernel_nonneg _ _ _ _ _ hquarter hquarter (fun _ => hm.le) a b
  have hrows (a : D × R) : (∑ b : D × R, m * L a b) ≤
      2 * lowExclusiveProbability (quarterPrimeMass Q) low * H :=
    lowUnionExclusiveKernel_weighted_rows _ _ _ _ hquarter hquarter
      (quarterPrimeMass_sum Q) hm hmarginal hcommon a
  have hflat := fairPrimeKernel_discarded_flat_error Q hQ hN hcut cell low profile hm hη hlocal
  have hε : 0 ≤ (2 * η + η ^ 2) / (m * m) + (9 / (8 * N : ℝ)) / (m * m) := by positivity
  have hbound := residueChannel_square_of_discarded (fullPrimeMass Q) (fun _ : D => m)
    (fairPrimeTransition Q cell) L (fun a b => K a b - L a b)
    (flatExclusiveKernel (quarterPrimeMass Q) (fun _ => m) profile)
    (fullPrimeMass_nonneg Q hQ) (fun _ => hm) hL
    (fun a b => by dsimp [K]; ring)
    (mul_nonneg (mul_nonneg (by norm_num) hσ) hH) hε hrows hflat f
  convert hbound using 1
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeSiteBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def selectedPrimeSubset (Q : Finset ℕ) (x : Q → Bool) : Finset ℕ :=
  Q.filter (fun p => if hp : p ∈ Q then x ⟨p, hp⟩ = true else False)

@[simp] theorem selectedPrimeSubset_mem (Q : Finset ℕ) (x : Q → Bool) (p : Q) :
    p.val ∈ selectedPrimeSubset Q x ↔ x p = true := by
  simp [selectedPrimeSubset, p.property]

theorem selectedPrimeSubset_subset (Q : Finset ℕ) (x : Q → Bool) :
    selectedPrimeSubset Q x ⊆ Q := filter_subset _ _

theorem selectedPrimeSubset_injective (Q : Finset ℕ) : Function.Injective (selectedPrimeSubset Q) := by
  intro x y hxy
  funext p
  have h : x p = true ↔ y p = true := by
    rw [← selectedPrimeSubset_mem Q x p, ← selectedPrimeSubset_mem Q y p, hxy]
  cases hx : x p <;> cases hy : y p <;> simp_all

open Classical in
theorem selectedPrimeSubset_surjective (Q S : Finset ℕ) (hS : S ⊆ Q) :
    ∃ x : Q → Bool, selectedPrimeSubset Q x = S := by
  refine ⟨fun p => decide (p.val ∈ S), ?_⟩
  ext p
  by_cases hp : p ∈ Q
  · simp [selectedPrimeSubset, hp]
  · have hpS : p ∉ S := fun h => hp (hS h)
    simp [selectedPrimeSubset, hp, hpS]

theorem retainedPrimeProduct_selected (Q : Finset ℕ) (x : Q → Bool) :
    retainedPrimeProduct Q x = ∏ p ∈ selectedPrimeSubset Q x, p := by
  have hfilter : Q.filter (fun p => p ∈ selectedPrimeSubset Q x) = selectedPrimeSubset Q x := by
    ext p
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => selectedPrimeSubset_subset Q x h
  calc
    _ = ∏ p : Q, if p.val ∈ selectedPrimeSubset Q x then p.val else 1 := by
      apply prod_congr rfl
      intro p _
      simp only [selectedPrimeSubset_mem]
    _ = ∏ p ∈ Q, if p ∈ selectedPrimeSubset Q x then p else 1 :=
      prod_coe_sort Q (fun p : ℕ => if p ∈ selectedPrimeSubset Q x then p else 1)
    _ = _ := by rw [prod_ite, hfilter]; simp

theorem bernoulliSiteMass_selected (Q : Finset ℕ) (q : ℕ → ℝ) (x : Q → Bool) :
    bernoulliSiteMass (fun p : Q => q p.val) x = bernoulliSubsetMass Q q (selectedPrimeSubset Q x) := by
  have hfilter : Q.filter (fun p => p ∈ selectedPrimeSubset Q x) = selectedPrimeSubset Q x := by
    ext p
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => selectedPrimeSubset_subset Q x h
  have hfilter' : Q.filter (fun p => p ∉ selectedPrimeSubset Q x) = Q \ selectedPrimeSubset Q x := by
    ext p
    simp
  calc
    _ = ∏ p : Q, if p.val ∈ selectedPrimeSubset Q x then q p.val else 1 - q p.val := by
      apply prod_congr rfl
      intro p _
      simp only [selectedPrimeSubset_mem]
      cases x p <;> rfl
    _ = ∏ p ∈ Q, if p ∈ selectedPrimeSubset Q x then q p else 1 - q p :=
      prod_coe_sort Q (fun p : ℕ => if p ∈ selectedPrimeSubset Q x then q p else 1 - q p)
    _ = _ := by rw [prod_ite, hfilter, hfilter']; rfl

open Classical in

theorem bernoulliPrimeSite_event (Q : Finset ℕ) (q : ℕ → ℝ) (A : ℕ → Prop) :
    (∑ x : Q → Bool, if A (retainedPrimeProduct Q x) then
      bernoulliSiteMass (fun p : Q => q p.val) x else 0) =
      ∑ S ∈ Q.powerset, if A (∏ p ∈ S, p) then bernoulliSubsetMass Q q S else 0 := by
  apply sum_bij (fun x _ => selectedPrimeSubset Q x)
  · intro x _
    exact mem_powerset.mpr (selectedPrimeSubset_subset Q x)
  · intro x _ y _ h
    exact selectedPrimeSubset_injective Q h
  · intro S hS
    obtain ⟨x, hx⟩ := selectedPrimeSubset_surjective Q S (mem_powerset.mp hS)
    exact ⟨x, mem_univ _, hx⟩
  · intro x _
    rw [retainedPrimeProduct_selected, bernoulliSiteMass_selected]

open Classical in
theorem quarterPrimeMass_small_log_tail
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in Filter.atTop, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (∑ x : auxiliaryPrimes B → Bool,
        if Real.log (retainedPrimeProduct (auxiliaryPrimes B) x) / B ≤ δ then
          quarterPrimeMass (auxiliaryPrimes B) x else 0) ≤
        C * (δ + 1 / auxiliaryRatio B) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := primeProduct_small_log_tail hM
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with B hB
  intro δ hδ hδ1
  have heq (x : auxiliaryPrimes B → Bool) :
      quarterPrimeMass (auxiliaryPrimes B) x =
        bernoulliSiteMass (fun p : auxiliaryPrimes B => (1 / 4 : ℝ) / p.val) x := by
    unfold quarterPrimeMass
    congr 1
    funext p
    ring
  simp_rw [heq]
  rw [bernoulliPrimeSite_event (auxiliaryPrimes B) (fun p : ℕ => (1 / 4 : ℝ) / p)
    (fun n : ℕ => Real.log n / B ≤ δ)]
  exact hB δ hδ hδ1

open Classical in
theorem primeSiteMass_event (Q : Finset ℕ) (z : ℝ) (K : Finset ℕ) :
    (∑ x : Q → Bool, if retainedPrimeProduct Q x ∈ K then
      bernoulliSiteMass (fun p : Q => z / p.val) x else 0) =
      ∑ n ∈ K, primeProductMass Q z n := by
  rw [primeProductMass_sum_event]
  have h := bernoulliPrimeSite_event Q (fun p : ℕ => z / p) (fun n => n ∈ K)
  convert h using 1 <;> apply sum_congr rfl <;> intro n _ <;> split_ifs <;> rfl

theorem quarterPrimeMass_eq (Q : Finset ℕ) (x : Q → Bool) :
    quarterPrimeMass Q x = bernoulliSiteMass (fun p : Q => (1 / 4 : ℝ) / p.val) x := by
  unfold quarterPrimeMass
  congr 1
  funext p
  ring

theorem retainedPrimeProduct_pos (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (x : Q → Bool) :
    0 < retainedPrimeProduct Q x := by
  rw [retainedPrimeProduct_selected]
  exact prod_pos (fun p hp => (hQ p (selectedPrimeSubset_subset Q x hp)).pos)

theorem retainedPrimeProduct_coprime (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {q : ℕ} (hq : q ≠ 0) (hcut : ∀ p ∈ Q, q < p) (x : Q → Bool) :
    (retainedPrimeProduct Q x).Coprime q := by
  rw [retainedPrimeProduct_selected, Nat.coprime_prod_left_iff]
  intro p hp
  have hpQ := selectedPrimeSubset_subset Q x hp
  apply (hQ p hpQ).coprime_iff_not_dvd.mpr
  intro hdiv
  exact (not_le_of_gt (hcut p hpQ)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hdiv)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeSiteLocalLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in
theorem primeSite_local_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ a b : ℝ,
        (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ a → a ≤ b → b ≤ 16 / 5 →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ r : (ZMod q)ˣ,
        |(∑ x : auxiliaryPrimes B → Bool,
          if Real.log (retainedPrimeProduct (auxiliaryPrimes B) x) / B ∈ Set.Ioc a b ∧
              (retainedPrimeProduct (auxiliaryPrimes B) x : ZMod q) = r then
            bernoulliSiteMass (fun p : auxiliaryPrimes B => z / p.val) x else 0) -
          (∫ s in a..b, scaledRoughDensity c z H B s) / q.totient| ≤
          C * (B : ℝ) ^ (-(80 : ℝ)) := by
  obtain ⟨c, hc, hcpos, H, C, hC, hbound⟩ := primeProduct_residue_local_interval_law hSD hSW hM hz
  refine ⟨c, hc, hcpos, H, C, hC, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop 0] with B hboundB hB
  intro a b ha hab hb q _ hq r
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  let K := (Ioc ⌊Real.exp (B * a)⌋₊ ⌊Real.exp (B * b)⌋₊).filter
    (fun (n : ℕ) => (n : ZMod q) = (r : ZMod q))
  have hevent (x : auxiliaryPrimes B → Bool) :
      (Real.log (retainedPrimeProduct (auxiliaryPrimes B) x) / B ∈ Set.Ioc a b ∧
        (retainedPrimeProduct (auxiliaryPrimes B) x : ZMod q) = r) ↔
      retainedPrimeProduct (auxiliaryPrimes B) x ∈ K := by
    have hnpos : (0 : ℝ) < retainedPrimeProduct (auxiliaryPrimes B) x := by
      exact_mod_cast retainedPrimeProduct_pos (auxiliaryPrimes B) (auxiliaryPrimes_prime B) x
    simp only [K, mem_filter, mem_Ioc, Set.mem_Ioc]
    rw [Nat.floor_lt (by positivity : 0 ≤ Real.exp (B * a)), Nat.le_floor_iff (by positivity : 0 ≤ Real.exp (B * b))]
    rw [lt_div_iff₀ hB0, div_le_iff₀ hB0]
    rw [Real.lt_log_iff_exp_lt hnpos, Real.log_le_iff_le_exp hnpos]
    ring_nf
  have hsum : (∑ x : auxiliaryPrimes B → Bool,
      if Real.log (retainedPrimeProduct (auxiliaryPrimes B) x) / B ∈ Set.Ioc a b ∧
          (retainedPrimeProduct (auxiliaryPrimes B) x : ZMod q) = r then
        bernoulliSiteMass (fun p : auxiliaryPrimes B => z / p.val) x else 0) =
        ∑ n ∈ K, primeProductMass (auxiliaryPrimes B) z n := by
    simp_rw [hevent]
    exact primeSiteMass_event (auxiliaryPrimes B) z K
  rw [hsum]
  exact hboundB a b ha hab hb q hq r

open Classical in
theorem quarterPrimeSite_local_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1 / 4) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ a b : ℝ,
        (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ a → a ≤ b → b ≤ 16 / 5 →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ r : (ZMod q)ˣ,
        |(∑ x : auxiliaryPrimes B → Bool,
          if Real.log (retainedPrimeProduct (auxiliaryPrimes B) x) / B ∈ Set.Ioc a b ∧
              (retainedPrimeProduct (auxiliaryPrimes B) x : ZMod q) = r then
            quarterPrimeMass (auxiliaryPrimes B) x else 0) -
          (∫ s in a..b, scaledRoughDensity c (1 / 4) H B s) / q.totient| ≤
          C * (B : ℝ) ^ (-(80 : ℝ)) := by
  have h := primeSite_local_law hSD hSW hM
    (Or.inl rfl : (1 / 4 : ℝ) = 1 / 4 ∨ (1 / 4 : ℝ) = 1 / 2)
  simpa only [quarterPrimeMass_eq] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeCellBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem scaledRoughDensity_integral_le (c : ℕ → ℝ) (z : ℝ) (H B : ℕ)
    {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbound : ∀ s ∈ Set.Icc a b, scaledRoughDensity c z H B s ≤ M) :
    (∫ s in a..b, scaledRoughDensity c z H B s) ≤ M * (b - a) := by
  have hc : ContinuousOn (scaledRoughDensity c z H B) (Set.Icc a b) := by
    intro s hs
    exact (hasDerivAt_scaledRoughDensity c z H B (ha.trans_le hs.1)).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (scaledRoughDensity c z H B) MeasureTheory.volume a b :=
    hc.intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hbound
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

open Classical in

theorem primeSite_interval_upper
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ b → b ≤ 16 / 5 →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
      ∀ r : (ZMod q)ˣ,
      (∑ x : auxiliaryPrimes B → Bool,
        if Real.log (retainedPrimeProduct (auxiliaryPrimes B) x) / B ∈ Set.Ioc a b ∧
          (retainedPrimeProduct (auxiliaryPrimes B) x : ZMod q) = r then
          bernoulliSiteMass (fun p : auxiliaryPrimes B => z / p.val) x else 0) ≤
        M * (b - a) / q.totient + C * (B : ℝ) ^ (-(80 : ℝ)) := by
  obtain ⟨c, hc, _, H, C, hC, hlocal⟩ := primeSite_local_law hSD hSW hM hz
  have hzpos : 0 < z := by rcases hz with rfl | rfl <;> norm_num
  have hzhalf : z ≤ 1 / 2 := by rcases hz with rfl | rfl <;> norm_num
  obtain ⟨M, hMpos, L, hbounded⟩ := scaledRoughDensity_bounded_lipschitz
    hM hMP c hc hzpos hzhalf (by norm_num : (0 : ℝ) < 1 / 4) H
  have hsmall : ∀ᶠ B : ℕ in atTop, (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop
    exact (ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono
      (fun _ h => h.le)
  refine ⟨M, C, hMpos, hC, ?_⟩
  filter_upwards [hlocal, hbounded, hsmall] with B hlocalB hboundedB hsmallB
  intro a b ha hab hb q _ hq r
  have he := hlocalB a b (hsmallB.trans ha) hab hb q hq r
  have hi := scaledRoughDensity_integral_le c z H B (by linarith : 0 < a) hab
    (fun s hs => (le_abs_self _).trans (hboundedB.1 s (ha.trans hs.1)))
  have hφ : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
  have hi' := div_le_div_of_nonneg_right hi hφ
  have he' := (abs_le.mp he).2
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DivisorReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset


theorem sum_divisors_reindex {M : Type*} [AddCommMonoid M]
    {a : ℕ} (ha : 0 < a) (N : ℕ) (F : ℕ → M) :
    (∑ n ∈ (range N).filter (fun n => a ∣ n), F n) =
      ∑ m ∈ (range N).filter (fun m => a*m < N), F (a*m) := by
  classical
  apply sum_bij (fun n _ => n/a)
  · intro n hn
    obtain ⟨hnN,hd⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    constructor
    · exact mem_range.mpr ((Nat.div_le_self n a).trans_lt (mem_range.mp hnN))
    · simpa only [Nat.mul_div_cancel' hd] using mem_range.mp hnN
  · intro n hn k hk hnk
    have hd := (mem_filter.mp hn).2
    have he := (mem_filter.mp hk).2
    calc
      n = a*(n/a) := (Nat.mul_div_cancel' hd).symm
      _ = a*(k/a) := by rw [hnk]
      _ = k := Nat.mul_div_cancel' he
  · intro m hm
    have ham := (mem_filter.mp hm).2
    refine ⟨a*m,mem_filter.mpr ⟨mem_range.mpr ham, dvd_mul_right a m⟩,?_⟩
    exact Nat.mul_div_cancel_left m ha
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem sum_dvd_ite_reindex {M : Type*} [AddCommMonoid M]
    {a : ℕ} (ha : 0 < a) (N : ℕ) (F : ℕ → M) :
    (∑ n ∈ range N, if a ∣ n then F n else 0) =
      ∑ m ∈ range N, if a*m < N then F (a*m) else 0 := by
  classical
  simpa only [sum_filter] using sum_divisors_reindex ha N F

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PartialPrimeChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

noncomputable def partialFairPrimeTransition {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (cell : ℕ → Option A) (x : Q → Bool) (a : A) : ℝ :=
  optionCellMass (fairRetentionMass x) (fun y => cell (retainedPrimeProduct Q y)) a

theorem partialFairPrimeTransition_nonneg {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (cell : ℕ → Option A) (x : Q → Bool) (a : A) :
    0 ≤ partialFairPrimeTransition Q cell x a :=
  optionCellMass_nonneg _ _ (fairRetentionMass_nonneg x) a

theorem partialFairPrimeTransition_sum_le {A : Type*} [Fintype A] [DecidableEq A]
    (Q : Finset ℕ) (cell : ℕ → Option A) (x : Q → Bool) :
    (∑ a, partialFairPrimeTransition Q cell x a) ≤ 1 := by
  have h := optionCellMass_sum_le (fairRetentionMass x) (fun y => cell (retainedPrimeProduct Q y))
    (fairRetentionMass_nonneg x)
  simpa only [partialFairPrimeTransition, fairRetentionMass_sum] using h

theorem partialFairPrimeTransition_marginal {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (cell : ℕ → Option A) (a : A) :
    (∑ x, fullPrimeMass Q x * partialFairPrimeTransition Q cell x a) =
      optionCellMass (bernoulliSiteMass (fun p : Q => (1 / (p.val : ℝ)) / 2))
        (fun y => cell (retainedPrimeProduct Q y)) a := by
  classical
  unfold partialFairPrimeTransition optionCellMass fullPrimeMass
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : cell (retainedPrimeProduct Q y) = some a
  · simp only [hy, ite_true]
    exact fairRetentionMass_marginal _ y
  · simp [hy]


theorem partialFairPrimeKernel_independent_error {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → Option A) {m : ℝ} (hm : 0 < m) (a b : A) :
    |finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell) a b -
      independentPairMass (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeProductCell Q cell) a b / (m * m)| ≤ (9 / (8 * N : ℝ)) / (m * m) := by
  have h := fairPrimeKernel_independent_error Q hQ hN hcut cell hm (some a) (some b)
  convert h using 1
  simp only [finiteTwoSplitKernel, partialFairPrimeTransition, fairPrimeTransition,
      fairSplitTransition, independentPairMass, primeOutputCell, primeProductCell,
      optionCellMass, Option.some.injEq]
  congr 6


theorem partialFairPrimeKernel_flat_error {D R : Type*} [DecidableEq D] [DecidableEq R]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → Option (D × R))
    (low : (Q → Bool) → Prop) [DecidablePred low] (profile : (Q → Bool) → D → ℝ)
    {m η : ℝ} (hm : 0 < m) (hη : 0 ≤ η)
    (hlocal : ∀ c d r,
      |highExclusiveCell (quarterPrimeMass Q) (primeProductCell Q cell) low c (d, r) -
        profile c d| ≤ η) (d e : D) (r s : R) :
    |(finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell)
        (d, r) (e, s) -
      lowUnionExclusiveKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeProductCell Q cell) low (fun _ => m) (d, r) (e, s)) -
      flatExclusiveKernel (quarterPrimeMass Q) (fun _ => m) profile d e| ≤
      (2 * η + η ^ 2) / (m * m) + (9 / (8 * N : ℝ)) / (m * m) := by
  have hw := quarterPrimeMass_nonneg Q hQ
  have hind := independentPairKernel_cutoff (quarterPrimeMass Q) (quarterPrimeMass Q)
    (primeProductCell Q cell) low (fun _ : D => m) (d, r) (e, s)
  have herr := partialFairPrimeKernel_independent_error Q hQ hN hcut cell hm (d, r) (e, s)
  have hhigh := exclusiveProductKernel_flat_error (quarterPrimeMass Q) (fun _ => m)
    (highExclusiveCell (quarterPrimeMass Q) (primeProductCell Q cell) low) profile hw
    (quarterPrimeMass_sum Q) (fun _ => hm)
    (fun c a => highExclusiveCell_nonneg _ _ _ hw c a)
    (fun c a => highExclusiveCell_le_one _ _ _ hw (quarterPrimeMass_sum Q) c a)
    hη hlocal d e r s
  rw [hind] at herr
  have heq : (finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m)
      (partialFairPrimeTransition Q cell) (d, r) (e, s) -
      lowUnionExclusiveKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeProductCell Q cell) low (fun _ => m) (d, r) (e, s)) -
      flatExclusiveKernel (quarterPrimeMass Q) (fun _ => m) profile d e =
    (finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m)
      (partialFairPrimeTransition Q cell) (d, r) (e, s) -
      (lowUnionExclusiveKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeProductCell Q cell) low (fun _ => m) (d, r) (e, s) +
      exclusiveProductKernel (quarterPrimeMass Q) (fun _ => m)
        (highExclusiveCell (quarterPrimeMass Q) (primeProductCell Q cell) low) (d, r) (e, s))) +
      (exclusiveProductKernel (quarterPrimeMass Q) (fun _ => m)
        (highExclusiveCell (quarterPrimeMass Q) (primeProductCell Q cell) low) (d, r) (e, s) -
      flatExclusiveKernel (quarterPrimeMass Q) (fun _ => m) profile d e) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add herr hhigh).trans_eq (add_comm _ _))

theorem partialFairPrimeResidueChannel_square_bound {D R : Type*}
    [Fintype D] [Fintype R] [Nonempty R] [DecidableEq D] [DecidableEq R]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → Option (D × R))
    (low : (Q → Bool) → Prop) [DecidablePred low] (profile : (Q → Bool) → D → ℝ)
    {m H η : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hmarginal : ∀ a, independentCellMarginal (quarterPrimeMass Q) (quarterPrimeMass Q)
      (primeProductCell Q cell) a ≤ H * m)
    (hcommon : ∀ e, low e → ∀ a,
      optionCellMass (quarterPrimeMass Q) (fun c => primeProductCell Q cell c e) a ≤ H * m)
    (hlocal : ∀ c d r,
      |highExclusiveCell (quarterPrimeMass Q) (primeProductCell Q cell) low c (d, r) -
        profile c d| ≤ η)
    (f : (Q → Bool) → ℝ) :
    (∑ a : D × R, m *
      (finiteChannel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell) f a -
        finiteResidueAverage (fun r =>
          finiteChannel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell)
            f (a.1, r))) ^ 2) ≤
      (8 * lowExclusiveProbability (quarterPrimeMass Q) low * H +
        4 * ((2 * η + η ^ 2 + 9 / (8 * N : ℝ)) / (m * m)) * ∑ _a : D × R, m) *
          ∑ x, fullPrimeMass Q x * f x ^ 2 := by
  have hquarter := quarterPrimeMass_nonneg Q hQ
  have hσ := lowExclusiveProbability_nonneg (quarterPrimeMass Q) low hquarter
  let K := finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell)
  let L := lowUnionExclusiveKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
    (primeProductCell Q cell) low (fun _ => m)
  have hL (a b : D × R) : 0 ≤ L a b :=
    lowUnionExclusiveKernel_nonneg _ _ _ _ _ hquarter hquarter (fun _ => hm.le) a b
  have hrows (a : D × R) : (∑ b : D × R, m * L a b) ≤
      2 * lowExclusiveProbability (quarterPrimeMass Q) low * H :=
    lowUnionExclusiveKernel_weighted_rows _ _ _ _ hquarter hquarter
      (quarterPrimeMass_sum Q) hm hmarginal hcommon a
  have hflat := partialFairPrimeKernel_flat_error Q hQ hN hcut cell low profile hm hη hlocal
  have hε : 0 ≤ (2 * η + η ^ 2) / (m * m) + (9 / (8 * N : ℝ)) / (m * m) := by positivity
  have hbound := residueChannel_square_of_discarded (fullPrimeMass Q) (fun _ : D => m)
    (partialFairPrimeTransition Q cell) L (fun a b => K a b - L a b)
    (flatExclusiveKernel (quarterPrimeMass Q) (fun _ => m) profile)
    (fullPrimeMass_nonneg Q hQ) (fun _ => hm) hL
    (fun a b => by dsimp [K]; ring)
    (mul_nonneg (mul_nonneg (by norm_num) hσ) hH) hε hrows hflat f
  convert hbound using 1
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeMarginalComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

open Classical in
theorem independentPrimeCellMass_eq_marginal {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (q : Q → ℝ) (cell : ℕ → Option A) (a : A) :
    (∑ y, if cell (independentSplitProducts Q y).1 = some a then
      bernoulliProductMass Finset.univ (fun p (_ : Fin 3) => q p) y else 0) =
      independentCellMarginal (bernoulliSiteMass q) (bernoulliSiteMass q)
        (primeProductCell Q cell) a := by
  have h := independentCategory_triple_test q
    (fun c e₁ _ => if primeProductCell Q cell c e₁ = some a then 1 else 0)
  have hl : (∑ y, if cell (independentSplitProducts Q y).1 = some a then
      bernoulliProductMass Finset.univ (fun p (_ : Fin 3) => q p) y else 0) =
      ∑ y, bernoulliProductMass Finset.univ (fun p (_ : Fin 3) => q p) y *
        (if primeProductCell Q cell ((categoryTripleEquiv Q y).1)
          ((categoryTripleEquiv Q y).2.1) = some a then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [categoryPrimeProduct_eq_retained]
    dsimp only [primeProductCell]
    split_ifs <;> simp_all
  rw [hl, h]
  unfold independentCellMarginal optionCellMass
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : primeProductCell Q cell c e = some a
  · simp only [he, ite_true, mul_one]
    rw [← Finset.mul_sum, bernoulliSiteMass_sum, mul_one]
  · simp [he]

open Classical in

theorem independentPrimeMarginal_fair_error {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → Option A) (a : A) :
    |independentCellMarginal (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeProductCell Q cell) a -
      optionCellMass (bernoulliSiteMass (fun p : Q => 1 / (2 * (p.val : ℝ))))
        (fun y => cell (retainedPrimeProduct Q y)) a| ≤ 9 / (8 * N : ℝ) := by
  let S : Set ℕ := {n | cell n = some a}
  have h := twoSplitPrimeProducts_cell_tail_bound Q hQ hN hcut S Set.univ
  have huniv (x : Q → Bool) : fairSplitPrimeCell Q Set.univ x = 1 := by
    rw [fairSplitPrimeCell_eq]
    simp only [Set.mem_univ, ite_true, fairRetentionMass_sum]
  have ha : (∑ x, if (actualSplitProducts Q x).1 ∈ S ∧
      (actualSplitProducts Q x).2 ∈ Set.univ then
        sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x else 0) =
      optionCellMass (bernoulliSiteMass (fun p : Q => 1 / (2 * (p.val : ℝ))))
        (fun y => cell (retainedPrimeProduct Q y)) a := by
    have hj := fairSplitPrimeCell_joint Q (fun p : Q => 1 / (p.val : ℝ)) S Set.univ
    have hm := fairSplitPrimeCell_marginal Q S
    simp_rw [huniv, mul_one] at hj
    have heq : (∑ x, if (actualSplitProducts Q x).1 ∈ S ∧
        (actualSplitProducts Q x).2 ∈ Set.univ then
          sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x else 0) =
        ∑ x, bernoulliSiteMass (fun p : Q => 1 / (p.val : ℝ)) x * fairSplitPrimeCell Q S x := by
      convert hj.symm using 1
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> rfl
    calc
      _ = _ := heq
      _ = _ := hm
      _ = _ := by
        unfold optionCellMass
        apply Finset.sum_congr rfl
        intro y _
        dsimp only [S, Set.mem_ofPred_eq]
        split_ifs <;> rfl
  have hi : (∑ y, if (independentSplitProducts Q y).1 ∈ S ∧
      (independentSplitProducts Q y).2 ∈ Set.univ then
        bernoulliProductMass Finset.univ
          (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y else 0) =
      independentCellMarginal (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeProductCell Q cell) a := by
    simp only [Set.mem_univ, and_true, S, Set.mem_ofPred_eq]
    exact independentPrimeCellMass_eq_marginal Q _ cell a
  have hh : |optionCellMass (bernoulliSiteMass (fun p : Q => 1 / (2 * (p.val : ℝ))))
        (fun y => cell (retainedPrimeProduct Q y)) a -
      independentCellMarginal (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeProductCell Q cell) a| ≤ 9 / (8 * N : ℝ) := by
    convert h using 1
    convert congrArg abs (congrArg₂ (fun x y : ℝ => x - y) ha.symm hi.symm) using 1
    congr 4 <;> funext x <;> split_ifs <;> rfl
  rwa [abs_sub_comm] at hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeCoarseChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators NNReal


theorem product_error_of_bounded_profile {a b u v M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (ha : |a - u| ≤ η) (hb : |b - v| ≤ η) :
    |a * b - u * v| ≤ 2 * M * η + η ^ 2 := by
  have hbabs : |b| ≤ M + η := by
    calc
      |b| = |v + (b - v)| := by congr 1; ring
      _ ≤ |v| + |b - v| := abs_add_le _ _
      _ ≤ M + η := add_le_add hv hb
  calc
    |a * b - u * v| = |(a - u) * b + u * (b - v)| := by congr 1; ring
    _ ≤ |(a - u) * b| + |u * (b - v)| := abs_add_le _ _
    _ = |a - u| * |b| + |u| * |b - v| := by rw [abs_mul, abs_mul]
    _ ≤ η * (M + η) + M * η := add_le_add
      (mul_le_mul ha hbabs (abs_nonneg _) hη)
      (mul_le_mul hu hb (abs_nonneg _) hM)
    _ = _ := by ring


theorem exclusiveProductKernel_eq_normalized {C D R : Type*} [Fintype C]
    (w : C → ℝ) (p : C → D × R → ℝ) {m : ℝ} (hm : m ≠ 0) (a b : D × R) :
    exclusiveProductKernel w (fun _ => m) p a b =
      ∑ c, w c * (p c a / m) * (p c b / m) := by
  unfold exclusiveProductKernel
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  field_simp


theorem exclusiveProductKernel_smooth_error {C D R : Type*} [Fintype C]
    (w : C → ℝ) (p : C → D × R → ℝ) (f : C → ℝ → ℝ)
    (location : D × R → ℝ) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    {m M η : ℝ} (hm : m ≠ 0) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hf : ∀ c x, |f c x| ≤ M)
    (hlocal : ∀ c a, |p c a / m - f c (location a)| ≤ η) (a b : D × R) :
    |exclusiveProductKernel w (fun _ => m) p a b - smoothMixtureKernel w f location a b| ≤
      2 * M * η + η ^ 2 := by
  rw [exclusiveProductKernel_eq_normalized w p hm]
  unfold smoothMixtureKernel
  calc
    _ = |∑ c, w c * ((p c a / m) * (p c b / m) - f c (location a) * f c (location b))| := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ ∑ c, |w c * ((p c a / m) * (p c b / m) - f c (location a) * f c (location b))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, w c * |(p c a / m) * (p c b / m) - f c (location a) * f c (location b)| := by
      simp_rw [abs_mul, abs_of_nonneg (hw _)]
    _ ≤ ∑ c, w c * (2 * M * η + η ^ 2) := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left
        (product_error_of_bounded_profile hM hη (hf c _) (hf c _)
          (hlocal c a) (hlocal c b)) (hw c)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]


theorem fairPrimeKernel_discarded_smooth_error {D R : Type*}
    [DecidableEq D] [DecidableEq R]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → D × R)
    (low : (Q → Bool) → Prop) [DecidablePred low]
    (f : (Q → Bool) → ℝ → ℝ) (location : D × R → ℝ)
    {m M η : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hf : ∀ c x, |f c x| ≤ M)
    (hlocal : ∀ c a, |primeHighExclusiveCell Q cell low c a / m - f c (location a)| ≤ η)
    (a b : D × R) :
    |(finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell) a b -
        primeLowUnionKernel Q cell low m a b) -
      smoothMixtureKernel (quarterPrimeMass Q) f location a b| ≤
        2 * M * η + η ^ 2 + (9 / (8 * N : ℝ)) / (m * m) := by
  have hind := independentPairKernel_cutoff (quarterPrimeMass Q) (quarterPrimeMass Q)
    (primeOutputCell Q cell) low (fun _ : D => m) a b
  change independentPairMass _ _ _ _ _ / (m * m) =
    primeLowUnionKernel Q cell low m a b +
      exclusiveProductKernel (quarterPrimeMass Q) (fun _ : D => m)
        (primeHighExclusiveCell Q cell low) a b at hind
  have herr := fairPrimeKernel_independent_error Q hQ hN hcut cell hm a b
  rw [hind] at herr
  have hhigh := exclusiveProductKernel_smooth_error (quarterPrimeMass Q)
    (primeHighExclusiveCell Q cell low) f location (quarterPrimeMass_nonneg Q hQ)
    (quarterPrimeMass_sum Q) hm.ne' hM hη hf hlocal a b
  have heq : (finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell) a b -
        primeLowUnionKernel Q cell low m a b) - smoothMixtureKernel (quarterPrimeMass Q) f location a b =
      (finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell) a b -
        (primeLowUnionKernel Q cell low m a b +
          exclusiveProductKernel (quarterPrimeMass Q) (fun _ : D => m)
            (primeHighExclusiveCell Q cell low) a b)) +
      (exclusiveProductKernel (quarterPrimeMass Q) (fun _ : D => m)
        (primeHighExclusiveCell Q cell low) a b -
          smoothMixtureKernel (quarterPrimeMass Q) f location a b) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add herr hhigh).trans_eq (add_comm _ _))


theorem fairPrimeCoarseChannel_square_bound {D R : Type*}
    [Fintype D] [Fintype R] [Nonempty R] [DecidableEq D] [DecidableEq R]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → D × R)
    (low : (Q → Bool) → Prop) [DecidablePred low]
    (f : (Q → Bool) → ℝ → ℝ) (location : D × R → ℝ)
    {m H M η mesh : ℝ} {L₀ : ℝ≥0}
    (hm : 0 < m) (hH : 0 ≤ H) (hM : 0 ≤ M) (hη : 0 ≤ η) (hmesh : 0 ≤ mesh)
    (hf : ∀ c x, |f c x| ≤ M) (hLip : ∀ c, LipschitzWith L₀ (f c))
    (hdiam : ∀ d r s, |location (d, r) - location (d, s)| ≤ mesh)
    (hmarginal : ∀ a, independentCellMarginal (quarterPrimeMass Q) (quarterPrimeMass Q)
      (primeOutputCell Q cell) a ≤ H * m)
    (hcommon : ∀ e, low e → ∀ a,
      optionCellMass (quarterPrimeMass Q) (fun c => primeOutputCell Q cell c e) a ≤ H * m)
    (hlocal : ∀ c a, |primeHighExclusiveCell Q cell low c a / m - f c (location a)| ≤ η)
    (g : (Q → Bool) → ℝ) :
    (∑ a : D × R, m *
      (finiteChannel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell) g a -
        finiteResidueAverage (fun r =>
          finiteChannel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell) g (a.1, r))) ^ 2) ≤
      (8 * lowExclusiveProbability (quarterPrimeMass Q) low * H +
        4 * (2 * M * η + η ^ 2 + (9 / (8 * N : ℝ)) / (m * m) +
          2 * M * (L₀ : ℝ) * mesh) * ∑ _a : D × R, m) *
            ∑ x, fullPrimeMass Q x * g x ^ 2 := by
  have hquarter := quarterPrimeMass_nonneg Q hQ
  have hσ := lowExclusiveProbability_nonneg (quarterPrimeMass Q) low hquarter
  let K := finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (fairPrimeTransition Q cell)
  let L := primeLowUnionKernel Q cell low m
  have hL (a b : D × R) : 0 ≤ L a b :=
    lowUnionExclusiveKernel_nonneg _ _ _ _ _ hquarter hquarter (fun _ => hm.le) a b
  have hrows (a : D × R) : (∑ b : D × R, m * L a b) ≤
      2 * lowExclusiveProbability (quarterPrimeMass Q) low * H :=
    lowUnionExclusiveKernel_weighted_rows _ _ _ _ hquarter hquarter
      (quarterPrimeMass_sum Q) hm hmarginal hcommon a
  have hsmooth := fairPrimeKernel_discarded_smooth_error Q hQ hN hcut cell low f location
    hm hM hη hf hlocal
  have hε : 0 ≤ 2 * M * η + η ^ 2 + (9 / (8 * N : ℝ)) / (m * m) := by positivity
  have hbound := coarseChannel_square_bound (fullPrimeMass Q) (fairPrimeTransition Q cell)
    (quarterPrimeMass Q) f location L (fun a b => K a b - L a b)
    (fullPrimeMass_nonneg Q hQ) hquarter (quarterPrimeMass_sum Q)
    hm (mul_nonneg (mul_nonneg (by norm_num) hσ) hH) hε hM hmesh hf hLip hdiam hL hrows
    (fun a b => by dsimp [K]; ring) hsmooth g
  convert hbound using 1
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/AdditionWindowSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem addition_window_harmonic_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {κ g ε : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hg1 : g < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (e j b z₀ : ℕ) (c₀ : ℤ) (q W : ℝ),
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B →
        (e*b : ℕ) ≤ Real.exp (κ*B) → (e : ℤ)*z₀ = b+(j : ℤ)*c₀ →
        0 ≤ q → q ≤ 1 → 2*(j : ℝ) ≤ W →
        (∑ n ∈ Ico (additionIntervalLower W j) (additionIntervalUpper W j),
          (∏ p ∈ primePrefix B g (auxiliaryPrimes B) \ additionExcludedPrimes B e b,
            residueWeight q 0 ((z₀ : ZMod p)+j*n)*residueWeight (1/2) 0 ((c₀ : ZMod p)+e*n))/
              ((z₀ : ℝ)+(j : ℝ)*n)) ≤
          K/(j : ℝ)*Real.exp ((-(3/2-q)*g+ε)*auxiliaryLogLength B)+
            4*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W := by
  obtain ⟨K,hK,hbound⟩ := addition_progression_harmonic_bound hFord hM hκ hg hg1 hε
  refine ⟨10*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro e j b z₀ c₀ q W he hb hj hcut hsize hbase hq hq1 hW
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hW0 : 0 < W := by linarith
  have hWhalf : 0 < W/2 := half_pos hW0
  have huv := additionInterval_order (j := j) hW0.le
  have hlen := additionInterval_length hj (by linarith : (j : ℝ) ≤ W)
  have hh := hB e j b z₀ c₀ q (W/2) (additionIntervalLower W j) (additionIntervalUpper W j)
    he hb hj hcut hsize hbase hq hq1 hWhalf huv
    (fun n hn => additionInterval_denominator hj hW hn)
  have hcoef : K*((additionIntervalUpper W j : ℝ)-additionIntervalLower W j)/(W/2) ≤
      (10*K)/(j : ℝ) := by
    calc
      _ ≤ K*(5*W/j)/(W/2) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlen hK.le) hWhalf.le
      _ = _ := by field_simp; ring
  refine hh.trans ?_
  have herr : 2*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/(W/2) =
      4*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W := by ring
  rw [herr]
  exact add_le_add (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le) le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LowAdditionSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def lowAdditionProgressionWeight (B : ℕ) (g : ℝ)
    (e j b z₀ : ℕ) (c₀ : ℤ) (q : ℝ) (n : ℕ) : ℝ :=
  (∏ p ∈ primePrefix B g (auxiliaryPrimes B) \ additionExcludedPrimes B e b,
    residueWeight q 0 ((z₀ : ZMod p)+j*n)*residueWeight (1/2) 0 ((c₀ : ZMod p)-e*n))/
      ((z₀ : ℝ)+(j : ℝ)*n)

theorem lowAdditionProgressionWeight_nonneg {B e j b z₀ n : ℕ} {g q : ℝ} {c₀ : ℤ}
    (hq : 0 ≤ q) : 0 ≤ lowAdditionProgressionWeight B g e j b z₀ c₀ q n := by
  apply div_nonneg _ (by positivity)
  exact prod_nonneg (fun _ _ => mul_nonneg (residueWeight_nonneg _ _ hq)
    (residueWeight_nonneg _ _ (by norm_num)))

theorem low_addition_window_harmonic_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {κ g ε : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hg1 : g < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (e j b z₀ : ℕ) (c₀ : ℤ) (q W : ℝ),
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B →
        (e*b : ℕ) ≤ Real.exp (κ*B) → (e : ℤ)*z₀+(j : ℤ)*c₀ = b →
        0 ≤ q → q ≤ 1 → 2*(j : ℝ) ≤ W →
        (∑ n ∈ Ico (additionIntervalLower W j) (additionIntervalUpper W j),
          lowAdditionProgressionWeight B g e j b z₀ c₀ q n) ≤
          K/(j : ℝ)*Real.exp ((-(3/2-q)*g+ε)*auxiliaryLogLength B)+
            4*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W := by
  obtain ⟨K,hK,hbound⟩ := numeric_prefix_harmonic_bound hFord hM hκ hg hg1 hε
  refine ⟨10*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro e j b z₀ c₀ q W he hb hj hcut hsize hbase hq hq1 hW
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hW0 : 0 < W := by linarith
  have hWhalf : 0 < W/2 := half_pos hW0
  have huv := additionInterval_order (j := j) hW0.le
  have hlen := additionInterval_length hj (by linarith : (j : ℝ) ≤ W)
  have hprod : (∏ p ∈ additionExcludedPrimes B e b, p : ℕ) ≤ Real.exp (κ*B) :=
    (by exact_mod_cast additionExcludedPrimes_product_le (B := B) he hb :
      ((∏ p ∈ additionExcludedPrimes B e b, p : ℕ) : ℝ) ≤ (e*b : ℕ)).trans hsize
  have hh := hB (additionExcludedPrimes B e b) z₀ j c₀ (-e) q (W/2)
    (additionIntervalLower W j) (additionIntervalUpper W j)
    (additionExcludedPrimes_subset B e b) hprod hq hq1 hWhalf huv
    (fun p hp => by simpa only [Int.cast_neg,Int.cast_natCast] using
      low_addition_progression_good_primes (g := g) he hb hj hcut hbase p hp)
    (fun n hn => by simpa only [Int.cast_natCast] using additionInterval_denominator hj hW hn)
  have hcoef : K*((additionIntervalUpper W j : ℝ)-additionIntervalLower W j)/(W/2) ≤
      (10*K)/(j : ℝ) := by
    calc
      _ ≤ K*(5*W/j)/(W/2) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlen hK.le) hWhalf.le
      _ = _ := by field_simp; ring
  have herr : 2*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/(W/2) =
      4*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W := by ring
  rw [herr] at hh
  have hfinal := hh.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le) le_rfl)
  simpa only [lowAdditionProgressionWeight,Int.cast_natCast,Int.cast_neg,neg_mul,sub_eq_add_neg] using hfinal

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeSiteMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem uniform_zero_bit_mass (p : ℕ) [NeZero p] (b : Bool) :
    finitePushMass (fun _ : ZMod p => (1 : ℝ)/p) (fun a => decide (a = 0)) b =
      bernoulliBitMass (1/(p : ℝ)) b := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  cases b
  · simp [finitePushMass,bernoulliBitMass]
    have he (x : ZMod p) : (if x = 0 then 0 else (p : ℝ)⁻¹) =
        (p : ℝ)⁻¹ - (if x = 0 then (p : ℝ)⁻¹ else 0) := by split_ifs <;> simp
    simp_rw [he]
    rw [sum_sub_distrib]
    simp [hp]
  · simp [finitePushMass,bernoulliBitMass]

theorem uniform_prime_site_mean (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (F : (Q → Bool) → ℝ) :
    (∑ n ∈ range (∏ p : Q, p.val), F (fun p => decide (p.val ∣ n))) /
      (∏ p : Q, (p.val : ℝ)) = ∑ x, fullPrimeMass Q x*F x := by
  let : ∀ p : Q, NeZero p.val := fun p => ⟨(hQ p p.property).ne_zero⟩
  have hcop : Pairwise (fun p q : Q => p.val.Coprime q.val) := by
    intro p q hpq
    exact (Nat.coprime_primes (hQ p p.property) (hQ q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hcrt := crt_uniform_mean (fun p : Q => p.val) hcop
    (fun x => F (fun p => decide (x p = 0)))
  have hpush := finiteProductMass_pushforward_test
    (fun p : Q => fun _ : ZMod p.val => (1 : ℝ)/p.val)
    (fun p : Q => fun a : ZMod p.val => decide (a = 0)) (fun x => (F x : ℂ))
  have hlocal : (fun p : Q => finitePushMass
      (fun _ : ZMod p.val => (1 : ℝ)/p.val) (fun a => decide (a = 0))) =
      (fun p : Q => bernoulliBitMass (1/(p.val : ℝ))) := by
    funext p b
    exact uniform_zero_bit_mass p.val b
  rw [hlocal] at hpush
  have hpushR : (∑ x, fullPrimeMass Q x*F x) =
      ∑ x, finiteProductMass (fun p : Q => fun _ : ZMod p.val => (1 : ℝ)/p.val) x *
        F (fun p => decide (x p = 0)) := by
    exact_mod_cast hpush
  rw [hpushR]
  simpa only [ZMod.natCast_eq_zero_iff] using hcrt

theorem prime_site_average_tendsto (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (F : (Q → Bool) → ℝ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, F (fun p => decide (p.val ∣ n)))/(N : ℝ))
      atTop (𝓝 (∑ x, fullPrimeMass Q x*F x)) := by
  let : ∀ p : Q, NeZero p.val := fun p => ⟨(hQ p p.property).ne_zero⟩
  let : NeZero (∏ p : Q, p.val) := ⟨prod_ne_zero_iff.mpr (fun p _ => NeZero.ne p.val)⟩
  have hcop : Pairwise (fun p q : Q => p.val.Coprime q.val) := by
    intro p q hpq
    exact (Nat.coprime_primes (hQ p p.property) (hQ q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  let e := ZMod.prodEquivPi (fun p : Q => p.val) hcop
  let f : ZMod (∏ p : Q, p.val) → ℂ := fun a => (F (fun p => decide (e a p = 0)) : ℂ)
  have he (n : ℕ) : e (n : ZMod (∏ p : Q, p.val)) = (n : ∀ p : Q, ZMod p.val) := map_natCast e n
  have hm : residueMean f = (∑ x, fullPrimeMass Q x*F x : ℝ) := by
    rw [residueMean,residue_sum_eq_range]
    dsimp only [f]
    simp only [he,Pi.natCast_apply,ZMod.natCast_eq_zero_iff]
    have hh := uniform_prime_site_mean Q hQ F
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hh
    push_cast at hc
    simpa only [Nat.cast_prod,Complex.ofReal_sum,Complex.ofReal_mul] using hc
  have ht := (Complex.continuous_re.tendsto _).comp (periodicAverage_tendsto f)
  rw [hm] at ht
  change Tendsto (fun N => (periodicAverage f N).re) atTop _ at ht
  simpa only [periodicAverage,f,he,Pi.natCast_apply,ZMod.natCast_eq_zero_iff,
    ← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re,
    Function.comp_apply] using ht

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeSitePrefix.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem prefix_scaled_sum_tendsto (f : ℕ → ℝ) {L A : ℝ} (hA : 0 < A)
    (hf : Tendsto (fun N : ℕ => (∑ n ∈ range N, f n)/(N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => (∑ n ∈ range (⌊A*x⌋₊+1), f n)/x) atTop (𝓝 (A*L)) := by
  have hAx : Tendsto (fun x : ℝ => A*x) atTop atTop := tendsto_id.const_mul_atTop hA
  have hN : Tendsto (fun x : ℝ => ⌊A*x⌋₊+1) atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_add_right ⌊A*x⌋₊ 1) (tendsto_nat_floor_atTop.comp hAx)
  have hfloor := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hAx
  have hsmall : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hratio : Tendsto (fun x : ℝ => ((⌊A*x⌋₊+1 : ℕ) : ℝ)/x) atTop (𝓝 A) := by
    have hh := (hfloor.mul_const A).add hsmall
    simp only [one_mul,add_zero,Function.comp_def] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hAx0 : A*x ≠ 0 := (mul_pos hA hx).ne'
    push_cast
    field_simp
  have hh := hratio.mul (hf.comp hN)
  apply hh.congr'
  filter_upwards [] with x
  have hN0 : ((⌊A*x⌋₊+1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_def]
  field_simp

theorem prime_site_scaled_sum_tendsto (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (F : (Q → Bool) → ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ range (⌊A*x⌋₊+1), F (fun p => decide (p.val ∣ n)))/x)
      atTop (𝓝 (A*∑ y, fullPrimeMass Q y*F y)) :=
  prefix_scaled_sum_tendsto _ hA (prime_site_average_tendsto Q hQ F)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeWindowError.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical
open scoped Topology

theorem prime_site_window_energy_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (E : (Q → Bool) → ℝ) {H : ℝ} (hH : 1 ≤ H) {A : ℝ} (hA : 0 < A)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : ArithmeticFunction ℂ,
      (∀ k, ‖f k‖^2 ≤ E (fun p => decide (p.val ∣ k))) →
      (1/(A*scale n))*(∫ z in (A*scale n)..2*(A*scale n),
        ‖PublishedInputs.complexShortAverage f H z‖^2) <
          6*(∑ x, fullPrimeMass Q x*E x)+ε := by
  have hX : Tendsto (fun n => A*scale n) atTop atTop := hscale.const_mul_atTop hA
  have ht := ((prime_site_scaled_sum_tendsto Q hQ E (by norm_num : (0 : ℝ) < 3)).const_mul 2).comp hX
  have ht' : Tendsto (fun n =>
      2*(∑ k ∈ range (⌊3*(A*scale n)⌋₊+1), E (fun p => decide (p.val ∣ k)))/(A*scale n))
      atTop (𝓝 (6*∑ x, fullPrimeMass Q x*E x)) := by
    convert ht using 1
    · ext n
      dsimp only [Function.comp_apply]
      ring
    · congr 1
      ring
  filter_upwards [hX.eventually_gt_atTop 0,hX.eventually_ge_atTop H,
    ht'.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))] with n hn hHn he
  intro f hf
  exact (complexShortAverage_energy_le_prefix f _ hf hH hn hHn).trans_lt he

end JointDickman

end OAI

end
