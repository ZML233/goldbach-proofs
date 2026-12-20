import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstFormMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientProductSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.IndependentRegularityLoss
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PartialWeightedChannel
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeWindowError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LowAdditionGeometry
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.EgyptianFractions.SecondDerivativeBudget
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Algebra.Polynomial.Eval.Degree

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ActiveVolumeMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def activeVolumeMajorant (B T N : ℕ) : ℝ :=
  ∑ D ∈ (auxiliaryPrimes B).powerset,
    coefficientWeight B (∏ p ∈ D, p) *
      ((∑ m ∈ range (N/(T*(∏ p ∈ D, p))+1), baseArithmeticResidueWeight B m)/(N : ℝ))

theorem baseArithmeticResidueWeight_nonneg (B n : ℕ) : 0 ≤ baseArithmeticResidueWeight B n := by
  unfold baseArithmeticResidueWeight residueBaseWeight
  exact mul_nonneg (Real.rpow_nonneg (by unfold auxiliaryRatio; positivity) _) (by positivity)

theorem arithmeticResidueWeight_le_base (B L : ℕ) (τ C : ℝ) (n : ℕ) :
    arithmeticResidueWeight B L τ C n ≤ baseArithmeticResidueWeight B n := by
  unfold arithmeticResidueWeight regularResidueWeight baseArithmeticResidueWeight
  split_ifs
  · rfl
  · exact baseArithmeticResidueWeight_nonneg B n

theorem active_residue_prefix_le (B L : ℕ) (τ C : ℝ) {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (∑ m ∈ range N, if d*m < N then arithmeticResidueWeight B L τ C m else 0) ≤
      ∑ m ∈ range (N/d+1), baseArithmeticResidueWeight B m := by
  classical
  have hs : (range N).filter (fun m => d*m < N) ⊆ range (N/d+1) := by
    intro m hm
    have hmul : m*d ≤ N := by simpa only [mul_comm] using (mem_filter.mp hm).2.le
    have hdiv := (Nat.le_div_iff_mul_le hd).mpr hmul
    exact mem_range.mpr (by omega)
  rw [← sum_filter]
  calc
    _ ≤ ∑ m ∈ (range N).filter (fun m => d*m < N), baseArithmeticResidueWeight B m :=
      sum_le_sum (fun m _ => arithmeticResidueWeight_le_base B L τ C m)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => baseArithmeticResidueWeight_nonneg B m)

theorem activeFirstFormVolume_le_majorant (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    {T : ℕ} (hT : 0 < T) (N : ℕ) (hu : ∀ c, u c ∈ Set.Icc (0 : ℝ) 1) :
    activeFirstFormVolume B L τ C u T N ≤ activeVolumeMajorant B T N := by
  classical
  unfold activeFirstFormVolume activeVolumeMajorant
  rw [sum_product, sum_div]
  apply sum_le_sum
  intro D hD
  let c := ∏ p ∈ D, p
  have hcpos : 0 < c := prod_pos (fun p hp =>
    (auxiliaryPrimes_prime B p (mem_powerset.mp hD hp)).pos)
  have hs := active_residue_prefix_le B L τ C (Nat.mul_pos hT hcpos) N
  have hc : u c * regularCoefficientWeight B L τ C c ≤ coefficientWeight B c :=
    (mul_le_of_le_one_left (regularCoefficientWeight_nonneg B L τ C c) (hu c).2).trans
      (regularCoefficientWeight_le B L τ C c)
  have he : (∑ m ∈ range N, activeFirstFormWeight B L τ C u T N D m) =
      (u c * regularCoefficientWeight B L τ C c) *
        ∑ m ∈ range N, if T*c*m < N then arithmeticResidueWeight B L τ C m else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    unfold activeFirstFormWeight firstFormWeight
    dsimp only [c]
    split_ifs <;> simp only [mul_zero]
  rw [he, mul_div_assoc]
  apply mul_le_mul hc (div_le_div_of_nonneg_right hs (Nat.cast_nonneg N))
  · apply div_nonneg _ (Nat.cast_nonneg N)
    apply sum_nonneg
    intro m _
    split_ifs
    · exact regularResidueWeight_nonneg B L τ C _
    · rfl
  · exact coefficientWeight_nonneg B c

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ActiveVolumeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

theorem activeVolumeMajorant_limit (B : ℕ) {T : ℕ} (hT : 0 < T) :
    Tendsto (activeVolumeMajorant B T) atTop (nhds
      (((∑ D ∈ (auxiliaryPrimes B).powerset,
        coefficientWeight B (∏ p ∈ D, p)/(∏ p ∈ D, (p : ℝ))) * baseArithmeticResidueMean B)/(T : ℝ))) := by
  have hlim : Tendsto (activeVolumeMajorant B T) atTop (nhds
      (∑ D ∈ (auxiliaryPrimes B).powerset, coefficientWeight B (∏ p ∈ D, p) *
        (baseArithmeticResidueMean B / ((T*(∏ p ∈ D, p) : ℕ) : ℝ)))) := by
    apply tendsto_finsetSum
    intro D hD
    have hd : 0 < ∏ p ∈ D, p := prod_pos (fun p hp =>
      (auxiliaryPrimes_prime B p (mem_powerset.mp hD hp)).pos)
    exact (mean_scaled_prefix (baseArithmeticResidueWeight_mean_tendsto B) (Nat.mul_pos hT hd)).const_mul _
  convert hlim using 1
  congr 1
  rw [sum_mul, sum_div]
  apply sum_congr rfl
  intro D hD
  have hd : (∏ p ∈ D, (p : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => by
    exact_mod_cast (auxiliaryPrimes_prime B p (mem_powerset.mp hD hp)).ne_zero)
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hT)
  rw [Nat.cast_mul, Nat.cast_prod]
  field_simp

theorem activeFirstFormVolume_bound {B : ℕ} (hB : 1 < B) (L : ℕ) (τ C : ℝ)
    (u : ℕ → ℝ) {T : ℕ} (hT : 0 < T) (hu : ∀ c, u c ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, activeFirstFormVolume B L τ C u T N ≤ 2*(B : ℝ)/(T : ℝ) := by
  have hBp : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have hb := div_le_div_of_nonneg_right (coefficient_harmonic_mul_residueMean_le hB) hTp.le
  have hstrict : ((∑ D ∈ (auxiliaryPrimes B).powerset,
      coefficientWeight B (∏ p ∈ D, p)/(∏ p ∈ D, (p : ℝ))) * baseArithmeticResidueMean B)/(T : ℝ) <
      2*(B : ℝ)/(T : ℝ) := by
    apply lt_of_le_of_lt hb
    rw [mul_div_assoc]
    have := div_pos hBp hTp
    linarith
  filter_upwards [(activeVolumeMajorant_limit B hT).eventually (eventually_le_nhds hstrict)] with N hN
  exact (activeFirstFormVolume_le_majorant B L τ C u hT N hu).trans hN

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MultiplicativeExponentialInput.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset ArithmeticFunction

namespace PublishedInputs

def MultiplicativeExponentialInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ArithmeticFunction ℝ, f.IsMultiplicative →
    (∀ n, |f n| ≤ 1) → ∀ (Y q : ℕ) (u : ℤ) (θ R : ℝ),
    2 ≤ Y → 0 < q → Nat.Coprime u.natAbs q →
    |θ-(u : ℝ)/q| ≤ 1/(q : ℝ)^2 →
    2 ≤ R → R ≤ q → (q : ℝ) ≤ Y/R →
    ‖∑ n ∈ Icc 1 Y, (f n : ℂ)*additivePhase ((n : ℝ)*θ)‖ ≤
      C*((Y : ℝ)/Real.log Y + Y*(Real.log R)^(3/2 : ℝ)/Real.sqrt R)

end PublishedInputs

theorem roughSquarefreeWeight_half_bounded (E : Finset ℕ) (n : ℕ) :
    |roughSquarefreeWeight E (1/2) n| ≤ 1 := by
  simp only [roughSquarefreeWeight,squarefreeWeight,coe_mk]
  split_ifs <;> first
    | exact (abs_of_nonneg (by positivity)).trans_le
        (pow_le_one₀ (by norm_num) (by norm_num))
    | norm_num

theorem roughSquarefreeWeight_half_square_sum (E : Finset ℕ) (Y : ℕ) :
    (∑ n ∈ Icc 1 Y, (roughSquarefreeWeight E (1/2) n)^2) ≤ Y := by
  calc
    _ ≤ ∑ _n ∈ Icc 1 Y, (1 : ℝ) := by
      apply sum_le_sum
      intro n _
      have h := roughSquarefreeWeight_half_bounded E n
      simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr h
    _ = _ := by simp

theorem rough_exponential_partial_sum_bound
    (hMV : PublishedInputs.MultiplicativeExponentialInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Finset ℕ) (Y q : ℕ) (u : ℤ) (θ R : ℝ),
    2 ≤ Y → 0 < q → Nat.Coprime u.natAbs q →
    |θ-(u : ℝ)/q| ≤ 1/(q : ℝ)^2 →
    2 ≤ R → R ≤ q → (q : ℝ) ≤ Y/R →
    ‖∑ n ∈ Icc 1 Y, (roughSquarefreeWeight E (1/2) n : ℂ)*additivePhase ((n : ℝ)*θ)‖ ≤
      C*((Y : ℝ)/Real.log Y + Y*(Real.log R)^(3/2 : ℝ)/Real.sqrt R) := by
  obtain ⟨C,hC,hbound⟩ := hMV
  exact ⟨C,hC,fun E => hbound (roughSquarefreeWeight E (1/2))
    (roughSquarefreeWeight_isMultiplicative E (1/2)) (roughSquarefreeWeight_half_bounded E)⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/DiagonalRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def amplificationOuterWeight (B c : ℕ) : ℝ :=
  amplificationBump (Real.log c / B)

noncomputable def amplificationInnerWeight (T a c : ℕ) : ℝ :=
  amplificationBump ((a : ℝ) / ((T : ℝ)*c))

theorem firstFormDiagonal_arithmetic_le {B : ℕ} (hB : 0 < B) (L : ℕ) (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (N : ℕ) (Q : ℝ)
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ a c, v a c ∈ Set.Icc (0 : ℝ) 1)
    (hJ : ∀ n, ‖J n‖ ≤ 2)
    (hcap : ∀ a m, regularCoefficientWeight B L τ C a * arithmeticResidueWeight B L τ C m ≤ Q) :
    firstFormDiagonal B L τ C u v J N ≤ 4*Q*(B : ℝ)*
      ((∑ n ∈ range N, arithmeticSubsetAmplification B L τ C (fun a c => u c * v a c) n)/(N : ℝ)) := by
  have h := firstFormDiagonal_le B L τ C u v J (fun _ => 1) N Q hu hv
    (fun n => by nlinarith [norm_nonneg (J n), hJ n]) hcap
  rw [firstFormMass_reindex hB] at h
  simpa only [one_mul, mul_assoc] using h


theorem smooth_diagonal_negligible
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau)
    (C : ℝ) (J : ℕ → ℕ → ℂ) (hJ : ∀ N n, ‖J N n‖ ≤ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      firstFormDiagonal B L τ C (amplificationOuterWeight B)
        (amplificationInnerWeight (amplificationMultiplier B)) (J N) N /
        ((B : ℝ)*amplificationMultiplier B) ≤ ε := by
  obtain ⟨Q,hQlim,hQbound⟩ := regular_pair_cap_negligible hL hτ hτsmall
  obtain ⟨K,hK,hKbound⟩ := smooth_arithmetic_first_upper hFord hM L τ C
  intro ε hε
  have hlim := hQlim.const_mul (4*(K+1))
  simp only [mul_zero] at hlim
  have hsmall := hlim.eventually (eventually_le_nhds hε)
  filter_upwards [hQbound,hKbound,amplificationMultiplier_valid,hsmall,eventually_gt_atTop 0]
    with B hcap hmoment hT hsmallB hB
  have hBT : (0 : ℝ) < (B : ℝ)*amplificationMultiplier B :=
    mul_pos (by exact_mod_cast hB) (by exact_mod_cast hT.1)
  have hm := hmoment (amplificationMultiplier B) hT.1 hT.2
  have hmean := arithmeticAmplification_moment_tendsto B L τ C
    (amplificationSmoothWeight B (amplificationMultiplier B)) 1
  have havg : ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range N, arithmeticSubsetAmplification B L τ C
        (amplificationSmoothWeight B (amplificationMultiplier B)) n)/(N : ℝ) ≤ K+1 := by
    simpa only [pow_one] using hmean.eventually
      (eventually_le_nhds (lt_of_le_of_lt hm (by linarith)))
  filter_upwards [havg] with N havgN
  have hQ0 : 0 ≤ Q B := (mul_nonneg (regularCoefficientWeight_nonneg B L τ C 0)
    (regularResidueWeight_nonneg B L τ C ∅)).trans (hcap C 0 ∅)
  have hd := firstFormDiagonal_arithmetic_le hB L τ C
    (amplificationOuterWeight B) (amplificationInnerWeight (amplificationMultiplier B))
    (J N) N (Q B) (fun c => (amplificationBump_bounds _).1)
    (fun a c => amplificationBump_bounds _) (hJ N)
    (fun a m => hcap C a (coefficientPrimeSet B m))
  have hratio : 0 ≤ Q B / (amplificationMultiplier B : ℝ) := div_nonneg hQ0 (Nat.cast_nonneg _)
  have hquot := div_le_div_of_nonneg_right hd hBT.le
  have he (A : ℝ) : (4*Q B*(B : ℝ)*A)/((B : ℝ)*amplificationMultiplier B) =
      4*(Q B/(amplificationMultiplier B : ℝ))*A := by
    have hb0 : (B : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hB)
    have ht0 : (amplificationMultiplier B : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hT.1)
    field_simp
  rw [he] at hquot
  have heq : (fun a c => amplificationOuterWeight B c *
      amplificationInnerWeight (amplificationMultiplier B) a c) =
      amplificationSmoothWeight B (amplificationMultiplier B) := rfl
  rw [heq] at hquot
  calc
    _ ≤ _ := hquot
    _ ≤ 4*(Q B/(amplificationMultiplier B : ℝ))*(K+1) :=
      mul_le_mul_of_nonneg_left havgN (mul_nonneg (by norm_num) hratio)
    _ ≤ ε := by nlinarith [hsmallB]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ReindexedCells.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators

theorem optionCellMass_map_equiv {E A B : Type*} [Fintype E] [DecidableEq A] [DecidableEq B]
    (v : E → ℝ) (cell : E → Option A) (e : A ≃ B) (a : A) :
    optionCellMass v (fun x => (cell x).map e) (e a) = optionCellMass v cell a := by
  unfold optionCellMass
  apply Finset.sum_congr rfl
  intro x _
  cases h : cell x with
  | none => simp [h]
  | some b => simp only [h, Option.map_some, Option.some.injEq, e.injective.eq_iff]

theorem partialFairPrimeTransition_map_equiv {A B : Type*} [DecidableEq A] [DecidableEq B]
    (Q : Finset ℕ) (cell : ℕ → Option A) (e : A ≃ B) (x : Q → Bool) (a : A) :
    partialFairPrimeTransition Q (fun n => (cell n).map e) x (e a) =
      partialFairPrimeTransition Q cell x a :=
  optionCellMass_map_equiv _ _ e a

theorem independentCellMarginal_map_equiv {C E A B : Type*}
    [Fintype C] [Fintype E] [DecidableEq A] [DecidableEq B]
    (w : C → ℝ) (v : E → ℝ) (cell : C → E → Option A) (e : A ≃ B) (a : A) :
    independentCellMarginal w v (fun c x => (cell c x).map e) (e a) =
      independentCellMarginal w v cell a := by
  unfold independentCellMarginal
  simp only [optionCellMass_map_equiv]

def trivialResidueEquiv (A : Type*) : A × (ZMod 1)ˣ ≃ A where
  toFun := Prod.fst
  invFun a := (a, 1)
  left_inv a := by cases a with | mk a r => exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

noncomputable def logarithmicCell {A : Type*} [DecidableEq A]
    (B : ℕ) (lower upper : A → ℝ) (n : ℕ) : Option A :=
  (logResidueCell B 1 lower upper n).map (trivialResidueEquiv A)

theorem logarithmicCell_mass {E A : Type*} [Fintype E] [DecidableEq A]
    (v : E → ℝ) (n : E → ℕ) (B : ℕ) (lower upper : A → ℝ) (a : A) :
    optionCellMass v (fun x => logarithmicCell B lower upper (n x)) a =
      optionCellMass v (fun x => logResidueCell B 1 lower upper (n x)) (a, 1) :=
  optionCellMass_map_equiv v _ (trivialResidueEquiv A) (a, 1)

theorem logarithmicCell_primeProduct_mass {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (B : ℕ) (lower upper : A → ℝ)
    (v : (Q → Bool) → ℝ) (c : Q → Bool) (a : A) :
    optionCellMass v (primeProductCell Q (logarithmicCell B lower upper) c) a =
      optionCellMass v (primeProductCell Q (logResidueCell B 1 lower upper) c) (a, 1) :=
  logarithmicCell_mass v _ B lower upper a

theorem logarithmicCell_marginal {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (B : ℕ) (lower upper : A → ℝ) (a : A) :
    independentCellMarginal (quarterPrimeMass Q) (quarterPrimeMass Q)
      (primeProductCell Q (logarithmicCell B lower upper)) a =
      independentCellMarginal (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeProductCell Q (logResidueCell B 1 lower upper)) (a, 1) :=
  independentCellMarginal_map_equiv _ _ _ (trivialResidueEquiv A) (a, 1)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/NumericAdditionClass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem primePrefix_exponent_mono {B : ℕ} (hB : 1 ≤ B) {g h : ℝ}
    (hgh : g ≤ h) (P : Finset ℕ) : primePrefix B g P ⊆ primePrefix B h P := by
  by_cases hh : h < 1
  · have hg : g < 1 := hgh.trans_lt hh
    simp only [primePrefix,ite_eq_left hg,ite_eq_left hh]
    intro p hp
    obtain ⟨hp,hlog⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,hlog.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hB) hgh)⟩
  · simp only [primePrefix,ite_eq_right hh]
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl

noncomputable def numericAdditionClass (B L : ℕ) (τ C : ℝ)
    (e j b d : ℕ) (W : ℝ) : Finset (Finset ℕ) :=
  (auxiliaryPrimes B).powerset.filter (fun Z => Z.card = d ∧
    W ≤ (∏ p ∈ Z, p : ℕ) ∧ ((∏ p ∈ Z, p : ℕ) : ℝ) ≤ 4*W ∧
    ∃ c : ℕ, 0 < c ∧ e*(∏ p ∈ Z, p) = b+j*c ∧
      RegularPrimeSet B L τ C (coefficientPrimeSet B c))

theorem mem_numericAdditionClass {B L e j b d : ℕ} {τ C W : ℝ} {Z : Finset ℕ} :
    Z ∈ numericAdditionClass B L τ C e j b d W ↔
      Z ⊆ auxiliaryPrimes B ∧ Z.card = d ∧
        W ≤ (∏ p ∈ Z, p : ℕ) ∧ ((∏ p ∈ Z, p : ℕ) : ℝ) ≤ 4*W ∧
        ∃ c : ℕ, 0 < c ∧ e*(∏ p ∈ Z, p) = b+j*c ∧
          RegularPrimeSet B L τ C (coefficientPrimeSet B c) := by
  simp only [numericAdditionClass,mem_filter,mem_powerset]

noncomputable def additionProgressionWeight (B : ℕ) (g : ℝ)
    (e j b z₀ : ℕ) (c₀ : ℤ) (q : ℝ) (n : ℕ) : ℝ :=
  (∏ p ∈ primePrefix B g (auxiliaryPrimes B) \ additionExcludedPrimes B e b,
    residueWeight q 0 ((z₀ : ZMod p)+j*n)*residueWeight (1/2) 0 ((c₀ : ZMod p)+e*n))/
      ((z₀ : ℝ)+(j : ℝ)*n)

theorem additionProgressionWeight_nonneg {B e j b z₀ n : ℕ} {g q : ℝ} {c₀ : ℤ}
    (hq : 0 ≤ q) : 0 ≤ additionProgressionWeight B g e j b z₀ c₀ q n := by
  apply div_nonneg _ (by positivity)
  exact prod_nonneg (fun _ _ => mul_nonneg (residueWeight_nonneg _ _ hq)
    (residueWeight_nonneg _ _ (by norm_num)))


theorem numeric_addition_class_progression_bound {B L k e j b d z₀ : ℕ}
    {τ C W g q : ℝ} {c₀ : ℤ}
    (hB : 1 ≤ B) (hk : k ∈ Icc 1 L) (hg : g ≤ (k : ℝ)/L)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hprogress : ∀ z c : ℕ, e*z = b+j*c →
      z = z₀+j*(z/j) ∧ (c : ℤ) = c₀+(e : ℤ)*((z/j : ℕ) : ℤ)) :
    (∑ Z ∈ numericAdditionClass B L τ C e j b d W,
      (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ)) ≤
      (((1/2 : ℝ)/q)^d*Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2))*
        ∑ n ∈ Ico (additionIntervalLower W j) (additionIntervalUpper W j),
          additionProgressionWeight B g e j b z₀ c₀ q n := by
  let A := numericAdditionClass B L τ C e j b d W
  let f : Finset ℕ → ℕ := fun Z => (∏ p ∈ Z, p)/j
  let F := additionProgressionWeight B g e j b z₀ c₀ q
  let a := ((1/2 : ℝ)/q)^d*Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hf (Z : Finset ℕ) (hZ : Z ∈ A) : f Z ∈
      Ico (additionIntervalLower W j) (additionIntervalUpper W j) := by
    obtain ⟨_,_,hlo,hhi,_⟩ := mem_numericAdditionClass.mp hZ
    exact additionInterval_contains hlo hhi
  have hinj : Set.InjOn f (↑A : Set (Finset ℕ)) := by
    intro Z hZ V hV heq
    obtain ⟨hZ,_,_,_,c,_,hc,_⟩ := mem_numericAdditionClass.mp hZ
    obtain ⟨hV,_,_,_,a',_,ha',_⟩ := mem_numericAdditionClass.mp hV
    have hz := (hprogress _ _ hc).1
    have hv := (hprogress _ _ ha').1
    apply primeProduct_injective (auxiliaryPrimes_prime B) hZ hV
    calc
      _ = z₀+j*f Z := hz
      _ = z₀+j*f V := by rw [heq]
      _ = _ := hv.symm
  have hpoint (Z : Finset ℕ) (hZ : Z ∈ A) :
      (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ) ≤ a*F (f Z) := by
    obtain ⟨hZ,hd,_,_,c,hc0,hc,hreg⟩ := mem_numericAdditionClass.mp hZ
    obtain ⟨hz,hcq⟩ := hprogress _ _ hc
    let P := primePrefix B g (auxiliaryPrimes B) \ additionExcludedPrimes B e b
    have hP : P ⊆ primePrefix B ((k : ℝ)/L) (auxiliaryPrimes B) :=
      sdiff_subset.trans (primePrefix_exponent_mono hB hg _)
    have hmajor := regular_numeric_addition_majorant Z P hc0.ne' hk hreg hP
      (fun p hp => auxiliaryPrimes_prime B p (hZ hp)) hq.le hq1
    rw [hd] at hmajor
    have hprod (p : ℕ) : ((∏ r ∈ Z, r : ℕ) : ZMod p) =
        (z₀ : ZMod p)+j*(f Z : ℕ) := by
      have ht := congrArg (fun n : ℕ => (n : ZMod p)) hz
      simpa only [Nat.cast_add,Nat.cast_mul] using ht
    have hquot (p : ℕ) : (c : ZMod p) = (c₀ : ZMod p)+e*(f Z : ℕ) := by
      have ht := congrArg (fun x : ℤ => (x : ZMod p)) hcq
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using ht
    have hden : ((∏ p ∈ Z, p : ℕ) : ℝ) = (z₀ : ℝ)+(j : ℝ)*(f Z : ℕ) := by
      exact_mod_cast hz
    have heq : (1/2 : ℝ)^d = ((1/2 : ℝ)/q)^d*q^d := by
      rw [← mul_pow,div_mul_cancel₀ _ hq.ne']
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hmajor (show 0 ≤ ((1/2 : ℝ)/q)^d by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ ((∏ p ∈ Z, p : ℕ) : ℝ) by positivity)
    refine hdiv.trans_eq ?_
    dsimp only [a,F,additionProgressionWeight]
    simp_rw [hprod,hquot]
    rw [hden]
    dsimp only [P]
    ring
  calc
    _ ≤ ∑ Z ∈ A, a*F (f Z) := sum_le_sum hpoint
    _ = a*∑ Z ∈ A, F (f Z) := (mul_sum _ _ _).symm
    _ = a*∑ n ∈ A.image f, F n := by rw [sum_image hinj]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (by
        intro n hn
        obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hn
        exact hf Z hZ) (fun _ _ _ => additionProgressionWeight_nonneg hq.le)) ha

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/NumericAdditionBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology


theorem numeric_addition_class_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {κ g ε : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hg1 : g < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (L k : ℕ) (τ C : ℝ) (e j b d : ℕ) (q W : ℝ),
        k ∈ Icc 1 L → g ≤ (k : ℝ)/L →
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B → e.Coprime j →
        (e*b : ℕ) ≤ Real.exp (κ*B) → 0 < q → q ≤ 1 → 2*(j : ℝ) ≤ W →
        (∑ Z ∈ numericAdditionClass B L τ C e j b d W,
          (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ)) ≤
          (((1/2 : ℝ)/q)^d*Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2))*
            (K/(j : ℝ)*Real.exp ((-(3/2-q)*g+ε)*auxiliaryLogLength B)+
              4*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W) := by
  obtain ⟨K,hK,hbound⟩ := addition_window_harmonic_bound hFord hM hκ hg hg1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with B hB hB1
  intro L k τ C e j b d q W hk hgk he hb hj hcut hej hsize hq hq1 hW
  by_cases hne : (numericAdditionClass B L τ C e j b d W).Nonempty
  · obtain ⟨Z,hZ⟩ := hne
    obtain ⟨_,_,_,_,c,_,hc,_⟩ := mem_numericAdditionClass.mp hZ
    obtain ⟨z₀,c₀,_,hbase,hprogress⟩ := addition_equation_progression hj hej hc
    have hsum := numeric_addition_class_progression_bound hB1 hk hgk hq hq1 hprogress
      (τ := τ) (C := C) (d := d) (W := W)
    refine hsum.trans (mul_le_mul_of_nonneg_left
      (hB e j b z₀ c₀ q W he hb hj hcut hsize hbase hq.le hq1 hW) ?_)
    positivity
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne,sum_empty]
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hW0 : 0 < W := by linarith
    positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LowNumericAdditionClass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def lowNumericAdditionClass (B L : ℕ) (τ C : ℝ)
    (e j b d : ℕ) (W : ℝ) : Finset (Finset ℕ) :=
  (auxiliaryPrimes B).powerset.filter (fun Z => Z.card = d ∧
    W ≤ (∏ p ∈ Z, p : ℕ) ∧ ((∏ p ∈ Z, p : ℕ) : ℝ) ≤ 4*W ∧
    ∃ c : ℕ, 0 < c ∧ e*(∏ p ∈ Z, p)+j*c = b ∧
      RegularPrimeSet B L τ C (coefficientPrimeSet B c))

theorem mem_lowNumericAdditionClass {B L e j b d : ℕ} {τ C W : ℝ} {Z : Finset ℕ} :
    Z ∈ lowNumericAdditionClass B L τ C e j b d W ↔
      Z ⊆ auxiliaryPrimes B ∧ Z.card = d ∧
        W ≤ (∏ p ∈ Z, p : ℕ) ∧ ((∏ p ∈ Z, p : ℕ) : ℝ) ≤ 4*W ∧
        ∃ c : ℕ, 0 < c ∧ e*(∏ p ∈ Z, p)+j*c = b ∧
          RegularPrimeSet B L τ C (coefficientPrimeSet B c) := by
  simp only [lowNumericAdditionClass,mem_filter,mem_powerset]


theorem low_numeric_addition_class_progression_bound {B L k e j b d z₀ : ℕ}
    {τ C W g q : ℝ} {c₀ : ℤ}
    (hB : 1 ≤ B) (hk : k ∈ Icc 1 L) (hg : g ≤ (k : ℝ)/L)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hprogress : ∀ z c : ℕ, e*z+j*c = b →
      z = z₀+j*(z/j) ∧ (c : ℤ) = c₀-(e : ℤ)*((z/j : ℕ) : ℤ)) :
    (∑ Z ∈ lowNumericAdditionClass B L τ C e j b d W,
      (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ)) ≤
      (((1/2 : ℝ)/q)^d*Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2))*
        ∑ n ∈ Ico (additionIntervalLower W j) (additionIntervalUpper W j),
          lowAdditionProgressionWeight B g e j b z₀ c₀ q n := by
  let A := lowNumericAdditionClass B L τ C e j b d W
  let f : Finset ℕ → ℕ := fun Z => (∏ p ∈ Z, p)/j
  let F := lowAdditionProgressionWeight B g e j b z₀ c₀ q
  let a := ((1/2 : ℝ)/q)^d*Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hf (Z : Finset ℕ) (hZ : Z ∈ A) : f Z ∈
      Ico (additionIntervalLower W j) (additionIntervalUpper W j) := by
    obtain ⟨_,_,hlo,hhi,_⟩ := mem_lowNumericAdditionClass.mp hZ
    exact additionInterval_contains hlo hhi
  have hinj : Set.InjOn f (↑A : Set (Finset ℕ)) := by
    intro Z hZ V hV heq
    obtain ⟨hZ,_,_,_,c,_,hc,_⟩ := mem_lowNumericAdditionClass.mp hZ
    obtain ⟨hV,_,_,_,a',_,ha',_⟩ := mem_lowNumericAdditionClass.mp hV
    have hz := (hprogress _ _ hc).1
    have hv := (hprogress _ _ ha').1
    apply primeProduct_injective (auxiliaryPrimes_prime B) hZ hV
    calc
      _ = z₀+j*f Z := hz
      _ = z₀+j*f V := by rw [heq]
      _ = _ := hv.symm
  have hpoint (Z : Finset ℕ) (hZ : Z ∈ A) :
      (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ) ≤ a*F (f Z) := by
    obtain ⟨hZ,hd,_,_,c,hc0,hc,hreg⟩ := mem_lowNumericAdditionClass.mp hZ
    obtain ⟨hz,hcq⟩ := hprogress _ _ hc
    let P := primePrefix B g (auxiliaryPrimes B) \ additionExcludedPrimes B e b
    have hP : P ⊆ primePrefix B ((k : ℝ)/L) (auxiliaryPrimes B) :=
      sdiff_subset.trans (primePrefix_exponent_mono hB hg _)
    have hmajor := regular_numeric_addition_majorant Z P hc0.ne' hk hreg hP
      (fun p hp => auxiliaryPrimes_prime B p (hZ hp)) hq.le hq1
    rw [hd] at hmajor
    have hprod (p : ℕ) : ((∏ r ∈ Z, r : ℕ) : ZMod p) =
        (z₀ : ZMod p)+j*(f Z : ℕ) := by
      have ht := congrArg (fun n : ℕ => (n : ZMod p)) hz
      simpa only [Nat.cast_add,Nat.cast_mul] using ht
    have hquot (p : ℕ) : (c : ZMod p) = (c₀ : ZMod p)-e*(f Z : ℕ) := by
      have ht := congrArg (fun x : ℤ => (x : ZMod p)) hcq
      simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using ht
    have hden : ((∏ p ∈ Z, p : ℕ) : ℝ) = (z₀ : ℝ)+(j : ℝ)*(f Z : ℕ) := by
      exact_mod_cast hz
    have heq : (1/2 : ℝ)^d = ((1/2 : ℝ)/q)^d*q^d := by
      rw [← mul_pow,div_mul_cancel₀ _ hq.ne']
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hmajor (show 0 ≤ ((1/2 : ℝ)/q)^d by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ ((∏ p ∈ Z, p : ℕ) : ℝ) by positivity)
    refine hdiv.trans_eq ?_
    dsimp only [a,F,lowAdditionProgressionWeight]
    simp_rw [hprod,hquot]
    rw [hden]
    dsimp only [P]
    ring
  calc
    _ ≤ ∑ Z ∈ A, a*F (f Z) := sum_le_sum hpoint
    _ = a*∑ Z ∈ A, F (f Z) := (mul_sum _ _ _).symm
    _ = a*∑ n ∈ A.image f, F n := by rw [sum_image hinj]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (by
        intro n hn
        obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hn
        exact hf Z hZ) (fun _ _ _ => lowAdditionProgressionWeight_nonneg hq.le)) ha

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LowNumericAdditionBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology


theorem low_numeric_addition_class_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {κ g ε : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hg1 : g < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (L k : ℕ) (τ C : ℝ) (e j b d : ℕ) (q W : ℝ),
        k ∈ Icc 1 L → g ≤ (k : ℝ)/L →
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B → e.Coprime j →
        (e*b : ℕ) ≤ Real.exp (κ*B) → 0 < q → q ≤ 1 → 2*(j : ℝ) ≤ W →
        (∑ Z ∈ lowNumericAdditionClass B L τ C e j b d W,
          (1/2 : ℝ)^d/((∏ p ∈ Z, p : ℕ) : ℝ)) ≤
          (((1/2 : ℝ)/q)^d*Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2))*
            (K/(j : ℝ)*Real.exp ((-(3/2-q)*g+ε)*auxiliaryLogLength B)+
              4*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W) := by
  obtain ⟨K,hK,hbound⟩ := low_addition_window_harmonic_bound hFord hM hκ hg hg1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with B hB hB1
  intro L k τ C e j b d q W hk hgk he hb hj hcut hej hsize hq hq1 hW
  by_cases hne : (lowNumericAdditionClass B L τ C e j b d W).Nonempty
  · obtain ⟨Z,hZ⟩ := hne
    obtain ⟨_,_,_,_,c,_,hc,_⟩ := mem_lowNumericAdditionClass.mp hZ
    obtain ⟨z₀,c₀,_,hbase,hprogress⟩ := low_addition_equation_progression hj hej hc
    have hsum := low_numeric_addition_class_progression_bound hB1 hk hgk hq hq1 hprogress
      (τ := τ) (C := C) (d := d) (W := W)
    refine hsum.trans (mul_le_mul_of_nonneg_left
      (hB e j b z₀ c₀ q W he hb hj hcut hsize hbase hq.le hq1 hW) ?_)
    positivity
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne,sum_empty]
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hW0 : 0 < W := by linarith
    positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IteratedDifferencing.lean
Apache License 2.0.
-/

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/DiscreteFirstDerivative.lean
Apache License 2.0.
-/

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LogIntervalApproximation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical
open scoped Topology

noncomputable def logIntervalRamp (a b δ t : ℝ) : ℝ :=
  averagingRamp (Real.exp (-(b+δ))) (Real.exp (-b)) t -
    averagingRamp (Real.exp (-a)) (Real.exp (-(a-δ))) t

theorem logIntervalRamp_continuous (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (logIntervalRamp a b δ) := by
  exact ((averagingRamp_lipschitz (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b))).continuous).sub
    ((averagingRamp_lipschitz (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ)))).continuous)

theorem logIntervalRamp_eq_one {a b δ s : ℝ} (hδ : 0 < δ)
    (hs : s ∈ Set.Ioc a b) : logIntervalRamp a b δ (Real.exp (-s)) = 1 := by
  unfold logIntervalRamp
  rw [averagingRamp_one (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b))
    (Real.exp_le_exp.mpr (by linarith [hs.2])),
    averagingRamp_zero (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ)))
    (Real.exp_le_exp.mpr (by linarith [hs.1]))]
  ring

theorem logIntervalRamp_eq_zero_left {a b δ s : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hs : s ≤ a-δ) : logIntervalRamp a b δ (Real.exp (-s)) = 0 := by
  unfold logIntervalRamp
  rw [averagingRamp_one (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b))
    (Real.exp_le_exp.mpr (by linarith)),
    averagingRamp_one (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ)))
    (Real.exp_le_exp.mpr (by linarith))]
  ring

theorem logIntervalRamp_eq_zero_right {a b δ s : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hs : b+δ ≤ s) : logIntervalRamp a b δ (Real.exp (-s)) = 0 := by
  unfold logIntervalRamp
  rw [averagingRamp_zero (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b))
    (Real.exp_le_exp.mpr (by linarith)),
    averagingRamp_zero (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ)))
    (Real.exp_le_exp.mpr (by linarith))]
  ring

theorem logIntervalRamp_abs_le_one (a b t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |logIntervalRamp a b δ t| ≤ 1 := by
  have h₁ := averagingRamp_bounds (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b)) t
  have h₂ := averagingRamp_bounds (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ))) t
  exact abs_le.mpr ⟨by dsimp [logIntervalRamp]; linarith,
    by dsimp [logIntervalRamp]; linarith⟩

theorem logIntervalRamp_square_error {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (s : ℝ) :
    ((if s ∈ Set.Ioc a b then (1 : ℝ) else 0)-logIntervalRamp a b δ (Real.exp (-s)))^2 ≤
      (if s ∈ Set.Ioc (a-δ) a then (1 : ℝ) else 0) +
        (if s ∈ Set.Ioc b (b+δ) then (1 : ℝ) else 0) := by
  have ha := logIntervalRamp_abs_le_one a b (Real.exp (-s)) hδ
  have hsq : (logIntervalRamp a b δ (Real.exp (-s)))^2 ≤ 1 := by
    rcases abs_le.mp ha with ⟨hl,hu⟩
    nlinarith [sq_nonneg (logIntervalRamp a b δ (Real.exp (-s)))]
  by_cases hi : s ∈ Set.Ioc a b
  · rw [ite_eq_left hi,logIntervalRamp_eq_one hδ hi]
    simp only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  · rw [ite_eq_right hi]
    by_cases hl : s ≤ a-δ
    · rw [logIntervalRamp_eq_zero_left hab hδ hl]
      simp only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    · by_cases hr : b+δ ≤ s
      · rw [logIntervalRamp_eq_zero_right hab hδ hr]
        simp only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)]
        positivity
      · have hb : s ∈ Set.Ioc (a-δ) a ∨ s ∈ Set.Ioc b (b+δ) := by
          simp only [Set.mem_Ioc] at *
          by_cases hs : s ≤ a
          · exact Or.inl ⟨lt_of_not_ge hl,hs⟩
          · exact Or.inr ⟨lt_of_not_ge (fun h => hi ⟨lt_of_not_ge hs,h⟩),le_of_lt (lt_of_not_ge hr)⟩
        rcases hb with hb | hb
        · rw [ite_eq_left hb]
          split_ifs <;> nlinarith
        · rw [ite_eq_left hb]
          split_ifs <;> nlinarith

theorem interval_polynomial_approximation (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t-f t| < ε := by
  let K := Set.Icc (0 : ℝ) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact K)
  let F : C(K,ℝ) := ⟨fun x => f x,hf.domRestrict⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polynomialFunctions K) (polynomialFunctions_separatesPoints K) F F.continuous ε hε
  have hp : (g : C(K,ℝ)) ∈ Set.range (Polynomial.toContinuousMapOnAlgHom K) := by
    rw [← polynomialFunctions_coe]
    exact g.property
  obtain ⟨P,hP⟩ := hp
  refine ⟨P,fun t ht => ?_⟩
  have hh := hg ⟨t,ht⟩
  rw [← hP] at hh
  change ‖P.eval t-f t‖ < ε at hh
  simpa only [Real.norm_eq_abs] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LogIntervalSquareError.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem polynomial_log_interval_square_error {a b δ η D : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ)
    (P : Polynomial ℝ)
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t-logIntervalRamp a b δ t/D| ≤ η)
    {s : ℝ} (hs : 0 ≤ s) :
    ((if s ∈ Set.Ioc a b then (1 : ℝ)/D else 0)-P.eval (Real.exp (-s)))^2 ≤
      2/D^2*((if s ∈ Set.Ioc (a-δ) a then (1 : ℝ) else 0)+
        (if s ∈ Set.Ioc b (b+δ) then (1 : ℝ) else 0))+2*η^2 := by
  let r := logIntervalRamp a b δ (Real.exp (-s))
  let t := if s ∈ Set.Ioc a b then (1 : ℝ) else 0
  have he := logIntervalRamp_square_error hab hδ s
  change (t-r)^2 ≤ _ at he
  have hp := hP (Real.exp (-s)) ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  have hp' : (r/D-P.eval (Real.exp (-s)))^2 ≤ η^2 := by
    rcases abs_le.mp hp with ⟨hl,hu⟩
    change -η ≤ P.eval (Real.exp (-s))-r/D at hl
    change P.eval (Real.exp (-s))-r/D ≤ η at hu
    nlinarith [sq_nonneg (P.eval (Real.exp (-s))-r/D)]
  have he' := div_le_div_of_nonneg_right he (sq_nonneg D)
  have hsplit : (t/D-P.eval (Real.exp (-s)))^2 ≤
      2*((t-r)/D)^2+2*(r/D-P.eval (Real.exp (-s)))^2 := by
    rw [sub_div]
    nlinarith [sq_nonneg ((t/D-r/D)-(r/D-P.eval (Real.exp (-s))))]
  have ht : (if s ∈ Set.Ioc a b then (1 : ℝ)/D else 0) = t/D := by
    dsimp [t]
    split_ifs <;> simp
  rw [ht]
  rw [div_pow] at hsplit
  calc
    _ ≤ 2*(((if s ∈ Set.Ioc (a-δ) a then (1 : ℝ) else 0)+
        (if s ∈ Set.Ioc b (b+δ) then (1 : ℝ) else 0))/D^2)+2*η^2 :=
      hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left he' (by norm_num))
        (mul_le_mul_of_nonneg_left hp' (by norm_num)))
    _ = _ := by ring

end JointDickman

end OAI

end
