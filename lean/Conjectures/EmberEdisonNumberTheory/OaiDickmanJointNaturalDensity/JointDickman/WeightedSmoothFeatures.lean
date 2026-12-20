import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphEdgeSwap
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticKernelMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeKernelMeanBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedPolynomialBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmoothDyadicPartition
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeDigitCRT

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SmoothArithmeticMassBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem smooth_arithmetic_mass_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B → (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      T*geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun _ x y z => tensorCutoff x y z) (fun _ => 1) (fun _ => 1) ≤
        ε B+C*(T/j)*singularSeries j := by
  let w := tensorPowerFactor 0
  have hw (x : ℝ) : w x = tensorBoxBump x := by simp [w,tensorPowerFactor_apply]
  have hs : ∀ x, x ≤ 1/4 ∨ 17/4 < x → w x = 0 := tensorPowerFactor_support 0
  obtain ⟨c,hc,_,H,ε,hε,hbound⟩ := schwartz_arithmetic_feature_comparison hSD hSW hM hMP
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) ≤ 17/4)
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) ≤ 17/4)
    ht hη (by norm_num : (0 : ℝ) ≤ 1) w w w hs hs hs
  obtain ⟨m,hm,hcompare⟩ := hbound 1 (by norm_num)
  obtain ⟨D,L,hD,_,hden⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  let K₀ := (m : ℝ)^2*(2*((((1+Real.log (17/4)-Real.log (1/4))/t+1)*(D*1*1*1)))*
    (Real.log (17/4)-Real.log (1/4)+2))/channelMesh m
  have hlogs : Real.log (1/4) ≤ Real.log (17/4) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hwidth : 0 ≤ 1+Real.log (17/4)-Real.log (1/4) := by linarith
  have hwidth' : 0 ≤ Real.log (17/4)-Real.log (1/4)+2 := by linarith
  have hmesh := channelMesh_pos hm
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨1+K₀,by positivity,ε,hε,?_⟩
  filter_upwards [hcompare,hden,eventually_ge_atTop 1] with B hb hd hB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog
  let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
  let K := geometricWindowKernel m B t (Real.log (1/4)) (Real.log (17/4)) S
    (endpointSpatialWeight m B t (T/j) d w w w)
  let E := ∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
    primeCoarseKernel m B K x y
  let A := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => tensorCutoff x y z) (fun _ => 1) (fun _ => 1)
  have hdb : ∀ k ∈ S, |d k| ≤ D := by
    intro k hk
    apply hd.1
    apply (le_div_iff₀ (show (0 : ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
    nlinarith [(hlog k hk).1]
  have hwb (x : ℝ) : |w x| ≤ 1 := by
    rw [hw,abs_of_nonneg tensorBoxBump.nonneg]
    exact tensorBoxBump.le_one
  have hKb : ∀ x y, |primeCoarseKernel m B K x y| ≤ K₀ := by
    intro x y
    exact geometric_primeCoarseKernel_bound hm hB ht (by norm_num) (by norm_num)
      hD (by norm_num) (by norm_num) (by norm_num) S d w w w hdb hwb hwb hwb x y
  have hE : |E| ≤ K₀ := primeKernel_mean_abs_le B _ hKb
  have he := hb j Q hQ hscale hcut T hT hlag S hbox hlog
    (fun _ => 1) (by simp) (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  have hA : A = weightedGeometricArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
      (fun _ => 1) (fun _ => 1) (fun _ => 1) w w w := by
    calc
      A = geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
          (fun _ x y z => 1*w x*w y*w z) (fun _ => 1) (fun _ => 1) := by
        dsimp only [A]
        congr 1
        funext k x y z
        simp [hw,tensorCutoff]
      _ = _ := geometricSmoothArithmeticSum_separated B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun _ => 1) w w w (fun _ => 1) (fun _ => 1)
  have he' : T*|A-(singularSeries j/(j : ℝ))*E| ≤ ε B+(T/j)*singularSeries j := by
    simpa only [hA,d,K,E,mul_one,one_mul] using he
  have hSp := (singularSeries_bounds hMP j).1
  have hscalar : 0 ≤ singularSeries j/(j : ℝ) := div_nonneg hSp (Nat.cast_nonneg j)
  have hE' : (singularSeries j/(j : ℝ))*E ≤ (singularSeries j/(j : ℝ))*K₀ :=
    mul_le_mul_of_nonneg_left ((le_abs_self E).trans hE) hscalar
  have hlinear := le_abs_self (A-(singularSeries j/(j : ℝ))*E)
  have hdiff := mul_le_mul_of_nonneg_left hlinear hT.le
  have hlast := mul_le_mul_of_nonneg_left hE' hT.le
  change T*A ≤ _
  have hid : T*((singularSeries j/(j : ℝ))*K₀) = K₀*(T/j)*singularSeries j := by ring
  rw [hid] at hlast
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SmoothArithmeticFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem smooth_arithmetic_feature_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (F : (Fin 4 → ℝ) → ℝ) (hF : ContinuousOn F tensorParameterBox)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∀ δ : ℝ, 0 < δ → ∃ P : MvPolynomial (Fin 4) ℝ,
      ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ H m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B → (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ s : ℤ → ℝ, (∀ k ∈ S, |s k| ≤ 3) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*|geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => F ![x,y,z,s k]*tensorCutoff x y z) g h-
        (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
          fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
            g x*h y*polynomialPrimeKernel P m B j c H T t S s x y)| ≤
        ε B+δ*(T/j)*singularSeries j ∧
        ∀ x y, |polynomialPrimeKernel P m B j c H T t S s x y| ≤ C₀ := by
  obtain ⟨C,hC,ε₀,hε₀,hmass⟩ := smooth_arithmetic_mass_bound hSD hSW hM hMP ht hη
  intro δ hδ
  let α := δ/(2*(C+1))
  have hα : 0 < α := div_pos hδ (by positivity)
  obtain ⟨P,hP⟩ := smooth_arithmetic_tensor_approximation F hF hα
  obtain ⟨c,hc,H,ε₁,hε₁,hpoly⟩ := polynomial_arithmetic_feature_comparison
    hSD hSW hM hMP P ht hη
  obtain ⟨m,hm,hpolyB⟩ := hpoly (δ/2) (by positivity)
  obtain ⟨C₀,hC₀,hbounded⟩ := polynomialPrimeKernel_bounded hM hMP P m hm c
    (fun d => (hc d).1) H ht
  refine ⟨P,c,hc,H,m,hm,C₀,hC₀,fun B => α*ε₀ B+ε₁ B,?_,?_⟩
  · simpa using (hε₀.const_mul α).add hε₁
  filter_upwards [hmass,hpolyB,hbounded] with B hmassB hpolyB hkb
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog s hs g h hg hh
  let A := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => F ![x,y,z,s k]*tensorCutoff x y z) g h
  let Aₚ := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => MvPolynomial.eval ![x,y,z,s k] P*tensorCutoff x y z) g h
  let V := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => tensorCutoff x y z) (fun _ => 1) (fun _ => 1)
  let K := (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
    fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
      g x*h y*polynomialPrimeKernel P m B j c H T t S s x y)
  have hap : |A-Aₚ| ≤ α*V := hP B j _ _ _ _ T t S s hs g h hg hh
  have hvol : T*V ≤ ε₀ B+C*(T/j)*singularSeries j :=
    hmassB j Q hQ hscale hcut T hT hlag S hbox hlog
  have hp : T*|Aₚ-K| ≤ ε₁ B+(δ/2)*(T/j)*singularSeries j := by
    simpa only [Aₚ,K,tensorCutoff,mul_assoc] using
      hpolyB j Q hQ hscale hcut T hT hlag S hbox hlog s hs g h hg hh
  have happrox : T*|A-Aₚ| ≤ α*(ε₀ B+C*(T/j)*singularSeries j) := by
    calc
      _ ≤ T*(α*V) := mul_le_mul_of_nonneg_left hap hT.le
      _ = α*(T*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvol hα.le
  have hbudget : α*C+δ/2 ≤ δ := by
    have haC : α*C ≤ δ/2 := calc
      α*C ≤ α*(C+1) := mul_le_mul_of_nonneg_left (by linarith) hα.le
      _ = δ/2 := by dsimp [α]; field_simp
    linarith
  have hSp := (singularSeries_bounds hMP j).1
  have hbudget' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbudget (show 0 ≤ T/(j : ℝ) by positivity)) hSp
  constructor
  · change T*|A-K| ≤ _
    have htri := mul_le_mul_of_nonneg_left (abs_sub_le A Aₚ K) hT.le
    nlinarith
  · exact hkb j T S (fun k hk => (hlog k hk).1) s hs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/HighBinPrimeWeight.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

 theorem highBinPrimeWeight {J k : ℕ} (hJ : 2 ≤ J) {x : ℝ} (hx : 1 ≤ x)
    {p : ℕ} (hp : p ∈ largePrimeSet x (x^((1 : ℝ)/J))) :
    primeBinWeight J (highBinZeroWeight J k) x p =
      if x^((k : ℝ)/J) < p then 0 else 1 := by
  classical
  obtain ⟨i,hi,huniq⟩ := largePrime_has_unique_bin hx hJ hp
  have hw : primeBinWeight J (highBinZeroWeight J k) x p = highBinZeroWeight J k i := by
    unfold primeBinWeight
    rw [prod_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hj : p ∉ primeBin x J (j.val+1) := fun hj => hji (huniq j hj)
      simp [hj]
    · simp
  rw [hw, highBinZeroWeight]
  obtain ⟨_,hpl,hpu⟩ := (mem_primeBin_iff (zero_le_one.trans hx) J (i.val+1) p).mp hi
  have hJr : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have he : k ≤ i.val+1 ↔ x^((k : ℝ)/J) < p := by
    constructor
    · intro hki
      have hh : (k : ℝ)/J ≤ (i.val+1 : ℕ)/J :=
        div_le_div_of_nonneg_right (by exact_mod_cast hki) hJr.le
      exact (Real.rpow_le_rpow_of_exponent_le hx hh).trans_lt hpl
    · intro hkp
      by_contra hk
      have hh : (((i.val+1 : ℕ) : ℝ)+1)/J ≤ (k : ℝ)/J := by
        apply div_le_div_of_nonneg_right _ hJr.le
        exact_mod_cast (show i.val+1+1 ≤ k by omega)
      exact (not_lt_of_ge (hpu.trans (Real.rpow_le_rpow_of_exponent_le hx hh))) hkp
  simp only [he]

 theorem largePrimeSet_cutoff_subset {J k : ℕ} (_hJ : 0 < J) (hk : 0 < k)
    {x : ℝ} (hx : 1 ≤ x) :
    largePrimeSet x (x^((k : ℝ)/J)) ⊆ largePrimeSet x (x^((1 : ℝ)/J)) := by
  have hr : (1 : ℝ)/J ≤ (k : ℝ)/J := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg J)
    exact_mod_cast hk
  intro p hp
  obtain ⟨hp,hpc⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,(Real.rpow_le_rpow_of_exponent_le hx hr).trans_lt hpc⟩

 theorem highBinPrimeDegree {J k : ℕ} (hJ : 2 ≤ J) (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x)
    (N h : ℕ) :
    primeGeneratingDegree (largePrimeSet x (x^((1 : ℝ)/J)))
      (primeBinWeight J (highBinZeroWeight J k) x) N h =
    primeGeneratingDegree (largePrimeSet x (x^((k : ℝ)/J))) (fun _ => 0) N h := by
  have hsub := largePrimeSet_cutoff_subset (by omega : 0 < J) hk hx
  rw [primeGeneratingDegree_restrict _ _ hsub]
  · apply primeGeneratingDegree_congr
    intro p hp
    rw [highBinPrimeWeight hJ hx (hsub hp)]
    exact ite_eq_left (mem_filter.mp hp).2
  · intro p hp hpQ
    rw [highBinPrimeWeight hJ hx hp]
    apply ite_eq_right
    intro hpc
    exact hpQ (mem_filter.mpr ⟨(mem_filter.mp hp).1,hpc⟩)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/BinGeneratingDickman.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Erdos970.NumberTheoryLean
open scoped Topology

 theorem highBinGenerating_eq_dickman {J k : ℕ} (hJ : 2 ≤ J) (hk : 0 < k) (hkJ : k < J) :
    binGeneratingLimit J (highBinZeroWeight J k) = Dickman.rho (1/((k : ℝ)/J)) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < (k : ℝ)/J := div_pos hkr hJr
  have hc1 : (k : ℝ)/J < 1 := (div_lt_one hJr).mpr (by exact_mod_cast hkJ)
  have hd (h : ℕ) : Tendsto (fun x =>
      primeGeneratingDegree (largePrimeSet x (x^((1 : ℝ)/J)))
        (primeBinWeight J (highBinZeroWeight J k) x) ⌊x⌋₊ h)
      atTop (𝓝 ((-1 : ℝ)^h*logarithmicSimplex h ((k : ℝ)/J))) := by
    cases h with
    | zero =>
      simp only [pow_zero, logarithmicSimplex_zero, mul_one]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact (primeGeneratingDegree_zero _ _ (Nat.floor_pos.mpr hx)).symm
    | succ n =>
      apply (primeAvoidanceDegree_tendsto hc hc1 n).congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact (highBinPrimeDegree hJ hk hx ⌊x⌋₊ (n+1)).symm
  have ht := tendsto_finsetSum (range (J+1)) (fun h _ => hd h)
  have hm : Tendsto (fun x => primeGeneratingModel (largePrimeSet x (x^((1 : ℝ)/J)))
      (primeBinWeight J (highBinZeroWeight J k) x) ⌊x⌋₊)
      atTop (𝓝 (logarithmicAvoidance J ((k : ℝ)/J))) := by
    apply ht.congr'
    filter_upwards [bounded_largePrimeSubsets_eventually J (by omega : 0 < J) 1,
      eventually_ge_atTop (1 : ℝ)] with x hcard hx
    rw [one_mul, allLargeBinPrimes_eq_largePrimeSet J (zero_le_one.trans hx)] at hcard
    exact (primeGeneratingModel_sum_degree _ _ _ J hcard).symm
  have hp := primeGeneratingModel_bin_tendsto hJ (highBinZeroWeight J k) zero_lt_one
  simp only [one_mul] at hp
  rw [tendsto_nhds_unique hp hm]
  apply logarithmicAvoidance_eq_dickman J hc
  rw [one_div_div]
  apply (div_le_iff₀ hkr).mpr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [hJr.le]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/FiniteBinDistributionDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

 theorem finiteBinDistributionInput : PublishedInputs.FiniteBinDistributionInput := by
  intro J hJ
  obtain ⟨ν,hν0,hν1,hνlim⟩ := finiteBinStateDistribution J hJ
  refine ⟨ν,hν0,hν1,hνlim,?_⟩
  intro k hk hkJ
  rw [highBinMarginal_eq_generating hJ ν (hνlim 1 zero_lt_one) k,
    highBinGenerating_eq_dickman hJ hk hkJ]
  have hc : 0 < (k : ℝ)/J := div_pos (by exact_mod_cast hk)
    (by exact_mod_cast (show 0 < J by omega))
  simp only [dickmanCDF, not_le.mpr hc, ite_false]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeDigitAverages.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs Classical

theorem uniformZModMass_sum (p : ℕ) [NeZero p] :
    (∑ _ : ZMod p, (1 : ℝ)/p) = 1 := by
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

theorem primeDigitMass_sum (B : ℕ) [∀ p : auxiliaryPrimes B, NeZero p.val] :
    (∑ r, primeDigitMass B r) = 1 :=
  finiteProductMass_sum _ (fun p => uniformZModMass_sum p.val)

noncomputable def residuePrimePatterns {B M : ℕ}
    (r : ∀ p : auxiliaryPrimes B, ZMod p.val) : BlockPrimePatterns B M :=
  fun p => blockPrimeHit M p.val (r p)

theorem residuePrimePatterns_arithmetic (B M u : ℕ) :
    residuePrimePatterns (M := M) (arithmeticFirstDigits B u) = arithmeticPrimePatterns B M u := by
  funext p
  let : NeZero p.val := ⟨(auxiliaryPrimes_prime B p.val p.property).ne_zero⟩
  simp only [residuePrimePatterns,arithmeticFirstDigits,primeDigits_first,arithmeticPrimePatterns]

theorem prime_square_crt_average (B : ℕ) [∀ p : auxiliaryPrimes B, NeZero p.val]
    (F : (∀ p : auxiliaryPrimes B, ZMod p.val) →
      (∀ p : auxiliaryPrimes B, ZMod p.val) → ℝ) :
    (∑ u ∈ range (∏ p ∈ auxiliaryPrimes B, p^2),
      F (arithmeticFirstDigits B u) (arithmeticSecondDigits B u)) /
        (∏ p ∈ auxiliaryPrimes B, (p : ℝ)^2) =
      finiteExpectation (primeDigitMass B)
        (fun r => finiteExpectation (primeDigitMass B) (F r)) := by
  trans (∑ r, ∑ t, F r t)/(∏ p ∈ auxiliaryPrimes B, (p : ℝ)^2)
  · exact prime_square_crt_digits (auxiliaryPrimes B) (auxiliaryPrimes_prime B) F
  · have hw (r : ∀ p : auxiliaryPrimes B, ZMod p.val) :
        primeDigitMass B r = 1/(∏ p ∈ auxiliaryPrimes B, (p : ℝ)) := by
      simp only [primeDigitMass,finiteProductMass,prod_div_distrib,prod_const_one]
      rw [(auxiliaryPrimes B).prod_coe_sort]
    have hsq : (∏ p ∈ auxiliaryPrimes B, (p : ℝ)^2) =
        (∏ p ∈ auxiliaryPrimes B, (p : ℝ))^2 := prod_pow _ _ _
    simp only [finiteExpectation,hw,hsq]
    simp_rw [mul_sum,one_div_mul_eq_div,div_div]
    rw [sum_div]
    apply sum_congr rfl
    intro r _
    rw [sum_div]
    congr 1
    funext t
    ring

theorem primeDigit_conditional_bound {B M : ℕ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (F : BlockPrimePatterns B M → (∀ p : auxiliaryPrimes B, ZMod p.val) → ℝ)
    {K : ℝ} (hF : ∀ H, finiteExpectation (conditionalResidueMass H) (F H) ≤ K) :
    finiteExpectation (primeDigitMass B) (fun r => F (residuePrimePatterns r) r) ≤ K := by
  let a := fun p : auxiliaryPrimes B => uniformImageMass (blockPrimeHit M p.val)
  have ha (p : auxiliaryPrimes B) : (∑ H, a p H) = 1 := by
    simp only [a,uniformImageMass_eq_push,finitePushMass_sum]
    simpa only [ZMod.card] using uniformZModMass_sum p.val
  have han : ∀ H, 0 ≤ finiteProductMass a H := by
    apply finiteProductMass_nonneg
    intro p H
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd := total_uniform_product_disintegration
    (fun p : auxiliaryPrimes B => blockPrimeHit M p.val) F
  simp only [ZMod.card] at hd
  change finiteExpectation (primeDigitMass B) (fun r => F (residuePrimePatterns r) r) =
    finiteExpectation (finiteProductMass a)
      (fun H => finiteExpectation (conditionalResidueMass H) (F H)) at hd
  rw [hd]
  exact (finiteExpectation_mono _ han hF).trans_eq
    (finiteExpectation_const _ (finiteProductMass_sum a ha) K)

theorem adaptive_masked_coefficient_probability {B L T H M N : ℕ} {τ C : ℝ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B)
    (hsize : ∀ p ∈ auxiliaryPrimes B, M < p)
    (hhalf : ∀ p ∈ auxiliaryPrimes B, 2*M ≤ p)
    (I : BlockPrimePatterns B M → Finset (BlockCandidateIndex M))
    (he : ∀ S e, e ∈ I S → BlockCandidateAdmissible B L T H τ C e)
    (hcard : ∀ S, (I S).card ≤ N) :
    finiteProbability (primeDigitMass B) (fun r =>
      MaskedCoefficientEvent (I (residuePrimePatterns r)) (residuePrimePatterns r) r) ≤
      24*(N : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
  rw [finiteProbability_eq_indicator_mean]
  apply primeDigit_conditional_bound (fun S r => if MaskedCoefficientEvent (I S) S r then 1 else 0)
  intro S
  have h := masked_coefficient_event_bound hB hT hM hP (I S) (he S) hsize hhalf S
  rw [finiteProbability_eq_indicator_mean] at h
  exact h.trans (by gcongr; exact_mod_cast hcard S)

theorem adaptive_coefficient_digit_probability {B L T H M N : ℕ} {τ C : ℝ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B)
    (I : (∀ p : auxiliaryPrimes B, ZMod p.val) → Finset (BlockCandidateIndex M))
    (he : ∀ r e, e ∈ I r → BlockCandidateAdmissible B L T H τ C e)
    (hcard : ∀ r, (I r).card ≤ N) :
    finiteExpectation (primeDigitMass B) (fun r =>
      finiteProbability (primeDigitMass B) (CoefficientDigitEvent B (I r) r)) ≤
      12*(N : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
  have hpoint r := (coefficient_digit_event_bound hB hT hM hP (I r) (he r) r).trans
    (show 12*((I r).card : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) ≤
      12*(N : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) by
        gcongr; exact_mod_cast hcard r)
  exact (finiteExpectation_mono _ (primeDigitMass_nonneg B) hpoint).trans_eq
    (finiteExpectation_const _ (primeDigitMass_sum B) _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/GrowingPrimeSamples.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

lemma prime_block_reciprocal_mass (M : ℕ) (hM : 0 < M) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (M:ℝ)/3 ≤ (p:ℝ) ∧ p ≤ M)
    (f : ℕ → ℂ) (hf : OneBounded f) :
    (∑ p ∈ P, ‖f p/(p:ℂ)‖^2) ≤ 9/(M:ℝ) := by
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hcard : (P.card:ℝ) ≤ M := by
    have hs : P ⊆ Icc 1 M := fun p hp => mem_Icc.mpr ⟨(hP p hp).1.pos,(hP p hp).2.2⟩
    have hh := card_le_card hs
    simpa using (show (P.card:ℝ) ≤ ((Icc 1 M).card:ℝ) by exact_mod_cast hh)
  calc
    _ ≤ ∑ _p ∈ P, (3/(M:ℝ))^2 := by
      apply sum_le_sum
      intro p hp
      have hpr : 0 < (p:ℝ) := by exact_mod_cast (hP p hp).1.pos
      rw [norm_div,Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      apply (div_le_div_of_nonneg_right (hf p (hP p hp).1.pos) hpr.le).trans
      apply (div_le_div_iff₀ hpr hMr).mpr
      linarith [(hP p hp).2.1]
    _ = (P.card:ℝ)*(3/(M:ℝ))^2 := by simp
    _ ≤ (M:ℝ)*(3/(M:ℝ))^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = 9/(M:ℝ) := by field_simp; norm_num


theorem growing_prime_samples : ∀ᶠ X : ℝ in atTop,
    ∀ M : ℕ, 2 ≤ M → 1 ≤ Real.log (M:ℝ) →
      (Real.log X)^100 ≤ (M:ℝ) → (M:ℝ) ≤ X^(1/100:ℝ) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (M:ℝ)/3 ≤ (p:ℝ) ∧ p ≤ M) →
      ∀ f : ℕ → ℂ, OneBounded f → ∀ V : ℝ, 0 < V → (M:ℝ)^(-1/6:ℝ) ≤ V →
      ∀ U : Finset ℝ, (∀ t ∈ U, |t| ≤ X) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U, V ≤ ‖mrtExponentialPolynomial P (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t‖) → (U.card:ℝ) ≤ X^(5/12:ℝ) := by
  filter_upwards [subsquare_prime_samples,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 3),eventually_ge_atTop 1]
    with X hX hlogX hX1
  intro M hM hlogM hlarge hscale P hP f hf V hV hMV U hU hsep hlargeU
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  obtain ⟨hlo,hhi,hr⟩ := growingPrimeMoment_bounds hX1 hlogM hM0
  apply hX M (growingPrimeMoment X M) hM hlo hhi hscale P
    (fun p => f p/(p:ℂ)) (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.2)
    X V (by linarith) le_rfl hV _ U hU hsep hlargeU
  exact growing_moment_mass hlogX hM0 hlarge hr hMV
    (prime_block_reciprocal_mass M (by omega) P hP f hf)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/WeightedSmoothFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem weighted_smooth_arithmetic_feature_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (F : (Fin 4 → ℝ) → ℝ) (hF : ContinuousOn F tensorParameterBox)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∀ δ : ℝ, 0 < δ → ∃ P : MvPolynomial (Fin 4) ℝ,
      ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ H m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B → (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ s : ℤ → ℝ, (∀ k ∈ S, |s k| ≤ 3) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ 1) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*|geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => r k*(F ![x,y,z,s k]*tensorCutoff x y z)) g h-
        (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
          fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
            g x*h y*weightedPolynomialPrimeKernel P m B j c H T t S s r x y)| ≤
        ε B+δ*(T/j)*singularSeries j ∧
        ∀ x y, |weightedPolynomialPrimeKernel P m B j c H T t S s r x y| ≤ C₀ := by
  obtain ⟨C,hC,ε₀,hε₀,hmass⟩ := smooth_arithmetic_mass_bound hSD hSW hM hMP ht hη
  intro δ hδ
  let α := δ/(2*(C+1))
  have hα : 0 < α := div_pos hδ (by positivity)
  obtain ⟨P,hP⟩ := weighted_smooth_tensor_approximation F hF hα
  obtain ⟨c,hc,H,ε₁,hε₁,hpoly⟩ := weighted_polynomial_arithmetic_feature_comparison
    hSD hSW hM hMP P ht hη
  obtain ⟨m,hm,hpolyB⟩ := hpoly (δ/2) (by positivity)
  obtain ⟨C₀,hC₀,hbounded⟩ := weightedPolynomialPrimeKernel_bounded hM hMP P m hm c
    (fun d => (hc d).1) H ht
  refine ⟨P,c,hc,H,m,hm,C₀,hC₀,fun B => α*ε₀ B+ε₁ B,?_,?_⟩
  · simpa using (hε₀.const_mul α).add hε₁
  filter_upwards [hmass,hpolyB,hbounded] with B hmassB hpolyB hkb
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog s hs r hr g h hg hh
  let A := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => r k*(F ![x,y,z,s k]*tensorCutoff x y z)) g h
  let Aₚ := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => r k*(MvPolynomial.eval ![x,y,z,s k] P*tensorCutoff x y z)) g h
  let V := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => tensorCutoff x y z) (fun _ => 1) (fun _ => 1)
  let K := (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
    fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
      g x*h y*weightedPolynomialPrimeKernel P m B j c H T t S s r x y)
  have hap : |A-Aₚ| ≤ α*V := hP B j _ _ _ _ T t S s hs r hr g h hg hh
  have hvol : T*V ≤ ε₀ B+C*(T/j)*singularSeries j :=
    hmassB j Q hQ hscale hcut T hT hlag S hbox hlog
  have hp : T*|Aₚ-K| ≤ ε₁ B+(δ/2)*(T/j)*singularSeries j := by
    simpa only [Aₚ,K,tensorCutoff,mul_assoc] using
      hpolyB j Q hQ hscale hcut T hT hlag S hbox hlog s hs r hr g h hg hh
  have happrox : T*|A-Aₚ| ≤ α*(ε₀ B+C*(T/j)*singularSeries j) := by
    calc
      _ ≤ T*(α*V) := mul_le_mul_of_nonneg_left hap hT.le
      _ = α*(T*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvol hα.le
  have hbudget : α*C+δ/2 ≤ δ := by
    have haC : α*C ≤ δ/2 := calc
      α*C ≤ α*(C+1) := mul_le_mul_of_nonneg_left (by linarith) hα.le
      _ = δ/2 := by dsimp [α]; field_simp
    linarith
  have hSp := (singularSeries_bounds hMP j).1
  have hbudget' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbudget (show 0 ≤ T/(j : ℝ) by positivity)) hSp
  constructor
  · change T*|A-K| ≤ _
    have htri := mul_le_mul_of_nonneg_left (abs_sub_le A Aₚ K) hT.le
    nlinarith
  · exact hkb j T S (fun k hk => (hlog k hk).1) s hs r hr

end JointDickman

end OAI

end
