import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateAdditionClasses
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionScaleDichotomy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AmplificationTensorProfile
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateMultiplicityAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def tiltedCandidatePairCount (B L T H : ℕ) (τ C : ℝ)
    {M : ℕ} (i t : Fin M) (A D : Finset ℕ) : ℝ :=
  regularTiltAverage B L τ C A (fun U => regularTiltAverage B L τ C D (fun V =>
    ((candidatePairRepresentations B L T H τ C i t (A ∪ U) (D ∪ V)).card : ℝ)))


theorem tiltedCandidatePairCount_le_classes
    {B L T H M : ℕ} {τ C K : ℝ} (hB : 5 ≤ B) (hL : 3 ≤ L)
    (hT : (T : ℝ) ≤ Real.exp B) (i t : Fin M) (A D : Finset ℕ)
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) (hK : 0 ≤ K)
    (hsmall : ∀ U V : Finset ℕ, RegularPrimeSet B L τ C U → RegularPrimeSet B L τ C V →
      ((smallCandidateAlternatives B L T H τ C i t A D U V).card : ℝ) ≤ K) :
    tiltedCandidatePairCount B L T H τ C i t A D ≤ K +
      ∑ k ∈ Icc 4 L,
        (regularTiltAverage B L τ C D (fun V =>
          tiltedAllLargeLowPairCount B L k (t.val-i.val) τ C (1/(L : ℝ)) A D V) +
        regularTiltAverage B L τ C A (fun U =>
          tiltedAllLargeHighPairCount B L k (t.val-i.val) τ C (1/(L : ℝ)) D A U)) := by
  let small := fun U V => ((smallCandidateAlternatives B L T H τ C i t A D U V).card : ℝ)
  let lo := fun k U V => ((allLargeLowAlternativePairs B L k (t.val-i.val) τ C (1/(L : ℝ)) A U D V).card : ℝ)
  let hi := fun k U V => ((allLargeHighAlternativePairs B L k (t.val-i.val) τ C (1/(L : ℝ)) D V A U).card : ℝ)
  have hpoint (U : Finset ℕ) (hU : U ∈ (auxiliaryPrimes B \ A).powerset)
      (V : Finset ℕ) (hV : V ∈ (auxiliaryPrimes B \ D).powerset) :
      ((candidatePairRepresentations B L T H τ C i t (A ∪ U) (D ∪ V)).card : ℝ) ≤
        small U V+∑ k ∈ Icc 4 L, (lo k U V+hi k U V) := by
    dsimp only [small,lo,hi]
    exact_mod_cast candidatePairRepresentations_card_le_addition_classes (H := H) (τ := τ) (C := C) hB hL hT i t A D U V
      hA hD ((mem_powerset.mp hU).trans sdiff_subset) ((mem_powerset.mp hV).trans sdiff_subset)
  calc
    _ ≤ regularTiltAverage B L τ C A (fun U => regularTiltAverage B L τ C D
        (fun V => small U V+∑ k ∈ Icc 4 L, (lo k U V+hi k U V))) := by
      apply regularTiltAverage_mono
      intro U hU _
      apply regularTiltAverage_mono
      intro V hV _
      exact hpoint U hU V hV
    _ = regularTiltAverage B L τ C A (fun U => regularTiltAverage B L τ C D (small U)) +
        ∑ k ∈ Icc 4 L,
          (regularTiltAverage B L τ C A (fun U => regularTiltAverage B L τ C D (lo k U)) +
          regularTiltAverage B L τ C A (fun U => regularTiltAverage B L τ C D (hi k U))) := by
      let avgA := regularTiltAverage B L τ C A
      let avgD := regularTiltAverage B L τ C D
      let indices := Icc 4 L
      let pair := fun k U V => lo k U V + hi k U V
      have inner (U : Finset ℕ) :
          avgD (fun V => small U V + ∑ k ∈ indices, pair k U V) =
            avgD (small U) + ∑ k ∈ indices, avgD (pair k U) :=
        (regularTiltAverage_add B L τ C D (small U) _).trans
          (congrArg (fun z : ℝ => avgD (small U) + z)
            (regularTiltAverage_sum B L τ C D indices (fun k V => pair k U V)))
      have splitPair (k : ℕ) (U : Finset ℕ) :
          avgD (pair k U) = avgD (lo k U) + avgD (hi k U) :=
        regularTiltAverage_add B L τ C D (lo k U) (hi k U)
      calc
        _ = avgA (fun U => avgD (small U) + ∑ k ∈ indices, avgD (pair k U)) :=
          congrArg avgA (funext inner)
        _ = avgA (fun U => avgD (small U)) +
            avgA (fun U => ∑ k ∈ indices, avgD (pair k U)) :=
          regularTiltAverage_add B L τ C A _ _
        _ = avgA (fun U => avgD (small U)) +
            ∑ k ∈ indices, avgA (fun U => avgD (pair k U)) :=
          congrArg (fun z : ℝ => avgA (fun U => avgD (small U)) + z)
            (regularTiltAverage_sum B L τ C A indices (fun k U => avgD (pair k U)))
        _ = _ := by
          apply congrArg (fun z : ℝ => avgA (fun U => avgD (small U)) + z)
          apply sum_congr rfl
          intro k _
          exact (congrArg avgA (funext (splitPair k))).trans
            (regularTiltAverage_add B L τ C A _ _)
    _ ≤ K+∑ k ∈ Icc 4 L,
          (regularTiltAverage B L τ C A (fun U => regularTiltAverage B L τ C D (lo k U)) +
          regularTiltAverage B L τ C A (fun U => regularTiltAverage B L τ C D (hi k U))) := by
      apply add_le_add _ le_rfl
      apply regularTiltAverage_bound hK
      intro U _ hUr
      apply regularTiltAverage_bound hK
      intro V _ hVr
      exact hsmall U V hUr hVr
    _ = _ := by
      refine congrArg (fun total : ℝ => K + total) ?_
      apply sum_congr rfl
      intro k _
      rw [regularTiltAverage_comm B L τ C A D (lo k)] <;> rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricDyadicPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def dyadicBoxIndices (L U : ℕ) : Finset ℤ :=
  (Ico L U).image (fun k => ((k+1 : ℕ) : ℤ))

theorem exp_nat_log_two (k : ℕ) : Real.exp ((k : ℝ)*Real.log 2) = (2 : ℝ)^k := by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem geometric_dyadic_partition {L U : ℕ} (hLU : L ≤ U) (z : ℝ)
    (hlo : 2 ≤ z/(2 : ℝ)^L) (hhi : z/(2 : ℝ)^U ≤ 1) :
    (∑ k ∈ dyadicBoxIndices L U, dyadicPartitionWeight (z/Real.exp ((k : ℝ)*Real.log 2))) = 1 := by
  classical
  rw [dyadicBoxIndices,sum_image]
  · simpa only [Int.cast_natCast,exp_nat_log_two] using dyadicPartition_sum hLU z hlo hhi
  · intro a _ b _ h
    exact Nat.add_right_cancel (Int.ofNat_inj.mp h)

theorem amplificationBoxWeight_normalized (B : ℕ) {T N c : ℝ}
    (hT : 0 < T) (hN : 0 < N) (hc : 0 < c) (a b : ℝ) :
    amplificationBoxWeight B (Real.log (N/T)/B) (a/N) (b/N) (c/(N/T)) =
      amplificationBump (Real.log c/B)*amplificationBump (a/(T*c))*
        amplificationBump (b/(T*c))*dyadicPartitionWeight (c/(N/T)) := by
  have hX := div_pos hN hT
  have hlog : Real.log (N/T)/B+Real.log (c/(N/T))/B = Real.log c/B := by
    rw [Real.log_div hc.ne' hX.ne']
    ring
  have ha : (a/N)/(c/(N/T)) = a/(T*c) := by field_simp
  have hb : (b/N)/(c/(N/T)) = b/(T*c) := by field_simp
  simp only [amplificationBoxWeight,amplificationSpatialProfile,hlog,ha,hb]
  ring

theorem amplificationBoxWeight_dyadic_sum (B : ℕ) {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (a b : ℝ) {L U : ℕ} (hLU : L ≤ U)
    (hlo : 2 ≤ (c*T)/(2 : ℝ)^L) (hhi : (c*T)/(2 : ℝ)^U ≤ 1) :
    (∑ k ∈ dyadicBoxIndices L U,
      amplificationBoxWeight B (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B)
        (a/Real.exp ((k : ℝ)*Real.log 2)) (b/Real.exp ((k : ℝ)*Real.log 2))
        (c/(Real.exp ((k : ℝ)*Real.log 2)/T))) =
      amplificationBump (Real.log c/B)*amplificationBump (a/(T*c))*
        amplificationBump (b/(T*c)) := by
  simp_rw [amplificationBoxWeight_normalized B hT (Real.exp_pos _) hc a b,
    div_div_eq_mul_div]
  rw [← mul_sum,geometric_dyadic_partition hLU (c*T) hlo hhi,mul_one]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationBoxSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem mem_tensor_interval_of_ratio {n : ℕ} {N : ℝ} (hN : 0 < N)
    (hn : (n : ℝ)/N ∈ Set.Icc (1/2 : ℝ) 4) :
    n ∈ Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊ := by
  have hlo := (le_div_iff₀ hN).mp hn.1
  have hhi := (div_le_iff₀ hN).mp hn.2
  apply mem_Ioc.mpr
  constructor
  · apply (Nat.floor_lt (show 0 ≤ (1/4 : ℝ)*N by positivity)).mpr
    nlinarith
  · apply (Nat.le_floor_iff (show 0 ≤ (17/4 : ℝ)*N by positivity)).mpr
    nlinarith

theorem amplificationBoxWeight_integer_support (B : ℕ) {T N : ℝ}
    (hT : 0 < T) (hN : 0 < N) (s : ℝ) (a b c : ℕ)
    (hw : amplificationBoxWeight B s (a/N) (b/N) (c/(N/T)) ≠ 0) :
    c ∈ Ioc ⌊(1/4 : ℝ)*(N/T)⌋₊ ⌊(17/4 : ℝ)*(N/T)⌋₊ ∧
    a ∈ Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊ ∧
    b ∈ Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊ := by
  obtain ⟨ha,hb,hc⟩ := amplificationSpatialProfile_support (right_ne_zero_of_mul hw)
  exact ⟨mem_tensor_interval_of_ratio (div_pos hN hT) ⟨hc.1,hc.2.trans (by norm_num)⟩,
    mem_tensor_interval_of_ratio hN ha,mem_tensor_interval_of_ratio hN hb⟩

noncomputable def amplificationArithmeticTerm (B j : ℕ) (T : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ) : ℝ :=
  if a = b+j*c then
    signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
    signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
    coefficientWeight B c*
    (amplificationBump (Real.log c/B)*amplificationBump (a/(T*c))*amplificationBump (b/(T*c)))
  else 0

noncomputable def amplificationBoxTerm (B j : ℕ) (T N : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ) : ℝ :=
  if a = b+j*c then
    signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
    signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
    coefficientWeight B c*
    amplificationBoxWeight B (Real.log (N/T)/B) (a/N) (b/N) (c/(N/T))
  else 0

theorem amplificationBoxTerm_support (B j : ℕ) {T N : ℝ} (hT : 0 < T) (hN : 0 < N)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ)
    (hf : amplificationBoxTerm B j T N g h c b a ≠ 0) :
    c ∈ Ioc ⌊(1/4 : ℝ)*(N/T)⌋₊ ⌊(17/4 : ℝ)*(N/T)⌋₊ ∧
    b ∈ Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊ ∧
    a ∈ Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊ := by
  have hw : amplificationBoxWeight B (Real.log (N/T)/B) (a/N) (b/N) (c/(N/T)) ≠ 0 := by
    intro hz
    apply hf
    simp only [amplificationBoxTerm,hz,mul_zero,ite_self]
  obtain ⟨hc,ha,hb⟩ := amplificationBoxWeight_integer_support B hT hN _ a b c hw
  exact ⟨hc,hb,ha⟩

theorem amplificationBoxTerm_eq (B j : ℕ) {T N : ℝ} (hT : 0 < T) (hN : 0 < N)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ) :
    amplificationBoxTerm B j T N g h c b a =
      amplificationArithmeticTerm B j T g h c b a*dyadicPartitionWeight (c/(N/T)) := by
  by_cases hc : c = 0
  · simp [amplificationBoxTerm,amplificationArithmeticTerm,hc,coefficientWeight]
  · have hcpos : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
    unfold amplificationBoxTerm amplificationArithmeticTerm
    rw [amplificationBoxWeight_normalized B hT hN hcpos]
    split_ifs <;> ring

theorem amplificationArithmeticTerm_log_support {B : ℕ} (hB : 0 < B) (j : ℕ) (T : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ)
    (hf : amplificationArithmeticTerm B j T g h c b a ≠ 0) :
    (B : ℝ) ≤ Real.log c ∧ Real.log c ≤ 2*B := by
  have hne : amplificationBump (Real.log c/B) ≠ 0 := by
    intro hz
    apply hf
    simp [amplificationArithmeticTerm,hz]
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hh := amplificationBump_support hne
  have hlo := (lt_div_iff₀ hBr).mp hh.1
  have hhi := (div_lt_iff₀ hBr).mp hh.2
  constructor <;> nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationBoxFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem amplification_box_feature_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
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
        (fun k x y z => amplificationBoxWeight B (s k) x y z) g h-
        (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
          fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
            g x*h y*polynomialPrimeKernel P m B j c H T t S s x y)| ≤
        ε B+δ*(T/j)*singularSeries j ∧
        ∀ x y, |polynomialPrimeKernel P m B j c H T t S s x y| ≤ C₀ := by
  obtain ⟨C,hC,hfreeze⟩ := amplificationBoxWeight_freezing
  obtain ⟨D,hD,ε₀,hε₀,hmass⟩ := smooth_arithmetic_mass_bound hSD hSW hM hMP ht hη
  have hrate : Tendsto (fun B : ℕ => C/(B : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  intro δ hδ
  obtain ⟨P,c,hc,H,m,hm,C₀,hC₀,ε₁,hε₁,hcompare⟩ := smooth_arithmetic_feature_comparison
    hSD hSW hM hMP amplificationTensorProfile amplificationTensorProfile_continuous ht hη
    (δ/2) (by positivity)
  have hbudget : ∀ᶠ B : ℕ in atTop, (C/(B : ℝ))*D ≤ δ/2 :=
    (hrate.mul_const D).eventually_le_const (by simpa using half_pos hδ)
  refine ⟨P,c,hc,H,m,hm,C₀,hC₀,fun B => ε₁ B+(C/(B : ℝ))*ε₀ B,?_,?_⟩
  · simpa using hε₁.add (hrate.mul hε₀)
  filter_upwards [hcompare,hmass,hbudget,eventually_gt_atTop 0] with B hb hmassB hbud hB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog s hs g h hg hh
  obtain ⟨hcomp,hbound⟩ := hb j Q hQ hscale hcut T hT hlag S hbox hlog s hs g h hg hh
  refine ⟨?_,hbound⟩
  let A := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => amplificationBoxWeight B (s k) x y z) g h
  let A₀ := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => amplificationTensorProfile ![x,y,z,s k]*tensorCutoff x y z) g h
  let V := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => tensorCutoff x y z) (fun _ => 1) (fun _ => 1)
  let K := (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
    fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*g x*h y*
      polynomialPrimeKernel P m B j c H T t S s x y)
  have hdiff : |A-A₀| ≤ (C/(B : ℝ))*V := by
    change |geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S _ g h-
      geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S _ g h| ≤ _
    rw [← geometricSmoothArithmeticSum_sub,← geometricSmoothArithmeticSum_smul]
    apply geometricSmoothArithmeticSum_abs_le _ _ _ _ _ _ _ _ _ _ _ g h hg hh
    intro k _ x y z
    rw [amplificationTensorProfile_cutoff]
    exact hfreeze B hB (s k) x y z
  have hV : T*V ≤ ε₀ B+D*(T/j)*singularSeries j :=
    hmassB j Q hQ hscale hcut T hT hlag S hbox hlog
  have hdiff' : T*|A-A₀| ≤ (C/(B : ℝ))*(ε₀ B+D*(T/j)*singularSeries j) := by
    calc
      _ ≤ T*((C/(B : ℝ))*V) := mul_le_mul_of_nonneg_left hdiff hT.le
      _ = (C/(B : ℝ))*(T*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (div_nonneg hC (Nat.cast_nonneg B))
  have hSp := (singularSeries_bounds hMP j).1
  have hbud' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbud (show 0 ≤ T/(j : ℝ) by positivity)) hSp
  have hcomp' : T*|A₀-K| ≤ ε₁ B+(δ/2)*(T/j)*singularSeries j := hcomp
  change T*|A-K| ≤ _
  have htri := mul_le_mul_of_nonneg_left (abs_sub_le A A₀ K) hT.le
  nlinarith

end JointDickman

end OAI

end
