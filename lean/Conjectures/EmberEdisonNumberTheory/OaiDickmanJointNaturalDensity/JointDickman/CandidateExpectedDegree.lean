import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.EgyptianFractions.ForwardDifference
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseFeatureBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SiteConditionedError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphTripleSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteProductTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionScaleDichotomy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeSiteTranspose
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AveragedRootFluctuation

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ForwardDifference.lean
Apache License 2.0.
-/

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticRootMask.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem candidateSiteValue_low {M : ℕ} (e : BlockCandidateIndex M) :
    candidateSiteValue e e.1.1 = (candidateLow e : ℤ) := by
  simp [candidateSiteValue]

theorem candidateSiteValue_high {B L T H M : ℕ} {τ C : ℝ}
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e) :
    candidateSiteValue e e.1.2 = (candidateHigh e : ℤ) := by
  have hi : e.1.1.val ≤ e.1.2.val := (show e.1.1.val < e.1.2.val from he.1).le
  have hlag : (candidateLag e : ℤ) = (e.1.2.val : ℤ)-e.1.1.val := by
    unfold candidateLag
    exact Int.ofNat_sub hi
  have hco : (candidateHigh e : ℤ) = candidateLow e+
      (candidateLag e : ℤ)*candidateQuotient e := by
    exact_mod_cast he.2.2.2.2.1
  rw [hlag] at hco
  exact hco.symm


theorem candidate_occupied_root_impossible {B L T H M p u : ℕ} {τ C : ℝ}
    [Fact p.Prime] {e : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e) (hp : p ∈ auxiliaryPrimes B)
    (ha : ¬ p ∣ candidateHigh e) (hb : ¬ p ∣ candidateLow e)
    (hc : ¬ p ∣ candidateQuotient e)
    (hno : ¬ CandidateForcedWitness B e (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (hocc : blockPrimeHit M p (u : ZMod p) ≠ emptyBlockPrimeHit M) :
    (u : ZMod p) ≠ candidateModRoot p e := by
  intro hroot
  have hnonempty : (blockPrimeHit M p (u : ZMod p)).val.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    exact hocc (Subtype.ext h)
  obtain ⟨s,hs⟩ := hnonempty
  have hsite : blockSiteRoot M p s = (u : ZMod p) := (mem_filter.mp hs).2
  have hd := candidateModRoot_site_collision e s hc (hroot.symm.trans hsite.symm)
  by_cases hslo : s = e.1.1
  · subst s
    rw [candidateSiteValue_low,Int.natAbs_natCast] at hd
    exact hb hd
  by_cases hshi : s = e.1.2
  · subst s
    rw [candidateSiteValue_high he,Int.natAbs_natCast] at hd
    exact ha hd
  apply hno
  refine ⟨s,hslo,hshi,p,mem_filter.mpr ⟨hp,hd⟩,?_⟩
  exact mem_filter.mpr ⟨hp,(blockPrimeHit_divisibility M p u s).mp hs⟩


theorem arithmetic_quotient_masked_hit {B L T H M p u m : ℕ} {τ C : ℝ}
    [Fact p.Prime] (I : Finset (BlockCandidateIndex M))
    {e : BlockCandidateIndex M} (heI : e ∈ I)
    (he : BlockCandidateAdmissible B L T H τ C e) (hp : p ∈ auxiliaryPrimes B)
    (heq : candidateHigh e*candidateLow e*m+candidateLow e =
      candidateQuotient e*(u+(e.1.1.val+1)))
    (ha : ¬ p ∣ candidateHigh e) (hb : ¬ p ∣ candidateLow e)
    (hc : ¬ p ∣ candidateQuotient e)
    (hno : ¬ CandidateForcedWitness B e (fun i => coefficientPrimeSet B (u+(i.val+1)))) :
    p ∣ m ↔ e ∈ (maskedCandidatePrimeHit I p
      (blockPrimeHit M p (u : ZMod p)) (u : ZMod p)).val := by
  have hr := candidate_affine_quotient_root e heq ha hb hc
  by_cases hocc : blockPrimeHit M p (u : ZMod p) = emptyBlockPrimeHit M
  · simp only [maskedCandidatePrimeHit,hocc,ite_true,rootHitType,rootHitSet,
      mem_filter,heI,true_and]
    exact hr.trans eq_comm
  · have hn := candidate_occupied_root_impossible he hp ha hb hc hno hocc
    have hm : ¬ p ∣ m := fun h => hn (hr.mp h)
    simp [maskedCandidatePrimeHit,hocc,hm]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LatentContributionCap.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem candidateMeanWeight_small
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (M : ℕ) (S : Fin M → Finset ℕ)
      (χ : BlockCandidateIndex M → ℝ), (∀ e, χ e ≤ 1) →
      ∀ e, candidateMeanWeight B L τ C S χ e ≤ (B : ℝ)^(-(22/100 : ℝ)) := by
  let ε := (1-5*weightExponent τ-(22/100 : ℝ))/12
  have hm := (weight_margins_of_le_samplingTau hτsmall).2.2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hexp : 5*(weightExponent τ+ε)+ε-1 ≤ -(22/100 : ℝ) := by
    dsimp [ε]
    linarith
  obtain ⟨K,hK,hroot⟩ := independentRootMean_bounded hM
  have hgrow := ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  filter_upwards [regular_weights_cap hL hτ hε,hroot,hgrow,eventually_gt_atTop 1]
    with B hcap hroot hgrow hB
  intro C M S χ hχ e
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  let Q := (B : ℝ)^(weightExponent τ+ε)
  have hQ : 0 ≤ Q := Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hpair (n : ℕ) (R : Finset ℕ) :
      regularCoefficientWeight B L τ C n*regularResidueWeight B L τ C R ≤ Q*Q :=
    mul_le_mul ((hcap C).2 n) ((hcap C).1 R)
      (regularResidueWeight_nonneg B L τ C R) hQ
  let W := regularCoefficientWeight B L τ C (candidateLow e)*
      regularResidueWeight B L τ C (S e.1.1 \ e.2.1)*
      (regularCoefficientWeight B L τ C (candidateHigh e)*
        regularResidueWeight B L τ C (S e.1.2 \ e.2.2))*
      regularCoefficientWeight B L τ C (candidateQuotient e)
  have hW : 0 ≤ W := by
    dsimp [W]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _) (regularResidueWeight_nonneg _ _ _ _ _))
      (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _) (regularResidueWeight_nonneg _ _ _ _ _)))
      (regularCoefficientWeight_nonneg _ _ _ _ _)
  have hcapW : W ≤ Q^5 := by
    have hh := mul_le_mul (mul_le_mul (hpair (candidateLow e) (S e.1.1 \ e.2.1))
      (hpair (candidateHigh e) (S e.1.2 \ e.2.2))
      (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _) (regularResidueWeight_nonneg _ _ _ _ _))
      (mul_nonneg hQ hQ)) ((hcap C).2 (candidateQuotient e))
      (regularCoefficientWeight_nonneg _ _ _ _ _) (by positivity)
    convert hh using 1; ring
  rw [candidateMeanWeight_eq]
  change W/(B : ℝ)*χ e*independentRootMean B L τ C ≤ _
  calc
    _ ≤ W/(B : ℝ)*independentRootMean B L τ C :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (div_nonneg hW hB0.le) (hχ e))
        (independentRootMean_nonneg _ _ _ _)
    _ ≤ (Q^5/(B : ℝ))*(B : ℝ)^ε :=
      mul_le_mul (div_le_div_of_nonneg_right hcapW hB0.le) ((hroot L τ C).trans hgrow)
        (independentRootMean_nonneg _ _ _ _) (by positivity)
    _ = (B : ℝ)^(5*(weightExponent τ+ε)+ε-1) := by
      have hp : (B : ℝ)^(5*(weightExponent τ+ε)+ε-1) =
          ((B : ℝ)^(weightExponent τ+ε))^5*(B : ℝ)^ε/(B : ℝ) := by
        calc
          _ = (B : ℝ)^((weightExponent τ+ε)*5+ε)/(B : ℝ) := by
            rw [Real.rpow_sub hB0,Real.rpow_one]
            congr 2
            ring
          _ = ((B : ℝ)^((weightExponent τ+ε)*5)*(B : ℝ)^ε)/(B : ℝ) := by
            rw [Real.rpow_add hB0]
          _ = _ := by
            rw [Real.rpow_mul hB0.le]
            norm_num
      rw [hp]
      dsimp [Q]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB.le) hexp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateMultiplicity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def candidatePairRepresentations (B L T H : ℕ) (τ C : ℝ)
    {M : ℕ} (i k : Fin M) (S R : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((endpointSplits B L τ C S).product (endpointSplits B L τ C R)).filter
    (fun ab => BlockCandidateAdmissible B L T H τ C ((i,k),ab))

theorem latentCandidateKernel_representation_sum (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (i k : Fin M) (hik : i < k) :
    latentCandidateKernel B L T H M τ C S χ i k =
      ∑ ab ∈ candidatePairRepresentations B L T H τ C i k (S i) (S k),
        candidateMeanWeight B L τ C S χ ((i,k),ab) := by
  rw [latentCandidateKernel_pair B L T H τ C S χ i k hik]
  simp only [candidatePairRepresentations,Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]


theorem latentCandidateKernel_square_multiplicity
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ) (S : Fin M → Finset ℕ)
      (χ : BlockCandidateIndex M → ℝ), (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      ∀ i k : Fin M, i < k →
      (latentCandidateKernel B L T H M τ C S χ i k)^2 ≤
        (B : ℝ)^(-(22/100 : ℝ))*
          (candidatePairRepresentations B L T H τ C i k (S i) (S k)).card*
          latentCandidateKernel B L T H M τ C S χ i k := by
  filter_upwards [candidateMeanWeight_small hM hL hτ hτsmall] with B hcap
  intro C T H M S χ hχ i k hik
  have hnn := latentCandidateKernel_nonneg B L T H M τ C S χ (fun e => (hχ e).1) i k
  have hbound : latentCandidateKernel B L T H M τ C S χ i k ≤
      (B : ℝ)^(-(22/100 : ℝ))*
        (candidatePairRepresentations B L T H τ C i k (S i) (S k)).card := by
    rw [latentCandidateKernel_representation_sum B L T H M τ C S χ i k hik]
    calc
      _ ≤ ∑ _ab ∈ candidatePairRepresentations B L T H τ C i k (S i) (S k),
          (B : ℝ)^(-(22/100 : ℝ)) :=
        sum_le_sum (fun ab _ => hcap C M S χ (fun e => (hχ e).2) ((i,k),ab))
      _ = _ := by simp [mul_comm]
  nlinarith [mul_le_mul_of_nonneg_right hbound hnn]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SmallCandidateMultiplicity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def smallCandidateAlternatives (B L T H : ℕ) (τ C : ℝ)
    {M : ℕ} (i k : Fin M) (A D U V : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (candidatePairRepresentations B L T H τ C i k (A ∪ U) (D ∪ V)).filter
    (fun ab => ab.1 \ A ⊆ primePrefix B ((3 : ℝ)/L) (ab.1 \ A) ∧
      ab.2 \ D ⊆ primePrefix B ((3 : ℝ)/L) (ab.2 \ D))

theorem smallCandidateAlternatives_subset (B L T H : ℕ) (τ C : ℝ)
    {M : ℕ} (i k : Fin M) (A D U V : Finset ℕ) :
    smallCandidateAlternatives B L T H τ C i k A D U V ⊆
      (regularSmallAlternatives B L 3 τ C A U).product
        (regularSmallAlternatives B L 3 τ C D V) := by
  intro ab hab
  obtain ⟨hab,hadd⟩ := mem_filter.mp hab
  have hm := mem_product.mp (mem_filter.mp hab).1
  have ha := mem_endpointSplits.mp hm.1
  have hd := mem_endpointSplits.mp hm.2
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ha.1,ha.2.1,hadd.1⟩,
    mem_filter.mpr ⟨mem_powerset.mpr hd.1,hd.2.1,hadd.2⟩⟩

noncomputable def smallMultiplicityExponent (L : ℕ) (τ : ℝ) : ℝ :=
  ((6 : ℝ)/L+4*τ)*Real.log 2+2*highOmissionExponent τ

theorem smallCandidateAlternatives_exp_bound {B L T H : ℕ} {τ C : ℝ}
    {M : ℕ} (i k : Fin M) (A D U V : Finset ℕ) (hL : 3 ≤ L)
    (hτ : 0 < τ) (hτsmall : τ ≤ 1/100) (hℓ : 0 ≤ auxiliaryLogLength B)
    (hA : RegularPrimeSet B L τ C A) (hD : RegularPrimeSet B L τ C D)
    (hU : RegularPrimeSet B L τ C U) (hV : RegularPrimeSet B L τ C V) :
    ((smallCandidateAlternatives B L T H τ C i k A D U V).card : ℝ) ≤
      Real.exp (smallMultiplicityExponent L τ*auxiliaryLogLength B) := by
  have ha := regularSmallAlternatives_exp_bound (k := 3) A U (by omega) (by simp; omega) hτ hτsmall hℓ hA hU
  have hd := regularSmallAlternatives_exp_bound (k := 3) D V (by omega) (by simp; omega) hτ hτsmall hℓ hD hV
  have hc : ((smallCandidateAlternatives B L T H τ C i k A D U V).card : ℝ) ≤
      (regularSmallAlternatives B L 3 τ C A U).card*
        (regularSmallAlternatives B L 3 τ C D V).card := by
    exact_mod_cast (card_le_card (smallCandidateAlternatives_subset B L T H τ C i k A D U V)).trans_eq
      (by rw [Finset.product_eq_sprod,card_product])
  refine hc.trans ((mul_le_mul ha hd (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  unfold smallMultiplicityExponent
  ring

theorem smallMultiplicityExponent_nonneg {L : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ 1/100) : 0 ≤ smallMultiplicityExponent L τ := by
  unfold smallMultiplicityExponent
  exact add_nonneg (mul_nonneg (add_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num) hτ)) (Real.log_nonneg (by norm_num)))
    (mul_nonneg (by norm_num) (highOmissionExponent_nonneg hτ hτsmall))


theorem smallCandidateAlternatives_rpow_bound {L : ℕ} (hL : 3 ≤ L)
    {τ : ℝ} (hτ : 0 < τ) (hτsmall : τ ≤ 1/100) :
    ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C : ℝ) (i k : Fin M) (A D U V : Finset ℕ),
      RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D →
      RegularPrimeSet B L τ C U → RegularPrimeSet B L τ C V →
      ((smallCandidateAlternatives B L T H τ C i k A D U V).card : ℝ) ≤
        (B : ℝ)^(smallMultiplicityExponent L τ) := by
  filter_upwards [auxiliaryLogLength_between, eventually_gt_atTop 0] with B hℓ hB
  intro T H M C i k A D U V hA hD hU hV
  have h := smallCandidateAlternatives_exp_bound (T := T) (H := H) i k A D U V hL hτ hτsmall hℓ.1 hA hD hU hV
  refine h.trans ?_
  rw [Real.rpow_def_of_pos (by exact_mod_cast hB : (0 : ℝ) < B)]
  exact Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hℓ.2 (smallMultiplicityExponent_nonneg hτ.le hτsmall (L := L))])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MultiplicityParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem smallMultiplicityExponent_tendsto (L : ℕ) :
    Tendsto (smallMultiplicityExponent L) (𝓝 0) (𝓝 ((6 : ℝ)/L*Real.log 2)) := by
  change Tendsto (fun τ : ℝ => ((6 : ℝ)/L+4*τ)*Real.log 2+2*highOmissionExponent τ) _ _
  have hh := (((tendsto_const_nhds (x := (6 : ℝ)/L)).add (tendsto_id.const_mul (4 : ℝ))).mul_const (Real.log 2)).add
    (highOmissionExponent_tendsto.const_mul (2 : ℝ))
  simpa [smallMultiplicityExponent] using hh


theorem exists_small_multiplicity_tolerance {L : ℕ} (hL : 10000 ≤ L) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ samplingTau ∧ smallMultiplicityExponent L τ < 8/1000 := by
  have hLr : (10000 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hb : (6 : ℝ)/L*Real.log 2 < 8/1000 := by
    have hd : (6 : ℝ)/L ≤ 6/10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLr
    have hp : 0 ≤ (6 : ℝ)/L := div_nonneg (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hlog hp]
  have he := (smallMultiplicityExponent_tendsto L).eventually (Iio_mem_nhds hb)
  obtain ⟨δ,hδ,hbound⟩ := Metric.eventually_nhds_iff.mp he
  let τ := min (δ/2) (samplingTau/2)
  have hsampling : 0 < samplingTau := by norm_num [samplingTau]
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  refine ⟨τ,hτ,?_,?_⟩
  · exact (min_le_right _ _).trans (by linarith)
  · apply hbound
    rw [Real.dist_eq,sub_zero,abs_of_pos hτ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

theorem smallCandidateAlternatives_power_bound {L : ℕ} (hL : 3 ≤ L)
    {τ : ℝ} (hτ : 0 < τ) (hτsmall : τ ≤ samplingTau)
    (he : smallMultiplicityExponent L τ ≤ 8/1000) :
    ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C : ℝ) (i k : Fin M) (A D U V : Finset ℕ),
      RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D →
      RegularPrimeSet B L τ C U → RegularPrimeSet B L τ C V →
      ((smallCandidateAlternatives B L T H τ C i k A D U V).card : ℝ) ≤
        (B : ℝ)^(8/1000 : ℝ) := by
  have hsmall : τ ≤ 1/100 := hτsmall.trans (by norm_num [samplingTau])
  filter_upwards [smallCandidateAlternatives_rpow_bound hL hτ hsmall, eventually_ge_atTop 1] with B hB hB1
  intro T H M C i k A D U V hA hD hU hV
  exact (hB T H M C i k A D U V hA hD hU hV).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB1) he)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MultiplicityMargins.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem largeMultiplicityLoss_tendsto (Δ δ ε : ℝ) :
    Tendsto (fun τ : ℝ => largeMultiplicityLoss Δ δ τ ε) (𝓝 0) (𝓝 (3*Δ+2*δ+5*ε)) := by
  have h := (((tendsto_const_nhds (x := 3*Δ+2*δ)).add
    (tendsto_id.const_mul (Real.log 2-Real.log (2*δ)))).add_const (5*ε)).add
      (highOmissionExponent_tendsto.const_mul 2)
  simpa [largeMultiplicityLoss] using h


theorem exists_common_multiplicity_tolerance {L : ℕ} (hL : 10000 ≤ L)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧
      smallMultiplicityExponent L τ < 8/1000 ∧
      largeMultiplicityLoss (1/(L : ℝ)) (1/200) τ (1/1000) < 4/100 := by
  have hLr : (10000 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hsmall : (6 : ℝ)/L*Real.log 2 < 8/1000 := by
    have hd : (6 : ℝ)/L ≤ 6/10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLr
    have hp : 0 ≤ (6 : ℝ)/L := div_nonneg (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hlog hp]
  have hlarge : 3*(1/(L : ℝ))+2*(1/200 : ℝ)+5*(1/1000) < 4/100 := by
    have hd : (1 : ℝ)/L ≤ 1/10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLr
    linarith
  have hnear := ((smallMultiplicityExponent_tendsto L).eventually (Iio_mem_nhds hsmall)).and
    ((largeMultiplicityLoss_tendsto (1/(L : ℝ)) (1/200) (1/1000)).eventually (Iio_mem_nhds hlarge))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let τ := min (r/2) (min cap samplingTau)
  have hτ : 0 < τ := lt_min (by positivity) (lt_min hcap samplingTau_pos)
  have hτr : τ < r := (min_le_left _ _).trans_lt (by linarith)
  have hp := hball (show dist τ 0 < r by simpa only [Real.dist_eq,sub_zero,abs_of_pos hτ] using hτr)
  exact ⟨τ,hτ,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),hp.1,hp.2⟩


theorem log_add_one_cube_div_rpow_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun B : ℝ => (Real.log B+1)^3/B^c) atTop (𝓝 0) := by
  have ht : Tendsto (fun B : ℝ => 8*(Real.log B)^3/B^c) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero,mul_div_assoc] using
      (log_power_div_power_tendsto_zero (3 : ℕ) hc).const_mul 8
  apply squeeze_zero' _ _ ht
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0 : ℝ)] with B hlog hB
    positivity
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0 : ℝ)] with B hlog hB
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hB.le _)
    have hh : Real.log B+1 ≤ 2*Real.log B := by linarith
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log B+1) hh 3
    nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeHighVanishing.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

theorem largeMultiplicityLoss_nonneg {Δ δ τ ε : ℝ}
    (hΔ : 0 ≤ Δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/100) (hε : 0 ≤ ε) :
    0 ≤ largeMultiplicityLoss Δ δ τ ε := by
  have hlog : Real.log (2*δ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have hdiff : 0 ≤ Real.log 2-Real.log (2*δ) := by
    have hh := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hhigh := highOmissionExponent_nonneg hτ hτ1
  unfold largeMultiplicityLoss
  positivity

noncomputable def largeClassError (K η ν : ℝ) (B : ℕ) : ℝ :=
  (K/η)*(Real.log B+1)^3/(B : ℝ)^((32/100 : ℝ)-ν)

theorem largeClassError_tendsto {K η ν : ℝ} (hν : ν < 32/100) :
    Tendsto (largeClassError K η ν) atTop (𝓝 0) := by
  have hh := ((log_add_one_cube_div_rpow_tendsto (sub_pos.mpr hν)).comp
    tendsto_natCast_atTop_atTop).const_mul (K/η)
  unfold largeClassError
  simpa only [mul_zero,mul_div_assoc,Function.comp_apply] using hh

theorem large_high_class_error_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ ε η : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      largeMultiplicityLoss Δ δ τ ε < 4/100 →
      ∃ K : ℝ, 0 < K ∧
        Tendsto (largeClassError K η (largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε)) atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop,
        ∀ (C : ℝ) (A D V : Finset ℕ) (j d f : ℕ),
          A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B → V ⊆ auxiliaryPrimes B →
          RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D → RegularPrimeSet B L τ C V →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
          0 < j → j ≤ auxiliaryCutoff B → (j : ℝ) ≤ (B : ℝ)^2 →
          η*(B : ℝ)^(32/100 : ℝ) ≤ j →
          tiltedLargeHighPairCount B L k j d f τ C Δ A D V ≤
            largeClassError K η (largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε) B := by
  obtain ⟨τ₁,hτ₁,hbound⟩ := large_high_alternative_bound hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε
  refine ⟨min τ₁ (1/1000),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall hloss
  have hτ₁' : τ ≤ τ₁ := hτsmall.trans (min_le_left _ _)
  have hτsmall' : τ ≤ 1/1000 := hτsmall.trans (min_le_right _ _)
  obtain ⟨K,hK,hestimate⟩ := hbound τ hτ hτ₁'
  let ν := largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε
  have hν : ν < 32/100 := by
    have hh := largeMultiplicityBase_bounds.2
    dsimp only [ν]
    linarith
  have hν0 : 0 ≤ ν := add_nonneg largeMultiplicityBase_bounds.1.le
    (largeMultiplicityLoss_nonneg hΔ.le hδ hδ1 hτ.le (by linarith) hε.le)
  refine ⟨K,hK,largeClassError_tendsto hν,?_⟩
  filter_upwards [hestimate,auxiliaryLogLength_between,eventually_gt_atTop 1] with B hB hℓB hB1
  intro C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hlog : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB1.le)
  have hL : 1 ≤ L := (mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
  have hcard (R : Finset ℕ) (hR : RegularPrimeSet B L τ C R) : (R.card : ℝ)+1 ≤ Real.log B+1 := by
    have hh := hR.total_upper hL
    have hc : (1/2+τ)*auxiliaryLogLength B ≤ auxiliaryLogLength B := by
      have hm := mul_le_mul_of_nonneg_right (show 1/2+τ ≤ (1 : ℝ) by linarith) hℓB.1
      simpa only [one_mul] using hm
    linarith [hh.trans hc,hℓB.2]
  have hprod : ((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1) ≤ (Real.log B+1)^3 := by
    have hp := mul_le_mul (mul_le_mul (hcard A hAr) (hcard D hDr) (by positivity) (by positivity))
      (hcard V hVr) (by positivity) (by positivity)
    nlinarith
  have hexp : Real.exp (ν*auxiliaryLogLength B) ≤ (B : ℝ)^ν := by
    rw [Real.rpow_def_of_pos hB0]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hℓB.2 hν0]
  have hjinv : K/(j : ℝ) ≤ K/(η*(B : ℝ)^(32/100 : ℝ)) :=
    div_le_div_of_nonneg_left hK.le (by positivity) hjlow
  have hh := hB C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB
  refine hh.trans ?_
  change K/(j : ℝ)*((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1)*
    Real.exp (ν*auxiliaryLogLength B) ≤ _
  calc
    _ = (K/(j : ℝ))*(((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1))*
        Real.exp (ν*auxiliaryLogLength B) := by ring
    _ ≤ (K/(η*(B : ℝ)^(32/100 : ℝ)))*(Real.log B+1)^3*(B : ℝ)^ν :=
      mul_le_mul (mul_le_mul hjinv hprod (by positivity) (by positivity)) hexp
        (Real.exp_pos _).le (by positivity)
    _ = _ := by
      dsimp only [largeClassError,ν]
      rw [Real.rpow_sub hB0]
      field_simp

theorem large_high_class_vanishing
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ ε η : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      largeMultiplicityLoss Δ δ τ ε < 4/100 →
      ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
        ∀ (C : ℝ) (A D V : Finset ℕ) (j d f : ℕ),
          A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B → V ⊆ auxiliaryPrimes B →
          RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D → RegularPrimeSet B L τ C V →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
          0 < j → j ≤ auxiliaryCutoff B → (j : ℝ) ≤ (B : ℝ)^2 →
          η*(B : ℝ)^(32/100 : ℝ) ≤ j →
          tiltedLargeHighPairCount B L k j d f τ C Δ A D V ≤ E B := by
  obtain ⟨τ₀,hτ₀,hbound⟩ := large_high_class_error_bound hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε hη
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ hτsmall hloss
  obtain ⟨K,_,hlim,hK⟩ := hbound τ hτ hτsmall hloss
  exact ⟨_,hlim,hK⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AllLargeHighVanishing.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def allLargeClassError (K η ν : ℝ) (B : ℕ) : ℝ :=
  (K/η)*(Real.log B+1)^5/(B : ℝ)^((32/100 : ℝ)-ν)

theorem log_add_one_fifth_div_rpow_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun B : ℝ => (Real.log B+1)^5/B^c) atTop (𝓝 0) := by
  have ht : Tendsto (fun B : ℝ => 32*(Real.log B)^5/B^c) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero,mul_div_assoc] using
      (log_power_div_power_tendsto_zero (5 : ℕ) hc).const_mul 32
  apply squeeze_zero' _ _ ht
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0 : ℝ)] with B hlog hB
    positivity
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0 : ℝ)] with B hlog hB
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hB.le _)
    have hh : Real.log B+1 ≤ 2*Real.log B := by linarith
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log B+1) hh 5
    nlinarith

theorem allLargeClassError_tendsto {K η ν : ℝ} (hν : ν < 32/100) :
    Tendsto (allLargeClassError K η ν) atTop (𝓝 0) := by
  have hh := ((log_add_one_fifth_div_rpow_tendsto (sub_pos.mpr hν)).comp
    tendsto_natCast_atTop_atTop).const_mul (K/η)
  unfold allLargeClassError
  simpa only [mul_zero,mul_div_assoc,Function.comp_apply] using hh


theorem all_large_high_class_vanishing
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ ε η : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      largeMultiplicityLoss Δ δ τ ε < 4/100 →
      ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
        ∀ (C : ℝ) (A D V : Finset ℕ) (j : ℕ),
          A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B → V ⊆ auxiliaryPrimes B →
          RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D → RegularPrimeSet B L τ C V →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
          0 < j → j ≤ auxiliaryCutoff B → (j : ℝ) ≤ (B : ℝ)^2 →
          η*(B : ℝ)^(32/100 : ℝ) ≤ j →
          tiltedAllLargeHighPairCount B L k j τ C Δ A D V ≤ E B := by
  obtain ⟨τ₁,hτ₁,hbound⟩ := large_high_class_error_bound hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε hη
  refine ⟨min τ₁ (1/2),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall hloss
  have hτ₁' : τ ≤ τ₁ := hτsmall.trans (min_le_left _ _)
  have hτhalf : τ ≤ 1/2 := hτsmall.trans (min_le_right _ _)
  obtain ⟨K,hK,_,hestimate⟩ := hbound τ hτ hτ₁' hloss
  let ν := largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε
  have hν : ν < 32/100 := by
    have hh := largeMultiplicityBase_bounds.2
    dsimp only [ν]
    linarith
  refine ⟨allLargeClassError K η ν,allLargeClassError_tendsto hν,?_⟩
  filter_upwards [hestimate,auxiliaryLogLength_between,eventually_gt_atTop 1] with B hB hℓB hB1
  intro C A D V j hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
  rw [tiltedAllLargeHighPairCount_eq_sum A D V hk hτhalf hℓB.1 hVr]
  let N := ⌊auxiliaryLogLength B⌋₊+1
  have hN : (N : ℝ) ≤ Real.log B+1 := by
    have hh := Nat.floor_le hℓB.1
    dsimp only [N]
    push_cast
    linarith [hℓB.2]
  have hlog : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB1.le)
  have hE : 0 ≤ largeClassError K η ν B := by
    unfold largeClassError
    positivity
  calc
    _ ≤ ∑ d ∈ range N, ∑ f ∈ range N, largeClassError K η ν B := by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro f _
      exact hB C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
    _ = (N : ℝ)^2*largeClassError K η ν B := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ (Real.log B+1)^2*largeClassError K η ν B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2) hE
    _ = _ := by unfold largeClassError allLargeClassError; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeLowVanishing.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

theorem large_low_class_error_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ ε η : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      largeMultiplicityLoss Δ δ τ ε < 4/100 →
      ∃ K : ℝ, 0 < K ∧
        Tendsto (largeClassError K η (largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε)) atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop,
        ∀ (C : ℝ) (A D V : Finset ℕ) (j d f : ℕ),
          A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B → V ⊆ auxiliaryPrimes B →
          RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D → RegularPrimeSet B L τ C V →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
          0 < j → j ≤ auxiliaryCutoff B → (j : ℝ) ≤ (B : ℝ)^2 →
          η*(B : ℝ)^(32/100 : ℝ) ≤ j →
          tiltedLargeLowPairCount B L k j d f τ C Δ A D V ≤
            largeClassError K η (largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε) B := by
  obtain ⟨τ₁,hτ₁,hbound⟩ := large_low_alternative_bound hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε
  refine ⟨min τ₁ (1/1000),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall hloss
  have hτ₁' : τ ≤ τ₁ := hτsmall.trans (min_le_left _ _)
  have hτsmall' : τ ≤ 1/1000 := hτsmall.trans (min_le_right _ _)
  obtain ⟨K,hK,hestimate⟩ := hbound τ hτ hτ₁'
  let ν := largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε
  have hν : ν < 32/100 := by
    have hh := largeMultiplicityBase_bounds.2
    dsimp only [ν]
    linarith
  have hν0 : 0 ≤ ν := add_nonneg largeMultiplicityBase_bounds.1.le
    (largeMultiplicityLoss_nonneg hΔ.le hδ hδ1 hτ.le (by linarith) hε.le)
  refine ⟨K,hK,largeClassError_tendsto hν,?_⟩
  filter_upwards [hestimate,auxiliaryLogLength_between,eventually_gt_atTop 1] with B hB hℓB hB1
  intro C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hlog : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB1.le)
  have hL : 1 ≤ L := (mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
  have hcard (R : Finset ℕ) (hR : RegularPrimeSet B L τ C R) : (R.card : ℝ)+1 ≤ Real.log B+1 := by
    have hh := hR.total_upper hL
    have hc : (1/2+τ)*auxiliaryLogLength B ≤ auxiliaryLogLength B := by
      have hm := mul_le_mul_of_nonneg_right (show 1/2+τ ≤ (1 : ℝ) by linarith) hℓB.1
      simpa only [one_mul] using hm
    linarith [hh.trans hc,hℓB.2]
  have hprod : ((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1) ≤ (Real.log B+1)^3 := by
    have hp := mul_le_mul (mul_le_mul (hcard A hAr) (hcard D hDr) (by positivity) (by positivity))
      (hcard V hVr) (by positivity) (by positivity)
    nlinarith
  have hexp : Real.exp (ν*auxiliaryLogLength B) ≤ (B : ℝ)^ν := by
    rw [Real.rpow_def_of_pos hB0]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hℓB.2 hν0]
  have hjinv : K/(j : ℝ) ≤ K/(η*(B : ℝ)^(32/100 : ℝ)) :=
    div_le_div_of_nonneg_left hK.le (by positivity) hjlow
  have hh := hB C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB
  refine hh.trans ?_
  change K/(j : ℝ)*((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1)*
    Real.exp (ν*auxiliaryLogLength B) ≤ _
  calc
    _ = (K/(j : ℝ))*(((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1))*
        Real.exp (ν*auxiliaryLogLength B) := by ring
    _ ≤ (K/(η*(B : ℝ)^(32/100 : ℝ)))*(Real.log B+1)^3*(B : ℝ)^ν :=
      mul_le_mul (mul_le_mul hjinv hprod (by positivity) (by positivity)) hexp
        (Real.exp_pos _).le (by positivity)
    _ = _ := by
      dsimp only [largeClassError,ν]
      rw [Real.rpow_sub hB0]
      field_simp

theorem large_low_class_vanishing
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ ε η : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      largeMultiplicityLoss Δ δ τ ε < 4/100 →
      ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
        ∀ (C : ℝ) (A D V : Finset ℕ) (j d f : ℕ),
          A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B → V ⊆ auxiliaryPrimes B →
          RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D → RegularPrimeSet B L τ C V →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
          0 < j → j ≤ auxiliaryCutoff B → (j : ℝ) ≤ (B : ℝ)^2 →
          η*(B : ℝ)^(32/100 : ℝ) ≤ j →
          tiltedLargeLowPairCount B L k j d f τ C Δ A D V ≤ E B := by
  obtain ⟨τ₀,hτ₀,hbound⟩ := large_low_class_error_bound hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε hη
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ hτsmall hloss
  obtain ⟨K,_,hlim,hK⟩ := hbound τ hτ hτsmall hloss
  exact ⟨_,hlim,hK⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AllLargeLowVanishing.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology


theorem all_large_low_class_vanishing
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ ε η : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      largeMultiplicityLoss Δ δ τ ε < 4/100 →
      ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
        ∀ (C : ℝ) (A D V : Finset ℕ) (j : ℕ),
          A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B → V ⊆ auxiliaryPrimes B →
          RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D → RegularPrimeSet B L τ C V →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
          0 < j → j ≤ auxiliaryCutoff B → (j : ℝ) ≤ (B : ℝ)^2 →
          η*(B : ℝ)^(32/100 : ℝ) ≤ j →
          tiltedAllLargeLowPairCount B L k j τ C Δ A D V ≤ E B := by
  obtain ⟨τ₁,hτ₁,hbound⟩ := large_low_class_error_bound hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε hη
  refine ⟨min τ₁ (1/2),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall hloss
  have hτ₁' : τ ≤ τ₁ := hτsmall.trans (min_le_left _ _)
  have hτhalf : τ ≤ 1/2 := hτsmall.trans (min_le_right _ _)
  obtain ⟨K,hK,_,hestimate⟩ := hbound τ hτ hτ₁' hloss
  let ν := largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε
  have hν : ν < 32/100 := by
    have hh := largeMultiplicityBase_bounds.2
    dsimp only [ν]
    linarith
  refine ⟨allLargeClassError K η ν,allLargeClassError_tendsto hν,?_⟩
  filter_upwards [hestimate,auxiliaryLogLength_between,eventually_gt_atTop 1] with B hB hℓB hB1
  intro C A D V j hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
  rw [tiltedAllLargeLowPairCount_eq_sum A D V hk hτhalf hℓB.1 hVr]
  let N := ⌊auxiliaryLogLength B⌋₊+1
  have hN : (N : ℝ) ≤ Real.log B+1 := by
    have hh := Nat.floor_le hℓB.1
    dsimp only [N]
    push_cast
    linarith [hℓB.2]
  have hlog : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB1.le)
  have hE : 0 ≤ largeClassError K η ν B := by
    unfold largeClassError
    positivity
  calc
    _ ≤ ∑ d ∈ range N, ∑ f ∈ range N, largeClassError K η ν B := by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro f _
      exact hB C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
    _ = (N : ℝ)^2*largeClassError K η ν B := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ (Real.log B+1)^2*largeClassError K η ν B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2) hE
    _ = _ := by unfold largeClassError allLargeClassError; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AveragedConditionedRoots.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

open Classical in
theorem averaged_siteConditionedError {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), 0 < T →
      (T : ℝ) ≤ Real.exp B → (M : ℝ) ≤ Real.exp B → M ≤ B^2 →
      finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => siteConditionedError B L T H M τ C (fun i => (S i).val)) ≤
        212*(B : ℝ)^19/(auxiliaryCutoff B : ℝ)+
        2*(B : ℝ)^6*(M : ℝ)/(auxiliaryCutoff B : ℝ)+
        2*((M : ℝ)^3*(B : ℝ)^2/((T : ℝ)*Real.exp B)) := by
  filter_upwards [siteConditionedError_pointwise hL hτ hτsmall,
    repeatedCandidateRoot_probability hL hτ hτsmall,eventually_ge_atTop 2]
    with B hpoint hrepeat hB
  intro C T H M hT hTexp hMexp hM
  let w := siteProductMass (fun _ : Fin M => independentPrimeSetMass B)
  have hw : ∀ S, 0 ≤ w S := siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)
  have hwone : ∑ S, w S = 1 := siteProductMass_sum _ (fun _ => independentPrimeSetMass_sum B)
  have hind : finiteExpectation w (fun S =>
      if RepeatedCandidateRoot B L T H M τ C (fun i => (S i).val) then 2 else 0) =
      2*finiteProbability w (fun S => RepeatedCandidateRoot B L T H M τ C (fun i => (S i).val)) := by
    unfold finiteExpectation finiteProbability
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    by_cases h : RepeatedCandidateRoot B L T H M τ C (fun i => (S i).val) <;> simp [h,mul_comm]
  have hs : (∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2) ≤ 1/(auxiliaryCutoff B : ℝ) :=
    sum_reciprocal_square_tail _ (pow_ne_zero _ (by omega))
      (fun p hp => by exact_mod_cast (mem_filter.mp hp).2)
  have hoc : finiteExpectation w (fun S => occupiedPrimeReciprocalMass B (fun i => (S i).val)) ≤
      (M : ℝ)/(auxiliaryCutoff B : ℝ) :=
    (independent_occupied_prime_mass B M).trans (by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg M))
  calc
    _ ≤ finiteExpectation w (fun S =>
        212*(B : ℝ)^19/(auxiliaryCutoff B : ℝ)+
        2*(B : ℝ)^6*occupiedPrimeReciprocalMass B (fun i => (S i).val)+
        if RepeatedCandidateRoot B L T H M τ C (fun i => (S i).val) then 2 else 0) :=
      finiteExpectation_mono w hw (fun S => hpoint C T H M _ hTexp hMexp hM)
    _ = 212*(B : ℝ)^19/(auxiliaryCutoff B : ℝ)+
        2*(B : ℝ)^6*finiteExpectation w (fun S => occupiedPrimeReciprocalMass B (fun i => (S i).val))+
        2*finiteProbability w (fun S => RepeatedCandidateRoot B L T H M τ C (fun i => (S i).val)) := by
      rw [finiteExpectation_add,finiteExpectation_add,finiteExpectation_const w hwone,
        finiteExpectation_const_mul,hind]
    _ ≤ _ := by
      have ha := mul_le_mul_of_nonneg_left hoc (show 0 ≤ 2*(B : ℝ)^6 by positivity)
      have hb := mul_le_mul_of_nonneg_left (hrepeat C T H M hT) (show (0 : ℝ) ≤ 2 by norm_num)
      convert add_le_add (add_le_add le_rfl ha) hb using 1
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ConditionedRootErrorLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

noncomputable def conditionedRootError (B : ℕ) : ℝ :=
  214*(B : ℝ)^19/(auxiliaryCutoff B : ℝ)+2*(B : ℝ)^8/Real.exp B

theorem conditionedRootError_majorant {B T M : ℕ} (hB : 1 ≤ B) (hT : 0 < T) (hM : M ≤ B^2) :
    212*(B : ℝ)^19/(auxiliaryCutoff B : ℝ)+
      2*(B : ℝ)^6*(M : ℝ)/(auxiliaryCutoff B : ℝ)+
      2*((M : ℝ)^3*(B : ℝ)^2/((T : ℝ)*Real.exp B)) ≤ conditionedRootError B := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hMr : (M : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hM
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hp : (0 : ℝ) ≤ auxiliaryCutoff B := Nat.cast_nonneg _
  have hmid : 2*(B : ℝ)^6*(M : ℝ)/(auxiliaryCutoff B : ℝ) ≤
      2*(B : ℝ)^19/(auxiliaryCutoff B : ℝ) := by
    calc
      _ ≤ 2*(B : ℝ)^6*(B : ℝ)^2/(auxiliaryCutoff B : ℝ) := by gcongr
      _ = 2*(B : ℝ)^8/(auxiliaryCutoff B : ℝ) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hlast : 2*((M : ℝ)^3*(B : ℝ)^2/((T : ℝ)*Real.exp B)) ≤ 2*(B : ℝ)^8/Real.exp B := by
    calc
      _ ≤ 2*(((B : ℝ)^2)^3*(B : ℝ)^2/((T : ℝ)*Real.exp B)) := by gcongr
      _ = 2*((B : ℝ)^8/((T : ℝ)*Real.exp B)) := by ring
      _ ≤ 2*((B : ℝ)^8/(1*Real.exp B)) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (212*(B : ℝ)^19/(auxiliaryCutoff B : ℝ)+2*(B : ℝ)^19/(auxiliaryCutoff B : ℝ))+
        2*(B : ℝ)^8/Real.exp B := add_le_add (add_le_add le_rfl hmid) hlast
    _ = _ := by unfold conditionedRootError; ring

theorem conditionedRootError_weighted_tendsto :
    Tendsto (fun B : ℕ => (B : ℝ)^10*conditionedRootError B) atTop (𝓝 0) := by
  have hp := (polynomial_div_primeCutoff_tendsto_zero (k := 29) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have he := ((isLittleO_pow_exp_pos_mul_atTop 18 (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have he' : Tendsto (fun B : ℕ => (B : ℝ)^18/Real.exp B) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul] using he
  have hp' : Tendsto (fun B : ℕ => (B : ℝ)^29/(auxiliaryCutoff B : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,auxiliaryCutoff,Nat.cast_pow] using hp
  have hh := (hp'.const_mul 214).add (he'.const_mul 2)
  simp only [mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [] with B
  unfold conditionedRootError
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ConditionedRootTests.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

theorem finiteExpectation_abs_bound {Ω : Type*} [Fintype Ω]
    (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) :
    |finiteExpectation w f| ≤ finiteExpectation w (fun x => |f x|) := by
  unfold finiteExpectation
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [abs_mul,abs_of_nonneg (hw x)]

theorem finiteExpectation_difference_l1 {Ω : Type*} [Fintype Ω]
    (w v f : Ω → ℝ) {L : ℝ} (hf : ∀ x, |f x| ≤ L) :
    |finiteExpectation w f-finiteExpectation v f| ≤ L*(∑ x, |w x-v x|) := by
  unfold finiteExpectation
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x, |w x*f x-v x*f x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |w x-v x| * L := by
      apply sum_le_sum
      intro x _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = _ := by rw [← sum_mul,mul_comm]

theorem siteConditionedRoot_test {B L T H M : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ)
    (F : (blockCandidates B L T H M τ C S → (auxiliaryPrimes B).powerset) → ℝ)
    {K : ℝ} (hF : ∀ R, |F R| ≤ K) :
    |finiteExpectation (siteConditionedRootProductMass B (blockCandidates B L T H M τ C S) S)
        (fun R => F (primeSiteTranspose (blockCandidates B L T H M τ C S) (auxiliaryPrimes B) R))-
      finiteExpectation (siteProductMass
        (fun _ : blockCandidates B L T H M τ C S => independentPrimeSetMass B)) F| ≤
      K*siteConditionedError B L T H M τ C S := by
  let I := blockCandidates B L T H M τ C S
  have hind : finiteExpectation (siteProductMass (fun _ : I => independentPrimeSetMass B)) F =
      finiteExpectation (bernoulliProductMass I (fun p : auxiliaryPrimes B => fun _ => 1/(p.val : ℝ)))
        (fun R => F (primeSiteTranspose I (auxiliaryPrimes B) R)) :=
    (primeSiteTranspose_sum I (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) F).symm
  rw [hind]
  exact finiteExpectation_difference_l1 _ _ _ (fun R => hF (primeSiteTranspose I (auxiliaryPrimes B) R))

open Classical in
theorem averaged_siteConditionedRoot_test {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), 0 < T →
      (T : ℝ) ≤ Real.exp B → (M : ℝ) ≤ Real.exp B → M ≤ B^2 →
      ∀ F : (S : Fin M → (auxiliaryPrimes B).powerset) →
        (blockCandidates B L T H M τ C (fun i => (S i).val) → (auxiliaryPrimes B).powerset) → ℝ,
      (∀ S R, |F S R| ≤ (B : ℝ)^10) →
      |finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => finiteExpectation
          (siteConditionedRootProductMass B (blockCandidates B L T H M τ C (fun i => (S i).val))
            (fun i => (S i).val))
          (fun R => F S (primeSiteTranspose
            (blockCandidates B L T H M τ C (fun i => (S i).val)) (auxiliaryPrimes B) R)))-
       finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => finiteExpectation (siteProductMass
          (fun _ : blockCandidates B L T H M τ C (fun i => (S i).val) => independentPrimeSetMass B)) (F S))| ≤
        (B : ℝ)^10*conditionedRootError B := by
  filter_upwards [averaged_siteConditionedError hL hτ hτsmall,eventually_ge_atTop 1] with B hB hB1
  intro C T H M hT hTexp hMexp hM F hF
  let w := siteProductMass (fun _ : Fin M => independentPrimeSetMass B)
  have hw : ∀ S, 0 ≤ w S := siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)
  rw [← finiteExpectation_sub]
  apply (finiteExpectation_abs_bound w _ hw).trans
  calc
    _ ≤ finiteExpectation w (fun S => (B : ℝ)^10*
        siteConditionedError B L T H M τ C (fun i => (S i).val)) :=
      finiteExpectation_mono w hw (fun S => siteConditionedRoot_test _ (F S) (hF S))
    _ = (B : ℝ)^10*finiteExpectation w
        (fun S => siteConditionedError B L T H M τ C (fun i => (S i).val)) := finiteExpectation_const_mul _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hB C T H M hT hTexp hMexp hM).trans (conditionedRootError_majorant hB1 hT hM))
      (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ConditionedRootFluctuation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

noncomputable def averagedConditionedRootError (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) : ℝ :=
  finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B)) (fun S =>
    finiteExpectation
      (siteConditionedRootProductMass B (blockCandidates B L T H M τ C (fun i => (S i).val))
        (fun i => (S i).val))
      (fun R => kernelCutNorm (fun i k =>
        independentCandidateKernel B L T H M τ C (fun i => (S i).val) χ
          (primeSiteTranspose (blockCandidates B L T H M τ C (fun i => (S i).val)) (auxiliaryPrimes B) R) i k-
        latentCandidateKernel B L T H M τ C (fun i => (S i).val) χ i k)))

theorem averagedConditionedRootError_bound
    (hFord : FordUpperSieveInput) (hMertens : PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → 0 < M → M ≤ B^2 →
      (M : ℝ) ≤ Real.exp B → ∀ χ : BlockCandidateIndex M → ℝ,
      (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      averagedConditionedRootError B L T H M τ C χ ≤
        K*(B : ℝ)^(-(7/200 : ℝ))+(B : ℝ)^10*conditionedRootError B := by
  obtain ⟨K,hK,hind⟩ := averagedIndependentRootError_bound hFord hMertens hL hτ hτsmall
  refine ⟨K,hK,?_⟩
  filter_upwards [hind,averaged_siteConditionedRoot_test hL hτ hτsmall,
    candidate_root_error_cap hL hτ hτsmall] with B hind htest hcap
  intro C T H M hT hTs hM0 hM hMexp χ hχ
  have hTe : (T : ℝ) ≤ Real.exp B := hTs.trans (Real.exp_le_exp.mpr (by
    have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    nlinarith))
  let F := fun (S : Fin M → (auxiliaryPrimes B).powerset)
    (R : blockCandidates B L T H M τ C (fun i => (S i).val) → (auxiliaryPrimes B).powerset) =>
    kernelCutNorm (fun i k => independentCandidateKernel B L T H M τ C (fun i => (S i).val) χ R i k-
      latentCandidateKernel B L T H M τ C (fun i => (S i).val) χ i k)
  have hc := htest C T H M hT hTe hMexp hM F
    (fun S R => hcap C T H M hM0 hM (fun i => (S i).val) χ hχ R)
  change |averagedConditionedRootError B L T H M τ C χ-
    averagedIndependentRootError B L T H M τ C χ| ≤ (B : ℝ)^10*conditionedRootError B at hc
  have hi := hind C T H M hT hTs hM0 χ hχ
  have hl := (le_abs_self (averagedConditionedRootError B L T H M τ C χ-
    averagedIndependentRootError B L T H M τ C χ)).trans hc
  linarith only [hl,hi]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateExpectedDegree.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology


theorem candidateSiteKernel_expected_degree
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, χ e ≤ 1) →
      ∀ i : Fin M, ∀ a ⊆ auxiliaryPrimes B,
      (∑ k : Fin M, finiteExpectation (independentPrimeSetMass B)
        (fun R => candidateSiteKernel B L T H M τ C χ i k a R.val)) ≤ K := by
  obtain ⟨K,hK,hbound⟩ := candidateSiteKernel_conditional_mean hFord hM
  refine ⟨2*K*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound] with B hbound
  intro L T H M τ C hT hTs χ hχ i a ha
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  calc
    _ ≤ ∑ k : Fin M, if i ≠ k ∧ Nat.dist i.val k.val < T then
        K/(T : ℝ)*singularFactor 24 (Nat.dist i.val k.val) else 0 := by
      apply sum_le_sum
      intro k _
      by_cases hik : i = k
      · subst k
        simp only [candidateSiteKernel_diag,finiteExpectation,mul_zero,sum_const_zero,
          ne_eq,not_true_eq_false,false_and,ite_false,le_refl]
      · by_cases hfar : T ≤ Nat.dist i.val k.val
        · simp only [candidateSiteKernel_zero_of_far χ i k a _ hfar,finiteExpectation,
            mul_zero,sum_const_zero,not_lt.mpr hfar,and_false,ite_false,le_refl]
        · rw [ite_eq_left ⟨hik,Nat.lt_of_not_ge hfar⟩]
          exact hbound L T H M τ C hT hTs χ hχ i k hik a ha
    _ = K/(T : ℝ)*(∑ k : Fin M, if i ≠ k ∧ Nat.dist i.val k.val < T then
        singularFactor 24 (Nat.dist i.val k.val) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp only [mul_zero]
    _ ≤ K/(T : ℝ)*(2*Real.exp 24*T) :=
      mul_le_mul_of_nonneg_left (distance_lag_singular_sum i T) (div_nonneg hK.le hTr.le)
    _ = _ := by field_simp

noncomputable def latentPrimeSiteKernel (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (i k : Fin M)
    (a b : (auxiliaryPrimes B).powerset) : ℝ :=
  candidateSiteKernel B L T H M τ C χ i k a.val b.val

theorem latentPrimeSiteKernel_realizes (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ)
    (S : Fin M → (auxiliaryPrimes B).powerset) (i k : Fin M) :
    realizedSiteKernel (latentPrimeSiteKernel B L T H M τ C χ) S i k =
      latentCandidateKernel B L T H M τ C (fun i => (S i).val) χ i k :=
  candidateSiteKernel_realizes B L T H M τ C χ (fun i => (S i).val) i k

theorem latentPrimeSiteKernel_row_mean
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      ∀ (i : Fin M) (a : (auxiliaryPrimes B).powerset),
      |siteRowMean (fun _ : Fin M => independentPrimeSetMass B)
        (latentPrimeSiteKernel B L T H M τ C χ) i a| ≤ K := by
  obtain ⟨K,hK,hbound⟩ := candidateSiteKernel_expected_degree hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hbound
  intro L T H M τ C hT hTs χ hχ i a
  have hnn : 0 ≤ siteRowMean (fun _ : Fin M => independentPrimeSetMass B)
      (latentPrimeSiteKernel B L T H M τ C χ) i a := by
    apply sum_nonneg
    intro j _
    apply finiteExpectation_nonneg _ _ (independentPrimeSetMass_nonneg B)
    intro b
    exact candidateSiteKernel_nonneg _ _ _ _ _ _ _ χ (fun e => (hχ e).1) _ _ _ _
  rw [abs_of_nonneg hnn]
  have he : siteRowMean (fun _ : Fin M => independentPrimeSetMass B)
      (latentPrimeSiteKernel B L T H M τ C χ) i a =
      ∑ k : Fin M, finiteExpectation (independentPrimeSetMass B)
        (fun R => candidateSiteKernel B L T H M τ C χ i k a.val R.val) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [candidateSiteKernel_diag,finiteExpectation,mul_zero,sum_const_zero,zero_add]
    rfl
  rw [he]
  exact hbound L T H M τ C hT hTs χ (fun e => (hχ e).2) i a.val (mem_powerset.mp a.property)

end JointDickman

end OAI

end
