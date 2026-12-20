import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmoothCoefficientMinorArc
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseErrorLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphCoefficientReindex
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseFeatureBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RemainderFailureWeight
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogErrorAllCutoffs

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DischargedSmoothMinorArc.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

open Classical in
theorem smooth_coefficient_minorArc_bounded_log
    {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ X θ : ℝ, 0 < X →
      (9/10 : ℝ)*B ≤ Real.log X → Real.log X ≤ (11/5 : ℝ)*B →
      ¬ InRationalArc θ ((B : ℝ)^12) ((B : ℝ)^13/X) →
      ∀ (w w' : ℝ → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ t, HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t, |w t| ≤ M) → (∀ t, |w' t| ≤ N) →
      (∀ t, t ≤ a ∨ b < t → w t = 0) →
      ‖smoothCoefficientAdditiveSum B X θ w‖ ≤
        C*b*(2*M+N*(b-a))*X*(B : ℝ)^(-1/2+ε) := by
  obtain ⟨C₀,hC₀,hbound⟩ := coefficient_minorArc_bounded_log hε
  have hb : 0 < b := ha.trans_le hab
  let C := C₀*(1+2*Real.pi*b)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlogb : ∀ᶠ B : ℕ in atTop, Real.log b ≤ (4/5:ℝ)*B :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<4/5)).eventually_ge_atTop _
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,minorArc_support_window (b := b) ha,eventually_ge_atTop 1,hlogb]
    with B hboundB hwindow hB hlogbB
  intro X θ hX hlogX hlogXhi hminor w w' M N hM hN hw hw' hwbound hw'bound hsupport
  obtain ⟨hXlarge,hwindowX⟩ := hwindow X hX hlogX
  let D := C*b*X*(B : ℝ)^(-1/2+ε)
  have hpartial : ∀ t ∈ Set.Icc (a*X) (b*X),
      ‖∑ n ∈ Icc 0 ⌊t⌋₊, (coefficientWeight B n : ℂ)*additivePhase ((n : ℝ)*θ)‖ ≤ D := by
    intro t ht
    obtain ⟨hY,hlogY,hXY,hYb⟩ := hwindowX t ht
    rw [coefficient_partial_sum_from_zero]
    have hY0 : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
    have hlogYhi : Real.log (⌊t⌋₊:ℝ) ≤ 3*(B:ℝ) := by
      have hh := Real.log_le_log hY0 hYb
      rw [Real.log_mul hb.ne' hX.ne'] at hh
      linarith
    exact (hboundB ⌊t⌋₊ X θ b (by omega) hlogY hlogYhi hXlarge hXY hYb hminor).trans
      (by
        dsimp [D,C]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
        nlinarith)
  have htest := complex_partial_summation_bound
    (fun n => (coefficientWeight B n : ℂ)*additivePhase ((n : ℝ)*θ))
    (scaledOscillatoryTest w 0 X) (scaledOscillatoryTestDeriv w w' 0 X)
    (a := a*X) (b := b*X) (D := D) (M := M) (N := N/X)
    (mul_nonneg ha.le hX.le) (mul_le_mul_of_nonneg_right hab hX.le)
    (by dsimp [D]; positivity) hM (div_nonneg hN hX.le)
    (fun t _ => hasDerivAt_scaledOscillatoryTest (hw (t/X)))
    (scaledOscillatoryTestDeriv_continuous (continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)) hw' 0 X).continuousOn
    (fun t _ => scaledOscillatoryTest_norm_le (hwbound (t/X)))
    (fun t _ => by
      simpa using scaledOscillatoryTestDeriv_norm_le (ξ := 0) hX
        (hwbound (t/X)) (hw'bound (t/X))) hpartial
  have hsum := tsum_eq_Ioc_of_scaled_support ha.le hab hX hsupport
    (fun n => (coefficientWeight B n : ℂ)*(w (n/X) : ℂ)*additivePhase ((n : ℝ)*θ))
    (fun n hn => by simp [hn])
  have hsum' : smoothCoefficientAdditiveSum B X θ w =
      ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
        scaledOscillatoryTest w 0 X n *
          ((coefficientWeight B n : ℂ)*additivePhase ((n : ℝ)*θ)) := by
    rw [smoothCoefficientAdditiveSum,hsum]
    apply sum_congr rfl
    intro n _
    simp only [scaledOscillatoryTest,oscillatoryTest,zero_mul]
    have hzero : additivePhase 0 = 1 := by simp [additivePhase]
    rw [hzero,mul_one]
    ring
  rw [hsum']
  refine htest.trans_eq ?_
  dsimp [D]
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/CandidateDefectPrimes.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def auxiliaryDivisors (B : ℕ) (z : ℤ) : Finset ℕ :=
  (auxiliaryPrimes B).filter (fun p => p ∣ z.natAbs)

theorem auxiliaryDivisors_mass {B : ℕ} {z : ℤ} (hz : z ≠ 0) {K : ℝ}
    (hsize : (z.natAbs : ℝ) ≤ Real.exp K) (hP : 0 < auxiliaryCutoff B) :
    (∑ p ∈ auxiliaryDivisors B z, 1/(p : ℝ)) ≤ K/(Real.log 2*auxiliaryCutoff B) := by
  apply large_prime_divisor_reciprocals hz _ _ (by exact_mod_cast hP) _ hsize
  · intro p hp
    obtain ⟨hp,hdiv⟩ := mem_filter.mp hp
    exact (auxiliaryPrimes_prime B p hp).mem_primeFactors hdiv (Int.natAbs_ne_zero.mpr hz)
  · intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2.le

open Classical in
noncomputable def candidateDefectPrimes {M : ℕ} (B : ℕ)
    (I : Finset (BlockCandidateIndex M)) : Finset ℕ :=
  I.biUnion (fun e => auxiliaryDivisors B (candidateQuotient e : ℤ) ∪
    (univ.biUnion (fun s : Fin M => auxiliaryDivisors B (candidateSiteValue e s))) ∪
    (I.biUnion (fun f => if e = f then ∅ else auxiliaryDivisors B (candidateRootDifference e f))))

open Classical in
theorem candidateDefectPrimes_mass {B L T H M : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B) (I : Finset (BlockCandidateIndex M))
    (ha : ∀ e ∈ I, BlockCandidateAdmissible B L T H τ C e)
    (hr : Set.InjOn blockCandidateRoot (I : Set (BlockCandidateIndex M))) :
    (∑ p ∈ candidateDefectPrimes B I, 1/(p : ℝ)) ≤
      (I.card : ℝ)*(2+5*(M : ℝ)+8*I.card)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
  let D := (B : ℝ)/(Real.log 2*auxiliaryCutoff B)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlocal (e : BlockCandidateIndex M) (he : e ∈ I) :
      (∑ p ∈ auxiliaryDivisors B (candidateQuotient e : ℤ) ∪
        (univ.biUnion (fun s : Fin M => auxiliaryDivisors B (candidateSiteValue e s))) ∪
        (I.biUnion (fun f => if e = f then ∅ else auxiliaryDivisors B (candidateRootDifference e f))),
        1/(p : ℝ)) ≤ (2+5*(M : ℝ)+8*I.card)*D := by
    have hc : (∑ p ∈ auxiliaryDivisors B (candidateQuotient e : ℤ), 1/(p : ℝ)) ≤ 2*D := by
      have hh := auxiliaryDivisors_mass (z := (candidateQuotient e : ℤ))
        (by exact_mod_cast (ha e he).2.2.2.1.ne')
        (by simpa only [Int.natAbs_natCast] using (candidate_quotient_exp_bounds (ha e he)).2) hP
      convert hh using 1; dsimp [D]; ring
    have hs : (∑ p ∈ univ.biUnion (fun s : Fin M => auxiliaryDivisors B (candidateSiteValue e s)),
        1/(p : ℝ)) ≤ (M : ℝ)*(5*D) := by
      apply (sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)).trans
      calc
        _ ≤ ∑ _s : Fin M, 5*D := sum_le_sum (fun s _ => by
          have hh := auxiliaryDivisors_mass (candidateSiteValue_ne_zero hB (ha e he) s)
            (candidateSiteValue_size hB hT hM (ha e he) s) hP
          convert hh using 1; dsimp [D]; ring)
        _ = _ := by simp
    have hd : (∑ p ∈ I.biUnion (fun f => if e = f then ∅ else
        auxiliaryDivisors B (candidateRootDifference e f)), 1/(p : ℝ)) ≤ (I.card : ℝ)*(8*D) := by
      apply (sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)).trans
      calc
        _ ≤ ∑ _f ∈ I, 8*D := sum_le_sum (fun f hf => by
          by_cases hef : e = f
          · simp only [hef,ite_true,sum_empty]; positivity
          · rw [ite_eq_right hef]
            have hroots : blockCandidateRoot e ≠ blockCandidateRoot f := fun h => hef (hr he hf h)
            have hh := auxiliaryDivisors_mass
              (candidateRootDifference_ne_zero (ha e he) (ha f hf) hroots)
              (candidateRootDifference_size hB hT hM (ha e he) (ha f hf)) hP
            convert hh using 1; dsimp [D]; ring)
        _ = _ := by simp
    calc
      _ ≤ ((∑ p ∈ auxiliaryDivisors B (candidateQuotient e : ℤ), 1/(p : ℝ))+
          ∑ p ∈ univ.biUnion (fun s : Fin M => auxiliaryDivisors B (candidateSiteValue e s)), 1/(p : ℝ))+
          ∑ p ∈ I.biUnion (fun f => if e = f then ∅ else
            auxiliaryDivisors B (candidateRootDifference e f)), 1/(p : ℝ) :=
        (sum_union_le_nonneg _ _ (fun p : ℕ => 1/(p : ℝ)) (fun _ => by positivity)).trans
          (add_le_add (sum_union_le_nonneg _ _ (fun p : ℕ => 1/(p : ℝ))
            (fun _ => by positivity)) le_rfl)
      _ ≤ 2*D+(M : ℝ)*(5*D)+(I.card : ℝ)*(8*D) := add_le_add (add_le_add hc hs) hd
      _ = _ := by ring
  calc
    _ ≤ ∑ e ∈ I, _ := sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _e ∈ I, (2+5*(M : ℝ)+8*I.card)*D := sum_le_sum hlocal
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; dsimp [D]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/CandidateGoodPrimes.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem candidateDefectPrimes_quotient_mem {B M p : ℕ}
    {I : Finset (BlockCandidateIndex M)} {e : BlockCandidateIndex M}
    (he : e ∈ I) (hp : p ∈ auxiliaryPrimes B) (hd : p ∣ candidateQuotient e) :
    p ∈ candidateDefectPrimes B I := by
  apply mem_biUnion.mpr
  refine ⟨e,he,mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ?_)))⟩
  exact mem_filter.mpr ⟨hp,by simpa only [Int.natAbs_natCast] using hd⟩

open Classical in
theorem candidateDefectPrimes_site_mem {B M p : ℕ}
    {I : Finset (BlockCandidateIndex M)} {e : BlockCandidateIndex M}
    (he : e ∈ I) (hp : p ∈ auxiliaryPrimes B) (s : Fin M)
    (hd : p ∣ (candidateSiteValue e s).natAbs) : p ∈ candidateDefectPrimes B I := by
  apply mem_biUnion.mpr
  refine ⟨e,he,mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ?_)))⟩
  exact mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨hp,hd⟩⟩

open Classical in
theorem candidateDefectPrimes_difference_mem {B M p : ℕ}
    {I : Finset (BlockCandidateIndex M)} {e f : BlockCandidateIndex M}
    (he : e ∈ I) (hf : f ∈ I) (hne : e ≠ f) (hp : p ∈ auxiliaryPrimes B)
    (hd : p ∣ (candidateRootDifference e f).natAbs) : p ∈ candidateDefectPrimes B I := by
  apply mem_biUnion.mpr
  refine ⟨e,he,mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨f,hf,?_⟩))⟩
  rw [ite_eq_right hne]
  exact mem_filter.mpr ⟨hp,hd⟩

open Classical in
theorem candidate_good_prime_roots {B M p : ℕ} [Fact p.Prime]
    (I : Finset (BlockCandidateIndex M)) (hp : p ∈ auxiliaryPrimes B)
    (hgood : p ∉ candidateDefectPrimes B I) :
    Set.InjOn (candidateModRoot p) (I : Set (BlockCandidateIndex M)) ∧
      ∀ e ∈ I, ∀ s : Fin M, candidateModRoot p e ≠ blockSiteRoot M p s := by
  have hc (e : BlockCandidateIndex M) (he : e ∈ I) : ¬ p ∣ candidateQuotient e :=
    fun hd => hgood (candidateDefectPrimes_quotient_mem he hp hd)
  constructor
  · intro e he f hf hroot
    by_contra hne
    exact hgood (candidateDefectPrimes_difference_mem he hf hne hp
      (candidateModRoot_collision e f (hc e he) (hc f hf) hroot))
  · intro e he s hroot
    exact hgood (candidateDefectPrimes_site_mem he hp s
      (candidateModRoot_site_collision e s (hc e he) hroot))

open Classical in
theorem unoccupied_candidate_test_bound {B M p : ℕ} [Fact p.Prime]
    (I : Finset (BlockCandidateIndex M)) (hp : p ∈ auxiliaryPrimes B)
    (hgood : p ∉ candidateDefectPrimes B I) (hsize : M < p) (hhalf : 2*M ≤ p)
    (F : Finset (BlockCandidateIndex M) → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ S ∈ I.powerset, |F S| ≤ L) :
    |(∑ r ∈ univ \ (univ.image (blockSiteRoot M p)), F (rootHitSet I (candidateModRoot p) r))/
      ((p-M : ℕ) : ℝ) -
      ∑ S ∈ I.powerset, bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S * F S| ≤
        8*L*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2 := by
  have hcard : (univ.image (blockSiteRoot M p)).card = M := by
    rw [card_image_of_injective _ (blockSiteRoot_injective M p hsize),card_univ,Fintype.card_fin]
  obtain ⟨hinj,havoid⟩ := candidate_good_prime_roots I hp hgood
  have hnot (e : BlockCandidateIndex M) (he : e ∈ I) :
      candidateModRoot p e ∉ univ.image (blockSiteRoot M p) := by
    rintro h
    obtain ⟨s,_,hs⟩ := mem_image.mp h
    exact havoid e he s hs.symm
  have hh := unoccupied_roots_test_bound I (candidateModRoot p) hinj
    (univ.image (blockSiteRoot M p)) (by rwa [hcard]) (by rwa [hcard]) hnot F hL hF
  simpa only [hcard] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/HigherPrimeDigits.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem prime_square_affine_digit {p : ℕ} (hp : p ≠ 0) {z c t : ℤ}
    (hz : (p : ℤ) ∣ z) :
    (p : ℤ)^2 ∣ z+(p : ℤ)*c*t ↔ (p : ℤ) ∣ z/p+c*t := by
  obtain ⟨k,rfl⟩ := hz
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  rw [Int.mul_ediv_cancel_left _ hp0, pow_two]
  have he : (p : ℤ)*k+(p : ℤ)*c*t = (p : ℤ)*(k+c*t) := by ring
  rw [he,Int.mul_dvd_mul_iff_left hp0]

noncomputable def higherDigitRoot (p : ℕ) [Fact p.Prime] (z c : ℤ) : ZMod p :=
  -(z/p : ℤ)/(c : ZMod p)


theorem prime_square_digit_root {p : ℕ} [Fact p.Prime] {z c : ℤ}
    (hz : (p : ℤ) ∣ z) (hc : ¬ (p : ℤ) ∣ c) (t : ZMod p) :
    ((p : ℤ)^2 ∣ z+(p : ℤ)*c*(t.val : ℤ)) ↔ t = higherDigitRoot p z c := by
  rw [prime_square_affine_digit (Fact.out : p.Prime).ne_zero hz]
  have hc0 : (c : ZMod p) ≠ 0 :=
    fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, higherDigitRoot, eq_div_iff hc0]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  constructor <;> intro h <;> linear_combination h


theorem prime_square_digit_probability {p : ℕ} [Fact p.Prime] {z c : ℤ}
    (hz : (p : ℤ) ∣ z) (hc : ¬ (p : ℤ) ∣ c) :
    (∑ t : ZMod p, if (p : ℤ)^2 ∣ z+(p : ℤ)*c*(t.val : ℤ)
      then (1 : ℝ) else 0)/(p : ℝ) = 1/(p : ℝ) := by
  simp_rw [prime_square_digit_root hz hc]
  simp

theorem affine_numerator_digit_probability {p : ℕ} [Fact p.Prime]
    (c b r i : ℤ) (hz : (p : ℤ) ∣ c*(r+i)-b) (hc : ¬ (p : ℤ) ∣ c) :
    (∑ t : ZMod p, if (p : ℤ)^2 ∣ c*(r+(p : ℤ)*(t.val : ℤ)+i)-b
      then (1 : ℝ) else 0)/(p : ℝ) = 1/(p : ℝ) := by
  have he (t : ZMod p) :
      c*(r+(p : ℤ)*(t.val : ℤ)+i)-b = (c*(r+i)-b)+(p : ℤ)*c*(t.val : ℤ) := by ring
  simp_rw [he]
  exact prime_square_digit_probability hz hc


theorem prime_square_digit_probability_le {p : ℕ} [Fact p.Prime] (z c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) :
    (∑ t : ZMod p, if (p : ℤ)^2 ∣ z+(p : ℤ)*c*(t.val : ℤ)
      then (1 : ℝ) else 0)/(p : ℝ) ≤ 1/(p : ℝ) := by
  by_cases hz : (p : ℤ) ∣ z
  · exact (prime_square_digit_probability hz hc).le
  · have hn (t : ZMod p) : ¬ (p : ℤ)^2 ∣ z+(p : ℤ)*c*(t.val : ℤ) := by
      intro h
      have hpz : (p : ℤ) ∣ z+(p : ℤ)*c*(t.val : ℤ) :=
        (dvd_pow_self _ (by omega : 2 ≠ 0)).trans h
      have hpt : (p : ℤ) ∣ (p : ℤ)*c*(t.val : ℤ) := by
        exact ⟨c*(t.val : ℤ),by ring⟩
      exact hz (by simpa using dvd_sub hpz hpt)
    simp only [hn,ite_false,sum_const_zero,zero_div]
    positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeDigitDecomposition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def primeDigits (p : ℕ) (x : ZMod (p^2)) : ZMod p × ZMod p :=
  ((x.val : ZMod p), (x.val/p : ZMod p))

noncomputable def joinPrimeDigits (p : ℕ) (x : ZMod p × ZMod p) : ZMod (p^2) :=
  (x.1.val+p*x.2.val : ℕ)

theorem primeDigits_join {p : ℕ} [NeZero p] (x : ZMod p × ZMod p) :
    primeDigits p (joinPrimeDigits p x) = x := by
  have hp : 0 < p := NeZero.pos p
  have hb : x.1.val+p*x.2.val < p^2 := by
    have h1 := x.1.val_lt
    have h2 := x.2.val_lt
    nlinarith
  unfold primeDigits joinPrimeDigits
  rw [ZMod.val_natCast_of_lt hb]
  apply Prod.ext
  · simp
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt x.1.val_lt, zero_add]
    exact ZMod.natCast_zmod_val _

theorem join_primeDigits {p : ℕ} [NeZero p] (x : ZMod (p^2)) :
    joinPrimeDigits p (primeDigits p x) = x := by
  have hp : 0 < p := NeZero.pos p
  have hq : x.val/p < p := (Nat.div_lt_iff_lt_mul hp).mpr (by
    simpa only [pow_two] using x.val_lt)
  unfold joinPrimeDigits primeDigits
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hq, Nat.mod_add_div]
  exact ZMod.natCast_zmod_val _

noncomputable def primeDigitEquiv (p : ℕ) [NeZero p] :
    ZMod (p^2) ≃ ZMod p × ZMod p where
  toFun := primeDigits p
  invFun := joinPrimeDigits p
  left_inv := join_primeDigits
  right_inv := primeDigits_join

theorem primeSquare_digit_mean {p : ℕ} [NeZero p]
    (F : ZMod p → ZMod p → ℝ) :
    (∑ x : ZMod (p^2), F (primeDigits p x).1 (primeDigits p x).2)/(p : ℝ)^2 =
      (∑ r : ZMod p, ∑ t : ZMod p, F r t)/(p : ℝ)^2 := by
  congr 1
  have h := (primeDigitEquiv p).sum_comp (fun x => F x.1 x.2)
  exact h.trans (Fintype.sum_prod_type _)


theorem primeSquare_first_digit_test {p : ℕ} [NeZero p]
    (f : ZMod p → ℝ) (g : ZMod p → ZMod p → ℝ) :
    (∑ x : ZMod (p^2), f (primeDigits p x).1 *
      g (primeDigits p x).1 (primeDigits p x).2)/(p : ℝ)^2 =
      ∑ r : ZMod p, (f r/(p : ℝ))*((∑ t : ZMod p, g r t)/(p : ℝ)) := by
  rw [primeSquare_digit_mean (fun r t => f r * g r t)]
  simp_rw [← mul_sum]
  rw [sum_div]
  apply sum_congr rfl
  intro r _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeDigitArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

theorem primeDigits_first {p : ℕ} [NeZero p] (u : ℕ) :
    (primeDigits p (u : ZMod (p^2))).1 = (u : ZMod p) := by
  change (((u : ZMod (p^2)).val : ℕ) : ZMod p) = (u : ZMod p)
  rw [ZMod.val_natCast,← ZMod.natCast_mod _ p,← ZMod.natCast_mod u p]
  congr 1
  exact Nat.mod_mod_of_dvd u (dvd_pow_self _ (by omega : 2 ≠ 0))

theorem prime_square_affine_digits {p : ℕ} [NeZero p] (u : ℕ) (c b i : ℤ) :
    (p : ℤ)^2 ∣ c*((u : ℤ)+i)-b ↔
    (p : ℤ)^2 ∣ c*((primeDigits p (u : ZMod (p^2))).1.val+
      (p : ℤ)*(primeDigits p (u : ZMod (p^2))).2.val+i)-b := by
  have he := join_primeDigits (u : ZMod (p^2))
  change (((primeDigits p (u : ZMod (p^2))).1.val+
    p*(primeDigits p (u : ZMod (p^2))).2.val : ℕ) : ZMod (p^2)) = (u : ZMod (p^2)) at he
  have hv : ((c*((u : ℤ)+i)-b : ℤ) : ZMod (p^2)) =
      ((c*((primeDigits p (u : ZMod (p^2))).1.val+
        (p : ℤ)*(primeDigits p (u : ZMod (p^2))).2.val+i)-b : ℤ) : ZMod (p^2)) := by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast]
    have he' := he
    push_cast at he'
    conv_lhs => rw [← he']
  have hi (z : ℤ) : (z : ZMod (p^2)) = 0 ↔ (p : ℤ)^2 ∣ z := by
    have heq : ((p^2 : ℕ) : ℤ) = (p : ℤ)^2 := by simp
    rw [← heq]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd z (p^2)
  rw [← hi,← hi,hv]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeDigitCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def primeDigitFamilyEquiv (P : Finset ℕ)
    [∀ p : P, NeZero p.val] :
    (∀ p : P, ZMod (p.val^2)) ≃ ((∀ p : P, ZMod p.val) × (∀ p : P, ZMod p.val)) where
  toFun x := (fun p => (primeDigits p.val (x p)).1, fun p => (primeDigits p.val (x p)).2)
  invFun x := fun p => joinPrimeDigits p.val (x.1 p,x.2 p)
  left_inv x := by funext p; exact join_primeDigits (x p)
  right_inv x := by
    apply Prod.ext <;> funext p
    · exact congrArg Prod.fst (primeDigits_join (x.1 p,x.2 p))
    · exact congrArg Prod.snd (primeDigits_join (x.1 p,x.2 p))


theorem prime_square_crt_digits (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (hP : ∀ p ∈ P, p.Prime)
    (F : (∀ p : P, ZMod p.val) → (∀ p : P, ZMod p.val) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P, p^2),
      F (fun p => (primeDigits p.val (n : ZMod (p.val^2))).1)
        (fun p => (primeDigits p.val (n : ZMod (p.val^2))).2)) /
      (∏ p ∈ P, (p : ℝ)^2) =
    (∑ r, ∑ t, F r t) / (∏ p ∈ P, (p : ℝ)^2) := by
  classical
  have hcop : Pairwise (fun p q : P => (p.val^2).Coprime (q.val^2)) := by
    intro p q hpq
    exact ((Nat.coprime_primes (hP p.val p.property) (hP q.val q.property)).mpr
      (fun h => hpq (Subtype.ext h))).pow _ _
  let G := fun x : ∀ p : P, ZMod (p.val^2) =>
    F (fun p => (primeDigits p.val (x p)).1) (fun p => (primeDigits p.val (x p)).2)
  have h := crt_uniform_mean (fun p : P => p.val^2) hcop G
  rw [P.prod_coe_sort (fun p : ℕ => p^2)] at h
  have hd : (∏ p : P, ((p.val^2 : ℕ) : ℝ)) = ∏ p ∈ P, (p : ℝ)^2 := by
    simp only [Nat.cast_pow]
    exact prod_coe_sort P (fun p : ℕ => (p : ℝ)^2)
  rw [hd] at h
  have hw (x : ∀ p : P, ZMod (p.val^2)) :
      finiteProductMass (fun p : P => fun _ : ZMod (p.val^2) => 1/((p.val^2 : ℕ) : ℝ)) x =
        1/(∏ p ∈ P, (p : ℝ)^2) := by
    simp only [finiteProductMass,prod_div_distrib,prod_const_one,hd]
  simp_rw [hw,one_div_mul_eq_div] at h
  rw [← sum_div] at h
  have hs : (∑ x, G x) = ∑ r, ∑ t, F r t := by
    have he := (primeDigitFamilyEquiv P).sum_comp (fun x => F x.1 x.2)
    exact he.trans (Fintype.sum_prod_type _)
  exact h.trans (congrArg (fun x => x/(∏ p ∈ P, (p : ℝ)^2)) hs)

end JointDickman

end OAI

end
