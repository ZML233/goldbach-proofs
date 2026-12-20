import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorBoxRegularity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticGraphSymmetry
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedCandidateMultiplicity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeProductGcdError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceMovingCutoff
import Mathlib.MeasureTheory.Integral.Average
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedSmoothFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRemainderError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszHingeBounds
import Mathlib.Analysis.Asymptotics.Defs

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateScalarIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem candidateQuotient_of_relation {M : ℕ} {e : BlockCandidateIndex M} {c : ℕ}
    (hj : 0 < candidateLag e)
    (he : candidateHigh e = candidateLow e+candidateLag e*c) :
    candidateQuotient e = c := by
  unfold candidateQuotient
  rw [he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left c hj]

open Classical in
theorem amplificationScalarWeight_support {B j T c b a : ℕ}
    (hB : 0 < B) (hT : 0 < T) (hc : 0 < c)
    (hw : amplificationScalarWeight B j T c b a ≠ 0) :
    a = b+j*c ∧ coefficientWeight B c ≠ 0 ∧
      (B : ℝ) ≤ Real.log c ∧ Real.log c ≤ 2*B ∧
      T*c ≤ b ∧ b ≤ 2*T*c ∧ T*c ≤ a ∧ a ≤ 2*T*c ∧
      c = ∏ p ∈ coefficientPrimeSet B c,p := by
  have he : a = b+j*c := by
    by_contra h
    exact hw (by simp [amplificationScalarWeight,h])
  rw [amplificationScalarWeight,ite_eq_left he] at hw
  obtain ⟨hcoef,hprod⟩ := mul_ne_zero_iff.mp hw
  obtain ⟨hprod,hb⟩ := mul_ne_zero_iff.mp hprod
  obtain ⟨hlog,ha⟩ := mul_ne_zero_iff.mp hprod
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hTC : (0 : ℝ) < T*c := by positivity
  have hl := amplificationBump_support hlog
  have hla := amplificationBump_support ha
  have hlb := amplificationBump_support hb
  have hloglo : (B : ℝ) ≤ Real.log c := by
    have := (lt_div_iff₀ hBr).mp hl.1
    linarith
  have hloghi : Real.log c ≤ 2*B := ((div_lt_iff₀ hBr).mp hl.2).le
  have hlo (n : ℕ) (h : 1 < (n : ℝ)/(T*c)) : T*c ≤ n := by
    have := (lt_div_iff₀ hTC).mp h
    have hn : (T : ℝ)*c ≤ n := by simpa only [one_mul] using this.le
    exact_mod_cast hn
  have hhi (n : ℕ) (h : (n : ℝ)/(T*c) < 2) : n ≤ 2*T*c := by
    have hh := (div_lt_iff₀ hTC).mp h
    have hn : (n : ℝ) ≤ 2*(T : ℝ)*c := by simpa only [mul_assoc] using hh.le
    exact_mod_cast hn
  refine ⟨he,hcoef,hloglo,hloghi,hlo b hlb.1,hhi b hlb.2,
    hlo a hla.1,hhi a hla.2,?_⟩
  apply coefficientWeight_eq_primeProduct hcoef
  change (c : ℝ) ≤ Real.exp (4*(B : ℝ))
  rw [← Real.exp_log hcr]
  apply Real.exp_le_exp.mpr
  linarith

open Classical in

theorem candidateAdmissible_of_scalar {B L T H M c : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hc : 0 < c)
    {i t : Fin M} (hit : i < t) {A D : Finset ℕ}
    (hH : H < t.val-i.val) (hjT : t.val-i.val < T)
    (hw : amplificationScalarWeight B (t.val-i.val) T c
      (∏ p ∈ A,p) (∏ p ∈ D,p) ≠ 0)
    (hcop : (∏ p ∈ A,p).Coprime (∏ p ∈ D,p))
    (hreg : RegularPrimeSet B L τ C (coefficientPrimeSet B c)) :
    BlockCandidateAdmissible B L T H τ C ((i,t),(A,D)) := by
  obtain ⟨he,hcoef,hlo,hhi,hbl,hbu,hal,hau,hprod⟩ :=
    amplificationScalarWeight_support hB hT hc hw
  have hj : 0 < candidateLag ((i,t),(A,D)) := by
    change 0 < t.val-i.val
    exact Nat.sub_pos_of_lt hit
  have heq : candidateHigh ((i,t),(A,D)) =
      candidateLow ((i,t),(A,D))+candidateLag ((i,t),(A,D))*c := he
  have hq := candidateQuotient_of_relation hj heq
  have hcop' := (additive_triple_coprime_iff he).mpr hcop.symm
  unfold BlockCandidateAdmissible
  rw [hq]
  exact ⟨hit,hH,hjT,hc,heq,hcop,hcop'.2.2,hcop'.2.1,hprod,hreg,
    hlo,hhi,hbl,hbu,hal,hau⟩

open Classical in
noncomputable def regularCandidateScalar {M : ℕ} (B L T H : ℕ) (τ C : ℝ)
    (e : BlockCandidateIndex M) : ℝ :=
  if BlockCandidateAdmissible B L T H τ C e then
    regularCoefficientWeight B L τ C (candidateQuotient e)*
      candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e
  else 0

open Classical in

theorem regularCandidateScalar_eq_of_relation {B L T H M c : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hc : 0 < c)
    {i t : Fin M} (hit : i < t) {A D : Finset ℕ}
    (hH : H < t.val-i.val) (hjT : t.val-i.val < T)
    (he : (∏ p ∈ D,p) = (∏ p ∈ A,p)+(t.val-i.val)*c) :
    regularCandidateScalar B L T H τ C ((i,t),(A,D)) =
      if (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) ∧
          RegularPrimeSet B L τ C (coefficientPrimeSet B c) then
        amplificationScalarWeight B (t.val-i.val) T c (∏ p ∈ A,p) (∏ p ∈ D,p)
      else 0 := by
  have hj : 0 < candidateLag ((i,t),(A,D)) := Nat.sub_pos_of_lt hit
  have hq : candidateQuotient ((i,t),(A,D)) = c := candidateQuotient_of_relation hj he
  have hcut : candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T)
      ((i,t),(A,D)) =
      amplificationBump (Real.log c/B)*amplificationBump ((∏ p ∈ D,p : ℕ)/(T*c : ℝ))*
        amplificationBump ((∏ p ∈ A,p : ℕ)/(T*c : ℝ)) := by
    simp only [candidateCutoff,amplificationOuterWeight,amplificationInnerWeight,
      hq,candidateHigh,candidateLow]
  by_cases ha : BlockCandidateAdmissible B L T H τ C ((i,t),(A,D))
  · have hp : (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) ∧
        RegularPrimeSet B L τ C (coefficientPrimeSet B c) := by
      exact ⟨ha.2.2.2.2.2.1,by simpa only [hq] using ha.2.2.2.2.2.2.2.2.2.1⟩
    rw [regularCandidateScalar,ite_eq_left ha,ite_eq_left hp,hq,hcut,
      regularCoefficientWeight,ite_eq_left hp.2,
      amplificationScalarWeight,ite_eq_left he]
  · rw [regularCandidateScalar,ite_eq_right ha]
    by_cases hp : (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) ∧
        RegularPrimeSet B L τ C (coefficientPrimeSet B c)
    · rw [ite_eq_left hp]
      symm
      by_contra hw
      exact ha (candidateAdmissible_of_scalar hB hT hc hit hH hjT hw hp.1 hp.2)
    · rw [ite_eq_right hp]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateScalarSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def regularArithmeticScalar (B L j : ℕ) (τ C : ℝ) (T : ℕ)
    (c b a : ℕ) : ℝ :=
  if b.Coprime a ∧ RegularPrimeSet B L τ C (coefficientPrimeSet B c) then
    amplificationScalarWeight B j T c b a else 0

open Classical in
theorem regularCandidateScalar_eq_sum {B L T H M V : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T)
    (hV : ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V)
    {i t : Fin M} (hit : i < t) {A D : Finset ℕ}
    (hH : H < t.val-i.val) (hjT : t.val-i.val < T) :
    regularCandidateScalar B L T H τ C ((i,t),(A,D)) =
      ∑ c ∈ Ioc 0 V, regularArithmeticScalar B L (t.val-i.val) τ C T c
        (∏ p ∈ A,p) (∏ p ∈ D,p) := by
  have hj : 0 < candidateLag ((i,t),(A,D)) := Nat.sub_pos_of_lt hit
  symm
  by_cases ha : BlockCandidateAdmissible B L T H τ C ((i,t),(A,D))
  · rcases ha with ⟨_,_,_,hq,he,_,_,_,_,_,_,hqhi,_,_,_,_⟩
    have hmem : candidateQuotient ((i,t),(A,D)) ∈ Ioc 0 V := by
      refine mem_Ioc.mpr ⟨hq,?_⟩
      apply le_trans _ hV
      apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
      rw [← Real.exp_log (by exact_mod_cast hq : (0 : ℝ) < candidateQuotient ((i,t),(A,D)))]
      exact Real.exp_le_exp.mpr hqhi
    rw [sum_eq_single (candidateQuotient ((i,t),(A,D)))]
    · exact (regularCandidateScalar_eq_of_relation hB hT hq hit hH hjT he).symm
    · intro c hc hne
      by_contra hn
      have hp : (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) ∧
          RegularPrimeSet B L τ C (coefficientPrimeSet B c) := by
        by_contra hp
        exact hn (by simp only [regularArithmeticScalar,ite_eq_right hp])
      have hw : amplificationScalarWeight B (t.val-i.val) T c
          (∏ p ∈ A,p) (∏ p ∈ D,p) ≠ 0 := by
        simpa only [regularArithmeticScalar,ite_eq_left hp] using hn
      have hec := (amplificationScalarWeight_support hB hT (mem_Ioc.mp hc).1 hw).1
      exact hne (candidateQuotient_of_relation hj hec).symm
    · intro hnot
      exact False.elim (hnot hmem)
  · rw [regularCandidateScalar,ite_eq_right ha]
    apply sum_eq_zero
    intro c hc
    by_cases hp : (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) ∧
        RegularPrimeSet B L τ C (coefficientPrimeSet B c)
    · rw [regularArithmeticScalar,ite_eq_left hp]
      by_contra hw
      exact ha (candidateAdmissible_of_scalar hB hT (mem_Ioc.mp hc).1 hit hH hjT hw hp.1 hp.2)
    · exact ite_eq_right hp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateFairArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def regularRetainedArithmeticKernel (B L j : ℕ) (τ C : ℝ)
    (T V : ℕ) (S R : Finset ℕ) : ℝ :=
  B*∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
    ∑ c ∈ Ioc 0 V, subsetRetentionMass S A*subsetRetentionMass R D*
      (if (RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A)) ∧
          (RegularPrimeSet B L τ C D ∧ RegularPrimeSet B L τ C (R \ D)) then
        regularArithmeticScalar B L j τ C T c (∏ p ∈ A,p) (∏ p ∈ D,p)
      else 0)

open Classical in

theorem candidateSiteKernel_eq_regularArithmetic {B L T H M V : ℕ} {τ C : ℝ}
    (hB : 1 < B) (hT : 0 < T)
    (hV : ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V)
    (i t : Fin M) (hit : i < t)
    (hH : H < t.val-i.val) (hjT : t.val-i.val < T)
    {S R : Finset ℕ} (hS : S ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B) :
    candidateSiteKernel B L T H M τ C
      (candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T)) i t S R =
      independentRootMean B L τ C*
        regularRetainedArithmeticKernel B L (t.val-i.val) τ C T V S R := by
  rw [candidateSiteKernel_fair_sum hB _ i t hit hS hR]
  unfold regularRetainedArithmeticKernel
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  have hp :
      (if BlockCandidateAdmissible B L T H τ C ((i,t),(A,D)) ∧
          (RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A)) ∧
          (RegularPrimeSet B L τ C D ∧ RegularPrimeSet B L τ C (R \ D)) then
        regularCoefficientWeight B L τ C (candidateQuotient ((i,t),(A,D)))*
          candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) ((i,t),(A,D))
      else 0) =
      ∑ c ∈ Ioc 0 V,
        if (RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A)) ∧
            (RegularPrimeSet B L τ C D ∧ RegularPrimeSet B L τ C (R \ D)) then
          regularArithmeticScalar B L (t.val-i.val) τ C T c (∏ p ∈ A,p) (∏ p ∈ D,p)
        else 0 := by
    by_cases hr : (RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A)) ∧
        (RegularPrimeSet B L τ C D ∧ RegularPrimeSet B L τ C (R \ D))
    · simp only [hr,and_true,ite_true]
      exact regularCandidateScalar_eq_sum (by omega) hT hV hit hH hjT
    · simp only [hr,and_false,ite_false,sum_const_zero]
  rw [hp]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro c _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SeparatedCellIntegral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory
open scoped Classical

lemma unit_measure_integral_sample {E : Set ℝ} (F : ℝ → ℝ)
    (hF : IntegrableOn F E) (hF0 : ∀ x ∈ E, 0 ≤ F x)
    (hE : volume E ≠ 0) (hEf : volume E ≠ ⊤) (hE1 : volume.real E ≤ 1) :
    ∃ x ∈ E, (∫ t in E, F t) ≤ F x := by
  obtain ⟨x,hx,havg⟩ := exists_setAverage_le hE hEf hF
  have hr : 0 < volume.real E := ENNReal.toReal_pos hE hEf
  rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul] at havg
  exact ⟨x,hx,((div_le_iff₀ hr).mp havg).trans
    (mul_le_of_le_one_right (hF0 x hx) hE1)⟩


theorem separated_cell_integral_bound (I : Finset ℕ) (E : ℕ → Set ℝ)
    (S : Set ℝ) (F : ℝ → ℝ) (B : ℝ)
    (hF : ∀ i ∈ I, IntegrableOn F (E i)) (hF0 : ∀ x ∈ S, 0 ≤ F x)
    (hES : ∀ i ∈ I, E i ⊆ S)
    (hEf : ∀ i ∈ I, volume (E i) ≠ ⊤)
    (hE1 : ∀ i ∈ I, volume.real (E i) ≤ 1)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ E i, ∀ y ∈ E j, 1 ≤ |x-y|)
    (hsample : ∀ U : Finset ℝ, (∀ x ∈ U, x ∈ S) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) → (∑ x ∈ U, F x) ≤ B) :
    (∑ i ∈ I, ∫ t in E i, F t) ≤ B := by
  let J := I.filter (fun i => volume (E i) ≠ 0)
  have hex : ∀ i ∈ J, ∃ x ∈ E i, (∫ t in E i, F t) ≤ F x := by
    intro i hi
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    exact unit_measure_integral_sample F (hF i hi) (fun x hx => hF0 x (hES i hi hx))
      hz (hEf i hi) (hE1 i hi)
  let pick : ℕ → ℝ := fun i => if hi : i ∈ J then (hex i hi).choose else 0
  have hpick : ∀ i ∈ J, pick i ∈ E i ∧ (∫ t in E i, F t) ≤ F (pick i) := by
    intro i hi
    dsimp only [pick]
    rw [dite_eq_left hi]
    exact (hex i hi).choose_spec
  have hinj : Set.InjOn pick J := by
    intro i hi j hj hij
    by_contra hne
    have hh := hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne
      (pick i) (hpick i hi).1 (pick j) (hpick j hj).1
    rw [hij,sub_self,abs_zero] at hh
    norm_num at hh
  have hsum : (∑ i ∈ I, ∫ t in E i, F t) = ∑ i ∈ J, ∫ t in E i, F t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hij
    have hz : volume (E i) = 0 := by
      by_contra hz
      exact hij (mem_filter.mpr ⟨hi,hz⟩)
    rw [Measure.restrict_eq_zero.mpr hz]
    simp
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ J, F (pick i) := sum_le_sum (fun i hi => (hpick i hi).2)
    _ = ∑ x ∈ J.image pick, F x := (sum_image hinj).symm
    _ ≤ B := hsample _ (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact hES i (mem_filter.mp hi).1 (hpick i hi).1) (by
      intro x hx y hy hxy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
        (fun hij => hxy (congrArg pick hij)) (pick i) (hpick i hi).1 (pick j) (hpick j hj).1)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IntegralFromSamples.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory Function
open scoped Classical

lemma unit_grid_cover {a : ℝ} {M : ℕ} {S : Set ℝ}
    (hS : S ⊆ Set.Ico a (a+M)) :
    S = ⋃ j ∈ range M, S ∩ Set.Ico (a+j) (a+(j+1:ℕ)) := by
  ext t
  constructor
  · intro ht
    have hs := hS ht
    let j := ⌊t-a⌋₊
    have hta : 0 ≤ t-a := by linarith [hs.1]
    have hj : j < M := (Nat.floor_lt hta).mpr (by linarith [hs.2])
    have hlo := Nat.floor_le hta
    have hhi := Nat.lt_floor_add_one (t-a)
    refine Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,ht,?_,?_⟩
    · dsimp [j]
      linarith
    · change t < a+(j+1:ℕ)
      push_cast
      dsimp [j]
      linarith
  · intro ht
    obtain ⟨j,_,ht⟩ := Set.mem_iUnion₂.mp ht
    exact ht.1

lemma unit_grid_same_parity_separated (a : ℝ) {i j : ℕ}
    (hp : i % 2=j % 2) (hne : i≠j) {x y : ℝ}
    (hx : x ∈ Set.Ico (a+i) (a+(i+1:ℕ)))
    (hy : y ∈ Set.Ico (a+j) (a+(j+1:ℕ))) : 1 ≤ |x-y| := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hgap : i+2 ≤ j := by omega
    have hgr : (i:ℝ)+2 ≤ j := by exact_mod_cast hgap
    have hxi : x < a+(i:ℝ)+1 := by simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hx.2
    have hyl : a+(j:ℝ) ≤ y := hy.1
    have hh : 1 ≤ y-x := by linarith
    exact hh.trans (by simpa only [abs_sub_comm] using le_abs_self (y-x))
  · have hgap : j+2 ≤ i := by omega
    have hgr : (j:ℝ)+2 ≤ i := by exact_mod_cast hgap
    have hyj : y < a+(j:ℝ)+1 := by simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hy.2
    have hxl : a+(i:ℝ) ≤ x := hx.1
    exact (show 1 ≤ x-y by linarith).trans (le_abs_self _)


theorem integral_le_twice_separated_samples (S : Set ℝ) (hSm : MeasurableSet S)
    (F : ℝ → ℝ) (hF0 : ∀ x ∈ S, 0 ≤ F x) (a : ℝ) (M : ℕ)
    (hS : S ⊆ Set.Ico a (a+M)) (hF : IntegrableOn F (Set.Ico a (a+M))) (B : ℝ)
    (hsample : ∀ U : Finset ℝ, (∀ x ∈ U, x ∈ S) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) → (∑ x ∈ U, F x) ≤ B) :
    (∫ x in S, F x) ≤ 2*B := by
  let E := fun j : ℕ => S ∩ Set.Ico (a+j) (a+(j+1:ℕ))
  have hEi : ∀ j ∈ range M, IntegrableOn F (E j) :=
    fun j _ => hF.mono_set (fun x hx => hS hx.1)
  have hEm : ∀ j ∈ range M, MeasurableSet (E j) := fun _ _ => hSm.inter measurableSet_Ico
  have hEf : ∀ j ∈ range M, volume (E j) ≠ ⊤ := by
    intro j _
    exact ne_top_of_le_ne_top (measure_Ico_lt_top (μ := volume)).ne
      (measure_mono Set.inter_subset_right)
  have hE1 : ∀ j ∈ range M, volume.real (E j) ≤ 1 := by
    intro j _
    have hh := measureReal_mono (μ := volume)
      (show E j ⊆ Set.Ico (a+j) (a+(j+1:ℕ)) from Set.inter_subset_right)
      (measure_Ico_lt_top (μ := volume)).ne
    rw [Real.volume_real_Ico] at hh
    have he : a+((j+1:ℕ):ℝ)-(a+(j:ℝ))=1 := by push_cast; ring
    simpa only [he,max_eq_left (by norm_num : (0:ℝ)≤1)] using hh
  have hdis : Set.Pairwise (↑(range M)) (Disjoint on E) := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hxL := hx.2.1
    have hxU := hx.2.2
    have hyL := hy.2.1
    have hyU := hy.2.2
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      push_cast at hxU
      linarith
    · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast hji
      push_cast at hyU
      linarith
  have hI : (∫ x in S, F x) = ∑ j ∈ range M, ∫ x in E j, F x := by
    calc
      _ = ∫ x in ⋃ j ∈ range M, E j, F x := by
        rw [← unit_grid_cover hS]
      _ = _ := integral_biUnion_finset (range M) hEm hdis hEi
  let I₀ := (range M).filter (fun j => j % 2=0)
  let I₁ := (range M).filter (fun j => ¬j % 2=0)
  have hclass (I : Finset ℕ) (hI : I ⊆ range M)
      (hp : ∀ i ∈ I, ∀ j ∈ I, i % 2=j % 2) : (∑ j ∈ I, ∫ x in E j, F x) ≤ B := by
    apply separated_cell_integral_bound I E S F B (fun j hj => hEi j (hI hj)) hF0
      (fun _ _ => Set.inter_subset_left) (fun j hj => hEf j (hI hj))
      (fun j hj => hE1 j (hI hj)) _ hsample
    intro i hi j hj hne x hx y hy
    exact unit_grid_same_parity_separated a (hp i hi j hj) hne hx.2 hy.2
  have h₀ := hclass I₀ (filter_subset _ _) (by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have h₁ := hclass I₁ (filter_subset _ _) (by
    intro i hi j hj
    have hi := (mem_filter.mp hi).2
    have hj := (mem_filter.mp hj).2
    omega)
  rw [hI,← sum_filter_add_sum_filter_not (range M) (fun j => j % 2=0)]
  change (∑ j ∈ I₀, ∫ x in E j, F x)+(∑ j ∈ I₁, ∫ x in E j, F x) ≤ 2*B
  linarith

theorem bounded_integral_le_twice_samples (S : Set ℝ) (hSm : MeasurableSet S)
    (F : ℝ → ℝ) (hF : Continuous F) (hF0 : ∀ x ∈ S, 0 ≤ F x)
    {T : ℝ} (_hT : 0 ≤ T) (hS : S ⊆ Set.Ioc (-T) T) (B : ℝ)
    (hsample : ∀ U : Finset ℝ, (∀ x ∈ U, x ∈ S) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) → (∑ x ∈ U, F x) ≤ B) :
    (∫ x in S, F x) ≤ 2*B := by
  let a := -T-1
  let M := ⌈2*T+2⌉₊
  have hcover : S ⊆ Set.Ico a (a+M) := by
    intro x hx
    obtain ⟨hslo,hshi⟩ := hS hx
    have hc := Nat.le_ceil (2*T+2)
    dsimp [a,M]
    constructor <;> linarith
  exact integral_le_twice_separated_samples S hSm F hF0 a M hcover
    (hF.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) B hsample

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LastBandSamples.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

theorem last_band_bin_samples (P Q : ℝ) (_hP : 2*Real.exp 1 ≤ P)
    (_hPQ : P ≤ Q) (hlogP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hH : 2 ≤ mrtBaseResolution P Q (1/12)) :
    ∀ᶠ X : ℝ in atTop, let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
      let D := canonicalMellinBands P Q (1/12)
      0 < J ∧ ∀ k ∈ D.bins (J-1), ∀ f : ℕ → ℂ, OneBounded f →
        ∀ U : Finset ℝ, (∀ t ∈ U, |t| ≤ X) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
        (∀ t ∈ U, D.threshold (J-1) k ≤ ‖D.polynomial f (J-1) k t‖) →
        (U.card:ℝ) ≤ X^(5/12:ℝ) := by
  filter_upwards [last_selected_band_lower P Q hlogP hQ,mellin_endpoint_scales,
    growing_prime_samples,eventually_ge_atTop 1] with X hlast hscale hsamples hX1
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  let D := canonicalMellinBands P Q (1/12)
  change 8 ≤ J ∧ (Real.log X)^(1/4:ℝ) ≤ Real.log (mrtBandLower P Q J) at hlast
  have hJ : 0 < J := by omega
  have hJid : J-1+1=J := by omega
  refine ⟨hJ,?_⟩
  intro k hk f hf U hU hsep hlarge
  change k ∈ D.bins (J-1) at hk
  change ∀ t ∈ U, D.threshold (J-1) k ≤ ‖D.polynomial f (J-1) k t‖ at hlarge
  let H := mrtResolution P Q (1/12) J
  let L := mrtPrimeLogLower H k
  let M := ⌈2*L⌉₊
  have hH2 : 2 ≤ H := by
    simpa only [hJid] using canonical_resolution_ge_two hH (J-1)
  have hH0 : 0 < H := by linarith
  have hk' : k ∈ mrtLogBins H (mrtBandLower P Q J) (mrtBandUpper Q J) := by
    change k ∈ mrtLogBins (mrtResolution P Q (1/12) (J-1+1))
      (mrtBandLower P Q (J-1+1)) (mrtBandUpper Q (J-1+1)) at hk
    simpa only [hJid] using hk
  have hp0 : 0 < mrtBandLower P Q J := Real.exp_pos _
  have hu1 : 1 ≤ mrtBandUpper Q J := by
    unfold mrtBandUpper
    apply Real.one_le_exp
    positivity
  have hends := mrt_log_bin_endpoints (show 1≤H by linarith) hp0 hu1 hk'
  change Real.exp (-1)*mrtBandLower P Q J ≤ L ∧ L ≤ mrtBandUpper Q J at hends
  have hLl : Real.exp ((Real.log X)^(1/4:ℝ)-1) ≤ L := by
    apply le_trans (b := Real.exp (Real.log (mrtBandLower P Q J)-1))
    · exact Real.exp_le_exp.mpr (by linarith [hlast.2])
    · have he : Real.exp (Real.log (mrtBandLower P Q J)-1) =
          Real.exp (-1)*mrtBandLower P Q J := by
        rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hp0,mul_comm]
      rw [he]
      exact hends.1
  have hLu : L ≤ Real.exp (Real.sqrt (Real.log X)) := hends.2.trans
    (by simpa only [hJid] using mellinBandCount_good Q _ hQ (show J-1<J by omega))
  obtain ⟨hM2,hlogM,hMlarge,hMsmall⟩ := hscale L hLl hLu
  have hMlo : 2*L ≤ (M:ℝ) := Nat.le_ceil _
  have hL1 : 1 ≤ L := mrt_prime_log_lower_one hH0 k
  have hMhi : (M:ℝ) ≤ 3*L := by
    have hh := Nat.ceil_lt_add_one (show 0≤2*L by positivity)
    dsimp [M]
    linarith
  have hV : (M:ℝ)^(-1/6:ℝ) ≤ D.threshold (J-1) k := by
    have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hlM : Real.log L ≤ Real.log (M:ℝ) := Real.log_le_log (by linarith) (by linarith)
    have he := (mrtFrequencyExponent_bounds (by norm_num : (0:ℝ)≤1/12) (J-1)).2
    dsimp only [D,canonicalMellinBands]
    rw [hJid]
    change (M:ℝ)^(-1/6:ℝ) ≤ Real.exp (-mrtFrequencyExponent (1/12) (J-1)*Real.log L)
    rw [Real.rpow_def_of_pos hM0]
    apply Real.exp_le_exp.mpr
    have he' : mrtFrequencyExponent (1/12) (J-1) ≤ (1/6 : ℝ) := by
      linarith only [he]
    calc
      Real.log (M : ℝ) * (-1/6) = (-(1/6 : ℝ)) * Real.log M := by ring
      _ ≤ (-(1/6 : ℝ)) * Real.log L :=
        mul_le_mul_of_nonpos_left hlM (by norm_num)
      _ ≤ -mrtFrequencyExponent (1/12) (J-1) * Real.log L :=
        mul_le_mul_of_nonneg_right (neg_le_neg he') hl0
  apply hsamples M hM2 hlogM hMlarge hMsmall
    ((D.primes (J-1)).filter (fun p => D.bin (J-1) p=k)) _ f hf
    (D.threshold (J-1) k) (Real.exp_pos _) hV U hU hsep hlarge
  intro p hp
  obtain ⟨hp,hpk⟩ := mem_filter.mp hp
  have hpprime : p.Prime := mrtPrimeBand_prime hp
  have hb := mrt_log_bin_prime_support hH2 hpprime.one_le
  have hpk' : mrtPrimeLogBin H p=k := by simpa only [D,canonicalMellinBands,hJid,H] using hpk
  rw [hpk'] at hb
  change L ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*L at hb
  refine ⟨hpprime,by linarith,?_⟩
  exact_mod_cast hb.2.trans hMlo

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CanonicalExceptionalSamples.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

lemma last_selected_bin_count (P Q η : ℝ) (hQ : 1 ≤ Real.log Q) :
    ∀ᶠ X : ℝ in atTop, let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
      ((canonicalMellinBands P Q η).bins (J-1)).card ≤
        mrtBaseResolution P Q η*(Real.log X)^2+1 := by
  have hJ := (mellinBandCount_tendsto Q hQ).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hJ.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hJX hlogX
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  have hJ1 : 1 ≤ J := hJX
  have hJid : J-1+1=J := by omega
  let U := mrtBandUpper Q J
  let H := mrtResolution P Q η J
  have hH0 : 0 ≤ H := (mrtResolution_pos P Q η hJ1).le
  have hU1 : 1 ≤ U := by
    dsimp [U,mrtBandUpper]
    apply Real.one_le_exp
    positivity
  have hsmallU : U ≤ Real.exp (Real.sqrt (Real.log X)) := by
    simpa only [hJid] using mellinBandCount_good Q _ hQ (show J-1<J by omega)
  have hlogU : Real.log U ≤ Real.sqrt (Real.log X) := by
    have hh := Real.log_le_log (by linarith : 0<U) hsmallU
    simpa only [Real.log_exp] using hh
  have hJs : (J:ℝ) ≤ Real.sqrt (Real.log X) :=
    (mrt_band_index_le_log_upper Q J hJ1 hQ).trans hlogU
  have hJsq : (J:ℝ)^2 ≤ Real.log X := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg J) hJs 2
    simpa only [Real.sq_sqrt (by linarith : 0≤Real.log X)] using hh
  have hsqrt : Real.sqrt (Real.log X) ≤ Real.log X := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith
  have hHle : H ≤ mrtBaseResolution P Q η*Real.log X := by
    dsimp [H,mrtResolution]
    nlinarith [mrtBaseResolution_pos P Q η]
  have hc := mrt_log_bin_card (P := mrtBandLower P Q J) hH0 hU1
  change ((Icc ⌊H*Real.log (mrtBandLower P Q J)⌋₊ ⌊H*Real.log U⌋₊).card:ℝ) ≤
    H*Real.log U+1 at hc
  change (((canonicalMellinBands P Q η).bins (J-1)).card:ℝ) ≤ _
  simp only [canonicalMellinBands,hJid]
  change ((Icc ⌊H*Real.log (mrtBandLower P Q J)⌋₊ ⌊H*Real.log U⌋₊).card:ℝ) ≤ _
  apply hc.trans
  have hb := mul_le_mul hHle (hlogU.trans hsqrt) (Real.log_nonneg hU1)
    (mul_nonneg (mrtBaseResolution_pos P Q η).le (by linarith : 0≤Real.log X))
  nlinarith

theorem canonical_exceptional_samples (P Q : ℝ) (hP : 2*Real.exp 1 ≤ P)
    (hPQ : P ≤ Q) (hlogP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hH : 2 ≤ mrtBaseResolution P Q (1/12)) :
    ∀ᶠ X : ℝ in atTop, let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
      let D := canonicalMellinBands P Q (1/12)
      ∀ f : ℕ → ℂ, OneBounded f → ∀ S : Finset ℝ,
      (∀ t ∈ S, |t| ≤ X) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ S, t ∈ mrtNoSmallBand D.bins (D.polynomial f) D.threshold J) →
      (S.card:ℝ) ≤ (mrtBaseResolution P Q (1/12)*(Real.log X)^2+1)*X^(5/12:ℝ) := by
  filter_upwards [last_band_bin_samples P Q hP hPQ hlogP hQ hH,
    last_selected_bin_count P Q (1/12) hQ, eventually_ge_atTop (1 : ℝ)] with X hbin hcount hX
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  let D := canonicalMellinBands P Q (1/12)
  change 0<J ∧ _ at hbin
  dsimp only
  intro f hf S hS hsep hres
  let E := fun k => S.filter (fun t => D.threshold (J-1) k ≤ ‖D.polynomial f (J-1) k t‖)
  have hcover : S ⊆ (D.bins (J-1)).biUnion E := by
    intro t ht
    obtain ⟨k,hk,hkt⟩ := mrt_no_small_band_large_witness D.bins (D.polynomial f) D.threshold
      (show J-1<J by omega) (hres t ht)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨ht,hkt.le⟩⟩
  have hbound (k : ℕ) (hk : k ∈ D.bins (J-1)) : ((E k).card:ℝ) ≤ X^(5/12:ℝ) := by
    apply hbin.2 k hk f hf (E k)
    · intro t ht
      exact hS t (mem_filter.mp ht).1
    · intro x hx y hy hxy
      exact hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
    · intro t ht
      exact (mem_filter.mp ht).2
  calc
    (S.card:ℝ) ≤ (((D.bins (J-1)).biUnion E).card:ℝ) := by exact_mod_cast card_le_card hcover
    _ ≤ ∑ k ∈ D.bins (J-1), ((E k).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _k ∈ D.bins (J-1), X^(5/12:ℝ) := sum_le_sum hbound
    _ = ((D.bins (J-1)).card:ℝ)*X^(5/12:ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg (by linarith) _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SignedProductGcd.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter

open Classical in
theorem primeProductMass_pair_sum_test (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℝ) (F : ℕ → ℕ → ℝ) :
    (∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
      primeProductMass P z a*primeProductMass P z b*F a b) =
      ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
        bernoulliSubsetMass P (fun p => z/p) A*
          bernoulliSubsetMass P (fun p => z/p) D*F (∏ p ∈ A,p) (∏ p ∈ D,p) := by
  calc
    _ = ∑ a ∈ primeSplitProductSupport P, primeProductMass P z a*
        (∑ b ∈ primeSplitProductSupport P, primeProductMass P z b*F a b) := by
      simp_rw [mul_sum,mul_assoc]
    _ = ∑ A ∈ P.powerset, bernoulliSubsetMass P (fun p => z/p) A*
        (∑ D ∈ P.powerset, bernoulliSubsetMass P (fun p => z/p) D*
          F (∏ p ∈ A,p) (∏ p ∈ D,p)) := by
      rw [primeProductMass_sum_test P hP]
      simp_rw [primeProductMass_sum_test P hP]
    _ = _ := by simp_rw [mul_sum,mul_assoc]

open Classical in
theorem halfPrimeProduct_bad_pair_mass (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {N : ℕ} (hN : N ≠ 0) (hcut : ∀ p ∈ P, N < p) :
    (∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
      primeProductMass P (1/2) a*primeProductMass P (1/2) b*
        (if a.Coprime b then 0 else 1)) ≤ 1/(4*N : ℝ) := by
  rw [primeProductMass_pair_sum_test P hP]
  have he : (∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
      bernoulliSubsetMass P (fun p => (1/2 : ℝ)/p) A*
        bernoulliSubsetMass P (fun p => (1/2 : ℝ)/p) D*
          (if (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) then 0 else 1)) =
      finiteProbability (primeSubsetPairMass P (fun p => (1/2 : ℝ)/p) (fun p => (1/2 : ℝ)/p))
        (fun x => ¬(∏ p ∈ x.1.val,p).Coprime (∏ p ∈ x.2.val,p)) := by
    classical
    simp only [finiteProbability,primeSubsetPairMass,Fintype.sum_prod_type]
    have hout := sum_coe_sort P.powerset (fun A =>
      ∑ D : P.powerset, if ¬(∏ p ∈ A,p).Coprime (∏ p ∈ D.val,p) then
        bernoulliSubsetMass P (fun p => (1/2 : ℝ)/p) A*
          bernoulliSubsetMass P (fun p => (1/2 : ℝ)/p) D.val else 0)
    convert hout.symm using 1
    apply sum_congr rfl
    intro A _
    have hin := sum_coe_sort P.powerset (fun D =>
      if ¬(∏ p ∈ A,p).Coprime (∏ p ∈ D,p) then
        bernoulliSubsetMass P (fun p => (1/2 : ℝ)/p) A*
          bernoulliSubsetMass P (fun p => (1/2 : ℝ)/p) D else 0)
    rw [hin]
    apply sum_congr rfl
    intro D _
    by_cases h : (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) <;> simp [h]
  rw [he]
  exact halfPrimeSubsetPair_gcd_error P hP hN hcut

open Classical in
theorem signedPrimeProductPair_coprime_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {N : ℕ} (hN : N ≠ 0) (hcut : ∀ p ∈ P, N < p)
    (g h : (P → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (F : ℕ → ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ a b, |F a b| ≤ L) :
    |(∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
      signedSplitProductMass P (subsetSiteTest P g) a*
        signedSplitProductMass P (subsetSiteTest P h) b*F a b)-
      (∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
        if a.Coprime b then signedSplitProductMass P (subsetSiteTest P g) a*
          signedSplitProductMass P (subsetSiteTest P h) b*F a b else 0)| ≤ L/(4*N : ℝ) := by
  let γ := signedSplitProductMass P (subsetSiteTest P g)
  let δ := signedSplitProductMass P (subsetSiteTest P h)
  let p := primeProductMass P (1/2)
  have hg' (a : ℕ) : |γ a| ≤ p a := signedSplitProductMass_abs_le hP (fun S _ => hg _) a
  have hh' (b : ℕ) : |δ b| ≤ p b := signedSplitProductMass_abs_le hP (fun S _ => hh _) b
  have hp (a : ℕ) : 0 ≤ p a := (abs_nonneg _).trans (hg' a)
  change |(∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P, γ a*δ b*F a b)-
    (∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
      if a.Coprime b then γ a*δ b*F a b else 0)| ≤ _
  have he : (∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P, γ a*δ b*F a b)-
      (∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
        if a.Coprime b then γ a*δ b*F a b else 0) =
      ∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
        if a.Coprime b then 0 else γ a*δ b*F a b := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    split_ifs <;> ring
  rw [he]
  calc
    _ ≤ ∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
        |if a.Coprime b then 0 else γ a*δ b*F a b| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
        p a*p b*L*(if a.Coprime b then 0 else 1) := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      by_cases hab : a.Coprime b
      · rw [ite_eq_left hab,ite_eq_left hab,abs_zero,mul_zero]
      · simp only [hab,ite_false,mul_one,abs_mul]
        exact mul_le_mul (mul_le_mul (hg' a) (hh' b) (abs_nonneg _) (hp a))
          (hF a b) (abs_nonneg _) (mul_nonneg (hp a) (hp b))
    _ = L*(∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
        p a*p b*(if a.Coprime b then 0 else 1)) := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    _ ≤ L*(1/(4*N : ℝ)) := mul_le_mul_of_nonneg_left (halfPrimeProduct_bad_pair_mass P hP hN hcut) hL
    _ = _ := by ring

open Classical in

theorem amplificationFairKernel_product_expectation (B j : ℕ) (T : ℝ) (V : ℕ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    (∑ x : auxiliaryPrimes B → Bool, ∑ z : auxiliaryPrimes B → Bool,
      fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) z*g x*h z*
        amplificationFairKernel B j T V x z) =
    ∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
      ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
          signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
            amplificationProductWeight B j T V a b := by
  have hinner (x z : auxiliaryPrimes B → Bool) :
      (∑ y : auxiliaryPrimes B → Bool, ∑ w : auxiliaryPrimes B → Bool,
        fairRetentionMass x y*fairRetentionMass z w*
          amplificationProductWeight B j T V
            (retainedPrimeProduct (auxiliaryPrimes B) y)
            (retainedPrimeProduct (auxiliaryPrimes B) w)) =
      amplificationFairKernel B j T V x z := by
    unfold amplificationProductWeight amplificationFairKernel
    simp_rw [mul_sum]
    simp_rw [sum_comm (s := univ) (t := Ioc 0 V)]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro w _
    ring
  rw [signedSplitProductMass_pair_expectation (auxiliaryPrimes B) g h
    (amplificationProductWeight B j T V) _ _ (Subset.refl _) (Subset.refl _)]
  simp_rw [hinner]

open Classical in

theorem amplification_product_coprime_error {B j : ℕ} (hB : 0 < B) (hj : 0 < j)
    (T : ℝ) (V : ℕ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) :
    |(∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
        ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
      signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
      signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
        amplificationProductWeight B j T V a b)-
      (∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
        ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
        if a.Coprime b then
          signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
          signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
            amplificationProductWeight B j T V a b else 0)| ≤
      ((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ)) := by
  apply signedPrimeProductPair_coprime_error (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    (show auxiliaryCutoff B ≠ 0 by exact pow_ne_zero _ (Nat.ne_of_gt hB))
    (fun p hp => by exact_mod_cast (mem_filter.mp hp).2) g h hg hh
    (amplificationProductWeight B j T V) (mul_nonneg (Nat.cast_nonneg _) (coefficientScale_nonneg B))
  intro a b
  rw [abs_of_nonneg (amplificationProductWeight_bounds B hj T V a b).1]
  exact (amplificationProductWeight_bounds B hj T V a b).2

theorem amplification_gcd_rate_tendsto :
    Filter.Tendsto (fun B : ℕ => (amplificationMultiplier B : ℝ)*
      (((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))))
      Filter.atTop (nhds 0) := by
  have ht := ((tendsto_pow_atTop (by norm_num : (997 : ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun B : ℕ => (B : ℝ)^997) Filter.atTop Filter.atTop)
  have hlim : Filter.Tendsto (fun B : ℕ => (1/4 : ℝ)*((B : ℝ)^997)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ht).const_mul (1/4 : ℝ)
  apply squeeze_zero'
    (Filter.Eventually.of_forall fun B => mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (coefficientScale_nonneg _))
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))) _ hlim
  filter_upwards [coefficientScale_eventually_le,amplificationMultiplier_comparable,
    Filter.eventually_gt_atTop 1] with B hscale hmul hB
  have hBr : (1 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hT : (amplificationMultiplier B : ℝ) ≤ B := hmul.2.2.trans (by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hBr.le (by norm_num : (8/25 : ℝ) ≤ 1)))
  calc
    _ ≤ (B : ℝ)*(((B : ℝ)*B)/(4*(auxiliaryCutoff B : ℝ))) := by
      apply mul_le_mul hT
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hB0.le)
          (by positivity)
      · exact div_nonneg (mul_nonneg hB0.le (coefficientScale_nonneg B)) (by positivity)
      · exact hB0.le
    _ = (1/4 : ℝ)*((B : ℝ)^997)⁻¹ := by
      simp only [auxiliaryCutoff,Nat.cast_pow]
      have hp : (B : ℝ)^1000 = (B : ℝ)^997*(B : ℝ)^3 := by rw [← pow_add]
      rw [hp]
      field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/UnitProgressionBinAverage.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem complex_progression_sum_characters {q : ℕ} [NeZero q]
    (S : Finset ℕ) (g : ℕ → ℂ) (r : (ZMod q)ˣ) :
    (q.totient : ℂ)*(∑ n ∈ S, if (n : ZMod q) = r then g n else 0) =
      ∑ χ : DirichletCharacter ℂ q, χ (r⁻¹ : (ZMod q)ˣ)*∑ n ∈ S, g n*χ (n : ZMod q) := by
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  calc
    _ = g n*(if (r : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) := by
      split_ifs <;> simp_all
      ring
    _ = g n*∑ χ : DirichletCharacter ℂ q, χ (r⁻¹ : (ZMod q)ˣ)*χ (n : ZMod q) := by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ r.isUnit,ZMod.inv_coe_unit]
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro χ _; ring

noncomputable def unitProgressionBinAverage {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (r : (ZMod q)ˣ) (H z : ℝ) : ℂ :=
  (∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊, if (n : ZMod q) = r then
    (binLabel E ζ n-μ)*(w n : ℂ) else 0)/(H : ℂ)

theorem unitProgressionBinAverage_characters {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} [NeZero q] (r : (ZMod q)ˣ) (H z : ℝ) :
    unitProgressionBinAverage E ζ μ w r H z =
      (∑ χ : DirichletCharacter ℂ q, χ (r⁻¹ : (ZMod q)ˣ)*
        twistedWeightedBinAverage E ζ μ w χ H z)/(q.totient : ℂ) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (eq_div_iff hφ).mpr
  rw [mul_comm]
  have he := congrArg (fun x : ℂ => x/(H : ℂ))
    (complex_progression_sum_characters (Ioc ⌊z⌋₊ ⌊z+H⌋₊)
      (fun n => (binLabel E ζ n-μ)*(w n : ℂ)) r)
  simpa only [unitProgressionBinAverage,twistedWeightedBinAverage,mul_div_assoc,sum_div] using he

theorem unitProgressionBinAverage_square_le {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} [NeZero q] (r : (ZMod q)ˣ) (H z : ℝ) :
    ‖unitProgressionBinAverage E ζ μ w r H z‖^2 ≤
      (∑ χ : DirichletCharacter ℂ q, ‖twistedWeightedBinAverage E ζ μ w χ H z‖^2)/(q.totient : ℝ) := by
  let F := fun χ : DirichletCharacter ℂ q => twistedWeightedBinAverage E ζ μ w χ H z
  have hc : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hn : ‖∑ χ : DirichletCharacter ℂ q, χ (r⁻¹ : (ZMod q)ˣ)*F χ‖ ≤ ∑ χ, ‖F χ‖ := by
    simpa only [norm_mul,DirichletCharacter.unit_norm_eq_one,one_mul] using
      norm_sum_le univ (fun χ : DirichletCharacter ℂ q => χ (r⁻¹ : (ZMod q)ˣ)*F χ)
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : DirichletCharacter ℂ q => (1 : ℝ)) (fun χ => ‖F χ‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hc] at hs
  have he := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [unitProgressionBinAverage_characters,norm_div,Complex.norm_natCast,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hφ)).mpr
  change _ ≤ ((∑ χ, ‖F χ‖^2)/(q.totient : ℝ))*(q.totient : ℝ)^2
  convert he using 1
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinDyadicLowFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology

theorem centered_weighted_bin_dyadic_low {J : ℕ} (hJ : 0<J)
    (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖≤1) (μ : ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D : ℝ, 0<D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (E : Finset ℕ) (hE : ∀ p∈E, p.Prime) (w : ℕ → ℝ)
    (hw : ∀ p∈E, 0≤w p ∧ w p≤1)
    {a b U ε : ℝ} (ha : 0<a) (hb : 0<b) (hU : 0<U) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, a*x≤N → (N:ℝ)≤b*x →
      (∫ t in -U..U, ‖angularMellinPolynomial (Ioc N (2*N))
        (centeredWeightedBinCoefficient J ζ μ E w x) t‖^2) ≤ ε := by
  let δ := Real.sqrt (ε/(2*U))
  have hδ : 0<δ := Real.sqrt_pos.mpr (by positivity)
  have hpref : ∀ D : ℝ, 0<D → Tendsto
      (fun x : ℝ => (∑ n ∈ Ioc 0 ⌊D*x⌋₊,
        centeredWeightedBinCoefficient J ζ μ E w x n)/(x:ℂ)) atTop (𝓝 0) := by
    intro D hD
    have hh := (weightedCenteredBinPrefix_tendsto hJ ζ μ hmean hE w hD).const_mul (D:ℂ)
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp only [weightedCenteredBinPrefix,centeredWeightedBinCoefficient,ArithmeticFunction.coe_mk]
    have hDc : (D:ℂ)≠0 := by exact_mod_cast hD.ne'
    have hxc : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
    field_simp
  have hlo := angularMellin_uniform_dyadic_low
    (fun x n => centeredWeightedBinCoefficient J ζ μ E w x n) (by norm_num : (0:ℝ)≤2)
    (centeredWeightedBinCoefficient_norm ζ hζ hμ w hw)
    (fun x => (centeredWeightedBinCoefficient J ζ μ E w x).map_zero)
    hpref ha hb hU.le hδ
  filter_upwards [hlo] with x hx
  intro N hN hN'
  have hh := angularMellin_bounded_energy_le (Ioc N (2*N))
    (centeredWeightedBinCoefficient J ζ μ E w x) hU.le hδ.le (hx N hN hN')
  apply hh.trans_eq
  dsimp [δ]
  rw [Real.sq_sqrt (by positivity)]
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/HalfArithmetic.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory PublishedInputs

noncomputable def halfArithmetic (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n/2,by simp⟩

lemma halfArithmetic_norm (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖≤2) (n : ℕ) :
    ‖halfArithmetic f n‖≤1 := by
  change ‖f n/2‖≤1
  rw [norm_div]
  norm_num
  linarith [hf n]

lemma halfArithmetic_polynomial (f : ArithmeticFunction ℂ) (K : Finset ℕ) (t : ℝ) :
    angularMellinPolynomial K (halfArithmetic f) t = angularMellinPolynomial K f t/2 := by
  rw [←mul_one_div (angularMellinPolynomial K f t) 2,mul_comm]
  rw [←angularMellinPolynomial_const_mul]
  congr 1
  funext n
  change f n/2=(1/2)*f n
  ring

lemma halfArithmetic_energy (f : ArithmeticFunction ℂ) (K : Finset ℕ) (T : ℝ) :
    (∫ t in -T..T, ‖angularMellinPolynomial K (halfArithmetic f) t‖^2) =
      (∫ t in -T..T, ‖angularMellinPolynomial K f t‖^2)/4 := by
  simp_rw [halfArithmetic_polynomial,norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,div_pow]
  rw [show (2:ℝ)^2=4 by norm_num]
  rw [intervalIntegral.integral_div]

lemma halfArithmetic_short (f : ArithmeticFunction ℂ) (H z : ℝ) :
    complexShortAverage (halfArithmetic f) H z = complexShortAverage f H z/2 := by
  simp only [complexShortAverage,halfArithmetic,ArithmeticFunction.coe_mk]
  rw [←sum_div]
  ring

lemma halfArithmetic_short_energy (f : ArithmeticFunction ℂ) (H X : ℝ) :
    (1/X)*(∫ z in X..2*X, ‖complexShortAverage f H z‖^2) =
      4*((1/X)*(∫ z in X..2*X, ‖complexShortAverage (halfArithmetic f) H z‖^2)) := by
  simp_rw [halfArithmetic_short,norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,div_pow]
  rw [show (2:ℝ)^2=4 by norm_num]
  rw [intervalIntegral.integral_div]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LogScaleBigO.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Asymptotics
open scoped Topology

theorem isBigO_uniform_log_square {F : ℝ → ℝ} {β : ℝ}
    (h : F =O[atTop] (fun x => x^2*(Real.log x)^β)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ t ∈ Set.Icc (x/2) (2*x),
      |F t| ≤ C*x^2*(Real.log x)^β := by
  obtain ⟨C,hC,hbound⟩ := isBigO_iff'.mp h
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hbound
  refine ⟨C*(4*(2:ℝ)^(|β|)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2*x₀)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with x hx hlog t ht
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2*x₀ ≤ x := (le_max_right _ _).trans hx
  have ht₀ : x₀ ≤ t := by linarith [ht.1]
  have ht0 : 0 < t := by linarith [ht.1]
  have hlogt : 0 < Real.log t := by
    have := (log_near_scale (by linarith : 0 < x) hlog ht).1
    linarith
  have hb := hx₀ t ht₀
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ t^2*(Real.log t)^β)] at hb
  calc
    _ ≤ C*(t^2*(Real.log t)^β) := hb
    _ ≤ C*((4*(2:ℝ)^(|β|))*x^2*(Real.log x)^β) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      have hg := logRieszMonomial_bound β (by linarith : 0 < x) hlog ht
      simpa only [logRieszMonomial,abs_of_nonneg (by positivity : 0 ≤ t^2*(Real.log t)^β)] using hg
    _ = _ := by ring

end JointDickman

end OAI

end
