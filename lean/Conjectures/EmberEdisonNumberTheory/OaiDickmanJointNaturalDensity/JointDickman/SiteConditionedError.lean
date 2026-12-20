import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionScaleDichotomy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeKernelMeanBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeSiteTranspose
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LowAlternativePairs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AveragedRootFluctuation
import Mathlib.Data.Nat.Dist

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SiteConditionedRootProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def siteConditionedRootProductMass {M : ℕ} (B : ℕ)
    (I : Finset (BlockCandidateIndex M)) (S : Fin M → Finset ℕ)
    (R : auxiliaryPrimes B → I.powerset) : ℝ :=
  finiteProductMass (fun p : auxiliaryPrimes B => @siteConditionedRootPrimeMass M I S p.val
    ⟨auxiliaryPrimes_prime B p.val p.property⟩) R

open Classical in
theorem siteConditionedRootProduct_l1 {B M : ℕ} (I : Finset (BlockCandidateIndex M))
    (S : Fin M → Finset ℕ) (hsize : ∀ p ∈ auxiliaryPrimes B, M < p)
    (hhalf : ∀ p ∈ auxiliaryPrimes B, 2*M ≤ p) :
    (∑ R, |siteConditionedRootProductMass B I S R-
      bernoulliProductMass I (fun p : auxiliaryPrimes B => fun _ => 1/(p.val : ℝ)) R|) ≤
      8*((I.card : ℝ)+(M : ℝ))^2*(∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2)+
      6*(I.card : ℝ)*(∑ p ∈ candidateDefectPrimes B I, 1/(p : ℝ))+
      2*(I.card : ℝ)*occupiedPrimeReciprocalMass B S := by
  let a := fun p : auxiliaryPrimes B => @siteConditionedRootPrimeMass M I S p.val
    ⟨auxiliaryPrimes_prime B p.val p.property⟩
  let b := fun p : auxiliaryPrimes B => fun R : I.powerset =>
    bernoulliSubsetMass I (fun _ => 1/(p.val : ℝ)) R.val
  have ha (p : auxiliaryPrimes B) (R : I.powerset) : 0 ≤ a p R := by
    let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val p.property⟩
    exact siteConditionedRootPrimeMass_nonneg I S p.val R
  have haone (p : auxiliaryPrimes B) : ∑ R, a p R = 1 := by
    let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val p.property⟩
    exact siteConditionedRootPrimeMass_sum I S p.val (hsize p.val p.property)
  have hb (p : auxiliaryPrimes B) (R : I.powerset) : 0 ≤ b p R := by
    apply bernoulliSubsetMass_nonneg (mem_powerset.mp R.property)
    intro _ _
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast (auxiliaryPrimes_prime B p.val p.property).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr hp⟩
  have hbone (p : auxiliaryPrimes B) : ∑ R, b p R = 1 :=
    (sum_coe_sort _ _).trans (bernoulliSubsetMass_sum _ _)
  let F := fun p : ℕ => 8*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2+
    (if p ∈ candidateDefectPrimes B I then 6*(I.card : ℝ)/(p : ℝ) else 0)+
    (if ∃ i, p ∈ S i then 2*(I.card : ℝ)/(p : ℝ) else 0)
  have hlocal (p : auxiliaryPrimes B) : (∑ R, |a p R-b p R|) ≤ F p.val :=
    @siteConditionedRootPrimeMass_l1 B M p.val
      ⟨auxiliaryPrimes_prime B p.val p.property⟩ I S p.property
      (hsize p.val p.property) (hhalf p.val p.property)
  have hdef : (auxiliaryPrimes B).filter (fun p => p ∈ candidateDefectPrimes B I) ⊆
      candidateDefectPrimes B I := fun _ hp => (mem_filter.mp hp).2
  have hrec : (∑ p ∈ auxiliaryPrimes B, if p ∈ candidateDefectPrimes B I then 1/(p : ℝ) else 0) ≤
      ∑ p ∈ candidateDefectPrimes B I, 1/(p : ℝ) := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg hdef (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ p : auxiliaryPrimes B, ∑ R, |a p R-b p R| :=
      finiteProductMass_l1_le a b ha hb haone hbone
    _ ≤ ∑ p : auxiliaryPrimes B, F p.val := sum_le_sum (fun p _ => hlocal p)
    _ = ∑ p ∈ auxiliaryPrimes B, F p := sum_coe_sort _ F
    _ = 8*((I.card : ℝ)+(M : ℝ))^2*(∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2)+
        6*(I.card : ℝ)*(∑ p ∈ auxiliaryPrimes B, if p ∈ candidateDefectPrimes B I then 1/(p : ℝ) else 0)+
        2*(I.card : ℝ)*occupiedPrimeReciprocalMass B S := by
      simp only [F,occupiedPrimeReciprocalMass,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      split_ifs <;> ring
    _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrec (by positivity))) le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/MaskedResidueModel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

abbrev BlockPrimePatterns (B M : ℕ) := auxiliaryPrimes B → (univ : Finset (Fin M)).powerset

noncomputable def primePatternsSites {B M : ℕ} (H : BlockPrimePatterns B M)
    (i : Fin M) : Finset ℕ :=
  (primeSiteTranspose univ (auxiliaryPrimes B) H ⟨i,mem_univ _⟩).val

theorem primePatternsSites_mem {B M : ℕ} (H : BlockPrimePatterns B M)
    (p : auxiliaryPrimes B) (i : Fin M) :
    p.val ∈ primePatternsSites H i ↔ i ∈ (H p).val :=
  primeSiteTranspose_mem univ (auxiliaryPrimes B) H ⟨i,mem_univ _⟩ p

theorem primePatterns_empty_iff {B M : ℕ} (H : BlockPrimePatterns B M)
    (p : auxiliaryPrimes B) :
    H p = emptyBlockPrimeHit M ↔ ¬ ∃ i, p.val ∈ primePatternsSites H i := by
  constructor
  · intro h ⟨i,hi⟩
    have hh := (primePatternsSites_mem H p i).mp hi
    rw [h] at hh
    simp [emptyBlockPrimeHit] at hh
  · intro h
    apply Subtype.ext
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h ⟨i,(primePatternsSites_mem H p i).mpr hi⟩

noncomputable def maskedPrimeRootFamily {B M : ℕ}
    (I : Finset (BlockCandidateIndex M)) (H : BlockPrimePatterns B M)
    (r : ∀ p : auxiliaryPrimes B, ZMod p.val) : auxiliaryPrimes B → I.powerset :=
  fun p => @maskedCandidatePrimeHit M I p.val
    ⟨auxiliaryPrimes_prime B p.val p.property⟩ (H p) (r p)

theorem maskedPrimeRootFamily_local {B M : ℕ}
    (I : Finset (BlockCandidateIndex M)) (H : BlockPrimePatterns B M)
    (p : auxiliaryPrimes B) [NeZero p.val] (hp : M < p.val) (R : I.powerset) :
    finitePushMass (totalUniformConditionalMass (blockPrimeHit M p.val) (H p))
      (@maskedCandidatePrimeHit M I p.val ⟨auxiliaryPrimes_prime B p.val p.property⟩ (H p)) R =
      @siteConditionedRootPrimeMass M I (primePatternsSites H) p.val
        ⟨auxiliaryPrimes_prime B p.val p.property⟩ R := by
  let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val p.property⟩
  rw [maskedCandidatePrimeHit_push I hp]
  have he := primePatterns_empty_iff H p
  unfold siteConditionedRootPrimeMass
  by_cases hh : H p = emptyBlockPrimeHit M
  · simp only [hh,ite_true,he.mp hh,ite_false]
  · have hn : ∃ i, p.val ∈ primePatternsSites H i := by simpa only [he,not_not] using hh
    simp only [hh,ite_false,hn,ite_true]


theorem masked_residue_disintegration {B M : ℕ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (hlarge : ∀ p ∈ auxiliaryPrimes B, M < p)
    (I : BlockPrimePatterns B M → Finset (BlockCandidateIndex M))
    (F : (H : BlockPrimePatterns B M) → (auxiliaryPrimes B → (I H).powerset) → ℝ) :
    (∑ r : ∀ p : auxiliaryPrimes B, ZMod p.val,
      finiteProductMass (fun (p : auxiliaryPrimes B) (_ : ZMod p.val) => 1/(p.val : ℝ)) r *
        F (fun p => blockPrimeHit M p.val (r p))
          (maskedPrimeRootFamily (I (fun p => blockPrimeHit M p.val (r p)))
            (fun p => blockPrimeHit M p.val (r p)) r)) =
    ∑ H : BlockPrimePatterns B M,
      categoricalProductMass univ (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) H *
        ∑ R, siteConditionedRootProductMass B (I H) (primePatternsSites H) R * F H R := by
  have hinner (H : BlockPrimePatterns B M) :
      (∑ r, finiteProductMass
        (fun p : auxiliaryPrimes B => totalUniformConditionalMass (blockPrimeHit M p.val) (H p)) r *
          F H (maskedPrimeRootFamily (I H) H r)) =
      ∑ R, siteConditionedRootProductMass B (I H) (primePatternsSites H) R * F H R := by
    let a := fun p : auxiliaryPrimes B => totalUniformConditionalMass (blockPrimeHit M p.val) (H p)
    let f := fun p : auxiliaryPrimes B => @maskedCandidatePrimeHit M (I H) p.val
      ⟨auxiliaryPrimes_prime B p.val p.property⟩ (H p)
    have hmass : finiteProductMass (fun p => finitePushMass (a p) (f p)) =
        siteConditionedRootProductMass B (I H) (primePatternsSites H) := by
      funext R
      apply prod_congr rfl
      intro p _
      exact maskedPrimeRootFamily_local (I H) H p (hlarge p.val p.property) (R p)
    have ht := finiteProductMass_pushforward_test a f (fun R => (F H R : ℂ))
    rw [hmass] at ht
    exact_mod_cast ht.symm
  have hm (H : BlockPrimePatterns B M) :
      finiteProductMass (fun p : auxiliaryPrimes B => uniformImageMass (blockPrimeHit M p.val)) H =
        categoricalProductMass univ (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) H := by
    apply prod_congr rfl
    intro p _
    exact blockPrimeImageMass M p.val (hlarge p.val p.property) (H p)
  have hd := total_uniform_product_disintegration
    (fun p : auxiliaryPrimes B => blockPrimeHit M p.val)
    (fun H r => F H (maskedPrimeRootFamily (I H) H r))
  simp only [ZMod.card] at hd
  rw [hd]
  apply sum_congr rfl
  intro H _
  rw [hm H,hinner H]

noncomputable def arithmeticPrimePatterns (B M u : ℕ) : BlockPrimePatterns B M :=
  fun p => blockPrimeHit M p.val (u : ZMod p.val)


theorem primePatternsSites_arithmetic (B M u : ℕ) (i : Fin M) :
    primePatternsSites (arithmeticPrimePatterns B M u) i =
      coefficientPrimeSet B (u+(i.val+1)) := by
  ext p
  by_cases hp : p ∈ auxiliaryPrimes B
  · have hs := primePatternsSites_mem (arithmeticPrimePatterns B M u) ⟨p,hp⟩ i
    rw [hs]
    change i ∈ (blockPrimeHit M p (u : ZMod p)).val ↔ _
    rw [blockPrimeHit_divisibility]
    simp [coefficientPrimeSet,hp]
  · have hs : p ∉ primePatternsSites (arithmeticPrimePatterns B M u) i := by
      intro h
      exact hp (mem_powerset.mp
        (primeSiteTranspose univ (auxiliaryPrimes B) (arithmeticPrimePatterns B M u)
          ⟨i,mem_univ _⟩).property h)
    simp [hs,coefficientPrimeSet,hp]


theorem masked_arithmetic_crt {B M : ℕ}
    (hlarge : ∀ p ∈ auxiliaryPrimes B, M < p)
    (I : BlockPrimePatterns B M → Finset (BlockCandidateIndex M))
    (F : (H : BlockPrimePatterns B M) → (auxiliaryPrimes B → (I H).powerset) → ℝ) :
    (∑ u ∈ range (∏ p ∈ auxiliaryPrimes B, p),
      F (arithmeticPrimePatterns B M u)
        (maskedPrimeRootFamily (I (arithmeticPrimePatterns B M u))
          (arithmeticPrimePatterns B M u) (fun p => (u : ZMod p.val)))) /
      (∏ p ∈ auxiliaryPrimes B, (p : ℝ)) =
    ∑ H : BlockPrimePatterns B M,
      categoricalProductMass univ (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) H *
        ∑ R, siteConditionedRootProductMass B (I H) (primePatternsSites H) R * F H R := by
  let : ∀ p : auxiliaryPrimes B, NeZero p.val :=
    fun p => ⟨(auxiliaryPrimes_prime B p.val p.property).ne_zero⟩
  have hcop : Pairwise (fun p q : auxiliaryPrimes B => p.val.Coprime q.val) := by
    intro p q hpq
    exact (Nat.coprime_primes (auxiliaryPrimes_prime B p.val p.property)
      (auxiliaryPrimes_prime B q.val q.property)).mpr (fun h => hpq (Subtype.ext h))
  have hc := crt_uniform_mean (fun p : auxiliaryPrimes B => p.val) hcop
    (fun r => F (fun p => blockPrimeHit M p.val (r p))
      (maskedPrimeRootFamily (I (fun p => blockPrimeHit M p.val (r p)))
        (fun p => blockPrimeHit M p.val (r p)) r))
  rw [(auxiliaryPrimes B).prod_coe_sort (fun p : ℕ => p),
    (auxiliaryPrimes B).prod_coe_sort (fun p : ℕ => (p : ℝ))] at hc
  exact hc.trans (masked_residue_disintegration hlarge I F)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CandidateSiteKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem latentCandidateKernel_symm (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) (i k : Fin M) :
    latentCandidateKernel B L T H M τ C S χ i k =
      latentCandidateKernel B L T H M τ C S χ k i := by
  unfold latentCandidateKernel candidateMatrix
  apply sum_congr rfl
  intro e _
  dsimp only
  split_ifs <;> simp_all

theorem latentCandidateKernel_diag (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) (i : Fin M) :
    latentCandidateKernel B L T H M τ C S χ i i = 0 := by
  unfold latentCandidateKernel candidateMatrix
  apply sum_eq_zero
  intro e _
  have hord := (mem_blockCandidates.mp e.property).2.1
  dsimp only
  by_cases hi : i = e.val.1.1 <;> by_cases hk : i = e.val.1.2
  · have hh : e.val.1.1 = e.val.1.2 := hi.symm.trans hk
    rw [hh] at hord
    exact False.elim (lt_irrefl _ hord)
  all_goals simp [hi,hk,ne_of_lt hord,Ne.symm (ne_of_lt hord)]

theorem latentCandidateKernel_nonneg (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (hχ : ∀ e, 0 ≤ χ e) (i k : Fin M) :
    0 ≤ latentCandidateKernel B L T H M τ C S χ i k := by
  unfold latentCandidateKernel
  apply candidateMatrix_nonneg
  intro e
  exact candidateMeanWeight_nonneg B L τ C S χ hχ e.val


theorem latentCandidateKernel_local {B L T H M : ℕ} {τ C : ℝ}
    (S R : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (i k : Fin M) (hi : S i = R i) (hk : S k = R k) :
    latentCandidateKernel B L T H M τ C S χ i k =
      latentCandidateKernel B L T H M τ C R χ i k := by
  have hf (i k : Fin M) (hik : i < k) (hi : S i = R i) (hk : S k = R k) :
      latentCandidateKernel B L T H M τ C S χ i k =
        latentCandidateKernel B L T H M τ C R χ i k := by
    rw [latentCandidateKernel_pair B L T H τ C S χ i k hik,
      latentCandidateKernel_pair B L T H τ C R χ i k hik]
    simp_rw [candidateMeanWeight_eq]
    rw [hi,hk]
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact hf i k hik hi hk
  · rw [latentCandidateKernel_diag,latentCandidateKernel_diag]
  · rw [latentCandidateKernel_symm B L T H M τ C S χ,
      latentCandidateKernel_symm B L T H M τ C R χ]
    exact hf k i hki hk hi

noncomputable def candidateSiteKernel (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (i k : Fin M) (a b : Finset ℕ) : ℝ :=
  latentCandidateKernel B L T H M τ C (Function.update (fun _ => a) k b) χ i k

theorem candidateSiteKernel_realizes (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (S : Fin M → Finset ℕ) (i k : Fin M) :
    candidateSiteKernel B L T H M τ C χ i k (S i) (S k) =
      latentCandidateKernel B L T H M τ C S χ i k := by
  apply latentCandidateKernel_local
  · by_cases h : i = k <;> simp [h]
  · simp

theorem candidateSiteKernel_diag (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (i : Fin M) (a b : Finset ℕ) :
    candidateSiteKernel B L T H M τ C χ i i a b = 0 :=
  latentCandidateKernel_diag _ _ _ _ _ _ _ _ _ _

theorem candidateSiteKernel_nonneg (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (hχ : ∀ e, 0 ≤ χ e)
    (i k : Fin M) (a b : Finset ℕ) :
    0 ≤ candidateSiteKernel B L T H M τ C χ i k a b :=
  latentCandidateKernel_nonneg _ _ _ _ _ _ _ _ _ hχ _ _

theorem candidateSiteKernel_symm (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (i k : Fin M) (a b : Finset ℕ) :
    candidateSiteKernel B L T H M τ C χ i k a b =
      candidateSiteKernel B L T H M τ C χ k i b a := by
  by_cases h : i = k
  · subst k
    rw [candidateSiteKernel_diag,candidateSiteKernel_diag]
  · unfold candidateSiteKernel
    rw [latentCandidateKernel_symm]
    apply latentCandidateKernel_local <;> simp [h,Ne.symm h]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CandidateSiteMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem candidateSiteKernel_conditional_mean
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, χ e ≤ 1) →
      ∀ i k : Fin M, i ≠ k → ∀ a ⊆ auxiliaryPrimes B,
      finiteExpectation (independentPrimeSetMass B)
        (fun R => candidateSiteKernel B L T H M τ C χ i k a R.val) ≤
          K/(T : ℝ)*singularFactor 24 (Nat.dist i.val k.val) := by
  obtain ⟨K₁,hK₁,hf⟩ := latentCandidateKernel_forward_conditional_mean hFord hM
  obtain ⟨K₂,hK₂,hr⟩ := latentCandidateKernel_reverse_conditional_mean hFord hM
  refine ⟨K₁+K₂,add_pos hK₁ hK₂,?_⟩
  filter_upwards [hf,hr] with B hf hr
  intro L T H M τ C hT hTs χ hχ i k hik a ha
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : 0 ≤ singularFactor 24 (Nat.dist i.val k.val) :=
    zero_le_one.trans (singularFactor_one_le (by norm_num) _)
  rcases lt_or_gt_of_ne hik with hik | hki
  · have hh := hf L T H M τ C hT hTs (fun _ => a) χ hχ i k hik ha
    change finiteExpectation (independentPrimeSetMass B)
      (fun R => candidateSiteKernel B L T H M τ C χ i k a R.val) ≤ _ at hh
    rw [Nat.dist_eq_sub_of_le hik.le]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · apply div_le_div_of_nonneg_right _ hTr.le
      linarith
    · simpa only [Nat.dist_eq_sub_of_le hik.le] using hs
  · have hh := hr L T H M τ C hT hTs (fun _ => a) χ hχ k i hki ha
    have he : (fun R : (auxiliaryPrimes B).powerset =>
        candidateSiteKernel B L T H M τ C χ i k a R.val) =
        (fun R => latentCandidateKernel B L T H M τ C
          (Function.update (fun _ => a) k R.val) χ k i) := by
      funext R
      exact latentCandidateKernel_symm _ _ _ _ _ _ _ _ _ _ _
    rw [he,Nat.dist_eq_sub_of_le_right hki.le]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · apply div_le_div_of_nonneg_right _ hTr.le
      linarith
    · simpa only [Nat.dist_eq_sub_of_le_right hki.le] using hs

theorem candidateSiteKernel_zero_of_far {B L T H M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (i k : Fin M) (a b : Finset ℕ)
    (hfar : T ≤ Nat.dist i.val k.val) :
    candidateSiteKernel B L T H M τ C χ i k a b = 0 := by
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [Nat.dist_eq_sub_of_le hik.le] at hfar
    exact latentCandidateKernel_forward_zero _ _ _ _ hik hfar
  · exact candidateSiteKernel_diag _ _ _ _ _ _ _ _ _ _ _
  · rw [candidateSiteKernel_symm]
    rw [Nat.dist_eq_sub_of_le_right hki.le] at hfar
    exact latentCandidateKernel_forward_zero _ _ _ _ hki hfar

theorem backward_lag_singular_sum {M : ℕ} (i : Fin M) (T : ℕ) :
    (∑ k : Fin M, if k < i ∧ i.val-k.val < T then singularFactor 24 (i.val-k.val) else 0) ≤
      Real.exp 24*(T : ℝ) := by
  let I : Finset (Fin M) := univ.filter (fun k => k < i ∧ i.val-k.val < T)
  have hinj : Set.InjOn (fun k : Fin M => i.val-k.val) I := by
    intro k hk l hl he
    have hk' : k.val < i.val := (mem_filter.mp hk).2.1
    have hl' : l.val < i.val := (mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub : I.image (fun k => i.val-k.val) ⊆ Ioc 0 T := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hk := (mem_filter.mp hk).2
    have hik : k.val < i.val := hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k ∈ I, singularFactor 24 (i.val-k.val) := (sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => i.val-k.val), singularFactor 24 j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T, singularFactor 24 j := sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (singularFactor_one_le (by norm_num) j))
    _ ≤ _ := by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        singularFactor_nat_moment (by norm_num : (0 : ℝ) ≤ 24) 1 T

theorem distance_lag_singular_sum {M : ℕ} (i : Fin M) (T : ℕ) :
    (∑ k : Fin M, if i ≠ k ∧ Nat.dist i.val k.val < T then
      singularFactor 24 (Nat.dist i.val k.val) else 0) ≤ 2*Real.exp 24*(T : ℝ) := by
  have he (k : Fin M) :
      (if i ≠ k ∧ Nat.dist i.val k.val < T then singularFactor 24 (Nat.dist i.val k.val) else 0) =
      (if i < k ∧ k.val-i.val < T then singularFactor 24 (k.val-i.val) else 0) +
      (if k < i ∧ i.val-k.val < T then singularFactor 24 (i.val-k.val) else 0) := by
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le,Nat.dist_eq_sub_of_le h.le]
    · simp
    · simp [h,Ne.symm (ne_of_lt h),not_lt_of_ge h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [he]
  rw [sum_add_distrib]
  have hf := forward_lag_singular_sum i T
  have hb := backward_lag_singular_sum i T
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SiteConditionedError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

noncomputable def siteConditionedError (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) : ℝ :=
  let I := blockCandidates B L T H M τ C S
  ∑ R, |siteConditionedRootProductMass B I S R-
    bernoulliProductMass I (fun p : auxiliaryPrimes B => fun _ => 1/(p.val : ℝ)) R|

theorem siteConditionedError_le_two {B L T H M : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (hsize : ∀ p ∈ auxiliaryPrimes B, M < p) :
    siteConditionedError B L T H M τ C S ≤ 2 := by
  let I := blockCandidates B L T H M τ C S
  let a := fun p : auxiliaryPrimes B => @siteConditionedRootPrimeMass M I S p.val
    ⟨auxiliaryPrimes_prime B p.val p.property⟩
  let b := fun p : auxiliaryPrimes B => fun R : I.powerset =>
    bernoulliSubsetMass I (fun _ => 1/(p.val : ℝ)) R.val
  have ha (p : auxiliaryPrimes B) (R : I.powerset) : 0 ≤ a p R := by
    let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val p.property⟩
    exact siteConditionedRootPrimeMass_nonneg I S p.val R
  have haone (p : auxiliaryPrimes B) : ∑ R, a p R = 1 := by
    let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val p.property⟩
    exact siteConditionedRootPrimeMass_sum I S p.val (hsize p.val p.property)
  have hb (p : auxiliaryPrimes B) (R : I.powerset) : 0 ≤ b p R := by
    apply bernoulliSubsetMass_nonneg (mem_powerset.mp R.property)
    intro _ _
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast (auxiliaryPrimes_prime B p.val p.property).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr hp⟩
  have hbone (p : auxiliaryPrimes B) : ∑ R, b p R = 1 :=
    (sum_coe_sort _ _).trans (bernoulliSubsetMass_sum _ _)
  exact finiteMass_l1_le_two (finiteProductMass a) (finiteProductMass b)
    (finiteProductMass_nonneg a ha) (finiteProductMass_nonneg b hb)
    (finiteProductMass_sum a haone) (finiteProductMass_sum b hbone)

open Classical in
theorem siteConditionedError_pointwise {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ) (S : Fin M → Finset ℕ),
      (T : ℝ) ≤ Real.exp B → (M : ℝ) ≤ Real.exp B → M ≤ B^2 →
      siteConditionedError B L T H M τ C S ≤
        212*(B : ℝ)^19/(auxiliaryCutoff B : ℝ)+
        2*(B : ℝ)^6*occupiedPrimeReciprocalMass B S+
        if RepeatedCandidateRoot B L T H M τ C S then 2 else 0 := by
  filter_upwards [blockCandidates_card hL hτ hτsmall,eventually_ge_atTop 2] with B hcard hB
  intro C T H M S hT hMexp hM
  have ho : 0 ≤ occupiedPrimeReciprocalMass B S := by
    unfold occupiedPrimeReciprocalMass
    exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  by_cases hr : RepeatedCandidateRoot B L T H M τ C S
  · rw [ite_eq_left hr]
    exact (siteConditionedError_le_two S (fun p hp => (block_prime_twice_sites hB hM hp).1)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right hr,add_zero]
    let I := blockCandidates B L T H M τ C S
    have hP : 0 < auxiliaryCutoff B := pow_pos (by omega) 1000
    have hs : (∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2) ≤ 1/(auxiliaryCutoff B : ℝ) :=
      sum_reciprocal_square_tail _ hP.ne' (fun p hp => by exact_mod_cast (mem_filter.mp hp).2)
    have hd := candidateDefectPrimes_mass hB hT hMexp hP I
      (fun _ he => (mem_blockCandidates.mp he).2) (actual_candidate_roots_inj hr)
    have hn : (I.card : ℝ) ≤ (B : ℝ)^6 := by
      exact_mod_cast candidate_count_power_bound hM (hcard C T H M S)
    exact (siteConditionedRootProduct_l1 I S
      (fun p hp => (block_prime_twice_sites hB hM hp).1)
      (fun p hp => (block_prime_twice_sites hB hM hp).2)).trans
      (add_le_add (root_product_error_polynomial (by omega) hM (hcard C T H M S) hs hd)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) ho))

end JointDickman

end OAI

end
