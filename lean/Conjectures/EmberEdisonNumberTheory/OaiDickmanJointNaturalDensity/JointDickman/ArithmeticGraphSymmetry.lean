import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LagParameterVariation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortAffineLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientProductSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeSiteTranspose
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphTripleSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogarithmicAvoidanceRecurrence
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsquarePrimeSamples
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.QuotientSiteUnion
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PositiveArithmeticGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphEdgeSwap

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticRootIdentification.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem trimmedCandidatePrimeHit_eq {B M p : ℕ} [Fact p.Prime]
    (I : Finset (BlockCandidateIndex M)) (H : (univ : Finset (Fin M)).powerset)
    (r : ZMod p)
    (hno : ∀ e ∈ I, p ∈ candidateCoefficientPrimes B e →
      e ∉ (maskedCandidatePrimeHit I p H r).val) :
    trimmedCandidatePrimeHit B I p H r = maskedCandidatePrimeHit I p H r := by
  apply Subtype.ext
  apply filter_eq_self.mpr
  intro e he
  have hei : e ∈ I := mem_powerset.mp (maskedCandidatePrimeHit I p H r).property he
  exact fun hc => hno e hei hc he

noncomputable def arithmeticCandidatePrimeFamily {M : ℕ} (B : ℕ)
    (I : Finset (BlockCandidateIndex M)) (m : BlockCandidateIndex M → ℕ) :
    auxiliaryPrimes B → I.powerset := fun p => arithmeticCandidateHit I p.val m


theorem arithmetic_roots_eq_masked {B L T H M u : ℕ} {τ C : ℝ}
    (I : Finset (BlockCandidateIndex M)) (m : BlockCandidateIndex M → ℕ)
    (he : ∀ e ∈ I, BlockCandidateAdmissible B L T H τ C e)
    (heq : ∀ e ∈ I, candidateHigh e*candidateLow e*m e+candidateLow e =
      candidateQuotient e*(u+(e.1.1.val+1)))
    (hforce : ∀ e ∈ I, ¬ CandidateForcedWitness B e
      (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (hactual : ¬ ArithmeticCoefficientHit B I m)
    (hmasked : ¬ MaskedCoefficientEvent I (arithmeticPrimePatterns B M u)
      (fun p => (u : ZMod p.val))) :
    arithmeticCandidatePrimeFamily B I m =
      maskedPrimeRootFamily I (arithmeticPrimePatterns B M u) (fun p => (u : ZMod p.val)) := by
  funext p
  let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val p.property⟩
  have hc : ∀ e ∈ I, p.val ∈ candidateCoefficientPrimes B e → ¬ p.val ∣ m e := by
    intro e hei hcoef hdiv
    exact hactual ⟨e,hei,p.val,hcoef,hdiv⟩
  have hm : ∀ e ∈ I, p.val ∈ candidateCoefficientPrimes B e →
      e ∉ (maskedCandidatePrimeHit I p.val (blockPrimeHit M p.val (u : ZMod p.val))
        (u : ZMod p.val)).val := by
    intro e hei hcoef hdiv
    apply hmasked
    refine ⟨e,hei,p.val,hcoef,?_⟩
    simpa only [maskedCoefficientTest,dite_eq_left p.property,arithmeticPrimePatterns] using hdiv
  exact (arithmetic_candidate_hit_eq_trimmed I m p.property he heq hforce hc).trans
    (trimmedCandidatePrimeHit_eq I _ _ hm)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticCandidateWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def candidateCutoff {M : ℕ} (w : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (e : BlockCandidateIndex M) : ℝ :=
  w (candidateQuotient e)*v (candidateHigh e) (candidateQuotient e)*
    v (candidateLow e) (candidateQuotient e)


theorem arithmetic_graph_candidate_weight {B L T H M u : ℕ} {τ C : ℝ}
    (w : ℕ → ℝ) (v : ℕ → ℕ → ℝ) {e : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (hsq : ¬ BlockSquareHit B M u) :
    arithmeticGraphPairWeight B L τ C w v
      (candidateHigh e) (candidateLow e) (candidateQuotient e) (candidateLag e)
      (u+(e.1.1.val+1))/(B : ℝ) =
    candidateRootWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
      (candidateCutoff w v) e
      (coefficientPrimeSet B (divisorEdgeInverse (candidateHigh e) (candidateLow e)
        (candidateQuotient e) (u+(e.1.1.val+1)))) := by
  obtain ⟨hs,hadm⟩ := mem_blockCandidates.mp he
  obtain ⟨hlo,_,_⟩ := mem_endpointSplits.mp hs.1
  obtain ⟨hhi,_,_⟩ := mem_endpointSplits.mp hs.2
  have hlowP : e.2.1 ⊆ auxiliaryPrimes B := hlo.trans (filter_subset _ _)
  have hhighP : e.2.2 ⊆ auxiliaryPrimes B := hhi.trans (filter_subset _ _)
  have hlowD : candidateLow e ∣ u+(e.1.1.val+1) :=
    (primeProduct_dvd_site_iff hlowP).mpr hlo
  have hhighD : candidateHigh e ∣ u+(e.1.2.val+1) :=
    (primeProduct_dvd_site_iff hhighP).mpr hhi
  have hno (i : Fin M) (p : ℕ) (hp : p ∈ auxiliaryPrimes B) : ¬ p^2 ∣ u+(i.val+1) :=
    fun hd => hsq ⟨i,p,hp,hd⟩
  have hqlow := coefficientPrimeSet_quotient hlowP hlowD (hno e.1.1)
  have hqhigh := coefficientPrimeSet_quotient hhighP hhighD (hno e.1.2)
  change coefficientPrimeSet B ((u+(e.1.1.val+1))/candidateLow e) = _ at hqlow
  change coefficientPrimeSet B ((u+(e.1.2.val+1))/candidateHigh e) = _ at hqhigh
  have hshift : (((u+(e.1.1.val+1) : ℕ) : ℤ)+(candidateLag e : ℤ)).toNat =
      u+(e.1.2.val+1) := by
    have hi : e.1.1.val ≤ e.1.2.val := (show e.1.1.val < e.1.2.val from hadm.1).le
    have hl : (candidateLag e : ℤ) = (e.1.2.val : ℤ)-e.1.1.val := Int.ofNat_sub hi
    rw [hl]
    omega
  unfold arithmeticGraphPairWeight arithmeticResidueWeight candidateRootWeight candidateCutoff
  rw [hshift]
  change (_ * (_ * regularResidueWeight B L τ C
      (coefficientPrimeSet B ((u+(e.1.1.val+1))/candidateLow e)) * _) *
    (_ * regularResidueWeight B L τ C
      (coefficientPrimeSet B ((u+(e.1.2.val+1))/candidateHigh e)) * _))/(B : ℝ) = _
  rw [hqlow,hqhigh]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateGraphEncoding.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def candidateGraphTriple {M : ℕ} (B : ℕ) (e : BlockCandidateIndex M) :
    GraphCoefficientTriple := (coefficientPrimeSet B (candidateQuotient e),e.2.2,e.2.1)

theorem candidateLag_pos {B L T H M : ℕ} {τ C : ℝ} {e : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e) : 0 < candidateLag e := by
  unfold candidateLag
  exact Nat.sub_pos_of_lt he.1

theorem candidateGraphTriple_lag {B L T H M : ℕ} {τ C : ℝ}
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e) :
    graphTripleLag (candidateGraphTriple B e) = (candidateLag e : ℤ) := by
  have hq := he.2.2.2.2.2.2.2.2.1
  have hq0 : (candidateQuotient e : ℤ) ≠ 0 := by exact_mod_cast he.2.2.2.1.ne'
  have heq : (candidateHigh e : ℤ)-candidateLow e =
      (candidateLag e : ℤ)*candidateQuotient e := by
    have h : (candidateHigh e : ℤ) = candidateLow e+(candidateLag e : ℤ)*candidateQuotient e := by
      exact_mod_cast he.2.2.2.2.1
    linarith
  change ((candidateHigh e : ℤ)-candidateLow e)/
    ((∏ p ∈ coefficientPrimeSet B (candidateQuotient e), p : ℕ) : ℤ) = _
  rw [← hq,heq,Int.mul_ediv_cancel _ hq0]

theorem candidateGraphTriple_mem {B L T H M : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (hS : ∀ i, S i ⊆ auxiliaryPrimes B)
    (hT : T ≤ auxiliaryCutoff B) {e : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C S) :
    candidateGraphTriple B e ∈ arithmeticGraphTriples B T := by
  obtain ⟨hs,ha⟩ := mem_blockCandidates.mp he
  have hlo := (mem_endpointSplits.mp hs.1).1.trans (hS e.1.1)
  have hhi := (mem_endpointSplits.mp hs.2).1.trans (hS e.1.2)
  have hj := candidateLag_pos ha
  have hq := ha.2.2.2.2.2.2.2.2.1
  have hab : e.2.2 ≠ e.2.1 := by
    intro hab
    have hsame : candidateHigh e = candidateLow e := by
      change (∏ p ∈ e.2.2, p) = ∏ p ∈ e.2.1, p
      rw [hab]
    have hrel := ha.2.2.2.2.1
    have hc := ha.2.2.2.1
    nlinarith
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
    mem_product.mpr ⟨mem_powerset.mpr hhi,mem_powerset.mpr hlo⟩⟩,?_⟩
  unfold GraphCoefficientAdmissible
  change e.2.2 ≠ e.2.1 ∧ graphTripleLag (candidateGraphTriple B e) ≠ 0 ∧
    (graphTripleLag (candidateGraphTriple B e)).natAbs < T ∧
    (candidateHigh e : ℤ)-candidateLow e = graphTripleLag (candidateGraphTriple B e)*
      ((∏ p ∈ coefficientPrimeSet B (candidateQuotient e), p : ℕ) : ℤ) ∧
    (candidateHigh e).Coprime (graphTripleLag (candidateGraphTriple B e)).natAbs
  rw [candidateGraphTriple_lag ha,Int.natAbs_natCast,← hq]
  refine ⟨hab,by exact_mod_cast hj.ne',ha.2.2.1,?_,?_⟩
  · have hh : (candidateHigh e : ℤ) = candidateLow e+(candidateLag e : ℤ)*candidateQuotient e := by
      exact_mod_cast ha.2.2.2.2.1
    linarith
  · exact auxiliaryProduct_coprime_small hhi hj (ha.2.2.1.le.trans hT)

theorem candidateGraphTriple_weight {B L T H M u : ℕ} {τ C : ℝ}
    {e : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (hsq : ¬ BlockSquareHit B M u) :
    graphTripleWeight B L τ C T (candidateGraphTriple B e) (u+(e.1.1.val+1))/(B : ℝ) =
      candidateRootWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
        (candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T)) e
        (coefficientPrimeSet B (divisorEdgeInverse (candidateHigh e) (candidateLow e)
          (candidateQuotient e) (u+(e.1.1.val+1)))) := by
  have ha := (mem_blockCandidates.mp he).2
  have hq := ha.2.2.2.2.2.2.2.2.1
  unfold graphTripleWeight
  rw [candidateGraphTriple_lag ha]
  change arithmeticGraphPairWeight B L τ C _ _ _ _
    (∏ p ∈ coefficientPrimeSet B (candidateQuotient e), p) _ _ / _ = _
  rw [← hq]
  exact arithmetic_graph_candidate_weight _ _ he hsq

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GraphCandidateDecoding.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def graphBlockCandidate {M : ℕ} (i k : Fin M)
    (g : GraphCoefficientTriple) : BlockCandidateIndex M := ((i,k),(g.2.2,g.2.1))

theorem graphBlockCandidate_quotient {B T M : ℕ} {i k : Fin M}
    {g : GraphCoefficientTriple} (hik : i < k)
    (hg : g ∈ supportedGraphTriples B T ((k.val-i.val : ℕ) : ℤ)) :
    candidateQuotient (graphBlockCandidate i k g) = ∏ p ∈ g.1, p := by
  have hj : 0 < k.val-i.val := Nat.sub_pos_of_lt hik
  have he := graphTriple_positive_relation hg
  change ((∏ p ∈ g.2.1, p)-(∏ p ∈ g.2.2, p))/(k.val-i.val) = _
  rw [he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hj]

theorem graphBlockCandidate_roundtrip {B T M : ℕ} {i k : Fin M}
    {g : GraphCoefficientTriple} (hik : i < k)
    (hg : g ∈ supportedGraphTriples B T ((k.val-i.val : ℕ) : ℤ)) :
    candidateGraphTriple B (graphBlockCandidate i k g) = g := by
  have hs := graphTriple_subsets (mem_filter.mp hg).1
  unfold candidateGraphTriple
  rw [graphBlockCandidate_quotient hik hg,coefficientPrimeSet_primeProduct hs.1]
  rfl

theorem candidateGraphTriple_roundtrip {B M : ℕ} {i k : Fin M}
    {e : BlockCandidateIndex M} (he : e.1 = (i,k)) :
    graphBlockCandidate i k (candidateGraphTriple B e) = e := by
  exact Prod.ext he.symm rfl

theorem graphTripleWeight_nonzero_regular {B L T n : ℕ} {τ C : ℝ}
    {g : GraphCoefficientTriple} (hg : g ∈ arithmeticGraphTriples B T)
    (hw : graphTripleWeight B L τ C T g n ≠ 0) :
    RegularPrimeSet B L τ C g.1 ∧
    RegularPrimeSet B L τ C g.2.1 ∧
    RegularPrimeSet B L τ C g.2.2 ∧
    RegularPrimeSet B L τ C (coefficientPrimeSet B (n/(∏ p ∈ g.2.2, p))) ∧
    RegularPrimeSet B L τ C
      (coefficientPrimeSet B (((n : ℤ)+graphTripleLag g).toNat/(∏ p ∈ g.2.1, p))) := by
  have hs := graphTriple_subsets hg
  have hc (d : ℕ) (h : regularCoefficientWeight B L τ C d ≠ 0) :
      RegularPrimeSet B L τ C (coefficientPrimeSet B d) := by
    by_contra hn
    exact h (by simp [regularCoefficientWeight,hn])
  have hr (d : ℕ) (h : arithmeticResidueWeight B L τ C d ≠ 0) :
      RegularPrimeSet B L τ C (coefficientPrimeSet B d) := by
    by_contra hn
    exact h (by simp [arithmeticResidueWeight,regularResidueWeight,hn])
  change (_ * _ * _) * (_ * _ * _) * (_ * _ * _) ≠ 0 at hw
  obtain ⟨hca,heb⟩ := mul_ne_zero_iff.mp hw
  obtain ⟨hcc,hea⟩ := mul_ne_zero_iff.mp hca
  obtain ⟨huc,_⟩ := mul_ne_zero_iff.mp hcc
  obtain ⟨_,hregc⟩ := mul_ne_zero_iff.mp huc
  obtain ⟨hara,_⟩ := mul_ne_zero_iff.mp hea
  obtain ⟨hrega,hra⟩ := mul_ne_zero_iff.mp hara
  obtain ⟨hbrb,_⟩ := mul_ne_zero_iff.mp heb
  obtain ⟨hregb,hrb⟩ := mul_ne_zero_iff.mp hbrb
  refine ⟨?_,?_,?_,hr _ hra,hr _ hrb⟩
  · simpa only [coefficientPrimeSet_primeProduct hs.1] using hc _ hregc
  · simpa only [coefficientPrimeSet_primeProduct hs.2.1] using hc _ hrega
  · simpa only [coefficientPrimeSet_primeProduct hs.2.2] using hc _ hregb

theorem graphBlockCandidate_mem {B L T H M N u : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T) {i k : Fin M} (hik : i < k)
    (hH : H < k.val-i.val) {g : GraphCoefficientTriple}
    (hg : g ∈ arithmeticGraphTriples B T)
    (hlag : graphTripleLag g = ((k.val-i.val : ℕ) : ℤ))
    (hn : u+(i.val+1) ∈ graphTripleEdges N g)
    (hw : graphTripleWeight B L τ C T g (u+(i.val+1)) ≠ 0)
    (hsq : ¬ BlockSquareHit B M u) :
    graphBlockCandidate i k g ∈ blockCandidates B L T H M τ C
      (fun l => coefficientPrimeSet B (u+(l.val+1))) := by
  have hs := graphTriple_subsets hg
  have hsup := graphTripleWeight_nonzero_supported hB hT τ C hg hlag hw
  have hq := graphBlockCandidate_quotient hik hsup
  have hreg := graphTripleWeight_nonzero_regular hg hw
  have hj : 0 < k.val-i.val := Nat.sub_pos_of_lt hik
  have hshift : (((u+(i.val+1) : ℕ) : ℤ)+graphTripleLag g).toNat = u+(k.val+1) := by
    rw [hlag,Int.ofNat_sub hik.le]
    omega
  have hbdiv : (∏ p ∈ g.2.2, p) ∣ u+(i.val+1) := (mem_filter.mp hn).2.1
  have hadiv : (∏ p ∈ g.2.1, p) ∣ u+(k.val+1) := by
    have h := (mem_filter.mp hn).2.2.1
    have he : (((u+(i.val+1) : ℕ) : ℤ)+graphTripleLag g) = (u+(k.val+1) : ℕ) := by
      rw [hlag,Int.ofNat_sub hik.le]
      push_cast
      ring
    rw [he] at h
    exact_mod_cast h
  have hno (l : Fin M) (p : ℕ) (hp : p ∈ auxiliaryPrimes B) : ¬ p^2 ∣ u+(l.val+1) :=
    fun hd => hsq ⟨l,p,hp,hd⟩
  have hcompb := coefficientPrimeSet_quotient hs.2.2 hbdiv (hno i)
  have hcompa := coefficientPrimeSet_quotient hs.2.1 hadiv (hno k)
  have hrega : RegularPrimeSet B L τ C (coefficientPrimeSet B (u+(k.val+1)) \ g.2.1) := by
    rw [hshift,hcompa] at hreg
    exact hreg.2.2.2.2
  have hregb : RegularPrimeSet B L τ C (coefficientPrimeSet B (u+(i.val+1)) \ g.2.2) := by
    rw [hcompb] at hreg
    exact hreg.2.2.2.1
  apply mem_blockCandidates.mpr
  refine ⟨⟨mem_endpointSplits.mpr ⟨(primeProduct_dvd_site_iff hs.2.2).mp hbdiv,
    hreg.2.2.1,hregb⟩,mem_endpointSplits.mpr
    ⟨(primeProduct_dvd_site_iff hs.2.1).mp hadiv,hreg.2.1,hrega⟩⟩,?_⟩
  have ha : 0 < ∏ p ∈ g.2.1, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.2.1 hp)).pos)
  have hc : 0 < ∏ p ∈ g.1, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.1 hp)).pos)
  have hadm := (mem_filter.mp hg).2
  have he : ((∏ p ∈ g.2.1, p : ℕ) : ℤ)-(∏ p ∈ g.2.2, p) =
      graphTripleLag g*(∏ p ∈ g.1, p) := hadm.2.2.2.1
  have hm := (divisorEdge_inverse_mem ha hc he hadm.2.2.2.2 hn).1
  have hca := (coprime_of_divisor_linear_succ (mem_filter.mp hm).2.2.2.1).1
  have hcb := (coprime_of_divisor_linear_succ (mem_filter.mp hm).2.2.2.2).1
  have hab := divisor_edge_coprime hca hadm.2.2.2.2 he
  have hwa := (mem_amplificationCoefficientPairs hB).mp (mem_filter.mp hsup).2.2.1
  have hwb := (mem_amplificationCoefficientPairs hB).mp (mem_filter.mp hsup).2.2.2
  unfold BlockCandidateAdmissible
  change i < k ∧ H < k.val-i.val ∧ k.val-i.val < T ∧
    0 < candidateQuotient (graphBlockCandidate i k g) ∧ _
  rw [hq]
  refine ⟨hik,hH,?_,hc,graphTriple_positive_relation hsup,hab.symm,hcb,hca,?_,?_,?_,?_,
    hwb.2.2.1,hwb.2.2.2.le,hwa.2.2.1,hwa.2.2.2.le⟩
  · have hjlt : (graphTripleLag g).natAbs < T := hadm.2.2.1
    simpa only [hlag,Int.natAbs_natCast] using hjlt
  · rw [coefficientPrimeSet_primeProduct hs.1]
  · simpa only [coefficientPrimeSet_primeProduct hs.1] using hreg.1
  · exact (Real.le_log_iff_exp_le (by positivity)).mpr hwa.1
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr hwa.2.1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticCandidateSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def arithmeticCandidateWeight (B L T : ℕ) (τ C : ℝ)
    {M : ℕ} (u : ℕ) (e : BlockCandidateIndex M) : ℝ :=
  candidateRootWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
    (candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T)) e
    (coefficientPrimeSet B (divisorEdgeInverse (candidateHigh e) (candidateLow e)
      (candidateQuotient e) (u+(e.1.1.val+1))))

theorem rawArithmeticGraphKernel_candidate_sum {B L T H M N u : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hTP : T ≤ auxiliaryCutoff B)
    {i k : Fin M} (hik : i < k) (hH : H < k.val-i.val)
    (hsq : ¬ BlockSquareHit B M u) :
    rawArithmeticGraphKernel B L τ C T N ((k.val-i.val : ℕ) : ℤ)
        (u+(i.val+1))/(B : ℝ) =
      ∑ e ∈ blockCandidates B L T H M τ C
          (fun l => coefficientPrimeSet B (u+(l.val+1))),
        if e.1 = (i,k) ∧ u+(i.val+1) ∈ graphTripleEdges N (candidateGraphTriple B e)
        then arithmeticCandidateWeight B L T τ C u e else 0 := by
  unfold rawArithmeticGraphKernel
  rw [sum_div]
  let f (g : GraphCoefficientTriple) : ℝ :=
    (if graphTripleLag g = ((k.val-i.val : ℕ) : ℤ) ∧
        u+(i.val+1) ∈ graphTripleEdges N g
      then graphTripleWeight B L τ C T g (u+(i.val+1)) else 0)/(B : ℝ)
  have hsupport (g : GraphCoefficientTriple) (hf : f g ≠ 0) :
      graphTripleLag g = ((k.val-i.val : ℕ) : ℤ) ∧
      u+(i.val+1) ∈ graphTripleEdges N g ∧
      graphTripleWeight B L τ C T g (u+(i.val+1)) ≠ 0 := by
    dsimp [f] at hf
    by_cases h : graphTripleLag g = ((k.val-i.val : ℕ) : ℤ) ∧
        u+(i.val+1) ∈ graphTripleEdges N g
    · refine ⟨h.1,h.2,?_⟩
      intro hz
      simp [h,hz] at hf
    · simp [h] at hf
  apply sum_bij_ne_zero (fun g _ _ => graphBlockCandidate i k g)
  · intro g hg hf
    obtain ⟨hlag,hn,hw⟩ := hsupport g hf
    exact graphBlockCandidate_mem hB hT hik hH hg hlag hn hw hsq
  · intro g hg hf g' hg' hf' heq
    have hs := hsupport g hf
    have hs' := hsupport g' hf'
    have hr := graphBlockCandidate_roundtrip hik
      (graphTripleWeight_nonzero_supported hB hT τ C hg hs.1 hs.2.2)
    have hr' := graphBlockCandidate_roundtrip hik
      (graphTripleWeight_nonzero_supported hB hT τ C hg' hs'.1 hs'.2.2)
    exact hr.symm.trans ((congrArg (candidateGraphTriple B) heq).trans hr')
  · intro e he hwe
    have hp : e.1 = (i,k) ∧
        u+(i.val+1) ∈ graphTripleEdges N (candidateGraphTriple B e) := by
      by_contra h
      simp only [ite_eq_right h,ne_eq,not_true_eq_false] at hwe
    have hg := candidateGraphTriple_mem _ (fun l => filter_subset _ _) hTP he
    have ha := (mem_blockCandidates.mp he).2
    have hj : candidateLag e = k.val-i.val := by
      change e.1.2.val-e.1.1.val = _
      rw [hp.1]
    have hlag : graphTripleLag (candidateGraphTriple B e) = ((k.val-i.val : ℕ) : ℤ) :=
      (candidateGraphTriple_lag ha).trans (congrArg (fun j : ℕ => (j : ℤ)) hj)
    refine ⟨candidateGraphTriple B e,hg,?_,candidateGraphTriple_roundtrip hp.1⟩
    have heweight := candidateGraphTriple_weight he hsq
    have hilow : e.1.1 = i := congrArg Prod.fst hp.1
    change _ = arithmeticCandidateWeight B L T τ C u e at heweight
    rw [hilow] at heweight
    dsimp [f]
    rw [ite_eq_left ⟨hlag,hp.2⟩,heweight]
    simpa only [ite_eq_left hp] using hwe
  · intro g hg hf
    obtain ⟨hlag,hn,hw⟩ := hsupport g hf
    have hs := graphTripleWeight_nonzero_supported hB hT τ C hg hlag hw
    have he := graphBlockCandidate_mem hB hT hik hH hg hlag hn hw hsq
    have hr := graphBlockCandidate_roundtrip hik hs
    have hwgt := candidateGraphTriple_weight he hsq
    change _ = arithmeticCandidateWeight B L T τ C u (graphBlockCandidate i k g) at hwgt
    rw [hr] at hwgt
    rw [ite_eq_left ⟨hlag,hn⟩,ite_eq_left (show
      (graphBlockCandidate i k g).1 = (i,k) ∧
        u+(i.val+1) ∈ graphTripleEdges N (candidateGraphTriple B (graphBlockCandidate i k g))
      from ⟨rfl,hr.symm ▸ hn⟩)]
    exact hwgt

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/OrderedBinTuples.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

noncomputable def orderedBinTupleMass (J h : ℕ) (A x : ℝ)
    (r : Fin h → Fin (J-1)) : ℝ := by
  classical
  exact ∑ v ∈ orderedPrimeTuples (largePrimeSet x (x^((1 : ℝ)/J))) h,
    if (∀ i, v i ∈ primeBin x J ((r i).val+1)) ∧ (∏ i, v i) ≤ ⌊A*x⌋₊
      then ∏ i, 1/(v i : ℝ) else 0

noncomputable def orderedBinTupleLimit (J h : ℕ) (r : Fin h → Fin (J-1)) : ℝ :=
  (FiniteMeasure.pi (fun _ : Fin h => logarithmicPrimeMeasure ((1 : ℝ)/J)))
    (orderedPrimeBox h (fun i => ((r i).val+1 : ℝ)/J)
      (fun i => ((r i).val+2 : ℝ)/J) 1)

theorem orderedBinTupleMass_tendsto {J : ℕ} (hJ : 2 ≤ J) {A : ℝ} (hA : 0 < A)
    (n : ℕ) (r : Fin (n+1) → Fin (J-1)) :
    Tendsto (fun x => orderedBinTupleMass J (n+1) A x r) atTop (𝓝 (orderedBinTupleLimit J (n+1) r)) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hc : 0 < (1 : ℝ)/J := div_pos zero_lt_one hJ0
  have hc1 : (1 : ℝ)/J < 1 := (div_lt_one hJ0).mpr (by exact_mod_cast (show 1 < J by omega))
  have ht := orderedReciprocalPrimeTuple_scaled_box_tendsto hc hc1 hA n
    (fun i => ((r i).val+1 : ℝ)/J) (fun i => ((r i).val+2 : ℝ)/J)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  unfold orderedBinTupleMass
  apply sum_congr rfl
  intro v hv
  have hp (i : Fin (n+1)) : (v i).Prime :=
    (Nat.mem_primesLE.mp (mem_filter.mp ((orderedPrimeTuples_mem.mp hv).1 i)).1).2
  have he : (∀ i, v i ∈ primeBin x J ((r i).val+1)) ↔
      ∀ i, x^(((r i).val+1 : ℝ)/J) < v i ∧ (v i : ℝ) ≤ x^(((r i).val+2 : ℝ)/J) := by
    apply forall_congr'
    intro i
    have hu : ((r i).val : ℝ)+1+1 = ((r i).val : ℝ)+2 := by ring
    simpa only [hp i, true_and, Nat.cast_add, Nat.cast_one, hu] using
      (mem_primeBin_iff (zero_le_one.trans hx) J ((r i).val+1) (v i))
  have hf : (∏ i, v i) ≤ ⌊A*x⌋₊ ↔ (∏ i, (v i : ℝ)) ≤ A*x := by
    rw [Nat.le_floor_iff (mul_nonneg hA.le (zero_le_one.trans hx))]
    norm_cast
  simp only [← he, ← hf]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeneratingBinExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology

open Classical in
theorem primeBinWeight_tuple_expansion {x : ℝ} (hx : 1 ≤ x) {J : ℕ} (hJ : 2 ≤ J)
    (z : Fin (J-1) → ℝ) {h : ℕ} (v : Fin h → ℕ)
    (hv : ∀ i, v i ∈ largePrimeSet x (x^((1 : ℝ)/J))) :
    (∏ i, (primeBinWeight J z x (v i)-1)) =
      ∑ r : Fin h → Fin (J-1),
        if ∀ i, v i ∈ primeBin x J ((r i).val+1) then ∏ i, (z (r i)-1) else 0 := by
  calc
    _ = ∏ i : Fin h, ∑ j : Fin (J-1),
        if v i ∈ primeBin x J (j.val+1) then z j-1 else 0 := by
      exact prod_congr rfl (fun i _ => primeBinWeight_sub_one hx hJ z (hv i))
    _ = ∑ r : Fin h → Fin (J-1),
        ∏ i, if v i ∈ primeBin x J ((r i).val+1) then z (r i)-1 else 0 :=
      Fintype.prod_sum _
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      rw [Fintype.prod_ite_zero]
      split_ifs <;> rfl

theorem primeGeneratingDegree_binExpansion {x A : ℝ} (hx : 1 ≤ x) {J : ℕ} (hJ : 2 ≤ J)
    (z : Fin (J-1) → ℝ) (h : ℕ) :
    primeGeneratingDegree (largePrimeSet x (x^((1 : ℝ)/J))) (primeBinWeight J z x) ⌊A*x⌋₊ h =
      ∑ r : Fin h → Fin (J-1), (∏ i, (z (r i)-1)) * orderedBinTupleMass J h A x r := by
  classical
  rw [primeGeneratingDegree_ordered]
  calc
    _ = ∑ v ∈ orderedPrimeTuples (largePrimeSet x (x^((1 : ℝ)/J))) h,
        ∑ r : Fin h → Fin (J-1), (∏ i, (z (r i)-1)) *
          (if (∀ i, v i ∈ primeBin x J ((r i).val+1)) ∧ (∏ i, v i) ≤ ⌊A*x⌋₊
            then ∏ i, 1/(v i : ℝ) else 0) := by
      apply sum_congr rfl
      intro v hv
      rw [primeBinWeight_tuple_expansion hx hJ z v (orderedPrimeTuples_mem.mp hv).1]
      have hd : ((∏ i, v i : ℕ) : ℝ) = ∏ i, (v i : ℝ) := by norm_cast
      rw [hd]
      by_cases hprod : (∏ i, v i) ≤ ⌊A*x⌋₊
      · simp only [hprod, ite_true, and_true, sum_div]
        apply sum_congr rfl
        intro r hr
        by_cases hb : ∀ i, v i ∈ primeBin x J ((r i).val+1)
        · simp [hb, prod_inv_distrib, div_eq_mul_inv]
        · simp [hb]
      · simp [hprod]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [orderedBinTupleMass, mul_sum]

theorem primeGeneratingDegree_bin_tendsto {J : ℕ} (hJ : 2 ≤ J)
    (z : Fin (J-1) → ℝ) {A : ℝ} (hA : 0 < A) (n : ℕ) :
    Tendsto (fun x => primeGeneratingDegree (largePrimeSet x (x^((1 : ℝ)/J)))
      (primeBinWeight J z x) ⌊A*x⌋₊ (n+1)) atTop
      (𝓝 (∑ r : Fin (n+1) → Fin (J-1), (∏ i, (z (r i)-1))*orderedBinTupleLimit J (n+1) r)) := by
  have ht := tendsto_finsetSum univ (fun r _ =>
    (orderedBinTupleMass_tendsto hJ hA n r).const_mul (∏ i, (z (r i)-1)))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (primeGeneratingDegree_binExpansion hx hJ z (n+1)).symm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeneratingFloorLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem allLargeBinPrimes_eq_largePrimeSet (J : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    allLargeBinPrimes J x = largePrimeSet x (x^((1 : ℝ)/J)) := by
  ext p
  simp only [allLargeBinPrimes,largePrimeSet,mem_filter,mem_Ioc,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    exact ⟨⟨hu,hp⟩,Nat.lt_of_floor_lt hl⟩
  · rintro ⟨⟨hu,hp⟩,hl⟩
    exact ⟨⟨(Nat.floor_lt (Real.rpow_nonneg hx _)).mpr hl,hu⟩,hp⟩

theorem primeTupleCount_mono_bound (P : Finset ℕ) (h : ℕ) {M N : ℝ} (hMN : M ≤ N) :
    primeTupleCount P h M ≤ primeTupleCount P h N := by
  classical
  apply card_le_card
  intro f hf
  exact mem_filter.mpr ⟨(mem_filter.mp hf).1,((mem_filter.mp hf).2).trans hMN⟩

theorem primeTupleCount_zero_le_one (P : Finset ℕ) (N : ℝ) :
    primeTupleCount P 0 N ≤ 1 := by
  classical
  exact (card_filter_le _ _).trans_eq (by simp)

theorem largePrimeTupleCount_floor_scaled_tendsto_zero (h : ℕ) {J : ℕ}
    (hJ : 0 < J) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ =>
      (primeTupleCount (allLargeBinPrimes J x) h (⌊A*x⌋₊ : ℝ) : ℝ)/(A*x))
      atTop (𝓝 0) := by
  cases h with
  | zero =>
    have hlim : Tendsto (fun x : ℝ => 1/(A*x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hA)
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      apply div_le_div_of_nonneg_right _ (mul_nonneg hA.le hx.le)
      exact_mod_cast primeTupleCount_zero_le_one (allLargeBinPrimes J x) (⌊A*x⌋₊ : ℝ)
  | succ h =>
    have hc : 0 < (1 : ℝ)/J := by positivity
    have hc1 : (1 : ℝ)/J ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hJ)
    have hlim := largePrimeTupleCount_scaled_tendsto_zero h hA hc hc1
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [allLargeBinPrimes_eq_largePrimeSet J hx.le]
      apply div_le_div_of_nonneg_right _ (mul_nonneg hA.le hx.le)
      exact_mod_cast primeTupleCount_mono_bound (largePrimeSet x (x^((1 : ℝ)/J))) (h+1)
        (Nat.floor_le (mul_nonneg hA.le hx.le))

theorem boundedPrimeSubsets_density_tendsto_zero {J : ℕ} (hJ : 0 < J)
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ =>
      ((boundedPrimeSubsets (allLargeBinPrimes J x) ⌊A*x⌋₊).card : ℝ)/(A*x))
      atTop (𝓝 0) := by
  have hlim := tendsto_finsetSum (range (J+1)) (fun h _ =>
    largePrimeTupleCount_floor_scaled_tendsto_zero h hJ hA)
  simp only [sum_const_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
  · filter_upwards [bounded_largePrimeSubsets_eventually J hJ A,
      eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have hb : ((boundedPrimeSubsets (allLargeBinPrimes J x) ⌊A*x⌋₊).card : ℝ) ≤
        ∑ h ∈ range (J+1), (primeTupleCount (allLargeBinPrimes J x) h (⌊A*x⌋₊ : ℝ) : ℝ) := by
      exact_mod_cast boundedPrimeSubsets_card_le (allLargeBinPrimes J x) ⌊A*x⌋₊ J hx
    simpa only [sum_div] using div_le_div_of_nonneg_right hb (mul_nonneg hA.le hx0.le)

theorem generating_floor_error_tendsto_zero {J : ℕ} (hJ : 0 < J)
    {A : ℝ} (hA : 0 < A) (z : ℝ → ℕ → ℝ)
    (hz : ∀ x p, 0 ≤ z x p ∧ z x p ≤ 1) :
    Tendsto (fun x : ℝ =>
      (primeGeneratingAverage (allLargeBinPrimes J x) (z x) ⌊A*x⌋₊ -
        primeGeneratingModel (allLargeBinPrimes J x) (z x) ⌊A*x⌋₊) *
          (⌊A*x⌋₊ : ℝ)/(A*x)) atTop (𝓝 0) := by
  have hN := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hA)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (boundedPrimeSubsets_density_tendsto_zero hJ hA)
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℝ)] with x hNx hx
  change 1 ≤ ⌊A*x⌋₊ at hNx
  have hn : 0 < ⌊A*x⌋₊ := hNx
  have hnr : (0 : ℝ) < ⌊A*x⌋₊ := by exact_mod_cast hn
  have hAx : 0 < A*x := mul_pos hA hx
  have hb := primeGeneratingModel_error (allLargeBinPrimes J x)
    (fun p hp => (mem_filter.mp hp).2) (z x) hn (by norm_num : (0 : ℝ) ≤ 1)
    (fun D _ => generating_coefficient_le_one (z x) (hz x) D)
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg ⌊A*x⌋₊ : (0 : ℝ) ≤ (⌊A*x⌋₊ : ℝ)),abs_of_pos hAx]
  calc
    _ ≤ ((1*((boundedPrimeSubsets (allLargeBinPrimes J x) ⌊A*x⌋₊).card : ℝ)/⌊A*x⌋₊) *
        ⌊A*x⌋₊)/(A*x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hnr.le) hAx.le
    _ = _ := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryLargeSamples.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

theorem auxiliary_large_samples (B : ℝ) (_hB : 1 ≤ B) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ a : ℝ in atTop, ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*a) →
      ∀ f : ℕ → ℂ, OneBounded f → ∀ U : Finset ℝ,
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U, |t| ≤ a^B) →
      (((U.filter (fun t => ((Real.log a)^10)⁻¹ <
        ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
          (fun p => -Real.log (p:ℝ)) t‖)).card):ℝ) ≤ a^γ := by
  let r := ⌈B⌉₊
  obtain ⟨C,hC,hbound⟩ := fixed_prime_moment_large_bound r
  let k : ℕ := 2+10*(2*r)
  have hlim : Tendsto (fun a : ℝ => C*(Real.log a)^k/a^γ) atTop (𝓝 0) := by
    have hh := (log_power_div_power_tendsto_zero (k:ℝ) hγ).const_mul C
    simpa only [Real.rpow_natCast,mul_zero,mul_div_assoc] using hh
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    hlim.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))] with a ha hsmall
  intro Q hQ f hf U hsep hU
  have ha1 : 1 ≤ a := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans ha
  have hlog : 0 < Real.log a := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    (by simpa using Real.log_le_log (Real.exp_pos 1) ha)
  have hheight : a^B ≤ a^r := by
    have hh := Real.rpow_le_rpow_of_exponent_le ha1 (Nat.le_ceil B)
    simpa only [Real.rpow_natCast] using hh
  let V := ((Real.log a)^10)⁻¹
  let S := U.filter (fun t => V < ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
    (fun p => -Real.log (p:ℝ)) t‖)
  have hh := hbound a ha Q hQ f hf S
    (fun x hx y hy hxy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy)
    (fun t ht => (hU t (mem_filter.mp ht).1).trans hheight) V (by dsimp [V]; positivity)
    (fun t ht => (mem_filter.mp ht).2.le)
  have he : C*(Real.log a)^2/V^(2*r) = C*(Real.log a)^k := by
    dsimp [V,k]
    rw [inv_pow,div_inv_eq_mul,mul_assoc,← pow_mul,← pow_add]
  apply hh.trans
  rw [he]
  exact (div_le_one (Real.rpow_pos_of_pos (by linarith : 0<a) γ)).mp hsmall

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticGraphPointCap.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem graphTripleWeight_le_one {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T n : ℕ) (g : GraphCoefficientTriple),
      graphTripleWeight B L τ C T g n/(B : ℝ) ≤ 1 := by
  filter_upwards [six_regular_weights_small hL hτ hτsmall,eventually_ge_atTop 1] with B hB hB1
  intro C T n g
  let a := ∏ p ∈ g.2.1, p
  let b := ∏ p ∈ g.2.2, p
  let c := ∏ p ∈ g.1, p
  let j := graphTripleLag g
  let W := fun d m => regularCoefficientWeight B L τ C d*arithmeticResidueWeight B L τ C m
  have hW d m : 0 ≤ W d m := mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _)
    (regularResidueWeight_nonneg _ _ _ _ _)
  have hc : amplificationOuterWeight B c*W c (divisorEdgeInverse a b c n) ≤
      W c (divisorEdgeInverse a b c n) :=
    mul_le_of_le_one_left (hW _ _) (amplificationBump_bounds _).2
  have ha : W a (n/b)*amplificationInnerWeight T a c ≤ W a (n/b) :=
    mul_le_of_le_one_right (hW _ _) (amplificationBump_bounds _).2
  have hb : W b (((n : ℤ)+j).toNat/a)*amplificationInnerWeight T b c ≤ W b (((n : ℤ)+j).toNat/a) :=
    mul_le_of_le_one_right (hW _ _) (amplificationBump_bounds _).2
  have hp : graphTripleWeight B L τ C T g n ≤
      W c (divisorEdgeInverse a b c n)*W a (n/b)*W b (((n : ℤ)+j).toNat/a) := by
    change (amplificationOuterWeight B c*regularCoefficientWeight B L τ C c*
      arithmeticResidueWeight B L τ C (divisorEdgeInverse a b c n))*
      (W a (n/b)*amplificationInnerWeight T a c)*
      (W b (((n : ℤ)+j).toNat/a)*amplificationInnerWeight T b c) ≤ _
    rw [mul_assoc (amplificationOuterWeight B c)]
    exact mul_le_mul (mul_le_mul hc ha (mul_nonneg (hW _ _) (amplificationBump_bounds _).1)
      (hW _ _)) hb (mul_nonneg (hW _ _) (amplificationBump_bounds _).1)
        (mul_nonneg (hW _ _) (hW _ _))
  calc
    _ ≤ (W c (divisorEdgeInverse a b c n)*W a (n/b)*W b (((n : ℤ)+j).toNat/a))/(B : ℝ) :=
      div_le_div_of_nonneg_right hp (Nat.cast_nonneg B)
    _ ≤ (B : ℝ)^(-(7/100 : ℝ)) := hB C c a b _ _ _
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hB1) (by norm_num)

theorem graph_endpoint_prime_subsets {B T M N u : ℕ} {i k : Fin M}
    (hik : i < k) {g : GraphCoefficientTriple} (hg : g ∈ arithmeticGraphTriples B T)
    (hlag : graphTripleLag g = ((k.val-i.val : ℕ) : ℤ))
    (hn : u+(i.val+1) ∈ graphTripleEdges N g) :
    g.2.2 ⊆ coefficientPrimeSet B (u+(i.val+1)) ∧
      g.2.1 ⊆ coefficientPrimeSet B (u+(k.val+1)) := by
  have hs := graphTriple_subsets hg
  have hbdiv : (∏ p ∈ g.2.2, p) ∣ u+(i.val+1) := (mem_filter.mp hn).2.1
  have hadiv : (∏ p ∈ g.2.1, p) ∣ u+(k.val+1) := by
    have h := (mem_filter.mp hn).2.2.1
    have he : (((u+(i.val+1) : ℕ) : ℤ)+graphTripleLag g) = (u+(k.val+1) : ℕ) := by
      rw [hlag,Int.ofNat_sub hik.le]
      push_cast
      ring
    rw [he] at h
    exact_mod_cast h
  exact ⟨(primeProduct_dvd_site_iff hs.2.2).mp hbdiv,
    (primeProduct_dvd_site_iff hs.2.1).mp hadiv⟩

theorem graph_regular_endpoint_count {B L T M N u : ℕ} {τ C : ℝ}
    (hcount : ∀ S R : Finset ℕ, RegularPrimeSet B L τ C S → RegularPrimeSet B L τ C R →
      2^(S ∪ R).card ≤ B)
    {i k : Fin M} (hik : i < k) {g : GraphCoefficientTriple}
    (hg : g ∈ arithmeticGraphTriples B T)
    (hlag : graphTripleLag g = ((k.val-i.val : ℕ) : ℤ))
    (hn : u+(i.val+1) ∈ graphTripleEdges N g)
    (hw : graphTripleWeight B L τ C T g (u+(i.val+1)) ≠ 0) :
    2^(coefficientPrimeSet B (u+(i.val+1))).card ≤ B ∧
      2^(coefficientPrimeSet B (u+(k.val+1))).card ≤ B := by
  have hs := graphTriple_subsets hg
  have hr := graphTripleWeight_nonzero_regular hg hw
  have hbdiv : (∏ p ∈ g.2.2, p) ∣ u+(i.val+1) := (mem_filter.mp hn).2.1
  have hshift : (((u+(i.val+1) : ℕ) : ℤ)+graphTripleLag g).toNat = u+(k.val+1) := by
    rw [hlag,Int.ofNat_sub hik.le]
    omega
  have hsub := graph_endpoint_prime_subsets hik hg hlag hn
  have hadiv := (primeProduct_dvd_site_iff hs.2.1).mpr hsub.2
  have hlo := hcount g.2.2 _ hr.2.2.1 hr.2.2.2.1
  have hhi := hcount g.2.1 _ hr.2.1 hr.2.2.2.2
  rw [coefficientPrimeSet_union_quotient hs.2.2 hbdiv] at hlo
  rw [hshift,coefficientPrimeSet_union_quotient hs.2.1 hadiv] at hhi
  exact ⟨hlo,hhi⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticGraphCandidateCount.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def activeGraphTriples (B L T N : ℕ) (τ C : ℝ) (j : ℤ) (n : ℕ) :
    Finset GraphCoefficientTriple :=
  (arithmeticGraphTriples B T).filter (fun g => graphTripleLag g = j ∧
    n ∈ graphTripleEdges N g ∧ graphTripleWeight B L τ C T g n ≠ 0)

theorem rawArithmeticGraphKernel_active (B L T N : ℕ) (τ C : ℝ) (j : ℤ) (n : ℕ) :
    rawArithmeticGraphKernel B L τ C T N j n/(B : ℝ) =
      ∑ g ∈ activeGraphTriples B L T N τ C j n, graphTripleWeight B L τ C T g n/(B : ℝ) := by
  unfold rawArithmeticGraphKernel activeGraphTriples
  rw [sum_div,sum_filter]
  apply sum_congr rfl
  intro g _
  by_cases hc : graphTripleLag g = j ∧ n ∈ graphTripleEdges N g
  · by_cases hw : graphTripleWeight B L τ C T g n = 0
    · simp [hc,hw]
    · simp [hc.1,hc.2,hw]
  · have hn : ¬ (graphTripleLag g = j ∧ n ∈ graphTripleEdges N g ∧
        graphTripleWeight B L τ C T g n ≠ 0) := fun h => hc ⟨h.1,h.2.1⟩
    simp [hc,hn]

theorem activeGraphTriples_card {B L T M N u : ℕ} {τ C : ℝ}
    (hB : 0 < B) (hT : 0 < T)
    (hcount : ∀ S R : Finset ℕ, RegularPrimeSet B L τ C S → RegularPrimeSet B L τ C R →
      2^(S ∪ R).card ≤ B)
    {i k : Fin M} (hik : i < k) :
    (activeGraphTriples B L T N τ C ((k.val-i.val : ℕ) : ℤ) (u+(i.val+1))).card ≤ B^2 := by
  let G := activeGraphTriples B L T N τ C ((k.val-i.val : ℕ) : ℤ) (u+(i.val+1))
  have hg (g : GraphCoefficientTriple) (h : g ∈ G) :
      g ∈ arithmeticGraphTriples B T ∧ graphTripleLag g = ((k.val-i.val : ℕ) : ℤ) ∧
      u+(i.val+1) ∈ graphTripleEdges N g ∧ graphTripleWeight B L τ C T g (u+(i.val+1)) ≠ 0 :=
    mem_filter.mp h
  change G.card ≤ B^2
  by_cases hne : G.Nonempty
  · obtain ⟨g0,hg0⟩ := hne
    obtain ⟨h0,hj0,hn0,hw0⟩ := hg g0 hg0
    have hcounts := graph_regular_endpoint_count hcount hik h0 hj0 hn0 hw0
    let S := (coefficientPrimeSet B (u+(i.val+1))).powerset ×ˢ
      (coefficientPrimeSet B (u+(k.val+1))).powerset
    have hmap : ∀ g ∈ G, (g.2.2,g.2.1) ∈ S := by
      intro g h
      obtain ⟨hgg,hj,hn,_⟩ := hg g h
      have hs := graph_endpoint_prime_subsets hik hgg hj hn
      exact mem_product.mpr ⟨mem_powerset.mpr hs.1,mem_powerset.mpr hs.2⟩
    have hinj : (G : Set GraphCoefficientTriple).InjOn (fun g => (g.2.2,g.2.1)) := by
      intro g h g' h' heq
      obtain ⟨hgg,hj,_,hw⟩ := hg g h
      obtain ⟨hgg',hj',_,hw'⟩ := hg g' h'
      have hr := graphBlockCandidate_roundtrip hik (graphTripleWeight_nonzero_supported hB hT τ C hgg hj hw)
      have hr' := graphBlockCandidate_roundtrip hik (graphTripleWeight_nonzero_supported hB hT τ C hgg' hj' hw')
      have he : graphBlockCandidate i k g = graphBlockCandidate i k g' := Prod.ext rfl heq
      exact hr.symm.trans ((congrArg (candidateGraphTriple B) he).trans hr')
    calc
      G.card ≤ S.card := card_le_card_of_injOn _ hmap hinj
      _ = 2^(coefficientPrimeSet B (u+(i.val+1))).card *
          2^(coefficientPrimeSet B (u+(k.val+1))).card := by simp [S]
      _ ≤ B*B := Nat.mul_le_mul hcounts.1 hcounts.2
      _ = B^2 := by ring
  · simp only [not_nonempty_iff_eq_empty.mp hne,card_empty]
    exact Nat.zero_le _

theorem rawArithmeticGraphKernel_forward_cap {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T M N u : ℕ), 0 < T →
      ∀ (i k : Fin M), i < k →
      rawArithmeticGraphKernel B L τ C T N ((k.val-i.val : ℕ) : ℤ) (u+(i.val+1))/(B : ℝ) ≤
        (B : ℝ)^2 := by
  filter_upwards [regular_endpoint_subset_count hL hτ hτsmall,
    graphTripleWeight_le_one hL hτ hτsmall,eventually_gt_atTop 0] with B hcount hweight hB
  intro C T M N u hT i k hik
  rw [rawArithmeticGraphKernel_active]
  calc
    _ ≤ ∑ _g ∈ activeGraphTriples B L T N τ C ((k.val-i.val : ℕ) : ℤ) (u+(i.val+1)), (1 : ℝ) :=
      sum_le_sum (fun g _ => hweight C T _ g)
    _ = ((activeGraphTriples B L T N τ C ((k.val-i.val : ℕ) : ℤ) (u+(i.val+1))).card : ℝ) := by simp
    _ ≤ (B : ℝ)^2 := by exact_mod_cast activeGraphTriples_card hB hT (hcount C) hik

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticGraphSymmetry.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem graphTripleSwap_condition {B T N n n' : ℕ} {j : ℤ} {g : GraphCoefficientTriple}
    (hg : g ∈ arithmeticGraphTriples B T) (he : (n : ℤ)+j = n') :
    (graphTripleLag (graphTripleSwap g) = -j ∧ n' ∈ graphTripleEdges N (graphTripleSwap g)) ↔
      (graphTripleLag g = j ∧ n ∈ graphTripleEdges N g) := by
  rw [graphTripleSwap_lag hg,neg_inj]
  constructor
  · rintro ⟨hlag,hn⟩
    have hs := (graphTripleSwap_edge (graphTripleSwap_mem hg) hn).1
    have hback : ((n' : ℤ)+graphTripleLag (graphTripleSwap g)).toNat = n := by
      rw [graphTripleSwap_lag hg,hlag]
      omega
    rw [hback,graphTripleSwap_involutive g] at hs
    exact ⟨hlag,hs⟩
  · rintro ⟨hlag,hn⟩
    have hs := (graphTripleSwap_edge hg hn).1
    have hforward : ((n : ℤ)+graphTripleLag g).toNat = n' := by rw [hlag,he,Int.toNat_natCast]
    rw [hforward] at hs
    exact ⟨hlag,hs⟩

theorem rawArithmeticGraphKernel_reverse {B L T N n n' : ℕ} {τ C : ℝ} {j : ℤ}
    (he : (n : ℤ)+j = n') :
    rawArithmeticGraphKernel B L τ C T N (-j) n' =
      rawArithmeticGraphKernel B L τ C T N j n := by
  unfold rawArithmeticGraphKernel
  symm
  apply sum_bij (fun g _ => graphTripleSwap g)
  · intro g hg
    exact graphTripleSwap_mem hg
  · intro g _ g' _ heq
    exact graphTripleSwap_involutive.injective heq
  · intro g hg
    exact ⟨graphTripleSwap g,graphTripleSwap_mem hg,graphTripleSwap_involutive g⟩
  · intro g hg
    have hc := graphTripleSwap_condition (N := N) hg he
    by_cases hh : graphTripleLag g = j ∧ n ∈ graphTripleEdges N g
    · have hs := hc.mpr hh
      rw [ite_eq_left hh,ite_eq_left hs]
      have hw := graphTripleSwap_weight (L := L) (τ := τ) (C := C) hg hh.2
      have hn : ((n : ℤ)+graphTripleLag g).toNat = n' := by rw [hh.1,he,Int.toNat_natCast]
      rw [hn] at hw
      exact hw.symm
    · rw [ite_eq_right hh,ite_eq_right (fun h => hh (hc.mp h))]

theorem rawArithmeticGraphKernel_block_reverse {B L T M N u : ℕ} {τ C : ℝ}
    (i k : Fin M) :
    rawArithmeticGraphKernel B L τ C T N ((i.val : ℤ)-k.val) (u+(k.val+1)) =
      rawArithmeticGraphKernel B L τ C T N ((k.val : ℤ)-i.val) (u+(i.val+1)) := by
  have he : ((u+(i.val+1) : ℕ) : ℤ)+((k.val : ℤ)-i.val) = (u+(k.val+1) : ℕ) := by
    push_cast
    ring
  simpa only [neg_sub] using rawArithmeticGraphKernel_reverse (B := B) (L := L)
    (T := T) (N := N) (τ := τ) (C := C) he

end JointDickman

end OAI

end
