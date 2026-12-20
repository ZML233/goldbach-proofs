import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidatePairSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeDivisorReciprocals
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRemainderError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/CandidateExceptionalPrimes.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def candidateRootNumerator {M : ℕ} (e : BlockCandidateIndex M) : ℤ :=
  (candidateLow e : ℤ)-(e.1.1.val+1)*candidateQuotient e

noncomputable def candidateSiteValue {M : ℕ} (e : BlockCandidateIndex M) (s : Fin M) : ℤ :=
  (candidateLow e : ℤ)+((s.val : ℤ)-e.1.1.val)*candidateQuotient e

noncomputable def candidateRootDifference {M : ℕ} (e f : BlockCandidateIndex M) : ℤ :=
  candidateRootNumerator e*candidateQuotient f-candidateRootNumerator f*candidateQuotient e

theorem candidate_quotient_exp_bounds {B L T H M : ℕ} {τ C : ℝ}
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e) :
    Real.exp (B : ℝ) ≤ candidateQuotient e ∧
      (candidateQuotient e : ℝ) ≤ Real.exp (2*B) := by
  have hc : (0 : ℝ) < candidateQuotient e := by exact_mod_cast he.2.2.2.1
  have hlo := he.2.2.2.2.2.2.2.2.2.2.1
  have hhi := he.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨(Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log hc),
    (Real.exp_log hc).symm.trans_le (Real.exp_le_exp.mpr hhi)⟩


theorem affine_candidate_size {B T M b c : ℕ} {t : ℤ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hc : (c : ℝ) ≤ Real.exp (2*B)) (hb : b ≤ 2*T*c) (ht : t.natAbs ≤ M) :
    (((b : ℤ)+t*c).natAbs : ℝ) ≤ Real.exp (5*B) := by
  have habs : ((b : ℤ)+t*c).natAbs ≤ b+t.natAbs*c := by
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_add_le (b : ℤ) (t*c)
  have ht' : (t.natAbs : ℝ) ≤ M := by exact_mod_cast ht
  have hb' : (b : ℝ) ≤ 2*T*c := by exact_mod_cast hb
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hbig : (3 : ℝ) ≤ Real.exp (2*B) := by
    have h := Real.add_one_le_exp (2*(B : ℝ))
    linarith
  calc
    (((b : ℤ)+t*c).natAbs : ℝ) ≤ (b : ℝ)+(t.natAbs : ℝ)*c := by exact_mod_cast habs
    _ ≤ (2*(T : ℝ)+M)*c := by nlinarith
    _ ≤ (3*Real.exp B)*Real.exp (2*B) :=
      mul_le_mul (by linarith) hc (Nat.cast_nonneg c) (by positivity)
    _ = 3*Real.exp (3*B) := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (2*B)*Real.exp (3*B) := mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem candidateRootNumerator_size {B L T H M : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e) :
    ((candidateRootNumerator e).natAbs : ℝ) ≤ Real.exp (5*B) := by
  have hi : e.1.1.val+1 ≤ M := by have h := e.1.1.isLt; omega
  have ht : (-(e.1.1.val+1 : ℤ)).natAbs ≤ M := by
    have hn : ((e.1.1.val : ℤ)+1) = ((e.1.1.val+1 : ℕ) : ℤ) := by push_cast; rfl
    rw [Int.natAbs_neg,hn,Int.natAbs_natCast]
    exact hi
  have hh := affine_candidate_size hB hT hM (candidate_quotient_exp_bounds he).2
    he.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ht
  simpa only [candidateRootNumerator,sub_eq_add_neg,neg_mul] using hh

theorem candidateSiteValue_size {B L T H M : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e) (s : Fin M) :
    ((candidateSiteValue e s).natAbs : ℝ) ≤ Real.exp (5*B) := by
  have ht : ((s.val : ℤ)-e.1.1.val).natAbs ≤ M := by
    have hh : |(s.val : ℤ)-e.1.1.val| ≤ (M : ℤ) := by
      apply abs_le.mpr
      have hs := s.isLt
      have hi := e.1.1.isLt
      constructor <;> omega
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  exact affine_candidate_size hB hT hM (candidate_quotient_exp_bounds he).2
    he.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ht

theorem candidateSiteValue_ne_zero {B L T H M : ℕ} {τ C : ℝ} (hB : 2 ≤ B)
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e) (s : Fin M) :
    candidateSiteValue e s ≠ 0 := by
  have hc : 1 < candidateQuotient e := by
    have h := (candidate_quotient_exp_bounds he).1
    have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
    have hx := Real.add_one_le_exp (B : ℝ)
    have : (1 : ℝ) < candidateQuotient e := by linarith
    exact_mod_cast this
  exact translated_candidate_coefficient_ne_zero he.2.2.2.2.2.2.1 hc _


theorem candidateSiteValue_prime_mass {B L T H M : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e) (s : Fin M)
    (P : ℝ) (hP : 0 < P) (Q : Finset ℕ)
    (hQ : Q ⊆ (candidateSiteValue e s).natAbs.primeFactors)
    (hcut : ∀ p ∈ Q, P ≤ (p : ℝ)) :
    (∑ p ∈ Q, 1/(p : ℝ)) ≤ (5*(B : ℝ))/(Real.log 2*P) :=
  large_prime_divisor_reciprocals (candidateSiteValue_ne_zero hB he s) Q hQ hP hcut
    (candidateSiteValue_size hB hT hM he s)

theorem candidateRoot_fraction {B L T H M : ℕ} {τ C : ℝ}
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e) :
    blockCandidateRoot e = (candidateRootNumerator e : ℚ)/(candidateQuotient e : ℚ) := by
  exact shiftedCandidateRoot_fraction _ _ _ he.2.2.2.1.ne'

theorem candidateRootDifference_ne_zero {B L T H M : ℕ} {τ C : ℝ}
    {e f : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e)
    (hf : BlockCandidateAdmissible B L T H τ C f)
    (hroots : blockCandidateRoot e ≠ blockCandidateRoot f) :
    candidateRootDifference e f ≠ 0 := by
  intro hzero
  apply hroots
  rw [candidateRoot_fraction he,candidateRoot_fraction hf]
  have he0 : (candidateQuotient e : ℚ) ≠ 0 := by exact_mod_cast he.2.2.2.1.ne'
  have hf0 : (candidateQuotient f : ℚ) ≠ 0 := by exact_mod_cast hf.2.2.2.1.ne'
  apply (div_eq_div_iff he0 hf0).mpr
  unfold candidateRootDifference at hzero
  have hz := sub_eq_zero.mp hzero
  exact_mod_cast hz

theorem candidateRootDifference_size {B L T H M : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    {e f : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e)
    (hf : BlockCandidateAdmissible B L T H τ C f) :
    ((candidateRootDifference e f).natAbs : ℝ) ≤ Real.exp (8*B) := by
  have hne := candidateRootNumerator_size hB hT hM he
  have hnf := candidateRootNumerator_size hB hT hM hf
  have hce := (candidate_quotient_exp_bounds he).2
  have hcf := (candidate_quotient_exp_bounds hf).2
  have hn : (candidateRootDifference e f).natAbs ≤
      (candidateRootNumerator e).natAbs*candidateQuotient f+
        (candidateRootNumerator f).natAbs*candidateQuotient e := by
    simpa only [candidateRootDifference,sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,
      Int.natAbs_natCast] using Int.natAbs_add_le
      (candidateRootNumerator e*candidateQuotient f)
      (-(candidateRootNumerator f*candidateQuotient e))
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hexp2 : (2 : ℝ) ≤ Real.exp B := by
    have h := Real.add_one_le_exp (B : ℝ)
    linarith
  calc
    ((candidateRootDifference e f).natAbs : ℝ) ≤
        ((candidateRootNumerator e).natAbs : ℝ)*candidateQuotient f+
        ((candidateRootNumerator f).natAbs : ℝ)*candidateQuotient e := by exact_mod_cast hn
    _ ≤ Real.exp (5*B)*Real.exp (2*B)+Real.exp (5*B)*Real.exp (2*B) :=
      (add_le_add) (mul_le_mul hne hcf (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul hnf hce (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ = 2*Real.exp (7*B) := by
      have hh : (5 : ℝ)*B+2*B = 7*B := by ring
      rw [← Real.exp_add,hh]
      ring
    _ ≤ Real.exp B*Real.exp (7*B) := mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


theorem candidateRootDifference_prime_mass {B L T H M : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    {e f : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e)
    (hf : BlockCandidateAdmissible B L T H τ C f)
    (hroots : blockCandidateRoot e ≠ blockCandidateRoot f)
    (P : ℝ) (hP : 0 < P) (Q : Finset ℕ)
    (hQ : Q ⊆ (candidateRootDifference e f).natAbs.primeFactors)
    (hcut : ∀ p ∈ Q, P ≤ (p : ℝ)) :
    (∑ p ∈ Q, 1/(p : ℝ)) ≤ (8*(B : ℝ))/(Real.log 2*P) :=
  large_prime_divisor_reciprocals (candidateRootDifference_ne_zero he hf hroots)
    Q hQ hP hcut (candidateRootDifference_size hB hT hM he hf)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeNearbySum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem squarefree_near_rational_sum_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℝ), f.IsMultiplicative → (∀ n, |f n| ≤ 1) →
    (∀ n, ¬Squarefree n → f n=0) → ∀ (N B q : ℕ) (u : ℤ) (θ V : ℝ),
    0 < N → 2 ≤ B → (80:ℝ)*Real.log B ≤ B →
    (B:ℝ)/2 ≤ Real.log N → Real.log N ≤ 3*(B:ℝ) →
    0 < q → u.natAbs.Coprime q → (B:ℝ)^12 ≤ q → (q:ℝ) ≤ N/(B:ℝ)^10 →
    (N:ℝ)*|θ-(u:ℝ)/q| ≤ V →
    ‖∑ n ∈ Ioc 0 N, (f n:ℂ)*additivePhase ((n:ℝ)*θ)‖ ≤
      C*(1+2*Real.pi*V)*N*(1+Real.log B)/(B:ℝ) := by
  obtain ⟨C,hC,hpartial⟩ := squarefree_rational_uniform_partial_sums
  refine ⟨C,hC,?_⟩
  intro f hf hb hs N B q u θ V hN hB hlogB hloglo hloghi hq hu hqlo hqhi hV
  let T := C*N*(1+Real.log B)/(B:ℝ)
  have hT : 0 ≤ T := by
    dsimp [T]
    have hlog : 0 ≤ Real.log B := Real.log_natCast_nonneg B
    positivity
  have h := nearby_additive_sum_bound (fun n => (f n:ℂ)) N θ ((u:ℝ)/q) T hT
    (hpartial f hf hb hs N B q u hN hB hlogB hloglo hloghi hq hu hqlo hqhi)
  apply h.trans
  calc
    _ ≤ T*(1+2*Real.pi*V) := by
      apply mul_le_mul_of_nonneg_left _ hT
      nlinarith [Real.pi_pos]
    _ = _ := by dsimp [T]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeMinorArc.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem squarefree_minor_arc_sum_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℝ), f.IsMultiplicative → (∀ n, |f n| ≤ 1) →
    (∀ n, ¬Squarefree n → f n=0) → ∀ (N B : ℕ) (X θ V : ℝ),
    0 < N → 2 ≤ B → (80:ℝ)*Real.log B ≤ B →
    (B:ℝ)/2 ≤ Real.log N → Real.log N ≤ 3*(B:ℝ) →
    (B:ℝ)^12 ≤ X → X ≤ (N:ℝ)*(B:ℝ)^2 → (N:ℝ) ≤ V*X →
    ¬ InRationalArc θ ((B:ℝ)^12) ((B:ℝ)^13/X) →
    ‖∑ n ∈ Ioc 0 N, (f n:ℂ)*additivePhase ((n:ℝ)*θ)‖ ≤
      C*(1+2*Real.pi*V)*N*(1+Real.log B)/(B:ℝ) := by
  obtain ⟨C,hC,hnear⟩ := squarefree_near_rational_sum_bound
  refine ⟨C,hC,?_⟩
  intro f hf hb hs N B X θ V hN hB hlogB hloglo hloghi hX hXN hNV hminor
  have hB0 : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hX0 : 0 < X := (pow_pos hB0 12).trans_le hX
  have hm : ¬ InRationalArc θ ((B:ℝ)^12) ((B:ℝ)^12/X) := by
    rintro ⟨r,hr,he⟩
    apply hminor
    refine ⟨r,hr,he.trans ?_⟩
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hB1 (by norm_num : 12 ≤ 13)) hX0.le
  obtain ⟨r,hrlo,hrhi,herr⟩ := minorArc_strong_rational_approximation (pow_pos hB0 12) hX hm
  have hqN : (r.den:ℝ) ≤ (N:ℝ)/(B:ℝ)^10 := by
    apply hrhi.trans
    calc
      _ ≤ ((N:ℝ)*(B:ℝ)^2)/(B:ℝ)^12 := div_le_div_of_nonneg_right hXN (pow_nonneg hB0.le 12)
      _ = _ := by field_simp
  apply hnear f hf hb hs N B r.den r.num θ V hN hB hlogB hloglo hloghi
    r.pos r.reduced hrlo.le hqN
  have hh := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg N)
  have hv : (N:ℝ)/X ≤ V := (div_le_iff₀ hX0).mpr hNV
  have hh' : (N:ℝ)*|θ-(r:ℝ)| ≤ (N:ℝ)/X := by
    simpa only [mul_one_div] using hh
  simpa only [Rat.cast_def] using hh'.trans hv

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeCoarseFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def primeGroupedTransition (m B : ℕ) (x : auxiliaryPrimes B → Bool)
    (a : Fin m × Fin (channelBlockCount m B)) : ℝ :=
  partialFairPrimeTransition (auxiliaryPrimes B)
    (logarithmicCell B (groupedLower m (channelBlockCount m B))
      (groupedUpper m (channelBlockCount m B))) x a

noncomputable def primeCoarseFeature (m B : ℕ) (d : Fin m)
    (x : auxiliaryPrimes B → Bool) : ℝ :=
  (∑ r : Fin (channelBlockCount m B), primeGroupedTransition m B x (d,r))/channelMesh m

theorem channelBlockCount_pos {m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    0 < channelBlockCount m B := by
  have h := channelFineCount_pos hm hB
  rw [channelFineCount_eq] at h
  exact Nat.pos_of_ne_zero (by intro he; simp [he] at h)

theorem channelMesh_block_normalization {m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    channelMesh (channelFineCount m B)*(channelBlockCount m B : ℝ) = channelMesh m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk0 : (channelBlockCount m B : ℝ) ≠ 0 := by
    exact_mod_cast (channelBlockCount_pos hm hB).ne'
  unfold channelMesh
  rw [channelFineCount_eq,Nat.cast_mul]
  field_simp

theorem primeCoarseFeature_bounds {m B : ℕ} (hm : 0 < m)
    (d : Fin m) (x : auxiliaryPrimes B → Bool) :
    0 ≤ primeCoarseFeature m B d x ∧ primeCoarseFeature m B d x ≤ 1/channelMesh m := by
  have hp (a : Fin m × Fin (channelBlockCount m B)) :
      0 ≤ primeGroupedTransition m B x a := partialFairPrimeTransition_nonneg _ _ _ _
  have hsum : (∑ r, primeGroupedTransition m B x (d,r)) ≤ 1 := by
    have hh := single_le_sum (s := univ) (f := fun e : Fin m =>
      ∑ r, primeGroupedTransition m B x (e,r))
      (fun e _ => sum_nonneg (fun r _ => hp (e,r))) (mem_univ d)
    have htotal : (∑ e : Fin m, ∑ r, primeGroupedTransition m B x (e,r)) ≤ 1 := by
      rw [← Fintype.sum_prod_type]
      exact partialFairPrimeTransition_sum_le _ _ _
    exact hh.trans htotal
  unfold primeCoarseFeature
  exact ⟨div_nonneg (sum_nonneg (fun r _ => hp (d,r))) (channelMesh_pos hm).le,
    div_le_div_of_nonneg_right hsum (channelMesh_pos hm).le⟩

theorem groupedManuscriptChannel_coarse_feature {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (g : (auxiliaryPrimes B → Bool) → ℝ)
    (a : Fin m × Fin (channelBlockCount m B)) :
    coarseGroupAverage (groupedManuscriptChannel m B g) a =
      ∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x*primeCoarseFeature m B a.1 x := by
  have hm0 := (channelMesh_pos hm).ne'
  have hδ0 := (channelMesh_pos (channelFineCount_pos hm hB)).ne'
  have hk0 : (channelBlockCount m B : ℝ) ≠ 0 := by
    exact_mod_cast (channelBlockCount_pos hm hB).ne'
  have he := channelMesh_block_normalization hm hB
  unfold coarseGroupAverage finiteResidueAverage groupedManuscriptChannel finiteChannel primeCoarseFeature
  simp only [Fintype.card_fin]
  change ((∑ r : Fin (channelBlockCount m B),
      (∑ x, fullPrimeMass (auxiliaryPrimes B) x*primeGroupedTransition m B x (a.1,r)*g x)/
        channelMesh (channelFineCount m B))/(channelBlockCount m B : ℝ)) = _
  simp only [sum_div,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro r _
  rw [← he]
  field_simp

theorem coarseLogMass_feature {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (i : Fin (channelFineCount m B)) :
    coarseLogMass m B g i = channelMesh (channelFineCount m B)*
      ∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x*
        primeCoarseFeature m B ((channelIndexEquiv m B).symm i).1 x := by
  unfold coarseLogMass
  rw [groupedManuscriptChannel_coarse_feature hm hB]

end JointDickman

end OAI

end
