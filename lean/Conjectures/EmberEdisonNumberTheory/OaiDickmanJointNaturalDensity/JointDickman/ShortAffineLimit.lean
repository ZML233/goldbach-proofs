import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LagParameterVariation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinMarginalMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateExpectedDegree
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeZetaPoleLog
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceTail

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/MaskedCoefficientErrors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs Classical

theorem maskedPrimeHit_probability {M p : ℕ} [Fact p.Prime]
    (I : Finset (BlockCandidateIndex M)) (H : (univ : Finset (Fin M)).powerset)
    (hp : M < p) (hhalf : 2*M ≤ p) {e : BlockCandidateIndex M} (he : e ∈ I) :
    finiteProbability (totalUniformConditionalMass (blockPrimeHit M p) H)
      (fun r => e ∈ (maskedCandidatePrimeHit I p H r).val) ≤ 2/(p : ℝ) := by
  rw [← finitePushMass_probability _ (maskedCandidatePrimeHit I p H)
    (fun R : I.powerset => e ∈ R.val)]
  have hm : finitePushMass (totalUniformConditionalMass (blockPrimeHit M p) H)
      (maskedCandidatePrimeHit I p H) =
      (fun R => if H = emptyBlockPrimeHit M then outsideCandidatePrimeMass I p R
        else (if R.val = ∅ then 1 else 0)) := by
    funext R
    exact maskedCandidatePrimeHit_push I hp H R
  rw [hm]
  by_cases hH : H = emptyBlockPrimeHit M
  · simp only [hH,ite_true]
    have hh := restrictedRootMass_hit_le I (candidateModRoot p)
      (univ \ univ.image (blockSiteRoot M p)) he
    have hc : (univ \ univ.image (blockSiteRoot M p)).card = p-M := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,blockForbidden_card hp]
    rw [hc] at hh
    exact hh.trans (unoccupied_reciprocal_estimates p M hp hhalf).1
  · simp only [hH,ite_false,finiteProbability]
    have hz : (∑ R : I.powerset, if e ∈ R.val then (if R.val = ∅ then (1 : ℝ) else 0) else 0) = 0 := by
      apply sum_eq_zero
      intro R _
      by_cases hr : R.val = ∅ <;> simp [hr]
    rw [hz]
    positivity

noncomputable def conditionalResidueMass {B M : ℕ}
    [∀ p : auxiliaryPrimes B, NeZero p.val] (H : BlockPrimePatterns B M)
    (r : ∀ p : auxiliaryPrimes B, ZMod p.val) : ℝ :=
  finiteProductMass (fun p : auxiliaryPrimes B => totalUniformConditionalMass (blockPrimeHit M p.val) (H p)) r

noncomputable def maskedCoefficientTest {B M : ℕ} (I : Finset (BlockCandidateIndex M))
    (H : BlockPrimePatterns B M) (e : BlockCandidateIndex M) (p : ℕ)
    (r : ∀ p : auxiliaryPrimes B, ZMod p.val) : Prop :=
  if hp : p ∈ auxiliaryPrimes B then
    e ∈ (@maskedCandidatePrimeHit M I p ⟨auxiliaryPrimes_prime B p hp⟩ (H ⟨p,hp⟩) (r ⟨p,hp⟩)).val
  else False

theorem masked_coefficient_single_bound {B M p : ℕ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (I : Finset (BlockCandidateIndex M)) (H : BlockPrimePatterns B M)
    {e : BlockCandidateIndex M} (he : e ∈ I) (hp : p ∈ auxiliaryPrimes B)
    (hsize : M < p) (hhalf : 2*M ≤ p) :
    finiteProbability (conditionalResidueMass H) (maskedCoefficientTest I H e p) ≤ 2/(p : ℝ) := by
  let q : auxiliaryPrimes B := ⟨p,hp⟩
  let : Fact p.Prime := ⟨auxiliaryPrimes_prime B p hp⟩
  let a := fun q : auxiliaryPrimes B => totalUniformConditionalMass (blockPrimeHit M q.val) (H q)
  let f := fun r : ZMod p => if e ∈ (maskedCandidatePrimeHit I p (H q) r).val then (1 : ℝ) else 0
  have ha : ∀ q : auxiliaryPrimes B, ∑ r, a q r = 1 := fun q => totalUniformConditionalMass_sum _ _
  have hb : finiteExpectation (a q) f ≤ 2/(p : ℝ) := by
    have h := maskedPrimeHit_probability I (H q) hsize hhalf he
    rw [finiteProbability_eq_indicator_mean] at h
    convert h using 1
    apply congrArg (finiteExpectation (a q))
    funext r
    by_cases hr : e ∈ (maskedCandidatePrimeHit I p (H q) r).val <;> simp [f,hr]
  have hc := (finiteProduct_expectation_coordinate a ha q f).trans_le hb
  rw [finiteProbability_eq_indicator_mean]
  convert hc using 1
  apply congrArg (finiteExpectation (conditionalResidueMass H))
  funext r
  have ht : maskedCoefficientTest I H e p r ↔
      e ∈ (maskedCandidatePrimeHit I p (H q) (r q)).val := by
    simp [maskedCoefficientTest,hp,q]
  by_cases hr : e ∈ (maskedCandidatePrimeHit I p (H q) (r q)).val <;> simp [f,ht,hr]

def MaskedCoefficientEvent {B M : ℕ} (I : Finset (BlockCandidateIndex M))
    (H : BlockPrimePatterns B M) (r : ∀ p : auxiliaryPrimes B, ZMod p.val) : Prop :=
  ∃ e ∈ I, ∃ p ∈ candidateCoefficientPrimes B e, maskedCoefficientTest I H e p r

theorem masked_coefficient_event_bound {B L T H M : ℕ} {τ C : ℝ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B) (I : Finset (BlockCandidateIndex M))
    (he : ∀ e ∈ I, BlockCandidateAdmissible B L T H τ C e)
    (hsize : ∀ p ∈ auxiliaryPrimes B, M < p) (hhalf : ∀ p ∈ auxiliaryPrimes B, 2*M ≤ p)
    (S : BlockPrimePatterns B M) :
    finiteProbability (conditionalResidueMass S) (MaskedCoefficientEvent I S) ≤
      24*(I.card : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
  have hw : ∀ r, 0 ≤ conditionalResidueMass S r :=
    finiteProductMass_nonneg _ (fun _ => totalUniformConditionalMass_nonneg _ _)
  calc
    _ ≤ ∑ e ∈ I, finiteProbability (conditionalResidueMass S)
        (fun r => ∃ p ∈ candidateCoefficientPrimes B e, maskedCoefficientTest I S e p r) :=
      finiteProbability_exists_mem _ hw I _
    _ ≤ ∑ e ∈ I, ∑ p ∈ candidateCoefficientPrimes B e,
        finiteProbability (conditionalResidueMass S) (maskedCoefficientTest I S e p) :=
      sum_le_sum (fun e _ => finiteProbability_exists_mem _ hw _ _)
    _ ≤ ∑ e ∈ I, ∑ p ∈ candidateCoefficientPrimes B e, 2/(p : ℝ) := by
      apply sum_le_sum
      intro e hei
      apply sum_le_sum
      intro p hp
      have hpa := ((mem_candidateCoefficientPrimes e).mp hp).1
      exact masked_coefficient_single_bound I S hei hpa (hsize p hpa) (hhalf p hpa)
    _ = ∑ e ∈ I, 2*(∑ p ∈ candidateCoefficientPrimes B e, 1/(p : ℝ)) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ ∑ _e ∈ I, 2*(12*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)) :=
      sum_le_sum (fun e hei => mul_le_mul_of_nonneg_left
        (candidateCoefficientPrimes_mass hB hT hM hP (he e hei)) (by norm_num))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientErrorScale.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

noncomputable def coefficientRootError (B : ℕ) : ℝ :=
  72*(B : ℝ)^17/(auxiliaryCutoff B : ℝ)

theorem coefficient_error_polynomial {B N : ℕ} (hB : 2 ≤ B) (hN : N ≤ B^6)
    {a b : ℝ}
    (ha : a ≤ 12*(N : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B))
    (hb : b ≤ 24*(N : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)) :
    (B : ℝ)^10*(a+b) ≤ coefficientRootError B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hP : (0 : ℝ) < auxiliaryCutoff B := by
    exact_mod_cast (show 0 < auxiliaryCutoff B from pow_pos (by omega) 1000)
  have hNr : (N : ℝ) ≤ (B : ℝ)^6 := by exact_mod_cast hN
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by have h := Real.log_two_gt_d9; linarith
  have hr : 1/(Real.log 2*auxiliaryCutoff B) ≤ 2/(auxiliaryCutoff B : ℝ) := by
    have hm : (auxiliaryCutoff B : ℝ)/2 ≤ Real.log 2*auxiliaryCutoff B := by nlinarith
    exact (one_div_le_one_div_of_le (by positivity) hm).trans_eq (by ring)
  calc
    _ ≤ (B : ℝ)^10*(12*(N : ℝ)*B/(Real.log 2*auxiliaryCutoff B)+
        24*(N : ℝ)*B/(Real.log 2*auxiliaryCutoff B)) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
    _ = 36*(B : ℝ)^10*(N : ℝ)*B*(1/(Real.log 2*auxiliaryCutoff B)) := by ring
    _ ≤ 36*(B : ℝ)^10*((B : ℝ)^6)*B*(2/(auxiliaryCutoff B : ℝ)) := by gcongr
    _ = coefficientRootError B := by unfold coefficientRootError; ring

theorem coefficientRootError_tendsto :
    Tendsto coefficientRootError atTop (𝓝 0) := by
  have h := (polynomial_div_primeCutoff_tendsto_zero (k := 17) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun B : ℕ => (B : ℝ)^17/(auxiliaryCutoff B : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,auxiliaryCutoff,Nat.cast_pow] using h
  have ht := hh.const_mul 72
  simp only [mul_zero] at ht
  convert ht using 1
  funext B
  unfold coefficientRootError
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/TypicalShortEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory PublishedInputs

noncomputable def restrictArithmetic (S : ℕ → Prop) [DecidablePred S]
    (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if S n then f n else 0, by simp⟩

theorem restrictArithmetic_norm_le (S : ℕ → Prop) [DecidablePred S]
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖restrictArithmetic S f n‖ ≤ 1 := by
  change ‖if S n then f n else 0‖ ≤ 1
  split_ifs
  · exact hf n
  · norm_num

lemma complexShortAverage_sub (f g : ArithmeticFunction ℂ) (H x : ℝ) :
    complexShortAverage (f - g) H x = complexShortAverage f H x - complexShortAverage g H x := by
  change ((∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, (f n - g n)) / (H : ℂ)) = _
  rw [sum_sub_distrib, sub_div]
  rfl


theorem shortAverage_restrict_energy (S : ℕ → Prop) [DecidablePred S]
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {X H : ℝ} (hX : 0 < X) (hH : 1 ≤ H) (hHX : H ≤ X) :
    (1 / X) * (∫ x in X..2 * X, ‖complexShortAverage f H x‖ ^ 2) ≤
      2 * ((1 / X) * (∫ x in X..2 * X, ‖complexShortAverage (restrictArithmetic S f) H x‖ ^ 2)) +
        4 * (((range (⌊3 * X⌋₊ + 1)).filter fun n => ¬S n).card : ℝ) / X := by
  let g := restrictArithmetic S f
  let E : ℕ → ℝ := fun n => if S n then 0 else 1
  have hE (n : ℕ) : ‖(f - g) n‖ ^ 2 ≤ E n := by
    change ‖f n - (if S n then f n else 0)‖ ^ 2 ≤ (if S n then 0 else 1)
    by_cases hn : S n
    · simp [hn]
    · have hh := pow_le_pow_left₀ (norm_nonneg (f n)) (hf n) 2
      simpa [hn] using hh
  have hbad := complexShortAverage_energy_le_prefix (f - g) E hE hH hX hHX
  have hcount : (∑ n ∈ range (⌊3 * X⌋₊ + 1), E n) =
      (((range (⌊3 * X⌋₊ + 1)).filter fun n => ¬S n).card : ℝ) := by
    rw [← sum_boole (fun n => ¬S n)]
    apply sum_congr rfl
    intro n _
    by_cases hn : S n <;> simp [E, hn]
  rw [hcount] at hbad
  have hpoint (x : ℝ) : ‖complexShortAverage f H x‖ ^ 2 ≤
      2 * ‖complexShortAverage g H x‖ ^ 2 + 2 * ‖complexShortAverage (f - g) H x‖ ^ 2 := by
    have hh := norm_add_le (complexShortAverage g H x) (complexShortAverage (f - g) H x)
    rw [complexShortAverage_sub, add_sub_cancel] at hh
    rw [complexShortAverage_sub]
    have h1 := norm_nonneg (complexShortAverage g H x)
    have h2 := norm_nonneg (complexShortAverage f H x - complexShortAverage g H x)
    have h3 := norm_nonneg (complexShortAverage f H x)
    nlinarith [sq_nonneg (‖complexShortAverage g H x‖ - ‖complexShortAverage f H x - complexShortAverage g H x‖)]
  have hH0 : 0 < H := by linarith
  have hi := intervalIntegral.integral_mono (by linarith : X ≤ 2 * X)
    (complexShortAverage_sq_integrable_any f hH0 X (2 * X))
    (((complexShortAverage_sq_integrable_any g hH0 X (2 * X)).const_mul 2).add
      ((complexShortAverage_sq_integrable_any (f - g) hH0 X (2 * X)).const_mul 2)) hpoint
  rw [intervalIntegral.integral_add
    ((complexShortAverage_sq_integrable_any g hH0 X (2 * X)).const_mul 2)
    ((complexShortAverage_sq_integrable_any (f - g) hH0 X (2 * X)).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  have hs := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 / X by positivity)
  dsimp only [g] at hs hbad
  simp only [div_eq_mul_inv] at hs hbad ⊢
  nlinarith only [hs, hbad]


theorem shortAverage_typical_dyadic_energy (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2)
    (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℕ → Prop) [DecidablePred S]
      (f : ArithmeticFunction ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ X H : ℝ, 0 < X → 1 ≤ H → H ≤ X → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ T : ℝ, 1 ≤ T →
        (∫ t in -T..T, ‖mellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊)
          (restrictArithmetic S f) t‖ ^ 2) ≤ A + B * T) →
      (1 / X) * (∫ x in X..2 * X, ‖complexShortAverage f H x‖ ^ 2) ≤
        C * (A + B * X / H) +
          4 * (3 / (m : ℝ) + 11 / H + H / X + 1 / X + 16 * η) ^ 2 +
          4 * (((range (⌊3 * X⌋₊ + 1)).filter fun n => ¬S n).card : ℝ) / X := by
  obtain ⟨C, hC, hbound⟩ := shortAverage_dyadic_energy η hη hηhalf m hm
  refine ⟨2 * C, by positivity, ?_⟩
  intro S _ f hf X H hX hH hHX A B hA hB hspectral
  have hh := hbound (restrictArithmetic S f) (restrictArithmetic_norm_le S f hf)
    X H hX hH hHX A B hA hB hspectral
  have ht := shortAverage_restrict_energy S f hf hX hH hHX
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ShortAffineDyadic.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory PublishedInputs

lemma short_affine_budget {X H a b : ℝ} {N : ℕ}
    (hN : 1≤(N:ℝ)) (hXN : X≤2*N) (hH : 0<H) (_ha : 0≤a) (hb : 0≤b) :
    8*a+(8*b/(N:ℝ)+3/(N:ℝ)^2)*X/H ≤ 8*a+16*b/H+6/H := by
  have hn : (0:ℝ)<N := by linarith
  have h1 : X/(N:ℝ)≤2 := (div_le_iff₀ hn).mpr (by nlinarith only [hXN])
  have h2 : X/(N:ℝ)^2≤2 := (div_le_iff₀ (sq_pos_of_pos hn)).mpr (by
    nlinarith only [hXN,hN])
  have hb' := mul_le_mul_of_nonneg_left h1 (show 0≤8*b/H by positivity)
  have hc' := mul_le_mul_of_nonneg_left h2 (show 0≤3/H by positivity)
  linear_combination hb'+hc'

theorem shortAverage_of_dyadic_affine (η : ℝ) (hη : 0<η) (hηhalf : η<1/2)
    (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0<C ∧ ∀ f : ArithmeticFunction ℂ, (∀ n, ‖f n‖≤1) →
      ∀ X H a b : ℝ, 2≤X → 1≤H → H^2≤X → 0≤a → 0≤b →
      (∀ (N : ℕ), N=⌊X⌋₊ ∨ N=2*⌊X⌋₊ → ∀ T : ℝ, 1≤T →
        (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤ a+b*T/N) →
      (1/X)*(∫ x in X..2*X, ‖complexShortAverage f H x‖^2) ≤
        C*(8*a+16*b/H+6/H)+2*(3/(m:ℝ)+13/H+16*η)^2 := by
  obtain ⟨C,hC,hshort⟩ := shortAverage_dyadic_energy η hη hηhalf m hm
  refine ⟨C,hC,?_⟩
  intro f hf X H a b hX hH hHX ha hb hspec
  let N := ⌊X⌋₊
  have hXp : 0<X := by linarith
  have hHp : 0<H := by linarith
  have hNnat : 1≤N := (Nat.le_floor_iff hXp.le).mpr (by simp only [Nat.cast_one]; linarith)
  have hN : 1≤(N:ℝ) := by exact_mod_cast hNnat
  have hNp : (0:ℝ)<N := by linarith
  have hXN : X≤2*N := by
    have hh := Nat.lt_floor_add_one X
    change X<(N:ℝ)+1 at hh
    linarith
  have hNX : H≤X := by nlinarith only [hH,hHX]
  have htwo := mellinPolynomial_two_dyadic_energy f N ha (by positivity : 0≤b/(N:ℝ))
    (by intro T hT; convert hspec N (Or.inl rfl) T hT using 1; ring)
    (by
      intro T hT
      have hh := hspec (2*N) (Or.inr rfl) T hT
      rw [show 2*(2*N)=4*N by omega] at hh
      have hn2 : (N:ℝ)≤((2*N:ℕ):ℝ) := by push_cast; linarith
      have hbT : 0≤b*T := by positivity
      apply hh.trans
      have hd := div_le_div_of_nonneg_left hbT hNp hn2
      convert add_le_add_left hd a using 1 <;> ring)
  have hfull := mellinPolynomial_real_cutoff_energy f hf (by linarith : 1≤X) htwo
  have hi := hshort f hf X H hXp hH hNX
    (8*a) (8*b/(N:ℝ)+3/(N:ℝ)^2) (by positivity) (by positivity) (by
      intro T hT
      convert hfull T hT using 1; ring)
  have hbgt := short_affine_budget hN hXN hHp ha hb
  have hHratio : H/X≤1/H := by
    apply (div_le_div_iff₀ hXp hHp).mpr
    nlinarith only [hHX]
  have hXinv : 1/X≤1/H := one_div_le_one_div_of_le hHp hNX
  have hsmooth : 2*(3/(m:ℝ)+11/H+H/X+1/X+16*η)^2 ≤
      2*(3/(m:ℝ)+13/H+16*η)^2 := by
    have hsum : 3/(m:ℝ)+11/H+H/X+1/X+16*η ≤ 3/(m:ℝ)+13/H+16*η := by
      linear_combination hHratio+hXinv
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 2) (by norm_num)
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left hbgt hC.le) hsmooth)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ShortAffineLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Topology

theorem shortAverage_iterated_affine
    (f : ℕ → ℝ → ArithmeticFunction ℂ) (hf : ∀ B x n, ‖f B x n‖≤1)
    (A H a b : ℕ → ℝ) (hA : ∀ B, 0<A B) (hH : Tendsto H atTop atTop)
    (hpos : ∀ᶠ B in atTop, 0≤a B ∧ 0≤b B)
    (hbudget : Tendsto (fun B => a B+b B/H B) atTop (𝓝 0))
    (hspec : ∀ᶠ B in atTop, ∀ᶠ x : ℝ in atTop,
      ∀ N : ℕ, (A B/2)*x≤N → (N:ℝ)≤(2*A B)*x → ∀ T : ℝ, 1≤T →
        (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) (f B x) t‖^2) ≤
          a B+b B*T/N) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ B in atTop, ∀ᶠ x : ℝ in atTop,
      (1/(A B*x))*(∫ z in (A B*x)..2*(A B*x), ‖complexShortAverage (f B x) (H B) z‖^2)<ε := by
  intro ε hε
  obtain ⟨η,hη,hηhalf,m,hm,hsmall⟩ := exists_mellin_smoothing_parameters (half_pos hε)
  obtain ⟨C,hC,hshort⟩ := shortAverage_of_dyadic_affine η hη hηhalf m hm
  have hi := tendsto_inv_atTop_zero.comp hH
  have hcost : Tendsto (fun B => C*(16*(a B+b B/H B)+6/H B)+
      2*(3/(m:ℝ)+13/H B+16*η)^2) atTop
      (𝓝 (2*(3/(m:ℝ)+16*η)^2)) := by
    have hb := ((hbudget.const_mul 16).add (hi.const_mul 6)).const_mul C
    have he := ((((hi.const_mul 13).const_add (3/(m:ℝ))).add_const (16*η)).pow 2).const_mul 2
    convert hb.add he using 1 <;> simp [Function.comp_apply,div_eq_mul_inv]
  have hnum := hcost.eventually (gt_mem_nhds (hsmall.trans (half_lt_self hε)))
  filter_upwards [hspec,hpos,hnum,hH.eventually_ge_atTop 1] with B hspec hpos hnum hHB
  have hX : Tendsto (fun x : ℝ => A B*x) atTop atTop := tendsto_id.const_mul_atTop (hA B)
  filter_upwards [hspec,hX.eventually_ge_atTop 2,hX.eventually_ge_atTop ((H B)^2)]
    with x hspec hX2 hXH
  have hfl : A B*x/2 ≤ (⌊A B*x⌋₊:ℝ) := by
    have hh := Nat.lt_floor_add_one (A B*x)
    linarith
  have hfu : (⌊A B*x⌋₊:ℝ)≤A B*x := Nat.floor_le (by linarith)
  have hs := hshort (f B x) (hf B x) (A B*x) (H B) (a B) (b B)
    hX2 hHB hXH hpos.1 hpos.2 (by
      intro N hN T hT
      apply hspec N _ _ T hT
      · rcases hN with rfl | rfl <;> push_cast <;> nlinarith only [hfl]
      · rcases hN with rfl | rfl <;> push_cast <;> nlinarith only [hfu,hX2])
  apply hs.trans_lt
  apply lt_of_le_of_lt _ hnum
  have hb : 8*a B+16*b B/H B+6/H B≤16*(a B+b B/H B)+6/H B := by
    have ha := hpos.1
    linear_combination 8*ha
  exact add_le_add (mul_le_mul_of_nonneg_left hb hC.le) le_rfl

end JointDickman

end OAI

end
