import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Collision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialTailEndpoint
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailBroadPriorBalance

/- Shifted versions of Sections 2 and 5 of The additive indecomposability of the primes,
   using the public Ostmann tail and logarithmic imbalance estimates. -/

namespace E432
open Filter OAI.Ostmann

theorem collision_tails {A B : Set ℕ} (h : Candidate A B) {a C : ℝ}
    (ha : 0 < a) (ht : Tails A B a) (hM : MertensLowerBound C) :
    ∀ᶠ L : ℝ in atTop, ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      ∀ P : Finset ℕ, P ⊆ Nat.primesLE (tailCollisionCutoff L) →
      (∑ p ∈ P, Real.log (p : ℝ) * tailCollisionDefect A 0 p
        (summandTail A (summandTailCutoff L) hi) (summandTail B (summandTailCutoff L) hi)
        (fun _ => 1 / ((summandTail A (summandTailCutoff L) hi).card : ℝ))
        (fun _ => 1 / ((summandTail B (summandTailCutoff L) hi).card : ℝ))) ≤
      tailDefectBudget a C L := by
  unfold Tails at ht
  filter_upwards [ht, collision_tail_budget ha hM] with L hsize hbud
  intro hi hhi P hP
  obtain ⟨h₁, h₂⟩ := hsize hi hhi
  unfold positiveSummandTail at h₁
  unfold negativeSummandTail at h₂
  rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ))] at h₁
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun n : ℕ => -(n : ℤ)) by
    intro a b hab
    exact Nat.cast_injective (R := ℤ) (neg_injective hab))] at h₂
  exact hbud A B h.left h.right h.cop hi hhi h₁ h₂ P hP

theorem collision_log_square {A B : Set ℕ} (h : Candidate A B) {a C : ℝ}
    (ha : 0 < a) (ht : Tails A B a) (hM : MertensEstimate C) :
    ∀ᶠ L : ℝ in atTop, ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      ∀ P : Finset ℕ, P ⊆ Nat.primesLE (tailCollisionCutoff L) →
      (∑ q ∈ P, |Real.log (((Finset.range q \ tailSupport A 0 q).card : ℝ) /
          (tailSupport A 0 q).card)| / q) ^ 2 ≤
        4 * tailDefectBudget a C L * primeReciprocalLogConstant C := by
  filter_upwards [collision_tails h ha ht hM.lower] with L hbud
  intro hi hhi P hP
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ hq => (Nat.mem_primesLE.mp (hP hq)).2
  let E := summandTail A (summandTailCutoff L) hi
  let D := summandTail B (summandTailCutoff L) hi
  exact collision_logarithmic_imbalance hM _ P hP (tailSupport A 0)
    (fun p => Finset.range p \ tailSupport A 0 p)
    (residueMass E (fun _ => 1 / (E.card : ℝ)))
    (fun p => fiberMass D (fun _ => 1 / (D.card : ℝ)) (negativeResidue p))
    (fun p hm => tailSupport_nonempty h.left 0 p (hp p hm).pos)
    (fun p hm => collision_complement h.cop h.right (hp p hm))
    (fun p _ => tailSupport_card_add_complement A 0 p) _ (hbud hi hhi P hP)

private theorem col_double {X : ℕ} {L : ℝ} (hX : (X : ℝ) = Real.exp (Real.exp L)) :
    ((X ^ 2 : ℕ) : ℝ) = Real.exp (2 * Real.exp L) := by
  rw [Nat.cast_pow, hX, two_mul, Real.exp_add, pow_two]

theorem collision_log_budget {A B : Set ℕ} (h : Candidate A B) {a C : ℝ}
    (ha : 0 < a) (ht : Tails A B a) (hM : MertensEstimate C) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      (∑ q ∈ Nat.primesLE ⌊Real.exp (Real.exp L / 2)⌋₊,
        |Real.log (((Finset.range q \ tailSupport A 0 q).card : ℝ) /
          (tailSupport A 0 q).card)| / q) ≤ L ^ (3 / 4 : ℝ) / 32 := by
  let M := primeReciprocalLogConstant C
  let E := 24 * Real.log 2 + 4 * C + 2 * Real.log 4 / a
  have htend : Tendsto (fun L : ℝ => 2 * Real.exp L) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Real.tendsto_exp_atTop
  filter_upwards [htend.eventually (collision_log_square h ha ht hM),
    eventual_sqrt_cutoff_le_tail,
    eventual_affine_square_budget (320 * M) (16 * E * M)] with L hsq hsub huse
  intro X hX
  let W := ∑ q ∈ Nat.primesLE ⌊Real.exp (Real.exp L / 2)⌋₊,
        |Real.log (((Finset.range q \ tailSupport A 0 q).card : ℝ) /
          (tailSupport A 0 q).card)| / q
  have hW : W ^ 2 ≤ 4 * (20 * L + E) * M := by
    have h0 := hsq (X ^ 2) (col_double hX) _ (Nat.primesLE_mono hsub)
    rw [tailDefectBudget_doubled_exp] at h0
    exact h0
  have hW' : (2*W)^2 ≤ 320 * M * L + 16 * E * M := by linarith only [hW]
  change W ≤ _
  linarith only [huse (2*W) hW']

theorem collision_band_budget {A B : Set ℕ} (h : Candidate A B) {a C : ℝ}
    (ha : 0 < a) (ht : Tails A B a) (hM : MertensLowerBound C) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      (∑ p ∈ logLogPrimeBand L, Real.log p * tailCollisionDefect A 0 p
        (summandTail A (summandTailCutoff (Real.exp L)) X)
        (summandTail B (summandTailCutoff (Real.exp L)) X)
        (fun _ => 1 / ((summandTail A (summandTailCutoff (Real.exp L)) X).card : ℝ))
        (fun _ => 1 / ((summandTail B (summandTailCutoff (Real.exp L)) X).card : ℝ))) ≤
        20 * L + (4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a) := by
  filter_upwards [Real.tendsto_exp_atTop.eventually (collision_tails h ha ht hM),
    eventual_logLogPrimeBand_subset_collision_cutoff] with L hbud hsub
  intro X hX
  refine (hbud X hX _ hsub).trans_eq ?_
  unfold tailDefectBudget
  rw [Real.log_exp]
  ring

private theorem col_broad_numeric {a C L Y G M : ℝ} (hL : 1 ≤ L)
    (hY : 0 < Y) (hYL : Y ≤ Real.exp L) (hG : 0 < G)
    (hbig : 128000 * tailCellLinearRate a C ≤ G) (hM : L / 16000 ≤ M) :
    4 * tailDefectBudget a C Y / G ≤ M / 2 := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine le_trans ?_ (div_le_div_of_nonneg_right hM (by norm_num : (0:ℝ) ≤ 2))
  apply (div_le_iff₀ hG).mpr
  linarith only [mul_le_mul_of_nonneg_right hbig hL0, tailDefectBudget_linear a C L Y hL hY hYL]

private theorem col_broad_prior_eq (A : Set ℕ) (P Q : Finset ℕ)
    (hp : ∀ p ∈ Q, Nat.Prime p) :
    (∑ p : P, if (p : ℝ) / 3 ≤ (tailSupport A 0 p).card ∧
          ((tailSupport A 0 p).card : ℝ) ≤ 2 * p / 3
        then primeSubsetPrior P Q p else 0) =
    ∑ p : P, if (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A 0 p) ∧
          residueDensity (tailDensityMask A 0 p) ≤ 2 / 3
        then primeSubsetPrior P Q p else 0 := by
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases hq : p.val ∈ Q
  · simp only [tailDensityMask_balanced_iff A 0 p (hp _ hq).pos]
  · simp [primeSubsetPrior, hq]

theorem broad_prior_balance {A B : Set ℕ} (h : Candidate A B) {a C : ℝ}
    (ha : 0 < a) (ht : Tails A B a) (hM : MertensEstimate C) :
    ∀ᶠ L : ℝ in atTop,
      ∀ Y : ℝ, Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      let Q := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)) \ D
      ∀ P : Finset ℕ, Q ⊆ P →
      (1 / 2 : ℝ) ≤ ∑ p : P,
        if (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A 0 p) ∧
            residueDensity (tailDensityMask A 0 p) ≤ 2 / 3
        then primeSubsetPrior P Q p else 0 := by
  have he (r : ℝ) (hr : 0 < r) : Tendsto (fun L : ℝ => Real.exp (r * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hr tendsto_id)
  obtain ⟨Y₀, hbud⟩ := eventually_atTop.mp (collision_tails h ha ht hM.lower)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventual_initial_regular_prime_range,
    whole_shell_retained_linear_mass hM 1 (by norm_num),
    (he (4 / 100) (by norm_num)).eventually (eventually_ge_atTop Y₀),
    (he (4 / 1000) (by norm_num)).eventually
      (eventually_ge_atTop (128000 * tailCellLinearRate a C))]
    with L hL hcut hmass hY₀ hG
  intro Y hY hYL hi hhi D hD
  let G := Real.exp ((4 / 1000 : ℝ) * L)
  let Q := primeLogCellSet 1 0 G (Real.exp ((6 / 1000 : ℝ) * L)) \ D
  let E := summandTail A (summandTailCutoff Y) hi
  let F := summandTail B (summandTailCutoff Y) hi
  have hpos : 0 < G := Real.exp_pos _
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hR : Q ⊆ initialRegularPrimeRange L :=
    initial_broad_cell_subset L _ _ hL0.le (by norm_num) D
  have hPQ : Q ⊆ Nat.primesLE (tailCollisionCutoff Y) := hR.trans (hcut Y hY hYL)
  have hprime : ∀ p ∈ Q, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp (hPQ hp)).2
  have hlog : ∀ p ∈ Q, G ≤ Real.log (p : ℝ) := by
    intro p hp
    exact (mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1).2.2.1.le
  have hm : L / 16000 ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ := hmass D (by rwa [one_mul])
  intro _ P hQP
  refine le_trans ?_ (le_of_eq (col_broad_prior_eq A P Q hprime))
  exact collision_harmonic_prior_balanced_mass P Q Q hQP (Finset.Subset.refl Q)
    (tailSupport A 0) (fun p => Finset.range p \ tailSupport A 0 p)
    (residueMass E (fun _ => 1 / (E.card : ℝ)))
    (fun p => fiberMass F (fun _ => 1 / (F.card : ℝ)) (negativeResidue p))
    (tailDefectBudget a C Y) G hpos hprime
    (fun p hp => tailSupport_nonempty h.left 0 p (hprime p hp).pos)
    (fun p hp => collision_complement h.cop h.right (hprime p hp))
    (fun p _ => tailSupport_card_add_complement A 0 p) hlog
    (hbud Y (hY₀.trans hY) hi hhi Q hPQ) (lt_of_lt_of_le (by positivity) hm)
    (col_broad_numeric hL ((Real.exp_pos _).trans_le hY) hYL hpos hG hm)

end E432
