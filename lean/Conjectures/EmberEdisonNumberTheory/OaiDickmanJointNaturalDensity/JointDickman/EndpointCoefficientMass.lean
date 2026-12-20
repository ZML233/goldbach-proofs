import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormHarmonic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedCountTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TailViolationSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientTripleBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SingleCoefficientTilt.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem single_tilted_density_normalization
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ B Z : ℕ, 1 < B → auxiliaryCutoff B ≤ Z → δ * B ≤ Real.log Z →
      ∀ (Q : Finset ℕ) (s : ℝ), Real.exp s ≤ 2 →
      coefficientScale B * tiltedSieveDensity (auxiliaryCutoff B) Z Q s ≤
      M * Real.exp (((Real.exp s - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q) := by
  obtain ⟨C, hC, hbound⟩ := coefficient_sieve_density_bound hM hδ
  refine ⟨C * Real.exp 4, by positivity, ?_⟩
  intro B Z hB hPZ hlog Q s hs
  calc
    _ ≤ coefficientScale B * (roughSieveDensity (auxiliaryCutoff B) Z *
        Real.exp (((Real.exp s - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q + 4)) :=
      mul_le_mul_of_nonneg_left (tilted_sieve_density_bound _ _ Q hs) (coefficientScale_nonneg B)
    _ = (coefficientScale B * roughSieveDensity (auxiliaryCutoff B) Z) *
        Real.exp 4 * Real.exp (((Real.exp s - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr; exact hbound B Z hB hPZ hlog

theorem single_coefficient_exp_moment
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B Z u v : ℕ,
      1 < B → 2 ≤ Z → auxiliaryCutoff B ≤ Z → δ * B ≤ Real.log Z → u ≤ v →
      ∀ (Q : Finset ℕ) (s : ℝ), Real.exp s ≤ 2 →
      (∑ n ∈ Ico u v, tiltedCoefficientWeight B Q s n) ≤
      C * ((v : ℝ) - u) * Real.exp (((Real.exp s - 1) / 2) *
        tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q) +
      coefficientScale B * (2 * (Z + 1 : ℝ) * Z) := by
  obtain ⟨Cs, hCs, hsieve⟩ := single_form_interval_sieve hFord hM
  obtain ⟨M, hMpos, hnorm⟩ := single_tilted_density_normalization hM hδ
  refine ⟨Cs * M, mul_pos hCs hMpos, ?_⟩
  intro B Z u v hB hZ hPZ hlog huv Q s hs
  have hP : ∀ p ∈ sievePrimes Z, p.Prime ∧ p ≤ Z ∧ 2 ≤ p := by
    intro p hp
    obtain ⟨hpZ, hp6⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hpZ).2, (Nat.mem_primesLE.mp hpZ).1, by omega⟩
  have hb := hsieve (sievePrimes Z) (tiltedSieveTheta (auxiliaryCutoff B) Q s) u v Z huv hZ hP
    (fun p _ => tiltedSieveTheta_bounds _ Q hs p)
  have hlen : 0 ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hmain := mul_le_mul_of_nonneg_left (hnorm B Z hB hPZ hlog Q s hs)
    (mul_nonneg hCs.le hlen)
  calc
    _ ≤ ∑ n ∈ Ico u v, coefficientScale B *
        ∏ p ∈ sievePrimes Z, residueWeight (tiltedSieveTheta (auxiliaryCutoff B) Q s p) 0 (n : ZMod p) :=
      sum_le_sum (fun n _ => tiltedCoefficientWeight_le_sieved B Z Q hs n)
    _ = coefficientScale B * (∑ n ∈ Ico u v,
        ∏ p ∈ sievePrimes Z, residueWeight (tiltedSieveTheta (auxiliaryCutoff B) Q s p) 0 (n : ZMod p)) :=
      (mul_sum _ _ _).symm
    _ ≤ coefficientScale B * (Cs * ((v : ℝ) - u) *
        tiltedSieveDensity (auxiliaryCutoff B) Z Q s + 2 * (Z + 1 : ℝ) * Z) :=
      mul_le_mul_of_nonneg_left hb (coefficientScale_nonneg B)
    _ ≤ _ := by
      dsimp only [tiltedSieveDensity] at hmain ⊢
      nlinarith only [hmain]

theorem single_coefficient_count_tail
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B Z u v : ℕ,
      1 < B → 2 ≤ Z → auxiliaryCutoff B ≤ Z → δ * B ≤ Real.log Z → u ≤ v →
      ∀ (Q : Finset ℕ) (s r : ℝ), Real.exp s ≤ 2 →
      (∑ n ∈ Ico u v, if s * r ≤ s * primeDivisorCount Q n then coefficientWeight B n else 0) ≤
      C * ((v : ℝ) - u) * Real.exp (-s * r + ((Real.exp s - 1) / 2) *
        tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q) +
      Real.exp (-s * r) * coefficientScale B * (2 * (Z + 1 : ℝ) * Z) := by
  obtain ⟨C, hC, hbound⟩ := single_coefficient_exp_moment hFord hM hδ
  refine ⟨C, hC, ?_⟩
  intro B Z u v hB hZ hPZ hlog huv Q s r hs
  have hm := weighted_exp_markov (Ico u v) (coefficientWeight B) (fun n => primeDivisorCount Q n) s r
    (fun n _ => coefficientWeight_nonneg B n)
  have hb := mul_le_mul_of_nonneg_left (hbound B Z u v hB hZ hPZ hlog huv Q s hs)
    (Real.exp_pos (-s * r)).le
  have h := hm.trans hb
  simpa only [tiltedCoefficientWeight, mul_add, Real.exp_add, mul_assoc, mul_left_comm, mul_comm] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientRegularityLoss.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def regularityRemainder (B L : ℕ) : ℝ :=
  (2 * (L : ℝ) * B + (B : ℝ)^2) / (B : ℝ)^10

theorem regularityRemainder_nonneg (B L : ℕ) : 0 ≤ regularityRemainder B L := by
  unfold regularityRemainder
  positivity

theorem regularityRemainder_tendsto (L : ℕ) :
    Tendsto (fun B => regularityRemainder B L) atTop (𝓝 0) := by
  have h₉ : Tendsto (fun B : ℕ => (2 * (L : ℝ)) / (B : ℝ)^9) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : (9 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h₈ : Tendsto (fun B : ℕ => (1 : ℝ) / (B : ℝ)^8) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : (8 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun B : ℕ => (2 * (L : ℝ)) / (B : ℝ)^9 + (1 : ℝ) / (B : ℝ)^8) atTop (𝓝 0) := by
    simpa using h₉.add h₈
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with B hB
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hB)
  unfold regularityRemainder
  field_simp [hB0]

open Classical in
noncomputable def discardedCoefficientWeight (B L j b d : ℕ) (τ C : ℝ) : ℝ :=
  if ∀ k : Fin 3, RegularPrimeSet B L τ C (coefficientPrimeSet B (coefficientForm k j b d))
  then 0 else tripleCoefficientWeight B j b d

theorem discardedCoefficientWeight_le (B L j b d : ℕ) (τ C : ℝ)
    (hC : 0 ≤ C) (hlog : 1 ≤ Real.log (auxiliaryCutoff B)) :
    discardedCoefficientWeight B L j b d τ C ≤ ∑ k : Fin 3,
      (prefixViolationMass B L τ (coefficientPrimeSet B (coefficientForm k j b d))
          (tripleCoefficientWeight B j b d) +
        tailViolationMass B C (coefficientPrimeSet B (coefficientForm k j b d))
          (tripleCoefficientWeight B j b d)) := by
  classical
  have hw := tripleCoefficientWeight_nonneg B j b d
  have hn (k : Fin 3) := add_nonneg
    (prefixViolationMass_nonneg B L τ (coefficientPrimeSet B (coefficientForm k j b d)) hw)
    (tailViolationMass_nonneg B C (coefficientPrimeSet B (coefficientForm k j b d)) hw)
  unfold discardedCoefficientWeight
  split_ifs with h
  · exact sum_nonneg (fun k _ => hn k)
  · obtain ⟨k, hk⟩ := not_forall.mp h
    exact (regularity_failure_union_bound _ hC hlog hw hk).trans
      (single_le_sum (fun i _ => hn i) (mem_univ k))


theorem coefficient_regularity_loss
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {δ : ℝ} (hδ : 0 < δ) (hδ32 : δ ≤ 32) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (j l₁ r₁ l₂ r₂ : ℕ),
          0 ≤ C → j ≠ 0 → l₁ ≤ r₁ → l₂ ≤ r₂ →
          Real.exp (δ * B) ≤ (r₁ : ℝ) - l₁ → Real.exp (δ * B) ≤ (r₂ : ℝ) - l₂ →
          (∑ b ∈ Ico l₁ r₁, ∑ d ∈ Ico l₂ r₂, discardedCoefficientWeight B L j b d τ C) ≤
            K * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) * singularFactor 24 j *
              (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  classical
  obtain ⟨Cp, hCp, hp⟩ := coefficient_prefix_sum_bound hFord hM hδ
  obtain ⟨Ct, hCt, ht⟩ := coefficient_tail_sum_bound hFord hM hδ
  obtain ⟨D, hD, htail⟩ := actual_tail_chernoff_sum hM (by linarith : 0 < δ / 8)
    (by linarith : δ / 8 ≤ 4)
  let K₀ := Cp + Ct * D + 1
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨3 * K₀, by positivity, ?_⟩
  intro L τ hL hτ
  obtain ⟨s, hs, hs1, he, hen, hprefix⟩ := prefixGridError_tendsto hM hτ
  let ε := fun B => prefixGridError B L (δ / 8) τ s + regularityRemainder B L
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (hprefix L (δ / 8) hL (by linarith) (by linarith)).add
      (regularityRemainder_tendsto L)
  refine ⟨ε, fun B => add_nonneg (prefixGridError_nonneg ..) (regularityRemainder_nonneg ..), hε, ?_⟩
  have hloglarge : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (auxiliaryCutoff B) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)).eventually_ge_atTop 1
  filter_upwards [sieveCutoff_eventually (by linarith : 0 < δ / 8), htail,
    auxiliaryLogLength_between, coefficient_rectangle_remainder_power hδ,
    hloglarge, eventually_gt_atTop 1] with B hcut htailB hℓ hrem hlog hB
  intro C j l₁ r₁ l₂ r₂ hC hj hI hJ hlen₁ hlen₂
  let A := ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) * singularFactor 24 j
  let E := coefficientRectangleRemainder B (sieveCutoff (δ / 8) B) l₁ r₁ l₂ r₂
  have hlen₁0 : 0 ≤ (r₁ : ℝ) - l₁ := (Real.exp_pos _).le.trans hlen₁
  have hlen₂0 : 0 ≤ (r₂ : ℝ) - l₂ := (Real.exp_pos _).le.trans hlen₂
  have hsig := singularFactor_one_le (by norm_num : (0 : ℝ) ≤ 24) j
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hlen₁0 hlen₂0) (by linarith)
  have hCpA : 0 ≤ Cp * A := mul_nonneg hCp.le hA
  have hCtA : 0 ≤ Ct * A := mul_nonneg hCt.le hA
  have hremE : (2 * (L : ℝ) * B + (B : ℝ)^2) * E ≤ A * regularityRemainder B L := by
    have hE : E ≤ (((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂)) / (B : ℝ)^10 := hrem _ _ hlen₁ hlen₂
    have hprod : ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) ≤ A :=
      le_mul_of_one_le_right (mul_nonneg hlen₁0 hlen₂0) hsig
    have hdiv := div_le_div_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ (B : ℝ)^10)
    have hh := mul_le_mul_of_nonneg_left (hE.trans hdiv)
      (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) * B + (B : ℝ)^2)
    simpa only [regularityRemainder, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
  have htail' := htailB (activeTailIndices B) C (fun i hi => (mem_filter.mp hi).2.le)
  have hsingle (k : Fin 3) :
      (∑ b ∈ Ico l₁ r₁, ∑ d ∈ Ico l₂ r₂,
        (prefixViolationMass B L τ (coefficientPrimeSet B (coefficientForm k j b d))
          (tripleCoefficientWeight B j b d) +
        tailViolationMass B C (coefficientPrimeSet B (coefficientForm k j b d))
          (tripleCoefficientWeight B j b d))) ≤
      K₀ * A * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
    have hpb := hp B j l₁ r₁ l₂ r₂ hB hcut.1 hcut.2.1
      (by linarith only [hcut.2.2.1]) hj hI hJ k L τ s hL hτ.le hs
        (by linarith only [hs1]) he hen hℓ.1 hℓ.2
    have htb := ht B j l₁ r₁ l₂ r₂ hB hcut.1 hcut.2.1
      (by linarith only [hcut.2.2.1]) hj hI hJ hlog k C hC
    have hsum := add_le_add hpb htb
    simp_rw [← sum_add_distrib] at hsum
    have htb' := mul_le_mul_of_nonneg_left htail' hCtA
    have hmain :
        Cp * A * prefixGridError B L (δ / 8) τ s +
        Ct * A * (∑ i ∈ activeTailIndices B, tailChernoffFactor B i (δ / 8) C) +
        (2 * (L : ℝ) * B + (B : ℝ)^2) * E ≤
        Cp * A * prefixGridError B L (δ / 8) τ s +
        (Ct * D) * A * Real.exp (-(1 / 10 : ℝ) * C) + A * regularityRemainder B L := by
      nlinarith only [htb', hremE]
    have hCpK : Cp ≤ K₀ := by dsimp [K₀]; linarith only [mul_pos hCt hD]
    have hCtK : Ct * D ≤ K₀ := by dsimp [K₀]; linarith only [hCp]
    have h1K : 1 ≤ K₀ := by dsimp [K₀]; linarith only [hCp, mul_pos hCt hD]
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpK hA)
      (prefixGridError_nonneg B L (δ / 8) τ s)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtK hA)
      (Real.exp_pos (-(1 / 10 : ℝ) * C)).le
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1K hA)
      (regularityRemainder_nonneg B L)
    have hfinal := add_le_add (add_le_add h₁ h₂) h₃
    calc
      _ ≤ Cp * A * prefixGridError B L (δ / 8) τ s +
          Ct * A * (∑ i ∈ activeTailIndices B, tailChernoffFactor B i (δ / 8) C) +
          (2 * (L : ℝ) * B + (B : ℝ)^2) * E := by
        convert hsum using 1
        dsimp [A, E]
        ring
      _ ≤ _ := hmain
      _ ≤ K₀ * A * prefixGridError B L (δ / 8) τ s +
          K₀ * A * Real.exp (-(1 / 10 : ℝ) * C) + K₀ * A * regularityRemainder B L := by
        simpa only [one_mul] using hfinal
      _ = K₀ * A * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by dsimp only [ε]; ring
  calc
    _ ≤ ∑ b ∈ Ico l₁ r₁, ∑ d ∈ Ico l₂ r₂, ∑ k : Fin 3,
        (prefixViolationMass B L τ (coefficientPrimeSet B (coefficientForm k j b d))
          (tripleCoefficientWeight B j b d) +
        tailViolationMass B C (coefficientPrimeSet B (coefficientForm k j b d))
          (tripleCoefficientWeight B j b d)) :=
      sum_le_sum (fun b _ => sum_le_sum (fun d _ => discardedCoefficientWeight_le B L j b d τ C hC hlog))
    _ = ∑ k : Fin 3, ∑ b ∈ Ico l₁ r₁, ∑ d ∈ Ico l₂ r₂,
        (prefixViolationMass B L τ (coefficientPrimeSet B (coefficientForm k j b d))
          (tripleCoefficientWeight B j b d) +
        tailViolationMass B C (coefficientPrimeSet B (coefficientForm k j b d))
          (tripleCoefficientWeight B j b d)) := by
      rw [show (∑ b ∈ Ico l₁ r₁, ∑ d ∈ Ico l₂ r₂, ∑ k : Fin 3, _) =
        ∑ b ∈ Ico l₁ r₁, ∑ k : Fin 3, ∑ d ∈ Ico l₂ r₂, _ from
          sum_congr rfl (fun _ _ => sum_comm)]
      exact sum_comm
    _ ≤ ∑ _k : Fin 3, K₀ * A * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) :=
      sum_le_sum (fun k _ => hsingle k)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [A]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SignedCoefficientSums.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in
noncomputable def coefficientRelationWeight (B : ℕ) (j : ℤ) (a b c : ℕ) : ℝ :=
  if (a : ℤ) = b + j * c then
    coefficientWeight B a * coefficientWeight B b * coefficientWeight B c else 0

noncomputable def signedCoefficientMass (B : ℕ) (j : ℤ) (I J : Finset ℕ) : ℝ :=
  ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ J, coefficientRelationWeight B j a b c

theorem coefficientRelationWeight_neg (B : ℕ) (j : ℤ) (a b c : ℕ) :
    coefficientRelationWeight B (-j) a b c = coefficientRelationWeight B j b a c := by
  have hh : ((a : ℤ) = b + -j * c) ↔ ((b : ℤ) = a + j * c) := by constructor <;> intro h <;> linarith
  unfold coefficientRelationWeight
  simp only [hh]
  split_ifs <;> ring

theorem signedCoefficientMass_neg (B : ℕ) (j : ℤ) (I J : Finset ℕ) :
    signedCoefficientMass B (-j) I J = signedCoefficientMass B j I J := by
  unfold signedCoefficientMass
  simp_rw [coefficientRelationWeight_neg]
  exact sum_comm

theorem coefficientRelationWeight_nat (B j a b c : ℕ) :
    coefficientRelationWeight B (j : ℤ) a b c =
      if a = b + j * c then tripleCoefficientWeight B j b c else 0 := by
  have hh : ((a : ℤ) = b + (j : ℤ) * c) ↔ a = b + j * c := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.cast_inj]
  unfold coefficientRelationWeight
  simp only [hh]
  split_ifs with h
  · rw [h]
    unfold tripleCoefficientWeight
    ring
  · rfl

theorem signedCoefficientMass_nat_le (B j : ℕ) (I J : Finset ℕ) :
    signedCoefficientMass B (j : ℤ) I J ≤
      ∑ b ∈ I, ∑ c ∈ J, tripleCoefficientWeight B j b c := by
  classical
  unfold signedCoefficientMass
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [sum_comm]
  apply sum_le_sum
  intro c _
  simp_rw [coefficientRelationWeight_nat]
  rw [sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact tripleCoefficientWeight_nonneg B j b c


theorem signed_coefficient_three_form_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℤ) (u v w x : ℕ),
      j ≠ 0 → u ≤ v → w ≤ x →
      Real.exp (δ * B) ≤ (v : ℝ) - u → Real.exp (δ * B) ≤ (x : ℝ) - w →
      signedCoefficientMass B j (Ico u v) (Ico w x) ≤
        C * ((v : ℝ) - u) * ((x : ℝ) - w) * singularFactor 24 j.natAbs := by
  obtain ⟨C, hC, hbound⟩ := coefficient_three_form_bound hFord hM hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with B hB
  intro j u v w x hj huv hwx hL hH
  have hnat : j.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hj
  have hh := (signedCoefficientMass_nat_le B j.natAbs (Ico u v) (Ico w x)).trans
    (hB j.natAbs u v w x hnat huv hwx hL hH)
  rcases Int.natAbs_eq j with hsign | hsign
  · simpa only [← hsign] using hh
  · rw [hsign, signedCoefficientMass_neg]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/EndpointCoefficientMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def endpointCoefficientMass (B b j q : ℕ) : ℝ :=
  ∑ c ∈ Ico q (4*q), if (b+j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) then
    primeProductMass (auxiliaryPrimes B) (1/2) (b+j*c)*coefficientWeight B c else 0


theorem endpointCoefficientMass_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T q j b : ℕ,
      0 < T → Real.exp (δ*B) ≤ (q : ℝ) → T*q ≤ b → j ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      endpointCoefficientMass B b j q ≤ K/((B : ℝ)*T)*singularFactor 24 j := by
  obtain ⟨K,hK,harmonic⟩ := two_form_harmonic_box hFord hM hδ κ
  obtain ⟨D,hD,hdom⟩ := primeProductMass_coefficient_domination hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [harmonic,hdom,eventually_gt_atTop 0] with B hB hmass hB0
  intro T q j b hT hq hTb hj hbsize hbrough
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hqr : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0 : 0 < q := by exact_mod_cast hqr
  have hb : 0 < b := lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb
  have hs := hB T q j b hT hq hTb hj hbsize hbrough
  have hpoint (c : ℕ) : (if (b+j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) then
      primeProductMass (auxiliaryPrimes B) (1/2) (b+j*c)*coefficientWeight B c else 0) ≤
      D/(B : ℝ)*(coefficientWeight B c*coefficientWeight B (b+j*c)/(b+j*c : ℕ)) := by
    split_ifs with ha
    · have hh := mul_le_mul_of_nonneg_right (hmass (b+j*c)
        (lt_of_lt_of_le hb (Nat.le_add_right _ _)) ha) (coefficientWeight_nonneg B c)
      convert hh using 1; ring
    · exact mul_nonneg (div_nonneg hD.le hBr.le)
        (div_nonneg (mul_nonneg (coefficientWeight_nonneg B c) (coefficientWeight_nonneg B (b+j*c)))
          (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ c ∈ Ico q (4*q), D/(B : ℝ)*
        (coefficientWeight B c*coefficientWeight B (b+j*c)/(b+j*c : ℕ)) :=
      sum_le_sum (fun c _ => hpoint c)
    _ = D/(B : ℝ)*(∑ c ∈ Ico q (4*q),
        coefficientWeight B c*coefficientWeight B (b+j*c)/(b+j*c : ℕ)) := (mul_sum _ _ _).symm
    _ ≤ D/(B : ℝ)*(K/(T : ℝ)*singularFactor 24 j) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg hD.le hBr.le)
    _ = _ := by ring

end JointDickman

end OAI

end
