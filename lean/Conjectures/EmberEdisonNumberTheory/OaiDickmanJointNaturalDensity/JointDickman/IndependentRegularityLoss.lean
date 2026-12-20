import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingleSieveMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointCoefficientMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SingleViolationSums.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem single_prefix_sum_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B u v : ℕ,
      1 < B → 2 ≤ sieveCutoff (δ / 8) B → auxiliaryCutoff B ≤ sieveCutoff (δ / 8) B →
      (δ / 16) * B ≤ Real.log (sieveCutoff (δ / 8) B) → u ≤ v →
      ∀ (L : ℕ) (τ s : ℝ), 0 < L → 0 ≤ τ → 0 < s → s ≤ 1 →
      Real.exp s ≤ 2 → Real.exp (-s) ≤ 2 →
      0 ≤ auxiliaryLogLength B → auxiliaryLogLength B ≤ Real.log B →
      (∑ n ∈ Ico u v, prefixViolationMass B L τ (coefficientPrimeSet B n) (coefficientWeight B n)) ≤
      C * ((v : ℝ) - u) * prefixGridError B L (δ / 8) τ s +
      2 * L * B * singleCoefficientRemainder B (sieveCutoff (δ / 8) B) := by
  classical
  obtain ⟨C, hC, hbound⟩ := single_prefix_pair_bound hFord hM hδ
  refine ⟨C, hC, ?_⟩
  intro B u v hB hZ hPZ hlog huv L τ s hL hτ hs hs1 he hen hℓ hℓlog
  unfold prefixViolationMass
  rw [sum_comm]
  have hh := sum_le_linear_remainder (Icc 1 L)
    (fun i => ∑ n ∈ Ico u v,
      ((if ((primePrefix B ((i : ℝ) / L) (coefficientPrimeSet B n)).card : ℝ) <
        (((i : ℝ) / L) / 2 - τ) * auxiliaryLogLength B then coefficientWeight B n else 0) +
      (if (((i : ℝ) / L) / 2 + τ) * auxiliaryLogLength B <
        ((primePrefix B ((i : ℝ) / L) (coefficientPrimeSet B n)).card : ℝ) then coefficientWeight B n else 0)))
    (fun i => prefixLowerFactor B (δ / 8) ((i : ℝ) / L) τ s + prefixUpperFactor B (δ / 8) ((i : ℝ) / L) τ s)
    (fun i => Real.exp (s * ((((i : ℝ) / L) / 2 - τ) * auxiliaryLogLength B)) +
      Real.exp (-s * ((((i : ℝ) / L) / 2 + τ) * auxiliaryLogLength B)))
    (R := 2 * B) (singleCoefficientRemainder_nonneg _ _)
    (fun i _ => hbound B u v hB hZ hPZ hlog huv ((i : ℝ) / L) τ s hs he hen)
    (fun i hi => by
      have hL' : (0 : ℝ) < L := by exact_mod_cast hL
      have hiL : (i : ℝ) ≤ L := by exact_mod_cast (mem_Icc.mp hi).2
      have hm := prefix_markov_multiplier_bounds (by omega : 1 ≤ B)
        (div_nonneg (Nat.cast_nonneg i) hL'.le) ((div_le_one hL').mpr hiL) hτ hs.le hs1 hℓ hℓlog
      linarith only [hm.1, hm.2])
  convert hh using 1
  simp only [prefixGridError, Nat.card_Icc, Nat.add_sub_cancel]
  ring

theorem single_tail_sum_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B u v : ℕ,
      1 < B → 2 ≤ sieveCutoff (δ / 8) B → auxiliaryCutoff B ≤ sieveCutoff (δ / 8) B →
      (δ / 16) * B ≤ Real.log (sieveCutoff (δ / 8) B) → u ≤ v →
      1 ≤ Real.log (auxiliaryCutoff B) → ∀ (C₀ : ℝ), 0 ≤ C₀ →
      (∑ n ∈ Ico u v, tailViolationMass B C₀ (coefficientPrimeSet B n) (coefficientWeight B n)) ≤
      C * ((v : ℝ) - u) * (∑ i ∈ activeTailIndices B, tailChernoffFactor B i (δ / 8) C₀) +
      (B : ℝ)^2 * singleCoefficientRemainder B (sieveCutoff (δ / 8) B) := by
  classical
  obtain ⟨C, hC, hbound⟩ := single_tail_violation_bound hFord hM hδ
  refine ⟨C, hC, ?_⟩
  intro B u v hB hZ hPZ hlog huv hlogP C₀ hC₀
  simp_rw [tailViolationMass_eq_restricted _ _ hC₀ hlogP]
  rw [sum_comm]
  have hh := sum_le_linear_remainder (activeTailIndices B)
    (fun i => ∑ n ∈ Ico u v,
      if (((coefficientPrimeSet B n).filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ) <
        (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C₀ then coefficientWeight B n else 0)
    (fun i => tailChernoffFactor B i (δ / 8) C₀)
    (fun i => Real.exp ((1 / 10 : ℝ) * ((2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C₀)))
    (R := B) (singleCoefficientRemainder_nonneg _ _)
    (fun i _ => hbound B u v hB hZ hPZ hlog huv i C₀)
    (fun i _ => by
      apply tail_markov_multiplier_bound (by exact_mod_cast (by omega : 1 ≤ B)) _ hC₀
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hlogP)
  apply hh.trans
  apply add_le_add_right
  have hcard : ((activeTailIndices B).card : ℝ) ≤ B := by
    exact_mod_cast (calc (activeTailIndices B).card ≤ (range B).card := card_filter_le _ _
                        _ = B := card_range B)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg B))
    (singleCoefficientRemainder_nonneg B (sieveCutoff (δ / 8) B))
  nlinarith only [h]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SingleRegularityLoss.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem coefficient_truncation_loss_bound (B L n : ℕ) (τ C : ℝ)
    (hC : 0 ≤ C) (hlog : 1 ≤ Real.log (auxiliaryCutoff B)) :
    coefficientWeight B n - regularCoefficientWeight B L τ C n ≤
      prefixViolationMass B L τ (coefficientPrimeSet B n) (coefficientWeight B n) +
      tailViolationMass B C (coefficientPrimeSet B n) (coefficientWeight B n) := by
  have hw := coefficientWeight_nonneg B n
  unfold regularCoefficientWeight
  split_ifs with hreg
  · simpa only [sub_self] using add_nonneg
      (prefixViolationMass_nonneg B L τ (coefficientPrimeSet B n) hw)
      (tailViolationMass_nonneg B C (coefficientPrimeSet B n) hw)
  · simpa only [sub_zero] using regularity_failure_union_bound (coefficientPrimeSet B n) hC hlog hw hreg


theorem single_coefficient_regularity_loss
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {δ : ℝ} (hδ : 0 < δ) (hδ32 : δ ≤ 32) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (u v : ℕ), 0 ≤ C → u ≤ v →
          Real.exp (δ * B) ≤ (v : ℝ) - u →
          (∑ n ∈ Ico u v, (coefficientWeight B n - regularCoefficientWeight B L τ C n)) ≤
            K * ((v : ℝ) - u) * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  obtain ⟨Cp, hCp, hp⟩ := single_prefix_sum_bound hFord hM hδ
  obtain ⟨Ct, hCt, ht⟩ := single_tail_sum_bound hFord hM hδ
  obtain ⟨D, hD, htail⟩ := actual_tail_chernoff_sum hM (by linarith : 0 < δ / 8)
    (by linarith : δ / 8 ≤ 4)
  let K := Cp + Ct * D + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro L τ hL hτ
  obtain ⟨s, hs, hs1, he, hen, hprefix⟩ := prefixGridError_tendsto hM hτ
  let ε := fun B => prefixGridError B L (δ / 8) τ s + regularityRemainder B L
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (hprefix L (δ / 8) hL (by linarith) (by linarith)).add (regularityRemainder_tendsto L)
  refine ⟨ε, fun B => add_nonneg (prefixGridError_nonneg ..) (regularityRemainder_nonneg ..), hε, ?_⟩
  have hloglarge : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (auxiliaryCutoff B) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)).eventually_ge_atTop 1
  filter_upwards [sieveCutoff_eventually (by linarith : 0 < δ / 8), htail,
    auxiliaryLogLength_between, single_coefficient_remainder_power hδ, hloglarge,
    eventually_gt_atTop 1] with B hcut htailB hℓ hrem hlog hB
  intro C u v hC huv hlen
  let H := (v : ℝ) - u
  let E := singleCoefficientRemainder B (sieveCutoff (δ / 8) B)
  have hH : 0 ≤ H := (Real.exp_pos _).le.trans hlen
  have hpB := hp B u v hB hcut.1 hcut.2.1 (by linarith only [hcut.2.2.1]) huv
    L τ s hL hτ.le hs (by linarith only [hs1]) he hen hℓ.1 hℓ.2
  have htB := ht B u v hB hcut.1 hcut.2.1 (by linarith only [hcut.2.2.1]) huv hlog C hC
  have hmass := sum_le_sum (s := Ico u v) (fun n _ => coefficient_truncation_loss_bound B L n τ C hC hlog)
  rw [sum_add_distrib] at hmass
  have hsum := hmass.trans (add_le_add hpB htB)
  have htail' := mul_le_mul_of_nonneg_left
    (htailB (activeTailIndices B) C (fun i hi => (mem_filter.mp hi).2.le)) (mul_nonneg hCt.le hH)
  have hrem' : (2 * (L : ℝ) * B + (B : ℝ)^2) * E ≤ H * regularityRemainder B L := by
    have hh := mul_le_mul_of_nonneg_left (hrem H hlen)
      (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) * B + (B : ℝ)^2)
    simpa only [E, regularityRemainder, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
  have hCpK : Cp ≤ K := by dsimp [K]; linarith only [mul_pos hCt hD]
  have hCtK : Ct * D ≤ K := by dsimp [K]; linarith only [hCp]
  have h1K : 1 ≤ K := by dsimp [K]; linarith only [hCp, mul_pos hCt hD]
  have hp' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpK hH)
    (prefixGridError_nonneg B L (δ / 8) τ s)
  have ht' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtK hH)
    (Real.exp_pos (-(1 / 10 : ℝ) * C)).le
  have hr' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1K hH)
    (regularityRemainder_nonneg B L)
  change _ ≤ K * H * (ε B + Real.exp (-(1 / 10 : ℝ) * C))
  dsimp only [H, E] at htail' hrem' hp' ht' hr'
  dsimp only [ε, H]
  nlinarith only [hsum, htail', hrem', hp', ht', hr']

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IndependentRegularityLoss.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem regularCoefficientWeight_le (B L : ℕ) (τ C : ℝ) (n : ℕ) :
    regularCoefficientWeight B L τ C n ≤ coefficientWeight B n := by
  unfold regularCoefficientWeight
  split_ifs
  · exact le_rfl
  · exact coefficientWeight_nonneg B n

theorem coefficient_truncation_loss_nonneg (B L : ℕ) (τ C : ℝ) (n : ℕ) :
    0 ≤ coefficientWeight B n - regularCoefficientWeight B L τ C n :=
  sub_nonneg.mpr (regularCoefficientWeight_le B L τ C n)

theorem independent_truncation_loss_pointwise (B L : ℕ) (τ C : ℝ) (a b : ℕ) :
    coefficientWeight B a * coefficientWeight B b -
        regularCoefficientWeight B L τ C a * regularCoefficientWeight B L τ C b ≤
      (coefficientWeight B a - regularCoefficientWeight B L τ C a) * coefficientWeight B b +
        coefficientWeight B a * (coefficientWeight B b - regularCoefficientWeight B L τ C b) := by
  have h := mul_nonneg (coefficient_truncation_loss_nonneg B L τ C a)
    (coefficient_truncation_loss_nonneg B L τ C b)
  nlinarith only [h]

set_option maxHeartbeats 800000 in
theorem independent_truncation_loss_sum (B L : ℕ) (τ C : ℝ) (I J : Finset ℕ) :
    (∑ a ∈ I, ∑ b ∈ J, (coefficientWeight B a * coefficientWeight B b -
        regularCoefficientWeight B L τ C a * regularCoefficientWeight B L τ C b)) ≤
      (∑ a ∈ I, (coefficientWeight B a - regularCoefficientWeight B L τ C a)) *
        (∑ b ∈ J, coefficientWeight B b) +
      (∑ a ∈ I, coefficientWeight B a) *
        (∑ b ∈ J, (coefficientWeight B b - regularCoefficientWeight B L τ C b)) := by
  calc
    _ ≤ ∑ a ∈ I, ∑ b ∈ J,
        ((coefficientWeight B a - regularCoefficientWeight B L τ C a) * coefficientWeight B b +
          coefficientWeight B a * (coefficientWeight B b - regularCoefficientWeight B L τ C b)) := by
      exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
        independent_truncation_loss_pointwise B L τ C a b
    _ = _ := by
      have factor (f g : ℕ → ℝ) :
          (∑ a ∈ I, ∑ b ∈ J, f a * g b) = (∑ a ∈ I, f a) * (∑ b ∈ J, g b) := by
        rw [sum_mul]
        exact sum_congr rfl fun a _ => by rw [mul_sum]
      simp only [sum_add_distrib, factor]


theorem independent_coefficient_regularity_loss
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {δ : ℝ} (hδ : 0 < δ) (hδ32 : δ ≤ 32) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (u v x y : ℕ), 0 ≤ C → u ≤ v → x ≤ y →
          Real.exp (δ * B) ≤ (v : ℝ) - u → Real.exp (δ * B) ≤ (y : ℝ) - x →
          (∑ a ∈ Ico u v, ∑ b ∈ Ico x y, (coefficientWeight B a * coefficientWeight B b -
            regularCoefficientWeight B L τ C a * regularCoefficientWeight B L τ C b)) ≤
            K * ((v : ℝ) - u) * ((y : ℝ) - x) * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  obtain ⟨K, hK, hloss⟩ := single_coefficient_regularity_loss hFord hM hδ hδ32
  obtain ⟨M, hM0, hmean⟩ := single_coefficient_mean_bound hFord hM hδ
  refine ⟨2 * K * M, by positivity, ?_⟩
  intro L τ hL hτ
  obtain ⟨ε, hε0, hε, hlarge⟩ := hloss L τ hL hτ
  refine ⟨ε, hε0, hε, ?_⟩
  filter_upwards [hlarge, hmean] with B hl hm
  intro C u v x y hC huv hxy huvlen hxylen
  have hu := hl C u v hC huv huvlen
  have hx := hl C x y hC hxy hxylen
  have hmu := hm u v huv huvlen
  have hmx := hm x y hxy hxylen
  have hu0 : 0 ≤ ∑ a ∈ Ico u v, coefficientWeight B a :=
    sum_nonneg fun a _ => coefficientWeight_nonneg B a
  have hx0 : 0 ≤ ∑ b ∈ Ico x y, coefficientWeight B b :=
    sum_nonneg fun b _ => coefficientWeight_nonneg B b
  have hdx0 : 0 ≤ ∑ b ∈ Ico x y, (coefficientWeight B b - regularCoefficientWeight B L τ C b) :=
    sum_nonneg fun b _ => coefficient_truncation_loss_nonneg B L τ C b
  have hU : 0 ≤ (v : ℝ) - u := (Real.exp_pos _).le.trans huvlen
  have hX : 0 ≤ (y : ℝ) - x := (Real.exp_pos _).le.trans hxylen
  have hF : 0 ≤ ε B + Real.exp (-(1 / 10 : ℝ) * C) := add_nonneg (hε0 B) (Real.exp_pos _).le
  have h1 := mul_le_mul hu hmx hx0 (mul_nonneg (mul_nonneg hK.le hU) hF)
  have h2 := mul_le_mul hmu hx hdx0 (mul_nonneg hM0.le hU)
  calc
    _ ≤ _ := independent_truncation_loss_sum B L τ C (Ico u v) (Ico x y)
    _ ≤ (K * ((v : ℝ) - u) * (ε B + Real.exp (-(1 / 10 : ℝ) * C))) * (M * ((y : ℝ) - x)) +
        (M * ((v : ℝ) - u)) * (K * ((y : ℝ) - x) * (ε B + Real.exp (-(1 / 10 : ℝ) * C))) :=
      (add_le_add) h1 h2
    _ = _ := by ring

end JointDickman

end OAI

end
