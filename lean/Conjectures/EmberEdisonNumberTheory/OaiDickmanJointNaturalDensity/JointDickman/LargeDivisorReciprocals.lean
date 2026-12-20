import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SamplingComparisonLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogErrorAllCutoffs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledSiteResponse
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeProductLocalLaw
import Mathlib.Data.Nat.Totient
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Mathlib.Analysis.PSeries

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SieveSingleDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

def sievePrimes (Z : ℕ) : Finset ℕ := (Nat.primesLE Z).filter (fun p => 6 ≤ p)

noncomputable def roughSieveTheta (P p : ℕ) : ℝ := if p ≤ P then 0 else 1 / 2

noncomputable def roughSieveRate (P p : ℕ) : ℝ := (1 - roughSieveTheta P p) / p

theorem roughSieveTheta_bounds (P p : ℕ) :
    0 ≤ roughSieveTheta P p ∧ roughSieveTheta P p ≤ 1 := by
  unfold roughSieveTheta
  split_ifs <;> norm_num

theorem roughSieveRate_bounds (P p : ℕ) (hp : p.Prime) :
    0 ≤ roughSieveRate P p ∧ roughSieveRate P p ≤ 1 / (p : ℝ) ∧
      roughSieveRate P p ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hθ := roughSieveTheta_bounds P p
  have hle : roughSieveRate P p ≤ 1 / (p : ℝ) := by
    unfold roughSieveRate
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  exact ⟨div_nonneg (by linarith) hp0.le, hle,
    hle.trans ((div_le_one hp0).mpr hp1)⟩

theorem roughSieveRate_sum {P Z : ℕ} (hPZ : P ≤ Z) :
    (∑ p ∈ Nat.primesLE Z, roughSieveRate P p) = (1 / 2 : ℝ) *
      ((∑ p ∈ Nat.primesLE Z, 1 / (p : ℝ)) + (∑ p ∈ Nat.primesLE P, 1 / (p : ℝ))) := by
  classical
  have hfilter : (Nat.primesLE Z).filter (fun p => p ≤ P) = Nat.primesLE P := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, hle⟩
      exact ⟨hle, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨⟨hle.trans hPZ, hp⟩, hle⟩
  have heq (p : ℕ) : roughSieveRate P p = (1 / 2 : ℝ) * (1 / (p : ℝ)) +
      (1 / 2 : ℝ) * (if p ≤ P then 1 / (p : ℝ) else 0) := by
    unfold roughSieveRate roughSieveTheta
    split_ifs <;> ring
  simp_rw [heq]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, hfilter]
  ring

theorem roughSieveRate_removed_le (P Z : ℕ) :
    (∑ p ∈ Nat.primesLE Z, roughSieveRate P p) ≤
      (∑ p ∈ sievePrimes Z, roughSieveRate P p) + 6 := by
  classical
  let S := (Nat.primesLE Z).filter (fun p => ¬6 ≤ p)
  have hcard : S.card ≤ 6 := by
    apply le_trans (card_le_card (show S ⊆ range 6 from fun p hp =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)))
    simp
  have hsum : (∑ p ∈ S, roughSieveRate P p) ≤ 6 := by
    calc
      _ ≤ ∑ _p ∈ S, (1 : ℝ) := sum_le_sum (fun p hp =>
        (roughSieveRate_bounds P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
      _ = S.card := by simp
      _ ≤ 6 := by exact_mod_cast hcard
  have heq := sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => 6 ≤ p)
    (roughSieveRate P)
  change (∑ p ∈ sievePrimes Z, roughSieveRate P p) + (∑ p ∈ S, roughSieveRate P p) = _ at heq
  linarith

noncomputable def roughSieveDensity (P Z : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes Z, (1 - roughSieveRate P p)


theorem roughSieveDensity_log_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Z : ℕ, 2 ≤ P → P ≤ Z →
      roughSieveDensity P Z ^ 2 * Real.log P * Real.log Z ≤ C := by
  obtain ⟨M, A, hA, hMertens⟩ := hM
  let K := M - A / Real.log 2
  have hlow (N : ℕ) (hN : 2 ≤ N) :
      Real.log (Real.log N) + K ≤ ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h := (abs_le.mp (hMertens N hN2)).1
    rw [Nat.floor_natCast, ← primesLE_eq_filter] at h
    have hdiv := div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (Real.log_le_log (by norm_num) hN2)
    dsimp [K]
    linarith
  refine ⟨Real.exp (12 - 2 * K), Real.exp_pos _, ?_⟩
  intro P Z hP hPZ
  have hZ : 2 ≤ Z := hP.trans hPZ
  have hlP : 0 < Real.log P := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlZ : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  let S := ∑ p ∈ sievePrimes Z, roughSieveRate P p
  have hS : (1 / 2 : ℝ) * (Real.log (Real.log P) + Real.log (Real.log Z)) + K - 6 ≤ S := by
    have hrem := roughSieveRate_removed_le P Z
    rw [roughSieveRate_sum hPZ] at hrem
    dsimp [S]
    linarith [hlow P hP, hlow Z hZ]
  have hd0 : 0 ≤ roughSieveDensity P Z := prod_nonneg (fun p hp =>
    sub_nonneg.mpr (roughSieveRate_bounds P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
  have hd : roughSieveDensity P Z ≤ Real.exp (-S) := by
    calc
      _ ≤ ∏ p ∈ sievePrimes Z, Real.exp (-roughSieveRate P p) := prod_le_prod₀
        (fun p hp => sub_nonneg.mpr
          (roughSieveRate_bounds P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
        (fun p _ => Real.one_sub_le_exp_neg _)
      _ = Real.exp (-S) := by rw [← Real.exp_sum, sum_neg_distrib]
  calc
    _ ≤ Real.exp (-S) ^ 2 * Real.log P * Real.log Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd0 hd 2) hlP.le) hlZ.le
    _ = Real.exp (-2 * S + Real.log (Real.log P) + Real.log (Real.log Z)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hlP, Real.exp_log hlZ]
      have he : Real.exp (-S) ^ 2 = Real.exp (-2 * S) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [he]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SieveScale.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem coefficientScale_sq_eq {B : ℕ} (hB : 1 < B) :
    coefficientScale B ^ 2 = (B : ℝ) * Real.log (auxiliaryCutoff B) := by
  have hR := auxiliaryRatio_pos hB
  have hpow : (auxiliaryRatio B ^ (1 / 2 : ℝ)) ^ 2 = auxiliaryRatio B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  rw [coefficientScale, mul_pow, hpow]
  have hmul := auxiliaryRatio_mul_log hB
  nlinarith

theorem roughSieveDensity_nonneg (P Z : ℕ) : 0 ≤ roughSieveDensity P Z :=
  prod_nonneg (fun p hp => sub_nonneg.mpr
    (roughSieveRate_bounds P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)

theorem coefficient_sieve_density_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B Z : ℕ, 1 < B → auxiliaryCutoff B ≤ Z →
      δ * B ≤ Real.log Z →
      coefficientScale B * roughSieveDensity (auxiliaryCutoff B) Z ≤ C := by
  obtain ⟨K, hK, hbound⟩ := roughSieveDensity_log_bound hM
  refine ⟨Real.sqrt (K / δ), Real.sqrt_pos.mpr (div_pos hK hδ), ?_⟩
  intro B Z hB hPZ hlog
  have hP : 2 ≤ auxiliaryCutoff B := by
    exact one_lt_pow₀ hB (by decide : (1000 : ℕ) ≠ 0)
  have hb := hbound (auxiliaryCutoff B) Z hP hPZ
  have hδmul := mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (sq_nonneg (roughSieveDensity (auxiliaryCutoff B) Z))
      (Real.log_natCast_nonneg (auxiliaryCutoff B)))
  have hsq : (coefficientScale B * roughSieveDensity (auxiliaryCutoff B) Z) ^ 2 ≤ K / δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_pow, coefficientScale_sq_eq hB]
    nlinarith
  apply (sq_le_sq₀ (mul_nonneg (coefficientScale_nonneg B) (roughSieveDensity_nonneg _ _))
    (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (div_pos hK hδ).le]

noncomputable def sieveCutoff (c : ℝ) (B : ℕ) : ℕ := ⌊Real.exp (c * B)⌋₊

theorem sieveCutoff_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ B : ℕ in atTop, 2 ≤ sieveCutoff c B ∧ auxiliaryCutoff B ≤ sieveCutoff c B ∧
      (c / 2) * B ≤ Real.log (sieveCutoff c B) ∧
      (sieveCutoff c B : ℝ) ≤ Real.exp (c * B) := by
  have hlarge : ∀ᶠ B : ℕ in atTop, 2 ≤ Real.exp ((c / 2) * B) :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < c / 2))).eventually_ge_atTop 2
  have hpoly : ∀ᶠ B : ℕ in atTop, (B : ℝ) ^ 1000 ≤ Real.exp ((c / 2) * B) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 1000 (by linarith : 0 < c / 2)).def
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) 1000),
      abs_of_pos (Real.exp_pos _), one_mul] using hB
  filter_upwards [hlarge, hpoly] with B hlargeB hpolyB
  have hfloor : Real.exp ((c / 2) * B) ≤ (sieveCutoff c B : ℝ) := by
    have heq : Real.exp (c * B) = Real.exp ((c / 2) * B) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h := Nat.lt_floor_add_one (Real.exp (c * B))
    change Real.exp (c * B) < (sieveCutoff c B : ℝ) + 1 at h
    rw [heq] at h
    nlinarith
  refine ⟨?_, ?_, ?_, Nat.floor_le (Real.exp_pos _).le⟩
  · exact_mod_cast hlargeB.trans hfloor
  · have h := hpolyB.trans hfloor
    exact_mod_cast h
  · have h := Real.log_le_log (Real.exp_pos ((c / 2) * B)) hfloor
    simpa only [Real.log_exp] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/ThreeFormSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem real_residue_sum_eq_range {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    (∑ r : ZMod p, f r) = ∑ n ∈ range p, f n := by
  have h := residue_sum_eq_range (fun r => (f r : ℂ))
  exact_mod_cast h

theorem real_residue_double_sum_eq_range {p : ℕ} [NeZero p]
    (f : ZMod p → ZMod p → ℝ) :
    (∑ r : ZMod p, ∑ s : ZMod p, f r s) =
      ∑ m ∈ range p, ∑ n ∈ range p, f m n := by
  rw [real_residue_sum_eq_range]
  apply sum_congr rfl
  intro m _
  exact real_residue_sum_eq_range _

noncomputable def threeFormLocalFactor (p j : ℕ) (t : ℝ) : ℝ :=
  (∑ b ∈ range p, ∑ c ∈ range p,
    residueWeight t 0 (b : ZMod p) * residueWeight t 0 (c : ZMod p) *
      residueWeight t 0 ((b : ZMod p) + j * c)) / (p : ℝ) ^ 2

theorem threeFormLocalFactor_eq_mean {p : ℕ} [NeZero p] (j : ℕ) (t : ℝ) :
    threeFormLocalFactor p j t = threeFormResidueMean (j : ZMod p) t := by
  unfold threeFormLocalFactor threeFormResidueMean
  rw [real_residue_double_sum_eq_range]

theorem threeFormLocalFactor_nonneg (p j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ threeFormLocalFactor p j t := by
  unfold threeFormLocalFactor
  exact div_nonneg (sum_nonneg (fun b _ => sum_nonneg (fun c _ =>
    mul_nonneg (mul_nonneg (residueWeight_nonneg _ _ ht) (residueWeight_nonneg _ _ ht))
      (residueWeight_nonneg _ _ ht)))) (sq_nonneg _)

open Classical in
theorem three_form_local_product_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (θ : ℕ → ℝ) (hθ : ∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) {j : ℕ} (hj : j ≠ 0) :
    (∏ p ∈ P, threeFormLocalFactor p j (θ p)) ≤
      (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 3 * singularFactor 24 j := by
  have hlocal (p : ℕ) (hp : p ∈ P) : threeFormLocalFactor p j (θ p) ≤
      (1 - (1 - θ p) / p) ^ 3 * (if p ∣ j then 1 + 24 / (p : ℝ) else 1) := by
    let : Fact p.Prime := ⟨hP p hp⟩
    rw [threeFormLocalFactor_eq_mean]
    simpa only [ZMod.natCast_eq_zero_iff] using
      threeFormResidueMean_bound (j : ZMod p) (hθ p hp).1 (hθ p hp).2
  have hs (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 - (1 - θ p) / p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_le
    have hp0 : (0 : ℝ) < p := by linarith
    apply sub_nonneg.mpr
    apply (div_le_one hp0).mpr
    linarith [(hθ p hp).1]
  have hexcept : (∏ p ∈ P, if p ∣ j then 1 + 24 / (p : ℝ) else 1) ≤
      singularFactor 24 j := by
    rw [← prod_filter]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hj
    · intro p _
      positivity
    · intro p _ _
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∏ p ∈ P, (1 - (1 - θ p) / p) ^ 3 *
        (if p ∣ j then 1 + 24 / (p : ℝ) else 1) :=
      prod_le_prod₀ (fun p hp => threeFormLocalFactor_nonneg p j (hθ p hp).1) hlocal
    _ = (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 3 *
        ∏ p ∈ P, if p ∣ j then 1 + 24 / (p : ℝ) else 1 := by
      rw [prod_mul_distrib, prod_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexcept (pow_nonneg (prod_nonneg hs) _)

noncomputable def threeFormSieveWeight (P : Finset ℕ) (θ : ℕ → ℝ) (j b c : ℕ) : ℝ :=
  ∏ p ∈ P, residueWeight (θ p) 0 (b : ZMod p) * residueWeight (θ p) 0 (c : ZMod p) *
    residueWeight (θ p) 0 ((b : ZMod p) + j * c)


theorem three_form_rectangle_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (θ : ℕ → ℝ)
      (j u v w x Z : ℕ), j ≠ 0 → u ≤ v → w ≤ x → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 6 ≤ p) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ b ∈ Ico u v, ∑ c ∈ Ico w x, threeFormSieveWeight P θ j b c) ≤
        C * ((v : ℝ) - u) * ((x : ℝ) - w) *
          (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 3 * singularFactor 24 j +
        2 * (((v : ℝ) - u) + ((x : ℝ) - w) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := affine_rectangle_sieve hFord hM (by norm_num : 0 < (3 : ℕ))
  refine ⟨C, hC, ?_⟩
  intro P θ j u v w x Z hj huv hwx hZ hP hθ
  classical
  let a : (p : P) → Fin 3 → ZMod p.val := fun _ => ![1, 0, 1]
  let b : (p : P) → Fin 3 → ZMod p.val := fun _ => ![0, 1, j]
  let c : (p : P) → Fin 3 → ZMod p.val := fun _ => ![0, 0, 0]
  let t : P → Fin 3 → ℝ := fun p _ => θ p.val
  have hproper (p : P) (i : Fin 3) : a p i ≠ 0 ∨ b p i ≠ 0 := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    fin_cases i <;> simp [a, b]
  have heq (p : P) (r s : ZMod p.val) :
      affineFormWeight (a p) (b p) (c p) (t p) r s =
        residueWeight (θ p.val) 0 r * residueWeight (θ p.val) 0 s *
          residueWeight (θ p.val) 0 (r + j * s) := by
    simp [affineFormWeight, a, b, c, t, Fin.prod_univ_succ, residueWeight, mul_assoc]
    split_ifs <;> rfl
  have hh := hbound P a b c t u v w x Z huv hwx hZ hP hproper (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hweight (r s : ℕ) : (∏ p : P, residueWeight (θ p.val) 0 (r : ZMod p.val) *
      residueWeight (θ p.val) 0 (s : ZMod p.val) *
        residueWeight (θ p.val) 0 ((r : ZMod p.val) + j * s)) = threeFormSieveWeight P θ j r s :=
    P.prod_coe_sort (fun p : ℕ => residueWeight (θ p) 0 (r : ZMod p) *
      residueWeight (θ p) 0 (s : ZMod p) * residueWeight (θ p) 0 ((r : ZMod p) + j * s))
  simp_rw [hweight] at hh
  change _ ≤ C * ((v : ℝ) - u) * ((x : ℝ) - w) *
    (∏ p : P, threeFormLocalFactor p.val j (θ p.val)) + _ at hh
  rw [P.prod_coe_sort (fun p : ℕ => threeFormLocalFactor p j (θ p))] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  have hprod := three_form_local_product_bound P (fun p hp => (hP p hp).1) θ hθ hj
  have harea : 0 ≤ C * ((v : ℝ) - u) * ((x : ℝ) - w) := by
    apply mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))
      (sub_nonneg.mpr (by exact_mod_cast hwx))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod harea

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/CoefficientSieveMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def sievedCoefficientWeight (P Z n : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes Z, residueWeight (roughSieveTheta P p) 0 (n : ZMod p)

theorem sievedCoefficientWeight_nonneg (P Z n : ℕ) : 0 ≤ sievedCoefficientWeight P Z n :=
  prod_nonneg (fun p _ => residueWeight_nonneg _ _ (roughSieveTheta_bounds P p).1)

theorem roughSquarefreeWeight_le_sieved (P Z n : ℕ) :
    roughSquarefreeWeight (Nat.primesLE P) (1 / 2) n ≤ sievedCoefficientWeight P Z n := by
  classical
  by_cases hd : Disjoint n.primeFactors (Nat.primesLE P)
  · by_cases hsq : Squarefree n
    · have hcard : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors, p) :=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _ := primeProduct_cardFactors _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p : ℕ) (hp : p ∈ sievePrimes Z) :
          residueWeight (roughSieveTheta P p) 0 (n : ZMod p) =
            if p ∣ n then (1 / 2 : ℝ) else 1 := by
        have hpprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn : p ∣ n
        · have hpP : ¬ p ≤ P := by
            intro h
            exact disjoint_left.mp hd (hpprime.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h, hpprime⟩)
          simp [residueWeight, ZMod.natCast_eq_zero_iff, hpn, roughSieveTheta, hpP]
        · simp [residueWeight, ZMod.natCast_eq_zero_iff, hpn]
      have hsub : (sievePrimes Z).filter (fun p => p ∣ n) ⊆ n.primeFactors := by
        intro p hp
        have hmem := mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have hsieve : sievedCoefficientWeight P Z n =
          (1 / 2 : ℝ) ^ ((sievePrimes Z).filter (fun p => p ∣ n)).card := by
        unfold sievedCoefficientWeight
        simp_rw [prod_congr rfl heq, ← prod_filter]
        simp
      rw [roughSquarefreeWeight, ArithmeticFunction.coe_mk, ite_eq_left hd,
        squarefreeWeight, ArithmeticFunction.coe_mk, ite_eq_left hsq, hcard, hsieve]
      exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (card_le_card hsub)
    · simpa [roughSquarefreeWeight, squarefreeWeight, hd, hsq] using sievedCoefficientWeight_nonneg P Z n
  · simpa [roughSquarefreeWeight, hd] using sievedCoefficientWeight_nonneg P Z n

theorem coefficientWeight_le_sieved (B Z n : ℕ) :
    coefficientWeight B n ≤ coefficientScale B * sievedCoefficientWeight (auxiliaryCutoff B) Z n :=
  mul_le_mul_of_nonneg_left (roughSquarefreeWeight_le_sieved _ _ _) (coefficientScale_nonneg B)

theorem coefficient_triple_le_sieved (B Z j b c : ℕ) :
    coefficientWeight B b * coefficientWeight B c * coefficientWeight B (b + j * c) ≤
      coefficientScale B ^ 3 *
        threeFormSieveWeight (sievePrimes Z) (roughSieveTheta (auxiliaryCutoff B)) j b c := by
  have h := mul_le_mul
    (mul_le_mul (coefficientWeight_le_sieved B Z b) (coefficientWeight_le_sieved B Z c)
      (coefficientWeight_nonneg B c)
      (mul_nonneg (coefficientScale_nonneg B) (sievedCoefficientWeight_nonneg _ _ _)))
    (coefficientWeight_le_sieved B Z (b + j * c)) (coefficientWeight_nonneg B (b + j * c))
    (mul_nonneg (mul_nonneg (coefficientScale_nonneg B) (sievedCoefficientWeight_nonneg _ _ _))
      (mul_nonneg (coefficientScale_nonneg B) (sievedCoefficientWeight_nonneg _ _ _)))
  apply h.trans_eq
  simp only [sievedCoefficientWeight, threeFormSieveWeight, Nat.cast_add, Nat.cast_mul,
    prod_mul_distrib]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RegularPrimeSets.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def auxiliaryLogLength (B : ℕ) : ℝ := Real.log (auxiliaryRatio B)

noncomputable def primePrefix (B : ℕ) (g : ℝ) (S : Finset ℕ) : Finset ℕ :=
  if g < 1 then S.filter (fun p : ℕ => Real.log p ≤ (B : ℝ) ^ g) else S

noncomputable def primeTailEndpoint (B i : ℕ) : ℝ :=
  (2 : ℝ) ^ i * Real.log (auxiliaryCutoff B)


def RegularPrimeSet (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ Icc 1 L, (((i : ℝ) / L) / 2 - τ) * auxiliaryLogLength B ≤
      (primePrefix B ((i : ℝ) / L) S).card ∧
    ((primePrefix B ((i : ℝ) / L) S).card : ℝ) ≤
      (((i : ℝ) / L) / 2 + τ) * auxiliaryLogLength B) ∧
  (∀ i : ℕ, (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C ≤
    ((S.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ))

noncomputable def coefficientPrimeSet (B n : ℕ) : Finset ℕ :=
  (auxiliaryPrimes B).filter (fun p => p ∣ n)

noncomputable def residueBaseWeight (B : ℕ) (S : Finset ℕ) : ℝ :=
  auxiliaryRatio B ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ S.card

open Classical in
noncomputable def regularResidueWeight (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : ℝ :=
  if RegularPrimeSet B L τ C S then residueBaseWeight B S else 0

open Classical in
noncomputable def regularCoefficientWeight (B L : ℕ) (τ C : ℝ) (n : ℕ) : ℝ :=
  if RegularPrimeSet B L τ C (coefficientPrimeSet B n) then coefficientWeight B n else 0

theorem RegularPrimeSet.total_lower {B L : ℕ} {τ C : ℝ} {S : Finset ℕ}
    (h : RegularPrimeSet B L τ C S) (hL : 1 ≤ L) :
    (1 / 2 - τ) * auxiliaryLogLength B ≤ (S.card : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  simpa only [div_self hL0, primePrefix, lt_self_iff_false, ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL, le_rfl⟩)).1

theorem residueBaseWeight_le_of_count {B : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hB : 1 < B) (hS : (1 / 2 - τ) * auxiliaryLogLength B ≤ (S.card : ℝ)) :
    residueBaseWeight B S ≤ auxiliaryRatio B ^ weightExponent τ := by
  have hR := auxiliaryRatio_pos hB
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have he : (1 / 2 : ℝ) ^ S.card = Real.exp (-Real.log 2 * (S.card : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), hlog]
  rw [residueBaseWeight, he, Real.rpow_def_of_pos hR, ← Real.exp_add,
    Real.rpow_def_of_pos hR]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hS (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  dsimp [auxiliaryLogLength, weightExponent, weightBaseExponent] at *
  nlinarith

theorem regularResidueWeight_nonneg (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) :
    0 ≤ regularResidueWeight B L τ C S := by
  unfold regularResidueWeight residueBaseWeight
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold auxiliaryRatio; positivity) _) (by positivity)
  · rfl

theorem regularCoefficientWeight_nonneg (B L : ℕ) (τ C : ℝ) (n : ℕ) :
    0 ≤ regularCoefficientWeight B L τ C n := by
  unfold regularCoefficientWeight
  split_ifs
  · exact coefficientWeight_nonneg _ _
  · rfl

theorem coefficientWeight_le_residueBaseWeight {B n : ℕ} (hn : n ≠ 0) :
    coefficientWeight B n ≤ Real.log (auxiliaryCutoff B) * residueBaseWeight B (coefficientPrimeSet B n) := by
  classical
  have hs0 : 0 ≤ coefficientScale B := coefficientScale_nonneg B
  have hright : 0 ≤ Real.log (auxiliaryCutoff B) * residueBaseWeight B (coefficientPrimeSet B n) := by
    exact mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by unfold auxiliaryRatio; positivity) _) (by positivity))
  by_cases hd : Disjoint n.primeFactors (Nat.primesLE (auxiliaryCutoff B))
  · by_cases hsq : Squarefree n
    · have hcard : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors, p) :=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _ := primeProduct_cardFactors _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have hsub : coefficientPrimeSet B n ⊆ n.primeFactors := by
        intro p hp
        obtain ⟨hpP, hpn⟩ := mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).2.mem_primeFactors hpn hn
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (card_le_card hsub)
      simpa only [coefficientWeight, roughSquarefreeWeight, ArithmeticFunction.coe_mk,
        ite_eq_left hd, squarefreeWeight, ite_eq_left hsq, hcard, residueBaseWeight,
        coefficientScale, mul_assoc] using mul_le_mul_of_nonneg_left hpow hs0
    · simpa [coefficientWeight, roughSquarefreeWeight, squarefreeWeight, hd, hsq] using hright
  · simpa [coefficientWeight, roughSquarefreeWeight, hd] using hright


theorem coefficientPrimeSet_eq_inter {B n : ℕ} (hn : n ≠ 0) :
    coefficientPrimeSet B n = n.primeFactors ∩ auxiliaryPrimes B := by
  classical
  ext p
  simp only [coefficientPrimeSet, mem_filter, mem_inter]
  constructor
  · rintro ⟨hp, hpn⟩
    exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.mem_primeFactors hpn hn, hp⟩
  · rintro ⟨hp, hP⟩
    exact ⟨hP, (Nat.mem_primeFactors.mp hp).2.1⟩

theorem primePrefix_inter (B : ℕ) (g : ℝ) (S T : Finset ℕ) :
    primePrefix B g (S ∩ T) = S ∩ primePrefix B g T := by
  classical
  unfold primePrefix
  split_ifs
  · ext p
    simp only [mem_filter, mem_inter]
    tauto
  · rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/MixedThreeFormSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def mixedThreeFormLocalFactor (p j : ℕ) (t u v : ℝ) : ℝ :=
  (∑ b ∈ range p, ∑ c ∈ range p,
    residueWeight t 0 (b : ZMod p) * residueWeight u 0 (c : ZMod p) *
      residueWeight v 0 ((b : ZMod p) + j * c)) / (p : ℝ) ^ 2

theorem mixedThreeFormLocalFactor_eq {p : ℕ} [NeZero p] (j : ℕ) (t u v : ℝ) :
    mixedThreeFormLocalFactor p j t u v = mixedThreeFormMean (j : ZMod p) t u v := by
  unfold mixedThreeFormLocalFactor mixedThreeFormMean
  rw [real_residue_double_sum_eq_range]

theorem mixedThreeFormLocalFactor_nonneg (p j : ℕ) {t u v : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ mixedThreeFormLocalFactor p j t u v := by
  unfold mixedThreeFormLocalFactor
  exact div_nonneg (sum_nonneg (fun _b _ => sum_nonneg (fun _c _ =>
    mul_nonneg (mul_nonneg (residueWeight_nonneg _ _ ht) (residueWeight_nonneg _ _ hu))
      (residueWeight_nonneg _ _ hv)))) (sq_nonneg _)

open Classical in
theorem mixed_three_form_local_product_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (t u v : ℕ → ℝ) (ht : ∀ p ∈ P, 0 ≤ t p ∧ t p ≤ 1)
    (hu : ∀ p ∈ P, 0 ≤ u p ∧ u p ≤ 1) (hv : ∀ p ∈ P, 0 ≤ v p ∧ v p ≤ 1)
    {j : ℕ} (hj : j ≠ 0) :
    (∏ p ∈ P, mixedThreeFormLocalFactor p j (t p) (u p) (v p)) ≤
      (∏ p ∈ P, (1 - (1 - t p) / p)) * (∏ p ∈ P, (1 - (1 - u p) / p)) *
        (∏ p ∈ P, (1 - (1 - v p) / p)) * singularFactor 24 j := by
  have hlocal (p : ℕ) (hp : p ∈ P) : mixedThreeFormLocalFactor p j (t p) (u p) (v p) ≤
      (1 - (1 - t p) / p) * (1 - (1 - u p) / p) * (1 - (1 - v p) / p) *
        (if p ∣ j then 1 + 24 / (p : ℝ) else 1) := by
    let : Fact p.Prime := ⟨hP p hp⟩
    rw [mixedThreeFormLocalFactor_eq]
    simpa only [ZMod.natCast_eq_zero_iff] using mixedThreeFormMean_bound (j : ZMod p)
      (ht p hp).1 (ht p hp).2 (hu p hp).1 (hu p hp).2 (hv p hp).1 (hv p hp).2
  have hs (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (p : ℕ) (hp : p ∈ P) :
      0 ≤ 1 - (1 - f p) / p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_le
    have hp0 : (0 : ℝ) < p := by linarith
    apply sub_nonneg.mpr
    apply (div_le_one hp0).mpr
    linarith [hf p hp]
  have hexcept : (∏ p ∈ P, if p ∣ j then 1 + 24 / (p : ℝ) else 1) ≤ singularFactor 24 j := by
    rw [← prod_filter]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hj
    · intros; positivity
    · intro p _ _
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∏ p ∈ P, (1 - (1 - t p) / p) * (1 - (1 - u p) / p) * (1 - (1 - v p) / p) *
        (if p ∣ j then 1 + 24 / (p : ℝ) else 1) := prod_le_prod₀
      (fun p hp => mixedThreeFormLocalFactor_nonneg p j (ht p hp).1 (hu p hp).1 (hv p hp).1) hlocal
    _ = (∏ p ∈ P, (1 - (1 - t p) / p)) * (∏ p ∈ P, (1 - (1 - u p) / p)) *
        (∏ p ∈ P, (1 - (1 - v p) / p)) * ∏ p ∈ P, if p ∣ j then 1 + 24 / (p : ℝ) else 1 := by
      simp only [prod_mul_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexcept
      (mul_nonneg (mul_nonneg (prod_nonneg (hs t (fun p hp => (ht p hp).1)))
        (prod_nonneg (hs u (fun p hp => (hu p hp).1))))
          (prod_nonneg (hs v (fun p hp => (hv p hp).1))))

noncomputable def mixedThreeFormSieveWeight (P : Finset ℕ) (t u v : ℕ → ℝ) (j b c : ℕ) : ℝ :=
  ∏ p ∈ P, residueWeight (t p) 0 (b : ZMod p) * residueWeight (u p) 0 (c : ZMod p) *
    residueWeight (v p) 0 ((b : ZMod p) + j * c)

theorem mixed_three_form_rectangle_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (t u v : ℕ → ℝ)
      (j l₁ r₁ l₂ r₂ Z : ℕ), j ≠ 0 → l₁ ≤ r₁ → l₂ ≤ r₂ → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 6 ≤ p) →
      (∀ p ∈ P, 0 ≤ t p ∧ t p ≤ 1) →
      (∀ p ∈ P, 0 ≤ u p ∧ u p ≤ 1) →
      (∀ p ∈ P, 0 ≤ v p ∧ v p ≤ 1) →
      (∑ b ∈ Ico l₁ r₁, ∑ c ∈ Ico l₂ r₂, mixedThreeFormSieveWeight P t u v j b c) ≤
        C * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) *
          ((∏ p ∈ P, (1 - (1 - t p) / p)) * (∏ p ∈ P, (1 - (1 - u p) / p)) *
            (∏ p ∈ P, (1 - (1 - v p) / p))) * singularFactor 24 j +
          2 * (((r₁ : ℝ) - l₁) + ((r₂ : ℝ) - l₂) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := affine_rectangle_sieve hFord hM (by norm_num : 0 < (3 : ℕ))
  refine ⟨C, hC, ?_⟩
  intro P t u v j l₁ r₁ l₂ r₂ Z hj hI hJ hZ hP ht hu hv
  classical
  let a : (p : P) → Fin 3 → ZMod p.val := fun _ => ![1, 0, 1]
  let b : (p : P) → Fin 3 → ZMod p.val := fun _ => ![0, 1, j]
  let c : (p : P) → Fin 3 → ZMod p.val := fun _ => ![0, 0, 0]
  let θ : P → Fin 3 → ℝ := fun p => ![t p.val, u p.val, v p.val]
  have hproper (p : P) (i : Fin 3) : a p i ≠ 0 ∨ b p i ≠ 0 := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    fin_cases i <;> simp [a, b]
  have hθ (p : P) (i : Fin 3) : 0 ≤ θ p i ∧ θ p i ≤ 1 := by
    fin_cases i
    · exact ht p.val p.property
    · exact hu p.val p.property
    · exact hv p.val p.property
  have heq (p : P) (r s : ZMod p.val) :
      affineFormWeight (a p) (b p) (c p) (θ p) r s =
        residueWeight (t p.val) 0 r * residueWeight (u p.val) 0 s *
          residueWeight (v p.val) 0 (r + j * s) := by
    simp [affineFormWeight, a, b, c, θ, Fin.prod_univ_succ, residueWeight, mul_assoc]
    split_ifs <;> rfl
  have hh := hbound P a b c θ l₁ r₁ l₂ r₂ Z hI hJ hZ hP hproper hθ
  simp_rw [heq] at hh
  have hweight (r s : ℕ) : (∏ p : P, residueWeight (t p.val) 0 (r : ZMod p.val) *
      residueWeight (u p.val) 0 (s : ZMod p.val) *
        residueWeight (v p.val) 0 ((r : ZMod p.val) + j * s)) = mixedThreeFormSieveWeight P t u v j r s :=
    P.prod_coe_sort (fun p : ℕ => residueWeight (t p) 0 (r : ZMod p) *
      residueWeight (u p) 0 (s : ZMod p) * residueWeight (v p) 0 ((r : ZMod p) + j * s))
  simp_rw [hweight] at hh
  change _ ≤ C * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) *
    (∏ p : P, mixedThreeFormLocalFactor p.val j (t p.val) (u p.val) (v p.val)) + _ at hh
  rw [P.prod_coe_sort (fun p : ℕ => mixedThreeFormLocalFactor p j (t p) (u p) (v p))] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  have hprod := mixed_three_form_local_product_bound P (fun p hp => (hP p hp).1) t u v ht hu hv hj
  have harea : 0 ≤ C * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) :=
    mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast hI)))
      (sub_nonneg.mpr (by exact_mod_cast hJ))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod harea

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughResidueHarmonic.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def roughResidueWeight {q : ℕ} (r : ZMod q)
    (E : Finset ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  if (n : ZMod q) = r then roughSquarefreeWeight E z n else 0

theorem finiteCountingFunction_roughResidue {q : ℕ} (r : ZMod q)
    (E : Finset ℕ) (z t : ℝ) :
    finiteCountingFunction (roughResidueWeight r E z) t = roughResidueSummatory r E z t := by
  unfold finiteCountingFunction roughResidueSummatory progressionSum roughResidueWeight
  rw [← Ioc_insert_left (Nat.zero_le ⌊t⌋₊), sum_insert left_notMem_Ioc]
  simp

theorem rough_residue_harmonic_interval_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z D : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) (hD : 0 ≤ D) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ a b : ℝ,
        9 ≤ a → a ≤ b → (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log a →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ r : (ZMod q)ˣ,
        |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
            roughResidueWeight (r : ZMod q) (Nat.primesLE (auxiliaryCutoff B)) z n / (n : ℝ)) -
          (∫ t in a..b, roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) z H
            (Real.log t) / t) / q.totient| ≤
          K * (B : ℝ) ^ (-D) * (2 + Real.log (b / a)) := by
  obtain ⟨c, hc0, hcpos, H, K, hK, hbound⟩ := roughResidueSummatory_expansion hSD hSW hM hz hD
  refine ⟨c, hc0, hcpos, H, K, hK, ?_⟩
  filter_upwards [hbound] with B hB
  intro a b ha hab hlog q _ hq r
  have ha0 : 0 < a := by linarith
  let E := Nat.primesLE (auxiliaryCutoff B)
  let F := fun t : ℝ => (t * ∑ j ∈ range (H + 1),
    roughCoefficient c E z j * (Real.log t) ^ (z - 1 - j)) / (q.totient : ℝ)
  let M := fun t : ℝ => roughDensityPolynomial c E z H (Real.log t) / (q.totient : ℝ)
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt F (M t) t :=
    (hasDerivAt_logarithmic_model c E z H (by linarith [ht.1])).div_const _
  have hFc : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hMc : ContinuousOn M (Set.Icc a b) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact (((roughDensityPolynomial_continuousAt c E z H (Real.log_pos ht1)).comp
      (Real.continuousAt_log (by linarith : t ≠ 0))).div_const _).continuousWithinAt
  have herr : ∀ t ∈ Set.Icc a b,
      |finiteCountingFunction (roughResidueWeight (r : ZMod q) E z) t - F t| ≤
        (K * (B : ℝ) ^ (-D)) * t := by
    intro t ht
    have hlogt : (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log t :=
      hlog.trans (Real.log_le_log ha0 ht.1)
    simpa only [finiteCountingFunction_roughResidue, F, E, mul_assoc, mul_left_comm, mul_comm] using
      hB t hlogt (ha.trans ht.1) q hq r
  have h := harmonic_counting_error_le (roughResidueWeight (r : ZMod q) E z) F ha0 hab hFc herr
  rw [← harmonic_model_integral F M ha0 hab hd hMc] at h
  have hint : (∫ t in a..b, M t / t) =
      (∫ t in a..b, roughDensityPolynomial c E z H (Real.log t) / t) / q.totient := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [M]
    ring
  rw [hint] at h
  exact h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeProductResidueInterval.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in
theorem sum_roughResidueWeight_div {q : ℕ} (S : Finset ℕ) (r : ZMod q)
    (E : Finset ℕ) (z : ℝ) :
    (∑ n ∈ S.filter (fun (n : ℕ) => (n : ZMod q) = r), roughSquarefreeWeight E z n / (n : ℝ)) =
      ∑ n ∈ S, roughResidueWeight r E z n / (n : ℝ) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h : (n : ZMod q) = r <;> simp [roughResidueWeight, h]

open Classical in
theorem primeProduct_residue_interval_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z D : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) (hD : 0 ≤ D) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ a b : ℝ,
        9 ≤ a → a ≤ b → b ≤ auxiliaryUpper B →
        (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log a →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ r : (ZMod q)ˣ,
        |(∑ n ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (n : ℕ) => (n : ZMod q) = (r : ZMod q)),
            primeProductMass (auxiliaryPrimes B) z n) -
          primeNormalizer (auxiliaryPrimes B) z *
            (∫ t in a..b, roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) z H
              (Real.log t) / t) / q.totient| ≤
          z ^ 2 / (auxiliaryCutoff B : ℝ) +
            K * (B : ℝ) ^ (-D) * (2 + Real.log (b / a)) := by
  obtain ⟨c, hc0, hcpos, H, K, hK, hrough⟩ := rough_residue_harmonic_interval_law hSD hSW hM hz hD
  have hz0 : 0 ≤ z := by rcases hz with rfl | rfl <;> norm_num
  have hz1 : z ≤ 1 := by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c, hc0, hcpos, H, K, hK, ?_⟩
  filter_upwards [hrough, eventually_gt_atTop 0] with B hB hB0
  intro a b ha hab hb hlog q _ hq r
  have hb0 : 0 ≤ b := by linarith
  have hcut : auxiliaryCutoff B ≠ 0 := pow_ne_zero 1000 (Nat.ne_of_gt hB0)
  have hmass := primeProductMass_harmonic_error (U := auxiliaryUpper B) hcut hz0 hz1
    ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => (n : ZMod q) = (r : ZMod q))) (fun n hn =>
      ((by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).2 : (n : ℝ) ≤ ⌊b⌋₊).trans
        (Nat.floor_le hb0)).trans hb)
  rw [sum_roughResidueWeight_div] at hmass
  have hQ := primeNormalizer_bounds (auxiliaryPrimes B) (auxiliaryPrimes_prime B) hz0 hz1
  have hweighted : |primeNormalizer (auxiliaryPrimes B) z *
      ((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
          roughResidueWeight (r : ZMod q) (Nat.primesLE (auxiliaryCutoff B)) z n / (n : ℝ)) -
        (∫ t in a..b, roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) z H
          (Real.log t) / t) / q.totient)| ≤
      K * (B : ℝ) ^ (-D) * (2 + Real.log (b / a)) := by
    rw [abs_mul, abs_of_nonneg hQ.1]
    simpa only [one_mul] using mul_le_mul hQ.2 (hB a b ha hab hlog q hq r)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  calc
    _ = |((∑ n ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (n : ℕ) => (n : ZMod q) = (r : ZMod q)),
          primeProductMass (auxiliaryPrimes B) z n) - primeNormalizer (auxiliaryPrimes B) z *
            ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
              roughResidueWeight (r : ZMod q) (Nat.primesLE (auxiliaryCutoff B)) z n / (n : ℝ)) +
        primeNormalizer (auxiliaryPrimes B) z *
          ((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
              roughResidueWeight (r : ZMod q) (Nat.primesLE (auxiliaryCutoff B)) z n / (n : ℝ)) -
            (∫ t in a..b, roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) z H
              (Real.log t) / t) / q.totient)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hmass hweighted)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeProductResidueLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in

theorem primeProduct_residue_log_interval_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ a b : ℝ,
        0 < a → a ≤ b → b ≤ 4 →
        9 ≤ Real.exp (B * a) → (B : ℝ) ^ (89 / 100 : ℝ) ≤ B * a →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ r : (ZMod q)ˣ,
        |(∑ n ∈ (Ioc ⌊Real.exp (B * a)⌋₊ ⌊Real.exp (B * b)⌋₊).filter (fun (n : ℕ) => (n : ZMod q) = (r : ZMod q)),
            primeProductMass (auxiliaryPrimes B) z n) -
          (∫ s in a..b, scaledRoughDensity c z H B s) / q.totient| ≤
          z ^ 2 / (auxiliaryCutoff B : ℝ) + K * (B : ℝ) ^ (-D) * (2 + B * (b - a)) := by
  obtain ⟨c, hc0, hcpos, H, K, hK, hbound⟩ := primeProduct_residue_interval_law hSD hSW hM hz hD
  refine ⟨c, hc0, hcpos, H, K, hK, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop 0] with B hB hB0
  intro a b ha hab hb hsize hscale q _ hq r
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB0
  have hexp : Real.exp (B * a) ≤ Real.exp (B * b) := Real.exp_le_exp.mpr (by nlinarith)
  have hupper : Real.exp (B * b) ≤ auxiliaryUpper B := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h := hB (Real.exp (B * a)) (Real.exp (B * b)) hsize hexp hupper
    (by simpa only [Real.log_exp] using hscale) q hq r
  rw [← scaledRoughDensity_integral c z H B hB0 ha hab] at h
  have hlog : Real.log (Real.exp (B * b) / Real.exp (B * a)) = B * (b - a) := by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  simpa only [hlog] using h

open Classical in

theorem primeProduct_residue_local_interval_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ a b : ℝ,
        (B : ℝ) ^ (-(1 / 10 : ℝ)) ≤ a → a ≤ b → b ≤ 16 / 5 →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ r : (ZMod q)ˣ,
        |(∑ n ∈ (Ioc ⌊Real.exp (B * a)⌋₊ ⌊Real.exp (B * b)⌋₊).filter (fun (n : ℕ) => (n : ZMod q) = (r : ZMod q)),
            primeProductMass (auxiliaryPrimes B) z n) -
          (∫ s in a..b, scaledRoughDensity c z H B s) / q.totient| ≤ C * (B : ℝ) ^ (-(80 : ℝ)) := by
  obtain ⟨c, hc0, hcpos, H, K, hK, hbound⟩ := primeProduct_residue_log_interval_law hSD hSW hM hz (by norm_num : (0 : ℝ) ≤ 81)
  refine ⟨c, hc0, hcpos, H, 1 + 6 * K, by positivity, ?_⟩
  have hlarge : ∀ᶠ B : ℕ in atTop, (9 : ℝ) ≤ (B : ℝ) ^ (9 / 10 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 9)
  filter_upwards [hbound, hlarge, eventually_ge_atTop 1] with B hB hlargeB hB1
  intro a b ha hab hb q _ hq r
  have hBreal : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨ha0, hsize, hscale⟩ := auxiliary_log_endpoint_conditions hB1 ha hlargeB
  have h := hB a b ha0 hab (by linarith) hsize hscale q hq r
  have hzsq : z ^ 2 ≤ 1 := by rcases hz with rfl | rfl <;> norm_num
  have htail : z ^ 2 / (auxiliaryCutoff B : ℝ) ≤ (B : ℝ) ^ (-(80 : ℝ)) := by
    calc
      _ ≤ 1 / (auxiliaryCutoff B : ℝ) :=
        div_le_div_of_nonneg_right hzsq (by positivity)
      _ = (B : ℝ) ^ (-(1000 : ℝ)) := by
        rw [Real.rpow_neg hB0.le]
        norm_num [auxiliaryCutoff]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hBreal (by norm_num)
  have hlen : 2 + (B : ℝ) * (b - a) ≤ 6 * B := by nlinarith
  have hpoly : K * (B : ℝ) ^ (-(81 : ℝ)) * (2 + (B : ℝ) * (b - a)) ≤
      6 * K * (B : ℝ) ^ (-(80 : ℝ)) := by
    calc
      _ ≤ K * (B : ℝ) ^ (-(81 : ℝ)) * (6 * B) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = _ := by
        have heq : (B : ℝ) ^ (-(81 : ℝ)) * B = (B : ℝ) ^ (-(80 : ℝ)) := by
          rw [show (-(80 : ℝ)) = -81 + 1 by norm_num, Real.rpow_add hB0, Real.rpow_one]
        nlinarith [heq]
  calc
    _ ≤ z ^ 2 / (auxiliaryCutoff B : ℝ) +
        K * (B : ℝ) ^ (-(81 : ℝ)) * (2 + B * (b - a)) := h
    _ ≤ (B : ℝ) ^ (-(80 : ℝ)) + 6 * K * (B : ℝ) ^ (-(80 : ℝ)) := add_le_add htail hpoly
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/TotientLogBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

theorem totient_eq_prime_product_real (q : ℕ) :
    (q.totient : ℝ) = q*∏ p ∈ q.primeFactors, (1-1/(p : ℝ)) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,Rat.cast_inv,one_div] using h

theorem totient_log_bound (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ q : ℕ,
      0 < q → q ≤ B^15 → (q : ℝ) ≤ K*Real.log B*q.totient := by
  let κ := Real.exp (-Real.eulerMascheroniConstant)/2
  have hκ : 0 < κ := half_pos (Real.exp_pos _)
  have hlim := hMP.comp ((tendsto_pow_atTop (by decide : (15 : ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop)
  have hsmall := hlim.eventually (eventually_ge_nhds (show κ < Real.exp (-Real.eulerMascheroniConstant) by
    dsimp [κ]; linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]))
  refine ⟨15/κ,by positivity,?_⟩
  filter_upwards [hsmall,eventually_ge_atTop 2] with B hproduct hB
  intro q hq hqB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hlog : 0 ≤ Real.log ((B : ℝ)^15) := Real.log_nonneg (one_le_pow₀ hB1)
  have hset : q.primeFactors ⊆ Nat.primesLE (B^15) := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hqB,Nat.prime_of_mem_primeFactors hp⟩
  have hprod : (∏ p ∈ Nat.primesLE (B^15), (1-1/(p : ℝ))) ≤
      ∏ p ∈ q.primeFactors, (1-1/(p : ℝ)) := by
    apply prod_le_prod_of_subset_of_le_one₀ hset
    · intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have hprod' : κ ≤ Real.log ((B : ℝ)^15)*
      ∏ p ∈ Nat.primesLE (B^15), (1-1/(p : ℝ)) := by
    simpa only [Function.comp_def,← Nat.cast_pow,Nat.floor_natCast,← primesLE_eq_filter] using hproduct
  have hh := hprod'.trans (mul_le_mul_of_nonneg_left hprod hlog)
  have hh' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have hh'' : (q : ℝ)*κ ≤ (15*Real.log B)*q.totient := by
    refine hh'.trans_eq ?_
    rw [totient_eq_prime_product_real,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  calc
    _ ≤ ((15*Real.log B)*q.totient)/κ := (le_div_iff₀ hκ).mpr hh''
    _ = _ := by ring

theorem majorArc_totient_power (hMP : PublishedInputs.PrimeProductMertensInput)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ B^15 →
      (B : ℝ)^(2/5 : ℝ) ≤ q →
      1/(q.totient : ℝ) ≤ (B : ℝ)^(-2/5+ε) := by
  obtain ⟨K,hK,hbound⟩ := totient_log_bound hMP
  have hlim := ((log_power_div_power_tendsto_zero 1 hε).const_mul K).comp
    tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlim
  filter_upwards [hbound,hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hboundB hsmall hB
  intro q hq hqB hqlo
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hlogpower : K*Real.log B ≤ (B : ℝ)^ε := by
    apply (div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
    simpa only [Function.comp_def,Real.rpow_one,mul_div_assoc] using hsmall
  have hφ : 1/(q.totient : ℝ) ≤ K*Real.log B/q := by
    apply (div_le_div_iff₀ hφ0 hq0).mpr
    simpa only [one_mul] using hboundB q hq hqB
  calc
    _ ≤ K*Real.log B/q := hφ
    _ ≤ (B : ℝ)^ε/(B : ℝ)^(2/5 : ℝ) :=
      div_le_div₀ (by positivity) hlogpower (Real.rpow_pos_of_pos hB0 _) hqlo
    _ = _ := by rw [← Real.rpow_sub hB0]; congr 1; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/TotientDivisorBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma prime_subset_reciprocal_product_le_divisors {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, (1+1/(p:ℝ))) ≤
      ∑ d ∈ n.divisors, 1/(d:ℝ) := by
  classical
  rw [prod_one_add]
  let e := fun S : Finset ℕ => ∏ p ∈ S, p
  have hi : Set.InjOn e n.primeFactors.powerset := by
    intro S hS T hT he
    change S ∈ n.primeFactors.powerset at hS
    change T ∈ n.primeFactors.powerset at hT
    have hSP := mem_powerset.mp hS
    have hTP := mem_powerset.mp hT
    have hpS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSP hp)
    have hpT : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hTP hp)
    have he' := congrArg Nat.primeFactors he
    simpa only [e,Nat.primeFactors_prod hpS,Nat.primeFactors_prod hpT] using he'
  have him : n.primeFactors.powerset.image e ⊆ n.divisors := by
    intro d hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨
      (prod_dvd_prod_of_subset S n.primeFactors id (mem_powerset.mp hS)).trans
        (Nat.prod_primeFactors_dvd n),hn.ne'⟩
  apply sum_le_sum_of_injOn e hi him
  · intro S hS
    dsimp [e]
    simp only [Nat.cast_prod,one_div,prod_inv_distrib]
    exact le_rfl
  · intro d hd _
    positivity

lemma totient_ratio_prime_product {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/n.totient = ∏ p ∈ n.primeFactors, (1-1/(p:ℝ))⁻¹ := by
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < 1-1/(p:ℝ) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hprod : 0 < ∏ p ∈ n.primeFactors, (1-1/(p:ℝ)) := prod_pos hfactor
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [totient_eq_prime_product_real,prod_inv_distrib]
  field_simp


theorem totient_ratio_le_divisor_reciprocals {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/n.totient ≤ Real.exp 2 * ∑ d ∈ n.divisors, 1/(d:ℝ) := by
  have hp2 (p : ℕ) (hp : p ∈ n.primeFactors) : (2:ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hx (p : ℕ) (hp : p ∈ n.primeFactors) :
      0 ≤ 1/(p:ℝ)^2 ∧ 1/(p:ℝ)^2 ≤ 1/2 := by
    constructor
    · positivity
    · have hp' := hp2 p hp
      apply (div_le_iff₀ (sq_pos_of_pos (by linarith : (0:ℝ) < p))).mpr
      nlinarith
  have hquad := inverse_product_le_exp n.primeFactors (fun p => 1/(p:ℝ)^2) hx
  have hsum : (∑ p ∈ n.primeFactors, 1/(p:ℝ)^2) ≤ 1 := by
    simpa using sum_reciprocal_square_tail n.primeFactors (N := 1) (by decide)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt)
  have hquad' : (∏ p ∈ n.primeFactors, (1-1/(p:ℝ)^2)⁻¹) ≤ Real.exp 2 :=
    hquad.trans (Real.exp_le_exp.mpr (by linarith))
  have he (p : ℕ) (hp : p ∈ n.primeFactors) :
      (1-1/(p:ℝ))⁻¹ = (1+1/(p:ℝ))*(1-1/(p:ℝ)^2)⁻¹ := by
    have hp' := hp2 p hp
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have h1 : 1-1/(p:ℝ) ≠ 0 := by
      have hh := (div_lt_one (by linarith : (0:ℝ) < p)).mpr (by linarith : (1:ℝ) < p)
      linarith
    have h2 : 1-1/(p:ℝ)^2 ≠ 0 := by linarith [(hx p hp).2]
    have hid : (1-1/(p:ℝ))*(1+1/(p:ℝ)) = 1-1/(p:ℝ)^2 := by
      field_simp
      ring
    rw [←div_eq_mul_inv]
    apply (eq_div_iff h2).mpr
    rw [←hid,←mul_assoc,inv_mul_cancel₀ h1,one_mul]
  rw [totient_ratio_prime_product hn]
  calc
    _ = (∏ p ∈ n.primeFactors, (1+1/(p:ℝ))) *
        (∏ p ∈ n.primeFactors, (1-1/(p:ℝ)^2)⁻¹) := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl he
    _ ≤ (∏ p ∈ n.primeFactors, (1+1/(p:ℝ))) * Real.exp 2 :=
      mul_le_mul_of_nonneg_left hquad' (prod_nonneg (fun p hp => by positivity))
    _ ≤ Real.exp 2 * ∑ d ∈ n.divisors, 1/(d:ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (prime_subset_reciprocal_product_le_divisors hn) (Real.exp_pos 2).le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/TotientWeightedKernel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem totient_weighted_sum_le_divisor_sum (F : ℕ → ℝ)
    (hF : ∀ n, 0 ≤ F n) (X : ℕ) :
    (∑ h ∈ Ioc 0 X, ((h:ℝ)/h.totient)*F h) ≤
      Real.exp 2 * ∑ d ∈ Ioc 0 X, (1/(d:ℝ)) * ∑ k ∈ Ioc 0 (X/d), F (d*k) := by
  have hpoint (h : ℕ) (hh : h ∈ Ioc 0 X) :
      ((h:ℝ)/h.totient)*F h ≤
        Real.exp 2 * ∑ d ∈ h.divisors, (1/(d:ℝ))*F (d*(h/d)) := by
    calc
      _ ≤ (Real.exp 2 * ∑ d ∈ h.divisors, 1/(d:ℝ))*F h :=
        mul_le_mul_of_nonneg_right (totient_ratio_le_divisor_reciprocals (mem_Ioc.mp hh).1) (hF h)
      _ = Real.exp 2 * ∑ d ∈ h.divisors, (1/(d:ℝ))*F (d*(h/d)) := by
        rw [mul_assoc,sum_mul]
        congr 1
        apply sum_congr rfl
        intro d hd
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  calc
    _ ≤ ∑ h ∈ Ioc 0 X, Real.exp 2 * ∑ d ∈ h.divisors, (1/(d:ℝ))*F (d*(h/d)) :=
      sum_le_sum hpoint
    _ = Real.exp 2 * ∑ d ∈ Ioc 0 X, ∑ k ∈ Ioc 0 (X/d), (1/(d:ℝ))*F (d*k) := by
      rw [←mul_sum]
      exact congrArg (fun x : ℝ => Real.exp 2*x)
        (sum_Ioc_divisors_reindex (fun d k => (1/(d:ℝ))*F (d*k)) X)
    _ = _ := by simp only [mul_sum]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/TotientSummability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem totient_reciprocal_subpower
    (hMP : PublishedInputs.PrimeProductMertensInput) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, 1/(q.totient : ℝ) ≤ (q : ℝ)^(-1+ε) := by
  obtain ⟨K,hK,hbound⟩ := totient_log_bound hMP
  have hlim := ((log_power_div_power_tendsto_zero 1 hε).const_mul K).comp
    tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlim
  filter_upwards [hbound,hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with q hboundq hsmall hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hφ0 : (0 : ℝ) < q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have hlogpower : K*Real.log q ≤ (q : ℝ)^ε := by
    apply (div_le_one (Real.rpow_pos_of_pos hq0 ε)).mp
    simpa only [Function.comp_def,Real.rpow_one,mul_div_assoc] using hsmall
  have hφ : 1/(q.totient : ℝ) ≤ K*Real.log q/q := by
    apply (div_le_div_iff₀ hφ0 hq0).mpr
    simpa only [one_mul] using hboundq q (by omega)
      (Nat.le_self_pow (by norm_num : 15 ≠ 0) q)
  calc
    _ ≤ K*Real.log q/q := hφ
    _ ≤ (q : ℝ)^ε/(q : ℝ) := div_le_div_of_nonneg_right hlogpower hq0.le
    _ = (q : ℝ)^ε/(q : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hq0]; congr 1; ring

theorem summable_totient_reciprocal_sq
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    Summable (fun q : ℕ => 1/(q.totient : ℝ)^2) := by
  have hbound := totient_reciprocal_subpower hMP (by norm_num : (0 : ℝ) < 1/4)
  have hmaj : Summable (fun q : ℕ => (q : ℝ)^(-3/2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hmaj
  filter_upwards [hbound,eventually_ge_atTop 1] with q hq hq1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/(q.totient : ℝ)^2)]
  calc
    _ = (1/(q.totient : ℝ))^2 := by ring
    _ ≤ ((q : ℝ)^(-1+(1/4 : ℝ)))^2 := pow_le_pow_left₀ (by positivity) hq 2
    _ = _ := by rw [← Real.rpow_mul_natCast hq0.le]; norm_num

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DeletedPrimeFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem inverse_square_le_singular {p : ℕ} (hp : p.Prime) {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    ((1 - d / p)⁻¹) ^ 2 ≤ 1 + 24 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hx : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hs0 : 0 < 1 - d / (p : ℝ) := by
    have : d / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
    linarith
  have hs1 : 1 - d / (p : ℝ) ≤ 1 := sub_le_self _ (div_nonneg hd hp0.le)
  have hcube : 1 ≤ (1 - d / (p : ℝ)) ^ 3 * (1 + 24 / (p : ℝ)) := by
    simpa only [div_eq_mul_inv, one_mul] using
      one_le_cube_singular_factor (by positivity : (0 : ℝ) ≤ 1 / p) hx hd hd1
  have hsquare : (1 - d / (p : ℝ)) ^ 3 ≤ (1 - d / (p : ℝ)) ^ 2 := by
    exact pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
  have hsq : 1 ≤ (1 - d / (p : ℝ)) ^ 2 * (1 + 24 / (p : ℝ)) :=
    hcube.trans (mul_le_mul_of_nonneg_right hsquare (by positivity))
  rw [inv_pow]
  exact (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hs0)).mpr (by simpa only [mul_comm] using hsq)

open Classical in
theorem delete_two_prime_sets (P : Finset ℕ) (a b : ℕ → Prop) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 < f p ∧ f p ≤ 1) :
    (∏ p ∈ P.filter (fun p => ¬a p ∧ ¬b p), f p) ^ 2 ≤
      (∏ p ∈ P, f p) ^ 2 * (∏ p ∈ P.filter a, (f p)⁻¹) ^ 2 *
        (∏ p ∈ P.filter b, (f p)⁻¹) ^ 2 := by
  rw [← prod_pow, prod_filter]
  have hlocal (p : ℕ) (hp : p ∈ P) :
      (if ¬a p ∧ ¬b p then f p ^ 2 else 1) ≤
        f p ^ 2 * (if a p then (f p)⁻¹ ^ 2 else 1) * (if b p then (f p)⁻¹ ^ 2 else 1) := by
    have heq : f p ^ 2 * (f p)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (hf p hp).1.ne', one_pow]
    have hinv : 1 ≤ (f p)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ (hf p hp).1).mpr (hf p hp).2)
    by_cases ha : a p <;> by_cases hb : b p <;>
      simp only [ha, hb, not_true_eq_false, not_false_eq_true, and_self, and_false,
        false_and, ite_true, ite_false, mul_one, heq, one_mul] <;>
      first | exact hinv | exact le_rfl
  calc
    _ ≤ ∏ p ∈ P, f p ^ 2 * (if a p then (f p)⁻¹ ^ 2 else 1) *
        (if b p then (f p)⁻¹ ^ 2 else 1) := by
      apply prod_le_prod₀
      · intro p _
        split_ifs <;> positivity
      · exact hlocal
    _ = _ := by
      simp only [prod_mul_distrib, ← prod_pow, ← prod_filter]

open Classical in
theorem deleted_divisor_factor_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (d : ℕ → ℝ) (hd : ∀ p ∈ P, 0 ≤ d p ∧ d p ≤ 1) {j : ℕ} (hj : j ≠ 0) :
    (∏ p ∈ P.filter (fun p => p ∣ j), (1 - d p / p)⁻¹) ^ 2 ≤ singularFactor 24 j := by
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ P.filter (fun p => p ∣ j), (1 + 24 / (p : ℝ)) := by
      apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
      intro p hp
      exact inverse_square_le_singular (hP p (mem_filter.mp hp).1)
        (hd p (mem_filter.mp hp).1).1 (hd p (mem_filter.mp hp).1).2
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_one_le₀
      · intro p hp
        exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hj
      · intros; positivity
      · intro p _ _
        exact le_add_of_nonneg_right (by positivity)


theorem large_divisor_inverse_square_bound (κ : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∀ (b : ℕ) (S : Finset ℕ), b ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ * B) → S ⊆ b.primeFactors →
      (∀ p ∈ S, auxiliaryCutoff B ≤ p) →
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤ Real.exp 1 := by
  have hlim : Tendsto (fun B : ℕ => (4 * κ / Real.log 2) *
      ((B : ℝ) / (auxiliaryCutoff B : ℝ))) atTop (𝓝 0) := by
    have h := ((polynomial_div_primeCutoff_tendsto_zero (k := 1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (4 * κ / Real.log 2)
    simpa only [Function.comp_def, auxiliaryCutoff, Nat.cast_pow, pow_one, mul_zero] using h
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro b S hb hbsize hS hcut
  have hP0 : (0 : ℝ) < auxiliaryCutoff B := by exact_mod_cast pow_pos (Nat.zero_lt_of_lt hB) 1000
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hprod : (∏ p ∈ S, p) ∣ b :=
    (prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd b)
  have hcard : (S.card : ℝ) * Real.log 2 ≤ κ * B := by
    refine (selectedPrime_card_log_bound S hprime).trans ?_
    have hle : (∏ p ∈ S, p : ℕ) ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hprod
    have hp0 : (0 : ℝ) < (∏ p ∈ S, p : ℕ) := by exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    have hle' : (∏ p ∈ S, p : ℕ) ≤ (b : ℝ) := by exact_mod_cast hle
    have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
    exact (Real.log_le_log hp0 hle').trans
      (by simpa only [Real.log_exp] using Real.log_le_log hbpos hbsize)
  have hinv := inverseSelectedPrimeOdds_le hP0 (by norm_num : (0 : ℝ) ≤ 1)
    le_rfl S hprime (fun p hp => by exact_mod_cast hcut p hp)
  have hs0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    have hinvp : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (Real.exp (2 * (S.card : ℝ) / auxiliaryCutoff B)) ^ 2 := pow_le_pow_left₀ hs0 hinv 2
    _ = Real.exp (4 * (S.card : ℝ) / auxiliaryCutoff B) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hcard' := (le_div_iff₀ hlog2).mpr hcard
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard' (by norm_num : (0 : ℝ) ≤ 4)) hP0.le
      apply h.trans
      calc
        _ = (4 * κ / Real.log 2) * ((B : ℝ) / (auxiliaryCutoff B : ℝ)) := by ring
        _ ≤ 1 := hsmall

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/GoodPrimeDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def goodSievePrimes (Z j b : ℕ) : Finset ℕ :=
  (sievePrimes Z).filter (fun p => ¬p ∣ j ∧ ¬p ∣ b)

theorem good_sieve_density_bound (κ : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∀ Z j b : ℕ, j ≠ 0 → b ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ * B) → Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      (∏ p ∈ goodSievePrimes Z j b, (1 - roughSieveRate (auxiliaryCutoff B) p)) ^ 2 ≤
        roughSieveDensity (auxiliaryCutoff B) Z ^ 2 * singularFactor 24 j * Real.exp 1 := by
  classical
  filter_upwards [large_divisor_inverse_square_bound κ] with B hlarge
  intro Z j b hj hb hbsize hbrough
  let P := sievePrimes Z
  let d := fun p => 1 - roughSieveTheta (auxiliaryCutoff B) p
  let f := fun p => 1 - roughSieveRate (auxiliaryCutoff B) p
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hd (p : ℕ) (_hp : p ∈ P) : 0 ≤ d p ∧ d p ≤ 1 := by
    have h := roughSieveTheta_bounds (auxiliaryCutoff B) p
    dsimp [d]
    constructor <;> linarith
  have hf (p : ℕ) (hp : p ∈ P) : 0 < f p ∧ f p ≤ 1 := by
    have h := roughSieveRate_bounds (auxiliaryCutoff B) p (hP p hp)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    dsimp [f]
    constructor <;> linarith
  have hjfactor : (∏ p ∈ P.filter (fun p => p ∣ j), (f p)⁻¹) ^ 2 ≤ singularFactor 24 j :=
    deleted_divisor_factor_le P hP d hd hj
  let S := P.filter (fun p => p ∣ b)
  have hS : S ⊆ b.primeFactors := fun p hp =>
    (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hb
  have hcut (p : ℕ) (hp : p ∈ S) : auxiliaryCutoff B ≤ p := by
    by_contra h
    have hpP : p ∈ Nat.primesLE (auxiliaryCutoff B) :=
      Nat.mem_primesLE.mpr ⟨Nat.le_of_lt (Nat.lt_of_not_ge h), hP p (mem_filter.mp hp).1⟩
    exact disjoint_left.mp hbrough (hS hp) hpP
  have hinv := hlarge b S hb hbsize hS hcut
  have hbprod : (∏ p ∈ S, (f p)⁻¹) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
    apply prod_le_prod₀
    · intro p hp
      exact inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (mem_filter.mp hp).1).two_le
      have hinvp : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      apply (inv_le_inv₀ (hf p (mem_filter.mp hp).1).1 (by linarith : 0 < 1 - 1 / (p : ℝ))).mpr
      have h := (roughSieveRate_bounds (auxiliaryCutoff B) p (hP p (mem_filter.mp hp).1)).2.1
      dsimp [f]
      linarith
  have hbfactor : (∏ p ∈ S, (f p)⁻¹) ^ 2 ≤ Real.exp 1 :=
    (pow_le_pow_left₀ (prod_nonneg (fun p hp => inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le)) hbprod 2).trans hinv
  have hdelete := delete_two_prime_sets P (fun p => p ∣ j) (fun p => p ∣ b) f hf
  have hpost : (∏ p ∈ P, f p) ^ 2 * (∏ p ∈ P.filter (fun p => p ∣ j), (f p)⁻¹) ^ 2 *
      (∏ p ∈ S, (f p)⁻¹) ^ 2 ≤
      roughSieveDensity (auxiliaryCutoff B) Z ^ 2 * singularFactor 24 j * Real.exp 1 := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hjfactor (sq_nonneg _)
    · exact hbfactor
    · exact sq_nonneg _
    · exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (singularFactor_one_le (by norm_num) j))
  have hdelete' : (∏ p ∈ goodSievePrimes Z j b, f p) ^ 2 ≤
      (∏ p ∈ P, f p) ^ 2 * (∏ p ∈ P.filter (fun p => p ∣ j), (f p)⁻¹) ^ 2 *
        (∏ p ∈ S, (f p)⁻¹) ^ 2 := by
    convert hdelete using 1 <;> simp only [goodSievePrimes, P, S] <;> congr!
  exact hdelete'.trans hpost

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LargeDivisorReciprocals.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem prime_divisor_card_log {b : ℕ} (hb : b ≠ 0) (S : Finset ℕ)
    (hS : S ⊆ b.primeFactors) :
    (S.card : ℝ)*Real.log 2 ≤ Real.log b := by
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hd : (∏ p ∈ S, p) ∣ b :=
    (prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd b)
  have hle : (∏ p ∈ S, p : ℕ) ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd
  have hp0 : (0 : ℝ) < (∏ p ∈ S, p : ℕ) := by
    exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
  exact (selectedPrime_card_log_bound S hprime).trans
    (Real.log_le_log hp0 (by exact_mod_cast hle))


theorem large_prime_divisor_reciprocals {b : ℤ} (hb : b ≠ 0)
    (S : Finset ℕ) (hS : S ⊆ b.natAbs.primeFactors)
    {P H : ℝ} (hP : 0 < P) (hcut : ∀ p ∈ S, P ≤ (p : ℝ))
    (hsize : (b.natAbs : ℝ) ≤ Real.exp H) :
    ∑ p ∈ S, 1/(p : ℝ) ≤ H/(Real.log 2*P) := by
  have hb0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hlog := prime_divisor_card_log hb0 S hS
  have hbpos : (0 : ℝ) < b.natAbs := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hcard : (S.card : ℝ)*Real.log 2 ≤ H :=
    hlog.trans (by simpa only [Real.log_exp] using Real.log_le_log hbpos hsize)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ ∑ _p ∈ S, 1/P := sum_le_sum (fun p hp => one_div_le_one_div_of_le hP (hcut p hp))
    _ = (S.card : ℝ)/P := by simp [div_eq_mul_inv]
    _ ≤ (H/Real.log 2)/P := div_le_div_of_nonneg_right ((le_div_iff₀ hlog2).mpr hcard) hP.le
    _ = _ := by ring

end JointDickman

end OAI

end
