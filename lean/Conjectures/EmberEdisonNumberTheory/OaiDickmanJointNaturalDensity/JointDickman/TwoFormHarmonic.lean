import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimePairCorrelations
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ReverseCoefficientMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteProductTail

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SingleFormSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem single_form_interval_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (θ : ℕ → ℝ) (u v Z : ℕ),
      u ≤ v → 2 ≤ Z → (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 ≤ p) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico u v, ∏ p ∈ P, residueWeight (θ p) 0 (n : ZMod p)) ≤
        C * ((v : ℝ) - u) * (∏ p ∈ P, (1 - (1 - θ p) / p)) + 2 * (Z + 1 : ℝ) * Z := by
  classical
  obtain ⟨C, hC, hbound⟩ := weighted_interval_sieve_polynomial hFord hM (by norm_num : 0 < (1 : ℕ))
  refine ⟨C, hC, ?_⟩
  intro P θ u v Z huv hZ hP hθ
  have hb := hbound P (fun _ => {0}) θ u v Z huv hZ
    (fun p hp => by simpa using hP p hp) (fun _ _ => by simp) hθ
  have heq (n : ℕ) : (∏ p ∈ rootEvents P (fun _ => {0}) n, θ p) =
      ∏ p ∈ P, residueWeight (θ p) 0 (n : ZMod p) := by
    simp only [rootEvents, prod_filter, mem_singleton, residueWeight]
    congr!
  simp_rw [heq] at hb
  have hfactor (p : ℕ) : 1 - 1 / (p : ℝ) + 1 / p * θ p = 1 - (1 - θ p) / p := by ring
  simpa only [card_singleton, Nat.cast_one, pow_one, hfactor] using hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/AdditionSieveDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def quarterOdds (p : ℕ) : ℝ := (1 / 4) / (1 - (1 / 4 : ℝ) / p)

noncomputable def additionSieveTheta (P p : ℕ) : ℝ := if p ≤ P then 0 else quarterOdds p

noncomputable def additionSieveDensity (P Z : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE Z, (1 - (1 - additionSieveTheta P p) / p)

theorem quarterOdds_bounds {p : ℕ} (hp : 2 ≤ p) : 0 ≤ quarterOdds p ∧ quarterOdds p ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith only [hp2]
  have hfrac : (1 / 4 : ℝ) / p ≤ 1 / 8 := by
    apply (div_le_iff₀ hp0).mpr
    linarith only [hp2]
  have hden : 0 < 1 - (1 / 4 : ℝ) / p := by linarith only [hfrac]
  exact ⟨div_nonneg (by norm_num) hden.le, (div_le_one hden).mpr (by linarith only [hfrac])⟩

theorem additionSieveTheta_bounds (P : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ additionSieveTheta P p ∧ additionSieveTheta P p ≤ 1 := by
  unfold additionSieveTheta
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact quarterOdds_bounds hp

theorem additionSieve_local_bound (P : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (if P < p then 1 - (1 / 4 : ℝ) / p else 1) *
        (1 - (1 - additionSieveTheta P p) / p) ≤
      (1 - 1 / (p : ℝ)) * Real.exp (1 / (p : ℝ)^2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith only [hp2]
  have hrec : 1 / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith only [hp2])
  have hbase : 0 ≤ 1 - 1 / (p : ℝ) := by linarith only [hrec]
  have hexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (p : ℝ)^2)) hbase
  by_cases hP : p ≤ P
  · simp only [additionSieveTheta, hP, ite_true, Nat.not_lt.mpr hP, ite_false, sub_zero]
    have hsq : 0 ≤ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)^2) := mul_nonneg hbase (by positivity)
    nlinarith only [hexp, hsq]
  · have hden : 1 - (1 / 4 : ℝ) / p ≠ 0 := by
      have hh : (1 / 4 : ℝ) / p ≤ 1 / 8 := (div_le_iff₀ hp0).mpr (by linarith only [hp2])
      linarith only [hh]
    have heq : (1 - (1 / 4 : ℝ) / p) * (1 - (1 - quarterOdds p) / p) =
        (1 - 1 / (p : ℝ)) + (1 / 4 : ℝ) * (1 / (p : ℝ)^2) := by
      have hden' : -1 + (p : ℝ) * 4 ≠ 0 := by linarith only [hp2]
      unfold quarterOdds
      field_simp [hden']
      linear_combination (p : ℝ) * mul_inv_cancel₀ hden'
    simp only [additionSieveTheta, hP, ite_false, Nat.lt_of_not_ge hP, ite_true, heq]
    have hcoef : (1 / 4 : ℝ) * (1 / (p : ℝ)^2) ≤
        (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hrec]) (by positivity)
    nlinarith only [hexp, hcoef]

theorem additionSieve_normalizer_bound (P Z : ℕ) :
    primeNormalizer ((Nat.primesLE Z).filter (fun p => P < p)) (1 / 4) * additionSieveDensity P Z ≤
      Real.exp 1 * ∏ p ∈ Nat.primesLE Z, (1 - 1 / (p : ℝ)) := by
  classical
  have hprime : ∀ p ∈ Nat.primesLE Z, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hbase : 0 ≤ ∏ p ∈ Nat.primesLE Z, (1 - 1 / (p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).one_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    exact sub_nonneg.mpr ((div_le_one hp0).mpr hp1)
  calc
    _ = ∏ p ∈ Nat.primesLE Z,
        (if P < p then 1 - (1 / 4 : ℝ) / p else 1) *
          (1 - (1 - additionSieveTheta P p) / p) := by
      rw [primeNormalizer, prod_filter, additionSieveDensity, prod_mul_distrib]
    _ ≤ ∏ p ∈ Nat.primesLE Z, (1 - 1 / (p : ℝ)) * Real.exp (1 / (p : ℝ)^2) := by
      apply prod_le_prod₀
      · intro p hp
        have hθ := additionSieveTheta_bounds P (hprime p hp).two_le
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).one_le
        have hfrac : (1 - additionSieveTheta P p) / p ≤ 1 :=
          (div_le_one hp0).mpr (by linarith only [hθ.1, hp1])
        apply mul_nonneg _ (sub_nonneg.mpr hfrac)
        split_ifs
        · have hh : (1 / 4 : ℝ) / p ≤ 1 := (div_le_one hp0).mpr (by linarith only [hp1])
          exact sub_nonneg.mpr hh
        · exact zero_le_one
      · intro p hp
        exact additionSieve_local_bound P (hprime p hp).two_le
    _ = (∏ p ∈ Nat.primesLE Z, (1 - 1 / (p : ℝ))) *
        Real.exp (∑ p ∈ Nat.primesLE Z, 1 / (p : ℝ)^2) := by rw [prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := by
      rw [mul_comm (Real.exp 1)]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hbase
      simpa using sum_reciprocal_square_tail (Nat.primesLE Z) (by norm_num : (1 : ℕ) ≠ 0)
        (fun p hp => (hprime p hp).one_lt)

theorem prime_roughness_product_log_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ Z : ℕ, 2 ≤ Z →
      (∏ p ∈ Nat.primesLE Z, (1 - 1 / (p : ℝ))) * Real.log Z ≤ K := by
  obtain ⟨M, A, hA, hMertens⟩ := hM
  refine ⟨Real.exp (-M + A / Real.log 2), Real.exp_pos _, ?_⟩
  intro Z hZ
  have hZ2 : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hlog : 0 < Real.log Z := Real.log_pos (by linarith only [hZ2])
  have hm := (abs_le.mp (hMertens Z hZ2)).1
  rw [Nat.floor_natCast, ← primesLE_eq_filter] at hm
  have herror := div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    (Real.log_le_log (by norm_num) hZ2)
  have hp : (∏ p ∈ Nat.primesLE Z, (1 - 1 / (p : ℝ))) ≤
      Real.exp (-(∑ p ∈ Nat.primesLE Z, 1 / (p : ℝ))) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr ((div_le_one hp0).mpr hp1)
    · intro p _
      exact Real.one_sub_le_exp_neg _
  calc
    _ ≤ Real.exp (-(∑ p ∈ Nat.primesLE Z, 1 / (p : ℝ))) * Real.log Z :=
      mul_le_mul_of_nonneg_right hp hlog.le
    _ = Real.exp (-(∑ p ∈ Nat.primesLE Z, 1 / (p : ℝ)) + Real.log (Real.log Z)) := by
      rw [Real.exp_add, Real.exp_log hlog]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hm, herror])

theorem additionSieve_density_log_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ P Z : ℕ, 2 ≤ Z →
      primeNormalizer ((Nat.primesLE Z).filter (fun p => P < p)) (1 / 4) *
        additionSieveDensity P Z * Real.log Z ≤ K := by
  obtain ⟨K, hK, hb⟩ := prime_roughness_product_log_bound hM
  refine ⟨Real.exp 1 * K, mul_pos (Real.exp_pos _) hK, ?_⟩
  intro P Z hZ
  have hl : 0 ≤ Real.log Z := Real.log_natCast_nonneg Z
  have hh := mul_le_mul_of_nonneg_right (additionSieve_normalizer_bound P Z) hl
  have hh' := mul_le_mul_of_nonneg_left (hb Z hZ) (Real.exp_pos 1).le
  nlinarith only [hh, hh']

theorem additionSieveDensity_nonneg (P Z : ℕ) : 0 ≤ additionSieveDensity P Z := by
  apply prod_nonneg
  intro p hp
  have hθ := additionSieveTheta_bounds P (Nat.mem_primesLE.mp hp).2.two_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
  exact sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith only [hθ.1, hp1]))

theorem quarterNormalizer_le_prefix {Q : Finset ℕ} {P Z : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hsub : (Nat.primesLE Z).filter (fun p => P < p) ⊆ Q) :
    primeNormalizer Q (1 / 4) ≤
      primeNormalizer ((Nat.primesLE Z).filter (fun p => P < p)) (1 / 4) := by
  apply prod_le_prod_of_subset_of_le_one₀ hsub
  · intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQ p hp).one_le
    exact sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith only [hp1]))
  · intro p hp _
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hf : (0 : ℝ) ≤ (1 / 4 : ℝ) / p := div_nonneg (by norm_num) hp0
    linarith only [hf]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/AdditionSieveMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def additionSieveWeight (P Z n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE Z, residueWeight (additionSieveTheta P p) 0 (n : ZMod p)

theorem additionSieveWeight_nonneg (P Z n : ℕ) : 0 ≤ additionSieveWeight P Z n := by
  apply prod_nonneg
  intro p hp
  exact residueWeight_nonneg _ _ (additionSieveTheta_bounds P (Nat.mem_primesLE.mp hp).2.two_le).1

theorem quarter_primeProductMass_at_product {Q S : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hS : S ⊆ Q) :
    primeProductMass Q (1 / 4) (∏ p ∈ S, p) =
      primeNormalizer Q (1 / 4) * (∏ p ∈ S, quarterOdds p) / (∏ p ∈ S, p : ℕ) := by
  have hden : ∀ p ∈ Q, 1 - (1 / 4 : ℝ) / p ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQ p hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith only [hp2]
    have hh : (1 / 4 : ℝ) / p < 1 := (div_lt_one hp0).mpr (by linarith only [hp2])
    linarith only [hh]
  rw [primeProductMass_exact (1 / 4) hQ hS hden]
  have hfactor (p : ℕ) : ((1 / 4 : ℝ) / p) / (1 - (1 / 4 : ℝ) / p) = quarterOdds p / p := by
    unfold quarterOdds
    ring
  simp_rw [hfactor]
  rw [prod_div_distrib, ← Nat.cast_prod]
  unfold primeNormalizer
  ring

theorem quarter_product_weight_le_sieve {Q S : Finset ℕ} (P Z : ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hS : S ⊆ Q) (hrough : ∀ p ∈ Q, P < p) :
    (∏ p ∈ S, quarterOdds p) ≤ additionSieveWeight P Z (∏ p ∈ S, p) := by
  classical
  let n := ∏ p ∈ S, p
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => hQ p (hS hp)
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero
  have hpf : n.primeFactors = S := Nat.primeFactors_prod hprime
  have heq (p : ℕ) (hp : p ∈ Nat.primesLE Z) :
      residueWeight (additionSieveTheta P p) 0 (n : ZMod p) =
        if p ∈ S then quarterOdds p else 1 := by
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hdiv : p ∣ n ↔ p ∈ S := by
      rw [← hpf, Nat.mem_primeFactors]
      simp only [hpp, hn, and_true, true_and, ne_eq, not_false_eq_true]
    by_cases hpS : p ∈ S
    · have hpP : ¬p ≤ P := Nat.not_le.mpr (hrough p (hS hpS))
      simp [residueWeight, ZMod.natCast_eq_zero_iff, hdiv, hpS, additionSieveTheta, hpP]
    · simp [residueWeight, ZMod.natCast_eq_zero_iff, hdiv, hpS]
  have hsubset : (Nat.primesLE Z).filter (fun p => p ∈ S) ⊆ S := fun p hp => (mem_filter.mp hp).2
  have hprod := prod_le_prod_of_subset_of_le_one₀ hsubset
    (fun p hp => (quarterOdds_bounds (hprime p hp).two_le).1)
    (fun p hp _ => (quarterOdds_bounds (hprime p hp).two_le).2)
  unfold additionSieveWeight
  change _ ≤ ∏ p ∈ Nat.primesLE Z, residueWeight (additionSieveTheta P p) 0 (n : ZMod p)
  rw [prod_congr rfl heq]
  rw [← prod_filter]
  exact hprod

theorem quarter_primeProductMass_le_sieve {Q : Finset ℕ} (P Z n : ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hrough : ∀ p ∈ Q, P < p) :
    primeProductMass Q (1 / 4) n ≤
      primeNormalizer Q (1 / 4) / n * additionSieveWeight P Z n := by
  classical
  by_cases hs : n ∈ Q.powerset.image (fun S => ∏ p ∈ S, p)
  · obtain ⟨S, hS, rfl⟩ := mem_image.mp hs
    have hSQ := mem_powerset.mp hS
    rw [quarter_primeProductMass_at_product hQ hSQ]
    have hQ0 := (primeNormalizer_bounds Q hQ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)).1
    calc
      _ = (primeNormalizer Q (1 / 4) / (∏ p ∈ S, p : ℕ)) * (∏ p ∈ S, quarterOdds p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (quarter_product_weight_le_sieve P Z hQ hSQ hrough)
        (div_nonneg hQ0 (Nat.cast_nonneg _))
  · rw [primeProductMass_eq_zero (1 / 4) n hs]
    exact mul_nonneg (div_nonneg
      (primeNormalizer_bounds Q hQ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)).1
      (Nat.cast_nonneg n)) (additionSieveWeight_nonneg P Z n)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/AdditionIntervalSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset


theorem addition_product_interval_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P Z u v : ℕ) (Q : Finset ℕ) (X : ℝ),
      u ≤ v → 2 ≤ Z → 0 < X →
      (∀ p ∈ Q, p.Prime) → (∀ p ∈ Q, P < p) →
      (Nat.primesLE Z).filter (fun p => P < p) ⊆ Q →
      (∀ n ∈ Ico u v, X ≤ (n : ℝ)) →
      (∑ n ∈ Ico u v, primeProductMass Q (1 / 4) n) ≤
        K * (((v : ℝ) - u) / (X * Real.log Z)) + 2 * (Z + 1 : ℝ) * Z / X := by
  obtain ⟨C, hC, hsieve⟩ := single_form_interval_sieve hFord hM
  obtain ⟨D, hD, hdensity⟩ := additionSieve_density_log_bound hM
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro P Z u v Q X huv hZ hX hQ hrough hprefix hlow
  have hZ1 : (1 : ℝ) < Z := by exact_mod_cast (by omega : 1 < Z)
  have hlog : 0 < Real.log Z := Real.log_pos hZ1
  have hq := primeNormalizer_bounds Q hQ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hlen : 0 ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hw := hsieve (Nat.primesLE Z) (additionSieveTheta P) u v Z huv hZ
    (fun p hp => ⟨(Nat.mem_primesLE.mp hp).2, (Nat.mem_primesLE.mp hp).1,
      (Nat.mem_primesLE.mp hp).2.two_le⟩)
    (fun p hp => additionSieveTheta_bounds P (Nat.mem_primesLE.mp hp).2.two_le)
  change (∑ n ∈ Ico u v, additionSieveWeight P Z n) ≤
    C * ((v : ℝ) - u) * additionSieveDensity P Z + 2 * (Z + 1 : ℝ) * Z at hw
  have hqD : primeNormalizer Q (1 / 4) * additionSieveDensity P Z ≤ D / Real.log Z := by
    apply (le_div_iff₀ hlog).mpr
    calc
      _ ≤ primeNormalizer ((Nat.primesLE Z).filter (fun p => P < p)) (1 / 4) *
          additionSieveDensity P Z * Real.log Z := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (quarterNormalizer_le_prefix hQ hprefix)
            (additionSieveDensity_nonneg P Z)) hlog.le
      _ ≤ D := hdensity P Z hZ
  have hsum : (∑ n ∈ Ico u v, primeProductMass Q (1 / 4) n) ≤
      (primeNormalizer Q (1 / 4) / X) * ∑ n ∈ Ico u v, additionSieveWeight P Z n := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    apply (quarter_primeProductMass_le_sieve P Z n hQ hrough).trans
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hq.1 hX (hlow n hn)) (additionSieveWeight_nonneg P Z n)
  calc
    _ ≤ _ := hsum
    _ ≤ (primeNormalizer Q (1 / 4) / X) *
        (C * ((v : ℝ) - u) * additionSieveDensity P Z + 2 * (Z + 1 : ℝ) * Z) :=
      mul_le_mul_of_nonneg_left hw (div_nonneg hq.1 hX.le)
    _ = (C * ((v : ℝ) - u) * (primeNormalizer Q (1 / 4) * additionSieveDensity P Z) +
        primeNormalizer Q (1 / 4) * (2 * (Z + 1 : ℝ) * Z)) / X := by ring
    _ ≤ (C * ((v : ℝ) - u) * (D / Real.log Z) + 2 * (Z + 1 : ℝ) * Z) / X := by
      apply div_le_div_of_nonneg_right _ hX.le
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hqD (mul_nonneg hC.le hlen)
      · exact mul_le_of_le_one_left (by positivity) hq.2
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeIndicatorErrors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem restricted_indicator_mean_error (P Q : Finset ℕ) (q : ℕ → ℝ) {D : ℝ}
    (hD : (∑ p ∈ P, |q p - (1 / 2 : ℝ) / p|) ≤ D) :
    |(∑ p ∈ P ∩ Q, q p) - (1 / 2 : ℝ) * (∑ p ∈ P ∩ Q, 1 / (p : ℝ))| ≤ D := by
  calc
    _ = |∑ p ∈ P ∩ Q, (q p - (1 / 2 : ℝ) / p)| := by
      congr 1
      rw [sum_sub_distrib, mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ ∑ p ∈ P ∩ Q, |q p - (1 / 2 : ℝ) / p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, |q p - (1 / 2 : ℝ) / p| :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => abs_nonneg _)
    _ ≤ D := hD


theorem exponential_mean_error {m M s r D : ℝ} (_hD : 0 ≤ D)
    (hmean : |m - M / 2| ≤ D) (hs : Real.exp s ≤ 2) :
    Real.exp (-s * r + (Real.exp s - 1) * m) ≤
      Real.exp D * Real.exp (-s * r + ((Real.exp s - 1) / 2) * M) := by
  have habs : |Real.exp s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [Real.exp_pos s], by linarith⟩
  have hprod : |(Real.exp s - 1) * (m - M / 2)| ≤ D := by
    rw [abs_mul]
    exact (mul_le_mul habs hmean (abs_nonneg _) (by norm_num)).trans_eq (one_mul D)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hu := (abs_le.mp hprod).2
  nlinarith only [hu]


theorem full_cutoff_prime_mass (B : ℕ) (Q : Finset ℕ)
    (hP : 6 ≤ auxiliaryCutoff B) :
    tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff 4 B) Q =
      ∑ p ∈ auxiliaryPrimes B ∩ Q, 1 / (p : ℝ) := by
  classical
  have hset : (sievePrimes (sieveCutoff 4 B)).filter
      (fun p => auxiliaryCutoff B < p ∧ p ∈ Q) = auxiliaryPrimes B ∩ Q := by
    ext p
    simp only [mem_filter, mem_inter, sievePrimes, auxiliaryPrimes, auxiliaryUpper,
      sieveCutoff, largePrimeSet, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpZ, hp⟩, _hp6⟩, hpP, hpQ⟩
      exact ⟨⟨⟨hpZ, hp⟩, by exact_mod_cast hpP⟩, hpQ⟩
    · rintro ⟨⟨⟨hpZ, hp⟩, hpP⟩, hpQ⟩
      have hPp : auxiliaryCutoff B < p := by exact_mod_cast hpP
      exact ⟨⟨⟨hpZ, hp⟩, by omega⟩, hPp, hpQ⟩
  unfold tiltPrimeReciprocalMass
  rw [hset]

theorem bernoulli_count_tail_stable (B : ℕ) (Q : Finset ℕ) (q : ℕ → ℝ)
    (s r : ℝ) {D : ℝ} (hP : 6 ≤ auxiliaryCutoff B) (hD : 0 ≤ D)
    (hq : ∀ p ∈ auxiliaryPrimes B, 0 ≤ q p ∧ q p ≤ 1)
    (herr : (∑ p ∈ auxiliaryPrimes B, |q p - (1 / 2 : ℝ) / p|) ≤ D)
    (hs : Real.exp s ≤ 2) :
    (∑ S ∈ (auxiliaryPrimes B).powerset,
      if s * r ≤ s * (S ∩ Q).card then bernoulliSubsetMass (auxiliaryPrimes B) q S else 0) ≤
      Real.exp D * Real.exp (-s * r + ((Real.exp s - 1) / 2) *
        tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff 4 B) Q) := by
  have hmean := restricted_indicator_mean_error (auxiliaryPrimes B) Q q herr
  rw [← full_cutoff_prime_mass B Q hP] at hmean
  have hmean' : |(∑ p ∈ auxiliaryPrimes B ∩ Q, q p) -
      tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff 4 B) Q / 2| ≤ D := by
    convert hmean using 1
    congr 1
    ring
  exact (bernoulliSubsetMass_restricted_count_tail _ Q q s r hq).trans
    (exponential_mean_error hD hmean' hs)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/TwoFormHarmonic.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem two_form_harmonic_box
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T q j b : ℕ,
      0 < T → Real.exp (δ*B) ≤ (q : ℝ) → T*q ≤ b → j ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      (∑ c ∈ Ico q (4*q),
        (coefficientWeight B c*coefficientWeight B (b+j*c))/(b+j*c : ℕ)) ≤
          K/(T : ℝ)*singularFactor 24 j := by
  obtain ⟨K,hK,hbound⟩ := coefficient_two_form_bound hFord hM hδ κ
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T q j b hT hq hTb hj hbsize hbrough
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hqr : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0 : 0 < q := by exact_mod_cast hqr
  have hb : b ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb)
  have hlen : Real.exp (δ*B) ≤ (4*q : ℕ)-(q : ℝ) := by
    push_cast
    linarith
  have hsum := hB j b q (4*q) hj hb hbsize hbrough (by omega) hlen
  have hden0 : (0 : ℝ) < (T : ℝ)*q := mul_pos hTr hqr
  calc
    _ ≤ (∑ c ∈ Ico q (4*q), coefficientWeight B c*coefficientWeight B (b+j*c))/((T : ℝ)*q) := by
      rw [sum_div]
      apply sum_le_sum
      intro c _
      have hden : (T : ℝ)*q ≤ (b+j*c : ℕ) := by
        exact_mod_cast hTb.trans (Nat.le_add_right b (j*c))
      exact div_le_div_of_nonneg_left
        (mul_nonneg (coefficientWeight_nonneg _ _) (coefficientWeight_nonneg _ _)) hden0 hden
    _ ≤ (K*((4*q : ℕ)-(q : ℝ))*singularFactor 24 j)/((T : ℝ)*q) :=
      div_le_div_of_nonneg_right hsum hden0.le
    _ = _ := by
      push_cast
      field_simp
      ring

end JointDickman

end OAI

end
