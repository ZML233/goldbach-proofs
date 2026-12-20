import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientTripleBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogarithmicAvoidanceRecurrence
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmoothDyadicPartition
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/TiltedSieveDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def tiltPrimeReciprocalMass (P Z : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ p ∈ (sievePrimes Z).filter (fun p => P < p ∧ p ∈ Q), 1 / (p : ℝ)

noncomputable def tiltedSieveDensity (P Z : ℕ) (Q : Finset ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ sievePrimes Z, (1 - (1 - tiltedSieveTheta P Q s p) / p)

theorem tilted_sieve_density_bound (P Z : ℕ) (Q : Finset ℕ) {s : ℝ}
    (hs : Real.exp s ≤ 2) :
    tiltedSieveDensity P Z Q s ≤ roughSieveDensity P Z *
      Real.exp (((Real.exp s - 1) / 2) * tiltPrimeReciprocalMass P Z Q + 4) := by
  classical
  let S := sievePrimes Z
  let x := fun p => (1 - tiltedSieveTheta P Q s p) / (p : ℝ)
  let y := roughSieveRate P
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hx (p : ℕ) (h : p ∈ S) : 0 ≤ x p ∧ x p ≤ 1 / 2 := by
    have htheta := tiltedSieveTheta_bounds P Q hs p
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    dsimp [x]
    constructor
    · exact div_nonneg (by linarith) hp0.le
    · apply (div_le_iff₀ hp0).mpr
      linarith
  have hy (p : ℕ) (h : p ∈ S) : 0 ≤ y p ∧ y p ≤ 1 / 2 := by
    have hb := roughSieveRate_bounds P p (hp p h)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    exact ⟨hb.1, hb.2.1.trans (one_div_le_one_div_of_le (by norm_num) hp2)⟩
  have hquad (f : ℕ → ℝ) (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1 / (p : ℝ)) :
      ∑ p ∈ S, f p ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ S, 1 / (p : ℝ) ^ 2 := by
        apply sum_le_sum
        intro p h
        simpa only [one_div_pow] using pow_le_pow_left₀ (hf p h).1 (hf p h).2 2
      _ ≤ 1 := by
        simpa using sum_reciprocal_square_tail S (by norm_num : (1 : ℕ) ≠ 0)
          (fun p h => (hp p h).one_lt)
  have hxq := hquad x (fun p h => ⟨(hx p h).1, by
    dsimp [x]
    exact div_le_div_of_nonneg_right (by linarith [(tiltedSieveTheta_bounds P Q hs p).1]) (Nat.cast_nonneg p)⟩)
  have hyq := hquad y (fun p h => ⟨(hy p h).1, (roughSieveRate_bounds P p (hp p h)).2.1⟩)
  have hxe := finite_log_product_error S x hx
  have hye := finite_log_product_error S y hy
  have hlin : (∑ p ∈ S, y p) - (∑ p ∈ S, x p) =
      ((Real.exp s - 1) / 2) * tiltPrimeReciprocalMass P Z Q := by
    rw [← sum_sub_distrib]
    unfold tiltPrimeReciprocalMass
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro p h
    by_cases hP : p ≤ P
    · have hn : ¬P < p := by omega
      simp [x, y, roughSieveRate, roughSieveTheta, tiltedSieveTheta, hP, hn]
    · have hP' : P < p := by omega
      by_cases hQ : p ∈ Q <;>
        simp [x, y, roughSieveRate, roughSieveTheta, tiltedSieveTheta, tiltedPrimeWeight, hP, hP', hQ]
      ring
  have hlog : Real.log (∏ p ∈ S, (1 - x p)) ≤
      Real.log (∏ p ∈ S, (1 - y p)) +
        ((Real.exp s - 1) / 2) * tiltPrimeReciprocalMass P Z Q + 4 := by
    have hxe' := (abs_le.mp hxe).2
    have hye' := (abs_le.mp hye).1
    linarith
  have hxprod : 0 < ∏ p ∈ S, (1 - x p) :=
    prod_pos (fun p h => by linarith [(hx p h).2])
  have hyprod : 0 < ∏ p ∈ S, (1 - y p) :=
    prod_pos (fun p h => by linarith [(hy p h).2])
  calc
    _ = Real.exp (Real.log (∏ p ∈ S, (1 - x p))) := (Real.exp_log hxprod).symm
    _ ≤ Real.exp (Real.log (∏ p ∈ S, (1 - y p)) +
        ((Real.exp s - 1) / 2) * tiltPrimeReciprocalMass P Z Q + 4) := Real.exp_le_exp.mpr hlog
    _ = _ := by rw [add_assoc, Real.exp_add, Real.exp_log hyprod]; rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RegularitySievePrimes.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem good_prefix_sieve_set (P Z : ℕ) {U : ℝ} (hP : 6 ≤ P)
    (hU : 0 ≤ U) (hUZ : U ≤ Z) :
    (sievePrimes Z).filter (fun p => P < p ∧ p ∈ largePrimeSet U P) = largePrimeSet U P := by
  classical
  ext p
  constructor
  · intro hp
    exact (mem_filter.mp hp).2.2
  · intro hp
    obtain ⟨hpU, hpP⟩ := mem_filter.mp hp
    obtain ⟨hpU, hprime⟩ := Nat.mem_primesLE.mp hpU
    have hpZ : p ≤ Z := by
      have hpr : (p : ℝ) ≤ U := (Nat.le_floor_iff hU).mp hpU
      exact_mod_cast hpr.trans hUZ
    have hPp : P < p := by exact_mod_cast hpP
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpZ, hprime⟩, by omega⟩, ⟨hPp, hp⟩⟩

theorem full_prefix_sieve_set (P Z : ℕ) {U : ℝ} (hP : 6 ≤ P) (hZU : (Z : ℝ) ≤ U) :
    (sievePrimes Z).filter (fun p => P < p ∧ p ∈ largePrimeSet U P) = largePrimeSet Z P := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hpS, hpP, _⟩ := mem_filter.mp hp
    obtain ⟨hpZ, _⟩ := mem_filter.mp hpS
    apply mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Nat.floor_natCast] using hpZ
    · exact_mod_cast hpP
  · intro hp
    obtain ⟨hpZ, hpP⟩ := mem_filter.mp hp
    rw [Nat.floor_natCast] at hpZ
    obtain ⟨hpZ, hprime⟩ := Nat.mem_primesLE.mp hpZ
    have hPp : P < p := by exact_mod_cast hpP
    have hpU : p ≤ ⌊U⌋₊ := Nat.le_floor ((by exact_mod_cast hpZ : (p : ℝ) ≤ Z).trans hZU)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpZ, hprime⟩, by omega⟩,
      ⟨hPp, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpU, hprime⟩, hpP⟩⟩⟩

theorem primePrefix_eq_largePrimeSet {B : ℕ} (hB : 1 ≤ B) {g : ℝ} (hg : g < 1) :
    primePrefix B g (auxiliaryPrimes B) =
      largePrimeSet (Real.exp ((B : ℝ) ^ g)) (auxiliaryCutoff B) := by
  classical
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpower : (B : ℝ) ^ g ≤ 4 * B := by
    have h := Real.rpow_le_rpow_of_exponent_le hB1 hg.le
    rw [Real.rpow_one] at h
    linarith
  have hupper : Real.exp ((B : ℝ) ^ g) ≤ auxiliaryUpper B := Real.exp_le_exp.mpr hpower
  rw [primePrefix, ite_eq_left hg]
  ext p
  constructor
  · intro hp
    obtain ⟨hpP, hplog⟩ := mem_filter.mp hp
    obtain ⟨hpU, hpCut⟩ := mem_filter.mp hpP
    obtain ⟨_, hprime⟩ := Nat.mem_primesLE.mp hpU
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpX : (p : ℝ) ≤ Real.exp ((B : ℝ) ^ g) := by
      simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hplog
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpX, hprime⟩, hpCut⟩
  · intro hp
    obtain ⟨hpU, hpCut⟩ := mem_filter.mp hp
    obtain ⟨hpU, hprime⟩ := Nat.mem_primesLE.mp hpU
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpX : (p : ℝ) ≤ Real.exp ((B : ℝ) ^ g) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp hpU
    have hpUpper : p ≤ ⌊auxiliaryUpper B⌋₊ := Nat.le_floor (hpX.trans hupper)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpUpper, hprime⟩, hpCut⟩, ?_⟩
    simpa only [Real.log_exp] using Real.log_le_log hp0 hpX

theorem prefix_endpoint_le_sieveCutoff {c g : ℝ} (hc : 0 < c) (hg : g < 1) :
    ∀ᶠ B : ℕ in atTop, Real.exp ((B : ℝ) ^ g) ≤ sieveCutoff c B := by
  have hlim : Tendsto (fun B : ℕ => (B : ℝ) ^ g / B) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      (power_div_power_tendsto_zero hg).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < c / 2)),
    sieveCutoff_eventually hc, eventually_gt_atTop 0] with B hsmall hcut hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hpow : (B : ℝ) ^ g ≤ Real.log (sieveCutoff c B) := by
    have h := (div_le_iff₀ hB0).mp hsmall
    exact h.trans hcut.2.2.1
  have hZ : (0 : ℝ) < sieveCutoff c B := by exact_mod_cast (by omega : 0 < sieveCutoff c B)
  simpa only [Real.exp_log hZ] using Real.exp_le_exp.mpr hpow


theorem tilt_prefix_mass_tendsto
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {c g : ℝ}
    (hc : 0 < c) (hc4 : c ≤ 4) (hg : 0 < g) (hg1 : g ≤ 1) :
    Tendsto (fun B : ℕ =>
      tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff c B)
        (primePrefix B g (auxiliaryPrimes B)) / auxiliaryLogLength B) atTop (𝓝 g) := by
  by_cases hglt : g < 1
  · have h := regularity_prefix_prime_sum_tendsto hM (by norm_num : (0 : ℝ) < 1) hg
    apply h.congr'
    filter_upwards [prefix_endpoint_le_sieveCutoff hc hglt,
      auxiliaryCutoff_tendsto.eventually_ge_atTop 6, eventually_ge_atTop 1] with B hX hP hB
    rw [one_mul, primePrefix_eq_largePrimeSet hB hglt]
    unfold tiltPrimeReciprocalMass
    rw [good_prefix_sieve_set _ _ hP (Real.exp_pos _).le hX]
  · have hg_eq : g = 1 := le_antisymm hg1 (le_of_not_gt hglt)
    subst g
    have h := regularity_prefix_prime_sum_tendsto hM hc (by norm_num : (0 : ℝ) < 1)
    apply h.congr'
    filter_upwards [sieveCutoff_eventually hc, auxiliaryCutoff_tendsto.eventually_ge_atTop 6] with B hcut hP
    have hZU : (sieveCutoff c B : ℝ) ≤ auxiliaryUpper B := by
      refine hcut.2.2.2.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right hc4 (Nat.cast_nonneg B)
    simp only [Real.rpow_one, primePrefix, lt_self_iff_false, ite_false]
    unfold tiltPrimeReciprocalMass auxiliaryPrimes
    rw [full_prefix_sieve_set _ _ hP hZU]
    simp only [largePrimeSet, Nat.floor_natCast, sieveCutoff]

open Classical in
theorem tail_sieve_set (B Z : ℕ) {Y : ℝ} (hP : 6 ≤ auxiliaryCutoff B)
    (hZU : (Z : ℝ) ≤ auxiliaryUpper B) (hY : Real.log (auxiliaryCutoff B) ≤ Y) :
    (sievePrimes Z).filter (fun p => auxiliaryCutoff B < p ∧
      p ∈ (auxiliaryPrimes B).filter (fun p : ℕ => Y < Real.log p)) =
        largePrimeSet Z (Real.exp Y) := by
  have hP0 : (0 : ℝ) < auxiliaryCutoff B := by exact_mod_cast (by omega : 0 < auxiliaryCutoff B)
  have hPY : (auxiliaryCutoff B : ℝ) ≤ Real.exp Y := by
    simpa only [Real.exp_log hP0] using Real.exp_le_exp.mpr hY
  ext p
  constructor
  · intro hp
    obtain ⟨hpS, _hpP, hpQ⟩ := mem_filter.mp hp
    obtain ⟨hpZ, _⟩ := mem_filter.mp hpS
    obtain ⟨hpZ, hprime⟩ := Nat.mem_primesLE.mp hpZ
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hYp := (mem_filter.mp hpQ).2
    have hxp : Real.exp Y < (p : ℝ) := by
      simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hYp
    exact mem_filter.mpr ⟨by simpa only [Nat.floor_natCast] using Nat.mem_primesLE.mpr ⟨hpZ, hprime⟩, hxp⟩
  · intro hp
    obtain ⟨hpZ, hxp⟩ := mem_filter.mp hp
    rw [Nat.floor_natCast] at hpZ
    obtain ⟨hpZ, hprime⟩ := Nat.mem_primesLE.mp hpZ
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpP : auxiliaryCutoff B < p := by exact_mod_cast (hPY.trans_lt hxp)
    have hpU : p ≤ ⌊auxiliaryUpper B⌋₊ := Nat.le_floor ((by exact_mod_cast hpZ : (p : ℝ) ≤ Z).trans hZU)
    have hlog : Y < Real.log p := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos Y) hxp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpZ, hprime⟩, by omega⟩,
      hpP, mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpU, hprime⟩, by exact_mod_cast hpP⟩, hlog⟩⟩

theorem tilt_tail_mass_lower
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {c : ℝ} (hc : 0 < c) (hc4 : c ≤ 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : ℝ, Real.log (auxiliaryCutoff B) ≤ Y →
      Real.log ((B : ℝ) / Y) - K ≤ tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff c B)
        ((auxiliaryPrimes B).filter (fun p : ℕ => Y < Real.log p)) := by
  classical
  obtain ⟨K, hK, hbound⟩ := regularity_tail_prime_sum_lower hM (by linarith : 0 < c / 2)
  refine ⟨K, hK, ?_⟩
  have hloglarge : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (auxiliaryCutoff B) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)).eventually_ge_atTop 1
  filter_upwards [sieveCutoff_eventually hc, auxiliaryCutoff_tendsto.eventually_ge_atTop 6,
    hloglarge, eventually_gt_atTop 0] with B hcut hP hlog hB
  intro Y hY
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hZU : (sieveCutoff c B : ℝ) ≤ auxiliaryUpper B :=
    hcut.2.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc4 hB0.le))
  unfold tiltPrimeReciprocalMass
  rw [tail_sieve_set B _ hP hZU hY]
  exact hbound B (sieveCutoff c B) Y hB0 (by exact_mod_cast hcut.1) hcut.2.2.1 (hlog.trans hY)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicAvoidanceDickman.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Erdos970.NumberTheoryLean

 theorem logarithmicAvoidance_eq_dickman (N : ℕ) {c : ℝ} (hc : 0 < c)
    (hN : 1/c ≤ (N : ℝ)+1) :
    logarithmicAvoidance N c = Dickman.rho (1/c) := by
  induction N generalizing c with
  | zero =>
    rw [logarithmicAvoidance_zero, Dickman.rho_initial (by simpa using hN)]
  | succ N ih =>
    by_cases hc1 : 1 ≤ c
    · rw [logarithmicAvoidance_initial hc1, Dickman.rho_initial]
      exact (div_le_one hc).mpr hc1
    · have hc1' : c ≤ 1 := (lt_of_not_ge hc1).le
      rw [logarithmicAvoidance_succ hc hc1', dickman_reciprocal_integral hc hc1']
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le hc1'
      intro s hs
      dsimp only
      have hs0 : 0 < s := hc.trans hs.1
      have hd : 0 < 1-s := sub_pos.mpr hs.2
      have he : 1/(s/(1-s)) = 1/s-1 := by
        field_simp
      have hb : 1/(s/(1-s)) ≤ (N : ℝ)+1 := by
        rw [he]
        have hinv := one_div_le_one_div_of_le hc hs.1.le
        push_cast at hN
        linarith
      rw [ih (div_pos hs0 hd) hb, he]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeAvoidanceDegreeLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology

 theorem orderedPrimeBox_full_mass {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ((FiniteMeasure.pi (fun _ : Fin n => logarithmicPrimeMeasure c))
      (orderedPrimeBox n (fun _ => c) (fun _ => 1) 1) : ℝ) = logarithmicSimplex n c := by
  have hs : ∀ᵐ t ∂(logarithmicPrimeMeasure c : Measure ℝ), t ∈ Set.Ioc c 1 := by
    rw [ae_iff]
    exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp (logarithmicPrimeMeasure_support hc)
  have hp : ∀ᵐ t : Fin n → ℝ ∂Measure.pi (fun _ : Fin n =>
      (logarithmicPrimeMeasure c : Measure ℝ)), t ∈ Set.pi Set.univ (fun _ => Set.Ioc c 1) := by
    have ht := eventually_all.mpr (fun i : Fin n => (Measure.tendsto_eval_ae_ae (i := i)).eventually hs)
    exact ht.mono (fun t ht i _ => ht i)
  have he : orderedPrimeBox n (fun _ => c) (fun _ => 1) 1 =
      Set.pi Set.univ (fun _ => Set.Ioc c 1) ∩ orderedTupleRegion n 1 := by
    ext t
    simp only [orderedPrimeBox, primeBoxCutoff, orderedTupleRegion, Set.mem_inter_iff]
    tauto
  change ((Measure.pi (fun _ : Fin n => (logarithmicPrimeMeasure c : Measure ℝ)))
    (orderedPrimeBox n (fun _ => c) (fun _ => 1) 1)).toReal = _
  rw [he, Measure.measure_inter_eq_of_ae hp]
  rfl

 theorem primeAvoidanceDegree_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (n : ℕ) :
    Tendsto (fun x => primeGeneratingDegree (largePrimeSet x (x^c)) (fun _ => 0) ⌊x⌋₊ (n+1))
      atTop (𝓝 ((-1 : ℝ)^(n+1)*logarithmicSimplex (n+1) c)) := by
  have ht := (orderedReciprocalPrimeTuple_scaled_box_tendsto hc hc1 zero_lt_one n
    (fun _ => c) (fun _ => 1)).const_mul ((-1 : ℝ)^(n+1))
  rw [orderedPrimeBox_full_mass hc] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [primeGeneratingDegree_ordered, mul_sum]
  apply sum_congr rfl
  intro v hv
  have hb (i : Fin (n+1)) : x^c < v i ∧ (v i : ℝ) ≤ x := by
    obtain ⟨hp,hlo⟩ := mem_filter.mp ((orderedPrimeTuples_mem.mp hv).1 i)
    obtain ⟨hpx,_⟩ := Nat.mem_primesLE.mp hp
    exact ⟨hlo,(Nat.le_floor_iff (zero_lt_one.trans hx).le).mp hpx⟩
  have hbd : (∏ i, v i) ≤ ⌊x⌋₊ ↔ (∏ i, (v i : ℝ)) ≤ x := by
    rw [Nat.le_floor_iff (zero_lt_one.trans hx).le]
    norm_cast
  have hi : (∀ i, x^c < v i ∧ (v i : ℝ) ≤ x^1) := by simpa using hb
  have hden : (∏ i, 1/(v i : ℝ)) = 1/(∏ i, v i : ℕ) := by
    push_cast
    simp [one_div, prod_inv_distrib]
  simp only [hi, true_and, one_mul, hbd, zero_sub, prod_const, card_univ, Fintype.card_fin]
  split_ifs <;> simp_all [div_eq_mul_inv]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeReciprocalInterval.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset


theorem prime_reciprocal_interval_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L U R : ℝ, 2 ≤ L → L ≤ U → 1 ≤ R → U ≤ R*L →
      (∑ p ∈ largePrimeSet U L, 1/(p:ℝ)) ≤ (Real.log R+C)/Real.log L := by
  obtain ⟨M,C,hC,hM⟩ := primeReciprocalMertensInput
  refine ⟨2*C,by positivity,?_⟩
  intro L U R hL hLU hR hU
  have hL0 : 0 < L := by linarith
  have hU0 : 0 < U := hL0.trans_le hLU
  have hR0 : 0 < R := by linarith
  have hl : 0 < Real.log L := Real.log_pos (by linarith)
  have hu : 0 < Real.log U := Real.log_pos (by linarith)
  have hlu : Real.log L ≤ Real.log U := Real.log_le_log hL0 hLU
  have hmL := hM L hL
  have hmU := hM U (hL.trans hLU)
  simp only [← primesLE_eq_filter] at hmL hmU
  change |primeReciprocalSum L-Real.log (Real.log L)-M| ≤ C/Real.log L at hmL
  change |primeReciprocalSum U-Real.log (Real.log U)-M| ≤ C/Real.log U at hmU
  have herror : C/Real.log U ≤ C/Real.log L := div_le_div_of_nonneg_left hC hl hlu
  have hlog : Real.log (Real.log U)-Real.log (Real.log L) ≤ Real.log R/Real.log L := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu hl)
    rw [Real.log_div hu.ne' hl.ne'] at h1
    have h2 := Real.log_le_log hU0 hU
    rw [Real.log_mul hR0.ne' hL0.ne'] at h2
    have h3 : Real.log U/Real.log L-1 ≤ Real.log R/Real.log L := by
      calc
        _ = (Real.log U-Real.log L)/Real.log L := by field_simp
        _ ≤ Real.log R/Real.log L := div_le_div_of_nonneg_right (by linarith) hl.le
    exact h1.trans h3
  rw [largePrimeSet_reciprocal_eq hL0.le hLU]
  have hLo := (abs_le.mp hmL).1
  have hHi := (abs_le.mp hmU).2
  calc
    _ ≤ (Real.log (Real.log U)-Real.log (Real.log L))+2*C/Real.log L := by
      have he : 2*C/Real.log L = C/Real.log L+C/Real.log L := by ring
      rw [he]
      linarith
    _ ≤ Real.log R/Real.log L+2*C/Real.log L := add_le_add hlog le_rfl
    _ = _ := by ring

theorem prime_reciprocal_interval_subset : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (L U R : ℝ), 2 ≤ L → 1 ≤ R → U ≤ R*L →
      (∀ p ∈ P, p.Prime ∧ L < (p:ℝ) ∧ (p:ℝ) ≤ U) →
      (∑ p ∈ P, 1/(p:ℝ)) ≤ (Real.log R+C)/Real.log L := by
  obtain ⟨C,hC,hbound⟩ := prime_reciprocal_interval_bound
  refine ⟨C,hC,?_⟩
  intro P L U R hL hR hU hP
  by_cases hLU : L ≤ U
  · apply le_trans (b := ∑ p ∈ largePrimeSet U L, 1/(p:ℝ))
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨Nat.le_floor (hP p hp).2.2,(hP p hp).1⟩,(hP p hp).2.1⟩
    · exact hbound L U R hL hLU hR hU
  · have he : P = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      exact hLU (le_trans (hP p hp).2.1.le (hP p hp).2.2))
    rw [he,sum_empty]
    exact div_nonneg (add_nonneg (Real.log_nonneg hR) hC) (Real.log_nonneg (by linarith))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeProductTail.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset


theorem prime_reciprocal_product_fiber : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (y Y N r : ℝ), 2 ≤ y → 0 < Y → Y ≤ N → 0 < r →
      (∀ p ∈ P, p.Prime ∧ y < (p:ℝ)) →
      (∑ p ∈ P.filter (fun p : ℕ => Y < r*(p:ℝ) ∧ r*(p:ℝ) ≤ N), 1/(p:ℝ)) ≤
        (Real.log (N/Y)+C)/Real.log y := by
  classical
  obtain ⟨C,hC,hbound⟩ := prime_reciprocal_interval_subset
  refine ⟨C,hC,?_⟩
  intro P y Y N r hy hY hYN hr hP
  have hN : 0 < N := hY.trans_le hYN
  have hR : 1 ≤ N/Y := (le_div_iff₀ hY).mpr (by simpa using hYN)
  have hL : 2 ≤ max y (Y/r) := hy.trans (le_max_left _ _)
  have hU : N/r ≤ (N/Y)*max y (Y/r) := by
    calc
      N/r = (N/Y)*(Y/r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hN.le hY.le)
  have hb := hbound (P.filter (fun p : ℕ => Y < r*(p:ℝ) ∧ r*(p:ℝ) ≤ N))
    (max y (Y/r)) (N/r) (N/Y) hL hR hU (by
      intro p hp
      obtain ⟨hp,hlo,hhi⟩ := mem_filter.mp hp
      refine ⟨(hP p hp).1,max_lt (hP p hp).2 ?_,?_⟩
      · exact (div_lt_iff₀ hr).mpr (by simpa [mul_comm] using hlo)
      · exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hhi))
  apply hb.trans
  exact div_le_div_of_nonneg_left (add_nonneg (Real.log_nonneg hR) hC)
    (Real.log_pos (by linarith))
    (Real.log_le_log (by linarith) (le_max_left _ _))

noncomputable def reciprocalPrimeTupleTail (P : Finset ℕ) (h : ℕ) (Y N : ℝ) : ℝ := by
  classical
  exact ∑ v ∈ (Fintype.piFinset (fun _ : Fin h => P)).filter
    (fun v => Y < ∏ i, (v i:ℝ) ∧ (∏ i, (v i:ℝ)) ≤ N), 1/(∏ i, (v i:ℝ))

theorem reciprocalPrimeTupleTail_fibers (P : Finset ℕ) (h : ℕ) (Y N : ℝ) :
    reciprocalPrimeTupleTail P (h+1) Y N =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
        (1/(∏ i, (v i:ℝ))) *
          ∑ p ∈ P.filter (fun p : ℕ => Y < (∏ i, (v i:ℝ))*(p:ℝ) ∧
            (∏ i, (v i:ℝ))*(p:ℝ) ≤ N), 1/(p:ℝ) := by
  classical
  have he := filter_piFinset_eq_map_consEquiv
    (fun _ : Fin (h+1) => P) (fun _ => True)
  simp only [filter_true] at he
  rw [reciprocalPrimeTupleTail,sum_filter,he,sum_map,sum_product,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [Function.Embedding.coeFn_mk, Fin.consEquiv_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [mul_comm (p:ℝ)]
  split_ifs <;> simp [div_mul_eq_div_mul_one_div, mul_comm]


theorem reciprocalPrimeTupleTail_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (h : ℕ) (y Y N : ℝ), 2 ≤ y → 0 < Y → Y ≤ N →
      (∀ p ∈ P, p.Prime ∧ y < (p:ℝ)) →
      reciprocalPrimeTupleTail P (h+1) Y N ≤
        ((Real.log (N/Y)+C)/Real.log y)*(∑ p ∈ P, 1/(p:ℝ))^h := by
  classical
  obtain ⟨C,hC,hbound⟩ := prime_reciprocal_product_fiber
  refine ⟨C,hC,?_⟩
  intro P h y Y N hy hY hYN hP
  rw [reciprocalPrimeTupleTail_fibers]
  calc
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
        (1/(∏ i, (v i:ℝ))) * ((Real.log (N/Y)+C)/Real.log y) := by
      apply sum_le_sum
      intro v hv
      have hprod : 0 < ∏ i, (v i:ℝ) := prod_pos (fun i _ => by
        have := (hP (v i) (Fintype.mem_piFinset.mp hv i)).2
        linarith)
      exact mul_le_mul_of_nonneg_left (hbound P y Y N _ hy hY hYN hprod hP)
        (by positivity)
    _ = _ := by
      rw [← sum_mul, sum_pow']
      have he : (∑ v ∈ Fintype.piFinset (fun _ : Fin h => P), 1/(∏ i, (v i:ℝ))) =
          ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P), ∏ i, 1/(v i:ℝ) := by
        apply sum_congr rfl
        intro v _
        simp only [one_div,prod_inv_distrib]
      rw [he,mul_comm]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeSubsetTail.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def primeSubsetTail (P : Finset ℕ) (Y N : ℝ) : ℝ := by
  classical
  exact ∑ D ∈ P.powerset.filter
    (fun D : Finset ℕ => Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N),
      1/(∏ p ∈ D, (p:ℝ))

theorem primeSubsetTail_degree_le (P : Finset ℕ) (h : ℕ) (Y N : ℝ) :
    (∑ D ∈ P.powersetCard h,
      if Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N
      then 1/(∏ p ∈ D, (p:ℝ)) else 0) ≤ reciprocalPrimeTupleTail P h Y N := by
  classical
  rw [sum_powersetCard_eq_ordered_tuples,reciprocalPrimeTupleTail,sum_filter]
  calc
    _ = ∑ v ∈ orderedPrimeTuples P h,
        if Y < (∏ i, (v i:ℝ)) ∧ (∏ i, (v i:ℝ)) ≤ N
        then 1/(∏ i, (v i:ℝ)) else 0 := by
      apply sum_congr rfl
      intro v hv
      rw [ordered_tuple_prod (orderedPrimeTuples_mem.mp hv).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro v _ _
      split_ifs <;> positivity)

theorem primeSubsetTail_sum_degree (P : Finset ℕ) (J : ℕ) (Y N : ℝ)
    (hcard : ∀ D ∈ P.powerset, (∏ p ∈ D, (p:ℝ)) ≤ N → D.card ≤ J) :
    primeSubsetTail P Y N = ∑ h ∈ range (J+1), ∑ D ∈ P.powersetCard h,
      if Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N
      then 1/(∏ p ∈ D, (p:ℝ)) else 0 := by
  classical
  let T := P.powerset.filter
    (fun D : Finset ℕ => Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N)
  have hf := sum_fiberwise_of_maps_to (g := Finset.card) (s := T)
    (t := range (J+1)) (fun D hD => mem_range.mpr (Nat.lt_succ_of_le
      (hcard D (mem_filter.mp hD).1 (mem_filter.mp hD).2.2)))
    (fun D : Finset ℕ => 1/(∏ p ∈ D, (p:ℝ)))
  change (∑ D ∈ T, 1/(∏ p ∈ D, (p:ℝ))) = _
  rw [← hf]
  apply sum_congr rfl
  intro h _
  have he : T.filter (fun D : Finset ℕ => D.card = h) = (P.powersetCard h).filter
      (fun D : Finset ℕ => Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N) := by
    ext D
    simp only [T,mem_filter,mem_powersetCard,mem_powerset]
    tauto
  rw [he,sum_filter]


theorem primeSubsetTail_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (J : ℕ) (y Y N : ℝ), 2 ≤ y → 1 ≤ Y → Y ≤ N →
      (∀ p ∈ P, p.Prime ∧ y < (p:ℝ)) →
      (∀ D ∈ P.powerset, (∏ p ∈ D, (p:ℝ)) ≤ N → D.card ≤ J) →
      primeSubsetTail P Y N ≤ ((Real.log (N/Y)+C)/Real.log y)*
        ∑ h ∈ range J, (∑ p ∈ P, 1/(p:ℝ))^h := by
  classical
  obtain ⟨C,hC,hbound⟩ := reciprocalPrimeTupleTail_bound
  refine ⟨C,hC,?_⟩
  intro P J y Y N hy hY hYN hP hcard
  rw [primeSubsetTail_sum_degree P J Y N hcard,sum_range_succ']
  have hz : (∑ D ∈ P.powersetCard 0,
      if Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N
      then 1/(∏ p ∈ D, (p:ℝ)) else 0) = 0 := by
    simp [not_lt_of_ge hY]
  rw [hz,add_zero,mul_sum]
  apply sum_le_sum
  intro h _
  exact (primeSubsetTail_degree_le P (h+1) Y N).trans
    (hbound P h y Y N hy (by linarith) hYN hP)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeReciprocalSquareMass.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset


theorem prime_reciprocal_square_mass : ∃ D : ℝ, 0 < D ∧
    ∀ (N : ℝ), 2 ≤ N → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N) →
      (∑ p ∈ Q, 1/(p:ℝ)^2) ≤ D/(N*Real.log N) := by
  obtain ⟨C,hC,hcount⟩ := chebyshevPrimeCountingInput
  refine ⟨2*(C+1),by positivity,?_⟩
  intro N hN Q hQ
  have hN0 : 0 < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : Real.log N ≤ Real.log (2*N) :=
    Real.log_le_log hN0 (by linarith)
  have hcard : (Q.card:ℝ) ≤ C*(2*N)/Real.log (2*N) := by
    apply le_trans (b := (Nat.primeCounting ⌊2*N⌋₊:ℝ))
    · rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast card_le_card (show Q ⊆ Nat.primesLE ⌊2*N⌋₊ by
        intro p hp
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hQ p hp).2.2, (hQ p hp).1⟩)
    · exact hcount (2*N) (by linarith)
  have hcard' : (Q.card:ℝ) ≤ 2*C*N/Real.log N := by
    exact hcard.trans (by
      rw [show C*(2*N)=2*C*N by ring]
      exact div_le_div_of_nonneg_left (by positivity) hlog hlog2)
  calc
    _ ≤ ∑ _p ∈ Q, 1/N^2 := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le (sq_pos_of_pos hN0)
        (pow_le_pow_left₀ hN0.le (hQ p hp).2.1 2)
    _ = (Q.card:ℝ)/N^2 := by simp [div_eq_mul_inv]
    _ ≤ (2*C*N/Real.log N)/N^2 := div_le_div_of_nonneg_right hcard' (sq_nonneg N)
    _ = 2*C/(N*Real.log N) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeEulerLog.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

noncomputable def squarefreeEulerLog (z : ℝ) (w : ℂ) : ℂ :=
  Complex.log (1+(z:ℂ)*w)+(z:ℂ)*Complex.log (1-w)

 theorem complex_log_error_bound {v : ℂ} {r : ℝ} (hr : r < 1) (hv : ‖v‖ ≤ r) :
    ‖Complex.log (1+v)-v‖ ≤ ‖v‖^2/(1-r) := by
  have hv1 : ‖v‖ < 1 := hv.trans_lt hr
  have hinv : (1-‖v‖)⁻¹ ≤ (1-r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  calc
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹/2 := Complex.norm_log_one_add_sub_self_le hv1
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹ := div_le_self (by positivity) (by norm_num)
    _ ≤ ‖v‖^2*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    _ = _ := rfl

 theorem squarefreeEulerLog_norm_bound {z r : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hr : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖squarefreeEulerLog z w‖ ≤ 2*‖w‖^2/(1-r) := by
  have hzw : ‖(z:ℂ)*w‖ ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    exact mul_le_of_le_one_left (norm_nonneg _) hz1
  have hv := complex_log_error_bound hr (hzw.trans hw)
  have hm := complex_log_error_bound hr (show ‖-w‖ ≤ r by simpa only [norm_neg] using hw)
  have heq : squarefreeEulerLog z w = (Complex.log (1+(z:ℂ)*w)-(z:ℂ)*w)+
      (z:ℂ)*(Complex.log (1-w)+w) := by unfold squarefreeEulerLog; ring
  rw [heq]
  have hq : 0 ≤ ‖w‖^2/(1-r) := by positivity
  calc
    _ ≤ ‖Complex.log (1+(z:ℂ)*w)-(z:ℂ)*w‖+
        ‖(z:ℂ)*(Complex.log (1-w)+w)‖ := norm_add_le _ _
    _ ≤ ‖w‖^2/(1-r)+‖w‖^2/(1-r) := by
      apply add_le_add
      · exact hv.trans (div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hzw) (by linarith))
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
        have hm' : ‖Complex.log (1-w)+w‖ ≤ ‖w‖^2/(1-r) := by
          simpa only [norm_neg,sub_neg_eq_add,← sub_eq_add_neg] using hm
        exact (mul_le_mul_of_nonneg_left hm' hz).trans (mul_le_of_le_one_left hq hz1)
    _ = _ := by ring

 theorem squarefreeEulerLog_zero (z : ℝ) : squarefreeEulerLog z 0 = 0 := by
  simp [squarefreeEulerLog]

 theorem squarefreeEulerLog_exp {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (squarefreeEulerLog z w) = (1+(z:ℂ)*w)*Complex.exp ((z:ℂ)*Complex.log (1-w)) := by
  have hzw : ‖(z:ℂ)*w‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt hw
  have hn : 1+(z:ℂ)*w ≠ 0 := by
    intro he
    have hv : (z:ℂ)*w = -1 := by linear_combination he
    rw [hv,norm_neg,norm_one] at hzw
    exact (lt_irrefl _ hzw)
  rw [squarefreeEulerLog,Complex.exp_add,Complex.exp_log hn]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DivisorProductDifference.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem divisor_product_difference_mean {P Q : Finset ℕ} (hQP : Q ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℝ) (hb : ∀ p ∈ P, 0 ≤ b p) (U : ℕ) :
    (∑ n ∈ Ioc 0 U, ((∏ p ∈ P, if p ∣ n then 1+b p else 1)-
      ∏ p ∈ Q, if p ∣ n then 1+b p else 1)) ≤
      (U : ℝ)*((∏ p ∈ P, (1+b p/p))-(∏ p ∈ Q, (1+b p/p))) := by
  have hsets : Q.powerset ⊆ P.powerset := powerset_mono.mpr hQP
  simp_rw [divisor_product_expansion P hP b,
    divisor_product_expansion Q (fun p hp => hP p (hQP hp)) b,← sum_sdiff hsets,add_sub_cancel_right]
  rw [sum_comm]
  calc
    _ = ∑ D ∈ P.powerset \ Q.powerset,
        ((U/(∏ p ∈ D, p) : ℕ) : ℝ)*∏ p ∈ D, b p := by
      apply sum_congr rfl
      intro D _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ D ∈ P.powerset \ Q.powerset,
        ((U : ℝ)/(∏ p ∈ D, p))*∏ p ∈ D, b p := by
      apply sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_right Nat.cast_div_le
      exact prod_nonneg (fun p hp => hb p (mem_powerset.mp (mem_sdiff.mp hD).1 hp))
    _ = (U : ℝ)*∑ D ∈ P.powerset \ Q.powerset, ∏ p ∈ D, b p/p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      rw [prod_div_distrib,Nat.cast_prod]
      ring
    _ = _ := by
      have hs := sum_sdiff hsets (f := fun D : Finset ℕ => ∏ p ∈ D, b p/p)
      rw [← prod_one_add,← prod_one_add] at hs
      congr 1
      linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeDistanceComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem primeDistance_phase_norm (p : ℕ) (t : ℝ) :
    ‖Complex.exp (-((t*Real.log (p : ℝ) : ℝ) : ℂ)*Complex.I)‖ = 1 := by
  simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.neg_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_self,neg_zero,Real.exp_zero]

theorem primeDistance_term_sub_le (f g : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (p : ℕ) (t : ℝ) :
    (1-(g p*Complex.exp (-((t*Real.log (p : ℝ) : ℝ) : ℂ)*Complex.I)).re)/(p : ℝ)-
      (1-(f p*Complex.exp (-((t*Real.log (p : ℝ) : ℝ) : ℂ)*Complex.I)).re)/(p : ℝ) ≤
        2/(p : ℝ) := by
  let e := Complex.exp (-((t*Real.log (p : ℝ) : ℝ) : ℂ)*Complex.I)
  have he : ‖e‖ = 1 := primeDistance_phase_norm p t
  have hfn : ‖f p*e‖ ≤ 1 := by simpa only [norm_mul,he,mul_one] using hf p
  have hgn : ‖g p*e‖ ≤ 1 := by simpa only [norm_mul,he,mul_one] using hg p
  have hl : -1 ≤ (g p*e).re := by
    have hh := (Complex.abs_re_le_norm (g p*e)).trans hgn
    exact (abs_le.mp hh).1
  have hu : (f p*e).re ≤ 1 := (Complex.re_le_norm _).trans hfn
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by dsimp [e] at hl hu; linarith) (Nat.cast_nonneg _)

theorem primeDistanceSquared_lower_of_agree (f g : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (P : Finset ℕ) (X Y t : ℝ)
    (heq : ∀ p : ℕ, p.Prime → p ∉ P → (p : ℝ) ≤ Y → f p = g p) :
    primeDistanceSquared g X t-2*((∑ p ∈ largePrimeSet X Y, 1/(p : ℝ))+
      ∑ p ∈ P, 1/(p : ℝ)) ≤ primeDistanceSquared f X t := by
  let S := (Icc 2 ⌊X⌋₊).filter Nat.Prime
  have hb : primeDistanceSquared g X t-primeDistanceSquared f X t ≤
      ∑ p ∈ S, ((if Y < (p : ℝ) then 2/(p : ℝ) else 0)+
        (if p ∈ P then 2/(p : ℝ) else 0)) := by
    unfold primeDistanceSquared
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    by_cases hP : p ∈ P
    · have hh := primeDistance_term_sub_le f g hf hg p t
      rw [ite_eq_left hP]
      split_ifs <;> linarith [show (0 : ℝ) ≤ 2/(p : ℝ) by positivity]
    · rw [ite_eq_right hP,add_zero]
      by_cases hY : Y < (p : ℝ)
      · rw [ite_eq_left hY]
        exact primeDistance_term_sub_le f g hf hg p t
      · rw [ite_eq_right hY,heq p hp' hP (le_of_not_gt hY),sub_self]
  have hl : (∑ p ∈ S, if Y < (p : ℝ) then 2/(p : ℝ) else 0) =
      2*∑ p ∈ largePrimeSet X Y, 1/(p : ℝ) := by
    rw [← sum_filter]
    change (∑ p ∈ ((Icc 2 ⌊X⌋₊).filter Nat.Prime).filter (fun p : ℕ => Y < (p : ℝ)), 2/(p : ℝ)) = _
    rw [← primesLE_eq_filter]
    change (∑ p ∈ largePrimeSet X Y, 2/(p : ℝ)) = _
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  have hp : (∑ p ∈ S, if p ∈ P then 2/(p : ℝ) else 0) ≤ 2*∑ p ∈ P, 1/(p : ℝ) := by
    rw [← sum_filter,mul_sum]
    calc
      _ ≤ ∑ p ∈ P, 2/(p : ℝ) := sum_le_sum_of_subset_of_nonneg
        (fun p hp => (mem_filter.mp hp).2) (fun p _ _ => by positivity)
      _ = _ := by apply sum_congr rfl; intro p _; ring
  rw [sum_add_distrib,hl] at hb
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeAgreementZeroDistance.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

lemma zeta_prime_distance_zero (X : ℝ) :
    primeDistanceSquared (ArithmeticFunction.zeta : ArithmeticFunction ℂ) X 0 = 0 := by
  unfold primeDistanceSquared
  apply sum_eq_zero
  intro p hp
  have hp0 := (mem_filter.mp hp).2.ne_zero
  simp [ArithmeticFunction.zeta_apply, hp0]


theorem prime_agreement_zero_distance_bounded {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (P : Finset ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℝ in atTop, ∀ f : ArithmeticFunction ℂ,
      (∀ n, ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → p ∉ P → (p:ℝ) ≤ X^c → f p = 1) →
      primeDistanceSquared f X 0 ≤ C := by
  let C := 2*(-Real.log c+1+∑ p ∈ P, 1/(p:ℝ))
  have hcLog : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  have hC : 0 ≤ C := by
    have hs : 0 ≤ ∑ p ∈ P, 1/(p:ℝ) := sum_nonneg (fun p _ => by positivity)
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  have htail := (largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [htail] with X hX
  intro f hf heq
  have hz : ∀ n : ℕ, ‖(ArithmeticFunction.zeta : ArithmeticFunction ℂ) n‖ ≤ 1 := by
    intro n
    by_cases hn : n=0 <;> simp [ArithmeticFunction.zeta_apply, hn]
  have hh := primeDistanceSquared_lower_of_agree
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) f hz hf P X (X^c) 0 (by
      intro p hp hpP hpX
      rw [heq p hp hpP hpX]
      simp [ArithmeticFunction.zeta_apply,hp.ne_zero])
  rw [zeta_prime_distance_zero] at hh
  dsimp [C]
  linarith

end JointDickman

end OAI

end
