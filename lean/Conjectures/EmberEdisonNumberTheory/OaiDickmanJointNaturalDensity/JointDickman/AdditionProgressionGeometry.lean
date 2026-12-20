import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ConditionalCoinSwap
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SplitProjectionSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SamplingComparisonLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TotientProductTruncation
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/NativeOrientedEvent.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

def nativeOrientedEvent (B L T : ℕ) (τ C Y : ℝ)
    (A D R Q I J U V : Finset ℕ) : Prop :=
  Disjoint A R ∧ Disjoint D Q ∧ U ⊆ R ∧ V ⊆ Q ∧
  RegularPrimeSet B L τ C R ∧ RegularPrimeSet B L τ C Q ∧
  (∀ p ∈ symmDiff A (I ∪ U), Real.log p ≤ Y) ∧
  (∀ p ∈ symmDiff D (J ∪ V), Real.log p ≤ Y) ∧
  (∏ p ∈ I ∪ U, p, ∏ p ∈ J ∪ V, p) ∈ amplificationCoefficientPairs B T ∧
  ∃ p ∈ (I ∪ U) \ A, Y / 2 < Real.log p

open Classical in
noncomputable def nativeOrientedMass (B L T : ℕ) (τ C Y : ℝ) (A D : Finset ℕ) : ℝ :=
  conditionalCoinAverage (auxiliaryPrimes B) A D
    (fun R Q I J U V => if nativeOrientedEvent B L T τ C Y A D R Q I J U V then 1 else 0)


theorem nativeOrientedMass_le {B L T i : ℕ} {τ C : ℝ} {A D : Finset ℕ}
    (hB : 0 < B) (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    nativeOrientedMass B L T τ C (primeTailEndpoint B i) A D ≤
      orientedSplitMass B A D (primeTailEndpoint B i) C T := by
  classical
  rw [orientedSplitMass_expansion B A D (primeTailEndpoint B i) C T hA hD]
  change conditionalCoinAverage _ _ _ _ ≤ conditionalCoinAverage _ _ _ _
  apply conditionalCoinAverage_mono (auxiliaryPrimes_prime B)
  intro I hI J hJ R hR Q hQ U _ V _
  by_cases he : nativeOrientedEvent B L T τ C (primeTailEndpoint B i) A D R Q I J U V
  · have he' := he
    obtain ⟨hAR, hDQ, hU, hV, hRreg, hQreg, hnoA, hnoD, hpair, hadd⟩ := he
    obtain ⟨hi, hu⟩ := retained_high_projection hA hR hAR hI hU hnoA
    obtain ⟨hj, hv⟩ := retained_high_projection hD hQ hDQ hJ hV hnoD
    have hi' : I ∩ (A ∩ upperAdditionPrimes B (primeTailEndpoint B i)) =
        A ∩ upperAdditionPrimes B (primeTailEndpoint B i) := by
      rw [← inter_assoc, inter_eq_left.mpr hI, hi]
    have hj' : J ∩ (D ∩ upperAdditionPrimes B (primeTailEndpoint B i)) =
        D ∩ upperAdditionPrimes B (primeTailEndpoint B i) := by
      rw [← inter_assoc, inter_eq_left.mpr hJ, hj]
    have hr : (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C ≤
        ((R ∩ upperAdditionPrimes B (primeTailEndpoint B i)).card : ℝ) := by
      rw [selected_upperAdditionPrimes hR]
      exact hRreg.2 i
    have hq : (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C ≤
        ((Q ∩ upperAdditionPrimes B (primeTailEndpoint B i)).card : ℝ) := by
      rw [selected_upperAdditionPrimes hQ]
      exact hQreg.2 i
    have ht := native_oriented_ratio_test hB hA hD hR hQ hAR hDQ hI hJ hU hV
      hnoA hnoD hpair hadd
    simp only [he', hi', hj', hq, hv, hr, hu, and_self, ite_true, ht, le_refl]
  · simp only [ite_eq_right he]
    split_ifs
    · unfold additionRatioTest
      split_ifs <;> norm_num
    · exact le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RetainedRatioTest.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem retained_ratio_test {B : ℕ} {Y T : ℝ} {A D R Q I J U V : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B)
    (hR : R ⊆ auxiliaryPrimes B) (hQ : Q ⊆ auxiliaryPrimes B)
    (hAR : Disjoint A R) (hDQ : Disjoint D Q)
    (hI : I ⊆ A) (hJ : J ⊆ D) (hU : U ⊆ R) (hV : V ⊆ Q)
    (hnoA : ∀ p ∈ symmDiff A (I ∪ U), Real.log p ≤ Y)
    (hnoD : ∀ p ∈ symmDiff D (J ∪ V), Real.log p ≤ Y)
    (hlo : T * (∏ p ∈ J ∪ V, p : ℕ) ≤ (∏ p ∈ I ∪ U, p : ℕ))
    (hhi : (∏ p ∈ I ∪ U, p : ℕ) ≤ 2 * (T * (∏ p ∈ J ∪ V, p : ℕ)))
    (hadd : ∃ p ∈ (I ∪ U) \ A, Y / 2 < Real.log p) :
    additionRatioTest Y T
      (∏ p ∈ (I ∩ (A ∩ additionPrimes B Y)) ∪ (A ∩ upperAdditionPrimes B Y), p : ℕ)
      (∏ p ∈ (J ∩ (D ∩ additionPrimes B Y)) ∪ (D ∩ upperAdditionPrimes B Y), p : ℕ)
      (U ∩ additionPrimes B Y) (V ∩ additionPrimes B Y) = 1 := by
  classical
  obtain ⟨hIA, hUhi⟩ := retained_high_projection hA hR hAR hI hU hnoA
  obtain ⟨hJD, hVhi⟩ := retained_high_projection hD hQ hDQ hJ hV hnoD
  rw [retained_low_high_union hA hI hIA, retained_low_high_union hD hJ hJD,
    added_low_projection (hU.trans hR) hUhi, added_low_projection (hV.trans hQ) hVhi]
  have hIU : Disjoint I U := hAR.mono hI hU
  have hJV : Disjoint J V := hDQ.mono hJ hV
  rw [prod_union hIU, prod_union hJV, Nat.cast_mul, Nat.cast_mul] at hlo hhi
  have hlarge := addition_product_log_large (auxiliaryPrimes_prime B) (hU.trans hR) hadd hI
  exact ite_eq_left ⟨hlo, hhi, hlarge.le⟩

theorem reciprocal_ratio_bounds {T a c : ℝ} (hT : 0 < T)
    (hlo : T * c ≤ a) (hhi : a ≤ 2 * (T * c)) :
    (1 / (2 * T)) * a ≤ c ∧ c ≤ 2 * ((1 / (2 * T)) * a) := by
  constructor
  · calc
      _ = a / (2 * T) := by ring
      _ ≤ c := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hhi])
  · calc
      c ≤ a / T := (le_div_iff₀ hT).mpr (by nlinarith only [hlo])
      _ = _ := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ConditionalOrientedEvent.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem conditional_oriented_event_bound {B L i : ℕ} {τ C T : ℝ} {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B)
    (E : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Prop)
    (hE : ∀ I ⊆ A, ∀ J ⊆ D, ∀ R ⊆ auxiliaryPrimes B, ∀ Q ⊆ auxiliaryPrimes B,
      ∀ U ⊆ R, ∀ V ⊆ Q, Disjoint A R → Disjoint D Q → E R Q I J U V →
      RegularPrimeSet B L τ C R ∧ RegularPrimeSet B L τ C Q ∧
      (∀ p ∈ symmDiff A (I ∪ U), Real.log p ≤ primeTailEndpoint B i) ∧
      (∀ p ∈ symmDiff D (J ∪ V), Real.log p ≤ primeTailEndpoint B i) ∧
      T * (∏ p ∈ J ∪ V, p : ℕ) ≤ (∏ p ∈ I ∪ U, p : ℕ) ∧
      (∏ p ∈ I ∪ U, p : ℕ) ≤ 2 * (T * (∏ p ∈ J ∪ V, p : ℕ)) ∧
      ∃ p ∈ (I ∪ U) \ A, primeTailEndpoint B i / 2 < Real.log p) :
    conditionalCoinAverage (auxiliaryPrimes B) A D
      (fun R Q I J U V => if E R Q I J U V then 1 else 0) ≤
      orientedSplitMass B A D (primeTailEndpoint B i) C T := by
  rw [orientedSplitMass_expansion B A D (primeTailEndpoint B i) C T hA hD]
  change conditionalCoinAverage _ _ _ _ ≤ conditionalCoinAverage _ _ _ _
  apply conditionalCoinAverage_le_on_support (auxiliaryPrimes_prime B)
  intro I hI J hJ R hR Q hQ U hU V hV hAR hDQ
  by_cases he : E R Q I J U V
  · obtain ⟨hr, hq, hnA, hnD, hlo, hhi, hadd⟩ := hE I hI J hJ R hR Q hQ U hU V hV hAR hDQ he
    obtain ⟨hi, hu⟩ := retained_high_projection hA hR hAR hI hU hnA
    obtain ⟨hj, hv⟩ := retained_high_projection hD hQ hDQ hJ hV hnD
    have hi' : I ∩ (A ∩ upperAdditionPrimes B (primeTailEndpoint B i)) =
        A ∩ upperAdditionPrimes B (primeTailEndpoint B i) := by
      rw [← inter_assoc, inter_eq_left.mpr hI, hi]
    have hj' : J ∩ (D ∩ upperAdditionPrimes B (primeTailEndpoint B i)) =
        D ∩ upperAdditionPrimes B (primeTailEndpoint B i) := by
      rw [← inter_assoc, inter_eq_left.mpr hJ, hj]
    have hr' : (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C ≤
        ((R ∩ upperAdditionPrimes B (primeTailEndpoint B i)).card : ℝ) := by
      rw [selected_upperAdditionPrimes hR]
      exact hr.2 i
    have hq' : (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C ≤
        ((Q ∩ upperAdditionPrimes B (primeTailEndpoint B i)).card : ℝ) := by
      rw [selected_upperAdditionPrimes hQ]
      exact hq.2 i
    have ht := retained_ratio_test hA hD hR hQ hAR hDQ hI hJ hU hV hnA hnD hlo hhi hadd
    simp only [he, hi', hj', hq', hv, hr', hu, and_self, ite_true, ht, le_refl]
  · simp only [he, ite_false]
    split_ifs
    · unfold additionRatioTest
      split_ifs <;> norm_num
    · exact le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointFourierBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

noncomputable def endpointFourierSum (B : ℕ) (a b X : ℝ)
    (g : Finset ℕ → ℝ) (w : ℝ → ℝ) (θ : ℝ) : ℂ :=
  finiteAdditiveSum (Ioc ⌊a*X⌋₊ ⌊b*X⌋₊)
    (fun n => (signedSplitProductMass (auxiliaryPrimes B) g n*w (n/X) : ℝ)) θ

theorem endpoint_weight_domination {B n : ℕ} {a X D M : ℝ}
    {γ : ℕ → ℝ} {w : ℝ → ℝ} (hB : 0 < B) (ha : 0 < a) (hX : 0 < X)
    (hD : 0 ≤ D) (_hM : 0 ≤ M) (hn : a*X < n)
    (hγ : |γ n| ≤ D*coefficientWeight B n/((B : ℝ)*n))
    (hw : |w (n/X)| ≤ M) :
    |γ n*w (n/X)| ≤ (D*M/((B : ℝ)*(a*X)))*coefficientWeight B n := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hn0 : (0 : ℝ) < n := (mul_pos ha hX).trans hn
  have hγ' : |γ n| ≤ D*coefficientWeight B n/((B : ℝ)*(a*X)) :=
    hγ.trans (div_le_div_of_nonneg_left (mul_nonneg hD (coefficientWeight_nonneg B n))
      (mul_pos hB0 (mul_pos ha hX))
      (mul_le_mul_of_nonneg_left hn.le hB0.le))
  rw [abs_mul]
  exact (mul_le_mul hγ' hw (abs_nonneg _)
    (div_nonneg (mul_nonneg hD (coefficientWeight_nonneg B n))
      (mul_pos hB0 (mul_pos ha hX)).le)).trans_eq (by ring)

theorem endpoint_fourier_bounds {B : ℕ} {a b X D M : ℝ}
    (hB : 0 < B) (ha : 0 < a) (hX : 0 < X) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (g : Finset ℕ → ℝ) (w : ℝ → ℝ)
    (hγ : ∀ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
      |signedSplitProductMass (auxiliaryPrimes B) g n| ≤
        D*coefficientWeight B n/((B : ℝ)*n))
    (hw : ∀ t, |w t| ≤ M) :
    (∀ θ, ‖endpointFourierSum B a b X g w θ‖ ≤
      (D*M/((B : ℝ)*(a*X)))*∑ n ∈ Ioc 0 ⌊b*X⌋₊, coefficientWeight B n) ∧
    (∫ θ in (0 : ℝ)..1, ‖endpointFourierSum B a b X g w θ‖^2) ≤
      (D*M/((B : ℝ)*(a*X)))^2*∑ n ∈ Ioc 0 ⌊b*X⌋₊, coefficientWeight B n^2 := by
  classical
  let F := D*M/((B : ℝ)*(a*X))
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hdom (n : ℕ) (hn : n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊) :
      |signedSplitProductMass (auxiliaryPrimes B) g n*w (n/X)| ≤ F*coefficientWeight B n := by
    exact endpoint_weight_domination hB ha hX hD hM
      ((Nat.floor_lt (mul_pos ha hX).le).mp (mem_Ioc.mp hn).1) (hγ n hn) (hw _)
  have hsub : Ioc ⌊a*X⌋₊ ⌊b*X⌋₊ ⊆ Ioc 0 ⌊b*X⌋₊ := by
    intro n hn
    simp only [mem_Ioc] at *
    omega
  constructor
  · intro θ
    calc
      _ ≤ ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
          ‖(signedSplitProductMass (auxiliaryPrimes B) g n*w (n/X) : ℝ) *
            additivePhase ((n : ℝ)*θ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊, F*coefficientWeight B n := by
        apply sum_le_sum
        intro n hn
        simpa only [norm_mul,norm_additivePhase,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul] using hdom n hn
      _ ≤ ∑ n ∈ Ioc 0 ⌊b*X⌋₊, F*coefficientWeight B n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg hF (coefficientWeight_nonneg B n))
      _ = _ := (mul_sum _ _ _).symm
  · unfold endpointFourierSum
    rw [finiteAdditiveSum_parseval]
    calc
      _ ≤ ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊, F^2*coefficientWeight B n^2 := by
        apply sum_le_sum
        intro n hn
        rw [Complex.norm_real,Real.norm_eq_abs]
        have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hF (coefficientWeight_nonneg B n))).mpr (hdom n hn)
        simpa only [mul_pow] using hh
      _ ≤ ∑ n ∈ Ioc 0 ⌊b*X⌋₊, F^2*coefficientWeight B n^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := (mul_sum _ _ _).symm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AdditionProgressionGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem auxiliary_product_coprime_lag {B j : ℕ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hj : 0 < j) (hcut : j ≤ auxiliaryCutoff B) :
    (∏ p ∈ A, p : ℕ).Coprime j := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  have hprime := auxiliaryPrimes_prime B p (hA hp)
  have hbig : auxiliaryCutoff B < p := by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact Nat.coprime_of_lt_prime hj.ne' (lt_of_le_of_lt hcut hbig) hprime


theorem addition_equation_modEq {e j b z w c d : ℕ} (hej : e.Coprime j)
    (hz : e*z = b+j*c) (hw : e*w = b+j*d) : Nat.ModEq j z w := by
  have he : Nat.ModEq j (e*z) (e*w) := by
    change (e*z) % j = (e*w) % j
    rw [hz,hw]
    simp [Nat.add_mod]
  exact Nat.ModEq.cancel_left_of_coprime hej.symm he


theorem addition_equation_progression {e j b w d : ℕ} (hj : 0 < j) (hej : e.Coprime j)
    (hw : e*w = b+j*d) :
    ∃ (z₀ : ℕ) (c₀ : ℤ), z₀ < j ∧
      (e : ℤ)*z₀ = b+(j : ℤ)*c₀ ∧
      ∀ (z c : ℕ), e*z = b+j*c →
        z = z₀+j*(z/j) ∧ (c : ℤ) = c₀+(e : ℤ)*((z/j : ℕ) : ℤ) := by
  let z₀ := w % j
  let c₀ : ℤ := (d : ℤ)-(e : ℤ)*((w/j : ℕ) : ℤ)
  have hwdecomp : w = z₀+j*(w/j) := (Nat.mod_add_div w j).symm
  have hwInt : (e : ℤ)*w = b+(j : ℤ)*d := by exact_mod_cast hw
  have hwdecInt : (w : ℤ) = z₀+(j : ℤ)*((w/j : ℕ) : ℤ) := by exact_mod_cast hwdecomp
  have hbase : (e : ℤ)*z₀ = b+(j : ℤ)*c₀ := by
    dsimp [c₀]
    simp only [Int.natCast_ediv] at hwdecInt
    linear_combination hwInt-(e : ℤ)*hwdecInt
  refine ⟨z₀,c₀,Nat.mod_lt _ hj,hbase,?_⟩
  intro z c hz
  have hmod : z % j = w % j := addition_equation_modEq hej hz hw
  have hzdec : z = z₀+j*(z/j) := by
    change z = w % j+j*(z/j)
    rw [← hmod]
    exact (Nat.mod_add_div z j).symm
  refine ⟨hzdec,?_⟩
  have hzInt : (e : ℤ)*z = b+(j : ℤ)*c := by exact_mod_cast hz
  have hzdecInt : (z : ℤ) = z₀+(j : ℤ)*((z/j : ℕ) : ℤ) := by exact_mod_cast hzdec
  apply mul_left_cancel₀ (show (j : ℤ) ≠ 0 by exact_mod_cast hj.ne')
  simp only [Int.natCast_ediv] at hzdecInt ⊢
  linear_combination -hzInt+hbase+(e : ℤ)*hzdecInt


theorem addition_progression_determinant {e j b z₀ : ℕ} {c₀ : ℤ}
    (hbase : (e : ℤ)*z₀ = b+(j : ℤ)*c₀) :
    (z₀ : ℤ)*e-c₀*j = b := by linear_combination hbase

end JointDickman

end OAI

end
