import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFourierReflection
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TotientProductTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Mathlib.Data.Nat.Factorial.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FirstCoefficientAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def firstCoefficientAverage (B L T : ℕ) (τ C : ℝ)
    (F : Finset ℕ → Finset ℕ → ℝ) : ℝ :=
  ∑ A ∈ (auxiliaryPrimes B).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
  ∑ D ∈ (auxiliaryPrimes B).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) D *
    (if firstCoefficientGood B L T τ C A D then F A D else 0)

theorem auxiliaryHalfSubsetMass_nonneg {B : ℕ} {A : Finset ℕ} (hA : A ⊆ auxiliaryPrimes B) :
    0 ≤ bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A := by
  apply bernoulliSubsetMass_nonneg hA
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
  exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

open Classical in
theorem firstCoefficientAverage_le {B L T : ℕ} {τ C K : ℝ}
    (hK : 0 ≤ K) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF : ∀ A ⊆ auxiliaryPrimes B, ∀ D ⊆ auxiliaryPrimes B,
      firstCoefficientGood B L T τ C A D → F A D ≤ K) :
    firstCoefficientAverage B L T τ C F ≤ K *
      ∑ ac ∈ amplificationCoefficientPairs B T,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2 := by
  rw [primeProductPair_sum_event]
  simp only [mul_sum]
  unfold firstCoefficientAverage
  apply sum_le_sum
  intro A hA
  rw [mul_sum]
  apply sum_le_sum
  intro D hD
  have ha := auxiliaryHalfSubsetMass_nonneg (mem_powerset.mp hA)
  have hd := auxiliaryHalfSubsetMass_nonneg (mem_powerset.mp hD)
  by_cases hg : firstCoefficientGood B L T τ C A D
  · have hm := hg.1
    simp only [hg, hm, ite_true]
    calc
      _ ≤ bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
          (bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) D * K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hF A (mem_powerset.mp hA) D (mem_powerset.mp hD) hg) hd) ha
      _ = _ := by ring
  · simp only [hg, ite_false, mul_zero]
    split_ifs
    · exact mul_nonneg hK (mul_nonneg ha hd)
    · simp only [mul_zero, le_refl]

open Classical in
theorem firstCoefficientAverage_sum (B L T : ℕ) (τ C : ℝ) (S : Finset ℕ)
    (F : ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ i ∈ S, firstCoefficientAverage B L T τ C (F i)) =
      firstCoefficientAverage B L T τ C (fun A D => ∑ i ∈ S, F i A D) := by
  unfold firstCoefficientAverage
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  simp only [← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  simp only [← mul_sum]
  congr 1
  by_cases hg : firstCoefficientGood B L T τ C A D <;> simp [hg]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/IntervalEnergyError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory

theorem weighted_interval_energy_error {a b E : ℝ} {F G H K : ℝ → ℂ}
    (hab : a ≤ b) (hE : 0 ≤ E) (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) (hK : Continuous K)
    (he : ∀ x ∈ Set.Icc a b, ‖H x-K x‖ ≤ E) :
    ‖(∫ x in a..b, F x*G x*H x)-(∫ x in a..b, F x*G x*K x)‖ ≤
      E/2*((∫ x in a..b, ‖F x‖^2)+(∫ x in a..b, ‖G x‖^2)) := by
  rw [← intervalIntegral.integral_sub (f := fun x => F x*G x*H x)
    (g := fun x => F x*G x*K x)
    (((hF.mul hG).mul hH).intervalIntegrable a b)
    (((hF.mul hG).mul hK).intervalIntegrable a b)]
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ‖F x*G x*H x-F x*G x*K x‖ ≤ E/2*(‖F x‖^2+‖G x‖^2) := by
    rw [← mul_sub,norm_mul,norm_mul]
    have hy : ‖F x‖*‖G x‖ ≤ (‖F x‖^2+‖G x‖^2)/2 := by
      nlinarith [sq_nonneg (‖F x‖-‖G x‖)]
    calc
      _ ≤ (‖F x‖*‖G x‖)*E := mul_le_mul_of_nonneg_left (he x hx) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hy hE]
  have hi : IntervalIntegrable (fun x => E/2*(‖F x‖^2+‖G x‖^2)) volume a b :=
    (continuous_const.mul ((hF.norm.pow 2).add (hG.norm.pow 2))).intervalIntegrable a b
  calc
    _ ≤ ∫ x in a..b, E/2*(‖F x‖^2+‖G x‖^2) :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall (fun x hx => hbound x ⟨hx.1.le,hx.2⟩)) hi
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f := fun x => ‖F x‖^2) (g := fun x => ‖G x‖^2)
        ((hF.norm.pow 2).intervalIntegrable a b) ((hG.norm.pow 2).intervalIntegrable a b)]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockSiteComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def blockSiteResidues (M : ℕ) (P : Finset ℕ) (n : ℕ) :
    P → (univ : Finset (Fin M)).powerset :=
  fun p => blockPrimeHit M p.val (n : ZMod p.val)

theorem block_sites_crt_mean (M : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, M < p)
    (F : (P → (univ : Finset (Fin M)).powerset) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P, p), F (blockSiteResidues M P n))/
        (∏ p ∈ P, (p : ℝ)) =
      ∑ x, categoricalProductMass univ (fun p : P => fun _ : Fin M => 1/(p.val : ℝ)) x * F x := by
  classical
  let : ∀ p : P, NeZero p.val := fun p => ⟨(hP p.val p.property).ne_zero⟩
  have hcop : Pairwise (fun p q : P => p.val.Coprime q.val) := by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hc := crt_uniform_mean (fun p : P => p.val) hcop
    (fun x => F (fun p => blockPrimeHit M p.val (x p)))
  have hp := finiteProductMass_pushforward_test
    (fun (p : P) (_ : ZMod p.val) => 1/(p.val : ℝ))
    (fun p : P => blockPrimeHit M p.val) (fun x => (F x : ℂ))
  simp only [blockPrimeHit_pushMass M _ (hlarge _ (Subtype.property _))] at hp
  have hp' : (∑ x, categoricalProductMass univ
      (fun p : P => fun _ : Fin M => 1/(p.val : ℝ)) x * F x) =
      ∑ x, finiteProductMass (fun (p : P) (_ : ZMod p.val) => 1/(p.val : ℝ)) x *
        F (fun p => blockPrimeHit M p.val (x p)) := by
    exact_mod_cast hp
  rw [P.prod_coe_sort (fun p : ℕ => p), P.prod_coe_sort (fun p : ℕ => (p : ℝ))] at hc
  exact hc.trans hp'.symm

theorem block_sites_independent_error (M : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, M < p)
    (F : (P → (univ : Finset (Fin M)).powerset) → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, |F x| ≤ L) :
    |(∑ n ∈ range (∏ p ∈ P, p), F (blockSiteResidues M P n))/
        (∏ p ∈ P, (p : ℝ)) -
      ∑ x, bernoulliProductMass univ (fun p : P => fun _ : Fin M => 1/(p.val : ℝ)) x * F x| ≤
        2*L*(M : ℝ)^2*(∑ p ∈ P, 1/(p : ℝ)^2) := by
  have hcard : ∀ p ∈ P, (univ : Finset (Fin M)).card ≤ p := by
    intro p hp
    simpa using (hlarge p hp).le
  have h := categoricalPrimeProduct_test_bound (univ : Finset (Fin M)) P hP hcard
    (fun x => (F x : ℂ)) hL
    (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hF x)
  rw [block_sites_crt_mean M P hP hlarge F]
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, card_univ, Fintype.card_fin] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockSiteErrorScale.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem amplification_block_size_le_square (A : ℕ) :
    ∀ᶠ B : ℕ in atTop, A*amplificationMultiplier B ≤ B^2 := by
  filter_upwards [amplificationMultiplier_comparable,eventually_ge_atTop A,
    eventually_ge_atTop 1] with B hT hA hB
  have hBreal : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpow : (B : ℝ)^(8/25 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hBreal (show (8/25 : ℝ) ≤ 1 by norm_num)
  have hTB : amplificationMultiplier B ≤ B := by exact_mod_cast hT.2.2.trans hpow
  calc
    _ ≤ B*B := Nat.mul_le_mul hA hTB
    _ = _ := by ring

theorem block_site_polynomial_error_bound {B M : ℕ} (hB : 1 < B) (hM : M ≤ B^2)
    {C : ℝ} (hC : 0 ≤ C) :
    2*(C*(B : ℝ)^10)*(M : ℝ)^2*(∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2) ≤
      2*C/(B : ℝ) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have ht := sum_reciprocal_square_tail (auxiliaryPrimes B)
    (show auxiliaryCutoff B ≠ 0 from pow_ne_zero _ (by omega)) (by
      intro p hp
      exact_mod_cast (mem_filter.mp hp).2)
  have hpow : (B : ℝ)^15 ≤ (auxiliaryCutoff B : ℝ) := by
    simp only [auxiliaryCutoff,Nat.cast_pow]
    exact pow_le_pow_right₀ hB1 (by norm_num : 15 ≤ 1000)
  have ht' := ht.trans (one_div_le_one_div_of_le (pow_pos hB0 15) hpow)
  have hMreal : (M : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hM
  calc
    _ ≤ 2*(C*(B : ℝ)^10)*((B : ℝ)^2)^2*(1/(B : ℝ)^15) := by gcongr
    _ = _ := by field_simp

theorem block_sites_auxiliary_comparison {B M : ℕ} (hB : 1 < B) (hM : M ≤ B^2)
    (F : (auxiliaryPrimes B → (univ : Finset (Fin M)).powerset) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ x, |F x| ≤ C*(B : ℝ)^10) :
    |(∑ n ∈ range (∏ p ∈ auxiliaryPrimes B, p), F (blockSiteResidues M (auxiliaryPrimes B) n))/
        (∏ p ∈ auxiliaryPrimes B, (p : ℝ)) -
      ∑ x, bernoulliProductMass univ
        (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) x * F x| ≤
      2*C/(B : ℝ) := by
  have hP : ∀ p ∈ auxiliaryPrimes B, p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hlarge : ∀ p ∈ auxiliaryPrimes B, M < p := by
    intro p hp
    have hp' : (auxiliaryCutoff B : ℝ) < p := (mem_filter.mp hp).2
    have hcut : B^2 ≤ auxiliaryCutoff B := by
      change B^2 ≤ B^1000
      exact pow_le_pow_right₀ (Nat.le_of_lt hB) (by decide : 2 ≤ 1000)
    have hpi : auxiliaryCutoff B < p := by exact_mod_cast hp'
    exact (hM.trans hcut).trans_lt hpi
  exact (block_sites_independent_error M (auxiliaryPrimes B) hP hlarge F
    (by positivity) hF).trans (block_site_polynomial_error_bound hB hM hC)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SingularSeriesPeriodic.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def periodicSingularSeries (Y Q n : ℕ) : ℝ :=
  totientLocalProduct Y n * ∑ q ∈ range Q, singularSeriesCoefficient n q

theorem totientLocalProduct_modEq {Y m n : ℕ}
    (h : m ≡ n [MOD Y.factorial]) : totientLocalProduct Y m = totientLocalProduct Y n := by
  apply prod_congr rfl
  intro p hp
  have hpY := Nat.mem_primesLE.mp hp
  have hd := h.dvd_iff (Nat.dvd_factorial hpY.2.pos hpY.1)
  simp only [hd]

theorem singularSeriesCoefficient_modEq {Q m n : ℕ}
    (h : m ≡ n [MOD Q.factorial]) {q : ℕ} (hq : q < Q) :
    singularSeriesCoefficient m q = singularSeriesCoefficient n q := by
  by_cases hq0 : q = 0
  · simp [hq0,singularSeriesCoefficient]
  have hqP : q ∣ Q.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hq0) hq.le
  have hh := (h.of_dvd hqP).gcd_eq
  have hc : q.Coprime m ↔ q.Coprime n := by
    change Nat.gcd q m = 1 ↔ Nat.gcd q n = 1
    rw [Nat.gcd_comm q m,Nat.gcd_comm q n,hh]
  simp only [singularSeriesCoefficient,hc]

theorem periodicSingularSeries_modEq (Y Q : ℕ) {m n : ℕ}
    (h : m ≡ n [MOD (max Y Q).factorial]) :
    periodicSingularSeries Y Q m = periodicSingularSeries Y Q n := by
  have hY := h.of_dvd (Nat.factorial_dvd_factorial (le_max_left Y Q))
  have hQ := h.of_dvd (Nat.factorial_dvd_factorial (le_max_right Y Q))
  unfold periodicSingularSeries
  rw [totientLocalProduct_modEq hY]
  congr 1
  exact sum_congr rfl (fun q hq => singularSeriesCoefficient_modEq hQ (mem_range.mp hq))

theorem periodicSingularSeries_periodic (Y Q : ℕ) :
    Function.Periodic (periodicSingularSeries Y Q) (max Y Q).factorial := by
  intro n
  exact periodicSingularSeries_modEq Y Q (by simp [Nat.ModEq])

end JointDickman

end OAI

end
