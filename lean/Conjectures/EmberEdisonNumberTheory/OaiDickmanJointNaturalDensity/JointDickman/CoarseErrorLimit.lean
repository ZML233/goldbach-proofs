import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HistogramCellCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.DivisorGraphSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmoothDyadicPartition
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMajorant
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRemainderError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MinorArcRate.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem minorArc_log_factor : ∀ᶠ B : ℕ in atTop,
    (Real.log ((B : ℝ)^10))^(3/2 : ℝ)/Real.sqrt ((B : ℝ)^10) ≤ 1/(B : ℝ) := by
  have hh := ((log_power_div_power_tendsto_zero (3/2) (by norm_num : (0 : ℝ) < 4)).const_mul
    ((10 : ℝ)^(3/2 : ℝ))).comp tendsto_natCast_atTop_atTop
  have hz : (10 : ℝ)^(3/2 : ℝ)*0 = 0 := mul_zero _
  rw [hz] at hh
  filter_upwards [hh.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hlog0 : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hnum : (Real.log ((B : ℝ)^10))^(3/2 : ℝ) ≤ (B : ℝ)^4 := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 10) hlog0]
    apply (div_le_one (pow_pos hB0 4)).mp
    convert hsmall using 1
    norm_num [Function.comp_def,mul_div_assoc]
  have hsqrt : Real.sqrt ((B : ℝ)^10) = (B : ℝ)^5 := by
    rw [show (B : ℝ)^10 = ((B : ℝ)^5)^2 by ring,Real.sqrt_sq (pow_nonneg hB0.le 5)]
  rw [hsqrt]
  calc
    _ ≤ (B : ℝ)^4/(B : ℝ)^5 := div_le_div_of_nonneg_right hnum (pow_nonneg hB0.le 5)
    _ = _ := by field_simp

theorem coefficient_minorArc_power_bound
    (hMV : PublishedInputs.MultiplicativeExponentialInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (Y : ℕ) (X θ : ℝ), 2 ≤ Y →
      (B : ℝ)/2 ≤ Real.log Y → (B : ℝ)^12 ≤ X →
      X ≤ (Y : ℝ)*(B : ℝ)^2 →
      ¬ InRationalArc θ ((B : ℝ)^12) ((B : ℝ)^13/X) →
      ‖coefficientAdditivePartialSum B Y θ‖ ≤ C*Y*(B : ℝ)^(-1/2+ε) := by
  obtain ⟨C,hC,hbound⟩ := coefficient_minorArc_bound hMV
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [coefficientScale_power hε,minorArc_log_factor,eventually_ge_atTop 2]
    with B hscale hlogfactor hB
  intro Y X θ hY hlog hX hYX hminor
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hlogY : 0 < Real.log (Y : ℝ) := (half_pos hB0).trans_le hlog
  have hlogR : 0 ≤ Real.log ((B : ℝ)^10) := Real.log_nonneg
    (one_le_pow₀ (show (1 : ℝ) ≤ B by exact_mod_cast (by omega : 1 ≤ B)))
  have hterm : (Y : ℝ)/Real.log Y + Y*(Real.log ((B : ℝ)^10))^(3/2 : ℝ)/
      Real.sqrt ((B : ℝ)^10) ≤ 3*Y/(B : ℝ) := by
    calc
      _ ≤ (Y : ℝ)/((B : ℝ)/2)+(Y : ℝ)*(1/(B : ℝ)) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left hY0 (half_pos hB0) hlog
        · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hlogfactor hY0
      _ = _ := by ring
  have hterm0 : 0 ≤ (Y : ℝ)/Real.log Y + Y*(Real.log ((B : ℝ)^10))^(3/2 : ℝ)/
      Real.sqrt ((B : ℝ)^10) := by positivity
  calc
    _ ≤ C*coefficientScale B*((Y : ℝ)/Real.log Y +
        Y*(Real.log ((B : ℝ)^10))^(3/2 : ℝ)/Real.sqrt ((B : ℝ)^10)) :=
      hbound B Y X θ hB hY hX hYX hminor
    _ ≤ C*(B : ℝ)^(1/2+ε)*(3*Y/(B : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hscale hC.le) hterm hterm0 (by positivity)
    _ = _ := by
      have he : (B : ℝ)^(1/2+ε)/(B : ℝ) = (B : ℝ)^(-1/2+ε) := by
        calc
          _ = (B : ℝ)^(1/2+ε)/(B : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hB0]; congr 1; ring
      calc
        _ = 3*C*Y*((B : ℝ)^(1/2+ε)/(B : ℝ)) := by ring
        _ = _ := by rw [he]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ComplexPartialSummation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem complex_partial_summation_bound (c : ℕ → ℂ) (φ φ' : ℝ → ℂ)
    {a b D M N : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (_hD : 0 ≤ D) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Set.Icc a b))
    (hvalue : ∀ t ∈ Set.Icc a b, ‖φ t‖ ≤ M)
    (hderiv : ∀ t ∈ Set.Icc a b, ‖φ' t‖ ≤ N)
    (hpartial : ∀ t ∈ Set.Icc a b, ‖∑ n ∈ Icc 0 ⌊t⌋₊, c n‖ ≤ D) :
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, φ n*c n‖ ≤ D*(2*M+N*(b-a)) := by
  have hd : ContinuousOn (deriv φ) (Set.Icc a b) :=
    hφ'.congr (fun t ht => (hφ t ht).deriv)
  have he := sum_mul_eq_sub_sub_integral_mul (c := c) ha hab
    (fun t ht => (hφ t ht).differentiableAt) hd.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at he
  have hint : ‖∫ t in a..b, deriv φ t*(∑ n ∈ Icc 0 ⌊t⌋₊, c n)‖ ≤ N*D*(b-a) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := fun t => deriv φ t*(∑ n ∈ Icc 0 ⌊t⌋₊, c n))
      (C := N*D) (fun t ht => by
        have ht' : t ∈ Set.Icc a b := Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc ht
        rw [(hφ t ht').deriv,norm_mul]
        exact mul_le_mul (hderiv t ht') (hpartial t ht') (norm_nonneg _) hN)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
  have hend (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ‖φ t*(∑ n ∈ Icc 0 ⌊t⌋₊, c n)‖ ≤ M*D := by
    rw [norm_mul]
    exact mul_le_mul (hvalue t ht) (hpartial t ht) (norm_nonneg _) hM
  rw [he]
  calc
    _ ≤ ‖φ b*(∑ n ∈ Icc 0 ⌊b⌋₊, c n)‖ +
        ‖φ a*(∑ n ∈ Icc 0 ⌊a⌋₊, c n)‖ +
        ‖∫ t in a..b, deriv φ t*(∑ n ∈ Icc 0 ⌊t⌋₊, c n)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ M*D+M*D+N*D*(b-a) :=
      (add_le_add) (add_le_add (hend b ⟨hab,le_rfl⟩) (hend a ⟨le_rfl,hab⟩)) hint
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/NonzeroGraphAtoms.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem firstFormAtom_nonzero_support (B L T : ℕ) (τ C : ℝ) (J : ℕ → ℂ)
    (N : ℕ) (D A : Finset ℕ) (m : ℕ)
    (h : firstFormAtom B L τ C (amplificationInnerWeight T) J N D m A ≠ 0) :
    (∏ p ∈ A, p)*m < N ∧ (∏ p ∈ D, p) ∣ (∏ p ∈ A, p)*m+1 ∧
      T*(∏ p ∈ D, p) < (∏ p ∈ A, p) ∧
      (∏ p ∈ A, p) < 2*(T*(∏ p ∈ D, p)) := by
  classical
  unfold firstFormAtom at h
  dsimp only at h
  split_ifs at h with hc
  · have hw : amplificationInnerWeight T (∏ p ∈ A, p) (∏ p ∈ D, p) ≠ 0 := by
      intro he
      simp only [he, mul_zero, Complex.ofReal_zero, zero_mul, ne_eq, not_true_eq_false] at h
    exact ⟨hc.1,hc.2,amplificationInnerWeight_support hw⟩
  · exact False.elim (h rfl)


theorem nonzero_atoms_small_coprime_lag {B L T : ℕ} (τ C : ℝ) (J : ℕ → ℂ)
    (N : ℕ) {D A E : Finset ℕ} (_hD : D ⊆ auxiliaryPrimes B)
    (hA : A ⊆ auxiliaryPrimes B) (hE : E ⊆ auxiliaryPrimes B) (hAE : A ≠ E)
    (hT : T ≤ auxiliaryCutoff B) (m : ℕ)
    (ha : firstFormAtom B L τ C (amplificationInnerWeight T) J N D m A ≠ 0)
    (hb : firstFormAtom B L τ C (amplificationInnerWeight T) J N D m E ≠ 0) :
    ∃ j : ℤ, j ≠ 0 ∧ j.natAbs < T ∧
      ((∏ p ∈ A, p : ℕ) : ℤ) - (∏ p ∈ E, p : ℕ) = j*(∏ p ∈ D, p : ℕ) ∧
      (∏ p ∈ A, p).Coprime (∏ p ∈ E, p) ∧
      (∏ p ∈ A, p).Coprime (∏ p ∈ D, p) ∧
      (∏ p ∈ E, p).Coprime (∏ p ∈ D, p) ∧
      (∏ p ∈ A, p).Coprime j.natAbs ∧ (∏ p ∈ E, p).Coprime j.natAbs := by
  obtain ⟨haN,hac,hwa⟩ := firstFormAtom_nonzero_support B L T τ C J N D A m ha
  obtain ⟨hbN,hbc,hwb⟩ := firstFormAtom_nonzero_support B L T τ C J N D E m hb
  have hab : (∏ p ∈ A, p) ≠ ∏ p ∈ E, p :=
    fun he => hAE (primeProduct_injective (auxiliaryPrimes_prime B) hA hE he)
  obtain ⟨j,hj0,hj,hjs⟩ := divisor_pair_small_lag hac hbc hab hwa hwb
  have haj := auxiliaryProduct_coprime_small hA (Int.natAbs_pos.mpr hj0) (hjs.le.trans hT)
  have hbj := auxiliaryProduct_coprime_small hE (Int.natAbs_pos.mpr hj0) (hjs.le.trans hT)
  have hac' := (coprime_of_divisor_linear_succ hac).1
  have hbc' := (coprime_of_divisor_linear_succ hbc).1
  exact ⟨j,hj0,hjs,hj,divisor_edge_coprime hac' haj hj,hac',hbc',haj,hbj⟩

theorem amplificationMultiplier_le_cutoff : ∀ᶠ B : ℕ in atTop,
    amplificationMultiplier B ≤ auxiliaryCutoff B := by
  filter_upwards [amplificationMultiplier_comparable,eventually_ge_atTop 1] with B hT hB
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpow : (B : ℝ)^(8/25 : ℝ) ≤ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hBr (by norm_num : (8/25 : ℝ) ≤ 1)
  have hTB : amplificationMultiplier B ≤ B := by exact_mod_cast hT.2.2.trans hpow
  have hbpow : B ≤ B ^ (1000 : ℕ) := le_self_pow₀ hB (by decide : (1000 : ℕ) ≠ 0)
  exact hTB.trans hbpow

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SmallBilinearVariables.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma nat_div_cast_le (N d : ℕ) (hd : 0 < d) :
    ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr
  exact_mod_cast Nat.div_mul_le_self N d

lemma prime_bilinear_inner_norm_le (c : ℕ → ℕ → ℂ) (N p : ℕ) (hp : p.Prime)
    (hc : ∀ m ∈ Ioc 0 (N/p), ‖c p m‖ ≤ Real.log p) :
    ‖∑ m ∈ Ioc 0 (N/p), c p m‖ ≤ (N:ℝ)*(Real.log p/p) := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 (N/p), ‖c p m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Ioc 0 (N/p), Real.log p := sum_le_sum hc
    _ = ((N/p:ℕ):ℝ)*Real.log p := by simp
    _ ≤ ((N:ℝ)/p)*Real.log p := mul_le_mul_of_nonneg_right
      (nat_div_cast_le N p hp.pos) (Real.log_natCast_nonneg p)
    _ = _ := by ring

theorem small_prime_bilinear_norm_le (c : ℕ → ℕ → ℂ) (N Z : ℕ)
    (hc : ∀ p ∈ Nat.primesLE Z, ∀ m ∈ Ioc 0 (N/p), ‖c p m‖ ≤ Real.log p) :
    ‖∑ p ∈ Nat.primesLE Z, ∑ m ∈ Ioc 0 (N/p), c p m‖ ≤
      N*Real.log 4*(1+Real.log Z) := by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE Z, ‖∑ m ∈ Ioc 0 (N/p), c p m‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Nat.primesLE Z, (N:ℝ)*(Real.log p/p) := by
      apply sum_le_sum
      intro p hp
      exact prime_bilinear_inner_norm_le c N p (Nat.mem_primesLE.mp hp).2 (hc p hp)
    _ = (N:ℝ)*∑ p ∈ Nat.primesLE Z, Real.log p/p := (mul_sum _ _ _).symm
    _ ≤ (N:ℝ)*(Real.log 4*(1+Real.log Z)) :=
      mul_le_mul_of_nonneg_left (prime_log_reciprocal_sum_le Z) (Nat.cast_nonneg N)
    _ = _ := by ring

lemma small_integer_inner_norm_le (c : ℕ → ℕ → ℂ) (N m : ℕ) (hm : 0 < m)
    (hc : ∀ p ∈ Nat.primesLE (N/m), ‖c p m‖ ≤ Real.log p) :
    ‖∑ p ∈ Nat.primesLE (N/m), c p m‖ ≤ Real.log 4*(N:ℝ)/m := by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE (N/m), ‖c p m‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Nat.primesLE (N/m), Real.log p := sum_le_sum hc
    _ = Chebyshev.theta ((N/m:ℕ):ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4*((N/m:ℕ):ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (N/m))
    _ ≤ Real.log 4*((N:ℝ)/m) := mul_le_mul_of_nonneg_left
      (nat_div_cast_le N m hm) (Real.log_nonneg (by norm_num))
    _ = _ := by ring

theorem small_integer_bilinear_norm_le (c : ℕ → ℕ → ℂ) (N Z : ℕ)
    (hc : ∀ m ∈ Ioc 0 Z, ∀ p ∈ Nat.primesLE (N/m), ‖c p m‖ ≤ Real.log p) :
    ‖∑ m ∈ Ioc 0 Z, ∑ p ∈ Nat.primesLE (N/m), c p m‖ ≤
      N*Real.log 4*(1+Real.log Z) := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 Z, ‖∑ p ∈ Nat.primesLE (N/m), c p m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Ioc 0 Z, Real.log 4*(N:ℝ)/m := by
      apply sum_le_sum
      intro m hm
      exact small_integer_inner_norm_le c N m (mem_Ioc.mp hm).1 (hc m hm)
    _ = (N:ℝ)*Real.log 4*∑ m ∈ Ioc 0 Z, 1/(m:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_initial_sum Z) (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/HyperbolaRounding.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma interval_sum_difference_norm (c : ℕ → ℂ) (Z K M : ℕ)
    (hZ : Z ≤ K) (hK : K ≤ M) (W : ℝ)
    (hc : ∀ m ∈ Ioc K M, ‖c m‖ ≤ W) :
    ‖(∑ m ∈ Ioc Z M, c m) - ∑ m ∈ Ioc Z K, c m‖ ≤ (M-K:ℕ)*W := by
  have he := sum_Ioc_consecutive c hZ hK
  rw [← he,add_sub_cancel_left]
  calc
    _ ≤ ∑ m ∈ Ioc K M, ‖c m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Ioc K M, W := sum_le_sum hc
    _ = _ := by simp

lemma rounded_cutoff_le (Z D M : ℕ) (hZ : Z ≤ M) :
    max Z (D*(M/D)) ≤ M := by
  exact max_le hZ (by simpa [mul_comm] using Nat.div_mul_le_self M D)

lemma rounded_cutoff_error (Z D M : ℕ) (hD : 0 < D) :
    M-max Z (D*(M/D)) < D := by
  have he : M-D*(M/D) = M % D := by
    have h := Nat.mod_add_div M D
    omega
  have hle : M-max Z (D*(M/D)) ≤ M-D*(M/D) :=
    Nat.sub_le_sub_left (le_max_right _ _) M
  exact (hle.trans_eq he).trans_lt (Nat.mod_lt M hD)

lemma rounded_hyperbola_error (P : Finset ℕ) (M : ℕ → ℕ)
    (c : ℕ → ℕ → ℂ) (Z D : ℕ) (hD : 0 < D)
    (hZ : ∀ p ∈ P, Z ≤ M p)
    (hc : ∀ p ∈ P, ∀ m ∈ Ioc Z (M p), ‖c p m‖ ≤ Real.log p) :
    ‖(∑ p ∈ P, ∑ m ∈ Ioc Z (M p), c p m) -
      ∑ p ∈ P, ∑ m ∈ Ioc Z (max Z (D*(M p/D))), c p m‖ ≤
      (D:ℝ)*∑ p ∈ P, Real.log p := by
  rw [←sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have hK := rounded_cutoff_le Z D (M p) (hZ p hp)
  have hn := interval_sum_difference_norm (c p) Z (max Z (D*(M p/D))) (M p)
    (le_max_left _ _) hK (Real.log p) (fun m hm => hc p hp m
      (mem_Ioc.mpr ⟨lt_of_le_of_lt (le_max_left _ _) (mem_Ioc.mp hm).1,
        (mem_Ioc.mp hm).2⟩))
  apply hn.trans
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (rounded_cutoff_error Z D (M p) hD).le)
    (Real.log_natCast_nonneg p)

lemma rounded_hyperbola_rectangles {R : Type*} [AddCommMonoid R]
    (P : Finset ℕ) (M : ℕ → ℕ) (c : ℕ → ℕ → R) (Z D H : ℕ)
    (hH : ∀ p ∈ P, M p/D < H) :
    (∑ p ∈ P, ∑ m ∈ Ioc Z (max Z (D*(M p/D))), c p m) =
      ∑ k ∈ range H, ∑ p ∈ P.filter (fun p => M p/D=k),
        ∑ m ∈ Ioc Z (max Z (D*k)), c p m := by
  classical
  symm
  calc
    _ = ∑ k ∈ range H, ∑ p ∈ P.filter (fun p => M p/D=k),
        ∑ m ∈ Ioc Z (max Z (D*(M p/D))), c p m := by
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = _ := sum_fiberwise_of_maps_to (fun p hp => mem_range.mpr (hH p hp)) _

lemma quotient_cell_count (M H : ℕ) (hH : 0 < H) :
    M/(M/H+1) < H := by
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos (M/H))).mpr
  have h := Nat.lt_mul_div_succ M hH
  simpa [mul_comm] using h

lemma quotient_cell_width (M H : ℕ) (hH : 0 < H) :
    ((M/H+1:ℕ):ℝ) ≤ (M:ℝ)/H+1 := by
  simp only [Nat.cast_add,Nat.cast_one]
  exact add_le_add (nat_div_cast_le M H hH) le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CoarseErrorLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology

theorem polynomial_error_div_tendsto {δ : ℕ → ℝ} {C p s : ℝ}
    (hC : 0 ≤ C) (hps : s < p)
    (hδ : ∀ᶠ B : ℕ in atTop, (B : ℝ) ^ (-s) ≤ δ B) :
    Tendsto (fun B : ℕ => C * (B : ℝ) ^ (-p) / δ B) atTop (𝓝 0) := by
  have hlim : Tendsto (fun B : ℕ => C * (B : ℝ) ^ (-(p - s))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hps)).comp tendsto_natCast_atTop_atTop).const_mul C
  have hb : ∀ᶠ B : ℕ in atTop,
      0 ≤ C * (B : ℝ) ^ (-p) / δ B ∧
        C * (B : ℝ) ^ (-p) / δ B ≤ C * (B : ℝ) ^ (-(p - s)) := by
    filter_upwards [hδ, eventually_gt_atTop 0] with B hδB hB
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
    have hlow : 0 < (B : ℝ) ^ (-s) := Real.rpow_pos_of_pos hB0 _
    have hn : 0 ≤ C * (B : ℝ) ^ (-p) := mul_nonneg hC (Real.rpow_nonneg hB0.le _)
    refine ⟨div_nonneg hn (hlow.trans_le hδB).le, ?_⟩
    calc
      _ ≤ C * (B : ℝ) ^ (-p) / (B : ℝ) ^ (-s) := div_le_div_of_nonneg_left hn hlow hδB
      _ = _ := by
        rw [mul_div_assoc, ← Real.rpow_sub hB0]
        congr 2
        ring
  exact squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) hlim

theorem channelMesh_fine_tendsto {m : ℕ} (hm : 0 < m) :
    Tendsto (fun B : ℕ => channelMesh (channelFineCount m B)) atTop (𝓝 0) := by
  have ht : Tendsto (fun B : ℕ => (5 / 2 : ℝ) / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun B => by unfold channelMesh; positivity) _ ht
  filter_upwards [eventually_ge_atTop 1] with B hB
  exact channelMesh_fine_upper hm hB

theorem channelMesh_fine_lower {m : ℕ} (hm : 0 < m) :
    ∀ᶠ B : ℕ in atTop, (B : ℝ) ^ (-(3 : ℝ)) ≤ channelMesh (channelFineCount m B) := by
  filter_upwards [channelFineCount_eventually_le_square hm, eventually_gt_atTop 0] with B hn hB
  simpa only [Nat.totient_one, Nat.cast_one, div_one] using
    (channel_atom_lower (q := 1) hB (channelFineCount_pos hm hB) hn (by omega : 1 ≤ B))

theorem coarseChannelError_fine_tendsto (A T M L θ mesh : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun B : ℕ => coarseChannelError A C T M L θ B
      (channelMesh (channelFineCount m B)) mesh (5 / 2)) atTop
      (𝓝 (8 * T * (2 * θ) ^ (1 / 4 : ℝ) * A + 20 * M * L * mesh)) := by
  let δ : ℕ → ℝ := fun B => channelMesh (channelFineCount m B)
  have hδ := channelMesh_fine_tendsto hm
  have hlow := channelMesh_fine_lower hm
  have hδsq : ∀ᶠ B : ℕ in atTop, (B : ℝ) ^ (-(6 : ℝ)) ≤ δ B * δ B := by
    filter_upwards [hlow, eventually_gt_atTop 0] with B hlowB hB
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
    have heq : (B : ℝ) ^ (-(6 : ℝ)) = (B : ℝ) ^ (-(3 : ℝ)) * (B : ℝ) ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add hB0]
      norm_num
    rw [heq]
    exact mul_self_le_mul_self (Real.rpow_nonneg hB0.le _) hlowB
  have hE := polynomial_error_div_tendsto hC (by norm_num : (3 : ℝ) < 80) hlow
  have hκ : Tendsto (fun B : ℕ => (9 / (8 * (auxiliaryCutoff B : ℝ))) / δ B) atTop (𝓝 0) := by
    apply (polynomial_error_div_tendsto (by norm_num : (0 : ℝ) ≤ 9 / 8)
      (by norm_num : (3 : ℝ) < 1000) hlow).congr'
    filter_upwards [eventually_gt_atTop 0] with B hB
    rw [primeComparisonError_power hB]
  have hκsq : Tendsto (fun B : ℕ => (9 / (8 * (auxiliaryCutoff B : ℝ))) / (δ B * δ B)) atTop (𝓝 0) := by
    apply (polynomial_error_div_tendsto (by norm_num : (0 : ℝ) ≤ 9 / 8)
      (by norm_num : (6 : ℝ) < 1000) hδsq).congr'
    filter_upwards [eventually_gt_atTop 0] with B hB
    rw [primeComparisonError_power hB]
  have hη : Tendsto (fun B : ℕ => C * (B : ℝ) ^ (-(80 : ℝ)) / δ B + L * δ B) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hE.add (hδ.const_mul L)
  have hrow : Tendsto (fun B : ℕ => A +
      (C * (B : ℝ) ^ (-(80 : ℝ)) + 9 / (8 * (auxiliaryCutoff B : ℝ))) / δ B)
      atTop (𝓝 A) := by
    simpa only [add_div, add_zero] using (hE.add hκ).const_add A
  have hinv : Tendsto (fun B : ℕ => 1 / auxiliaryRatio B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop auxiliaryRatio_tendsto
  have htail := (hinv.const_add (2 * θ)).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hfirst := ((htail.const_mul T).const_mul 8).mul hrow
  have hsecond := (((hη.const_mul (2 * M)).add (hη.pow 2)).add hκsq).const_add (2 * M * L * mesh)
  convert hfirst.add ((hsecond.const_mul 4).mul_const (5 / 2)) using 1
  · funext B
    unfold coarseChannelError
    dsimp only [δ]
    ring
  · norm_num
    ring

end JointDickman

end OAI

end
