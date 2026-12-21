import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure02
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure03
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure04

/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT License (adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open Cslib.NumberTheory

set_option maxHeartbeats 4000000 in
section
namespace OddTwin.Char3Prop26Final
noncomputable section
variable {F : Type*} [Field F]

/-! ### 1.0 Local Normalization & Divisor Helpers -/

theorem prod_factorSet_eq {F : Type*} [Field F] {f : F[X]} (hm : f.Monic) (hsq : Squarefree f) :
    (∏ p ∈ AsymmetricRough.factorSet f, p) = f := by
  have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq
  calc
    (∏ p ∈ AsymmetricRough.factorSet f, p)
      = (AsymmetricRough.factorSet f).val.prod := by simp [Finset.prod_val]
    _ = (normalizedFactors f).prod := by
        unfold AsymmetricRough.factorSet
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    _ = f := by
        rw [prod_normalizedFactors_eq hm.ne_zero, hm.normalize_eq_self]

theorem nf_and_deg_normalize {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    normalizedFactors (normalize f) = normalizedFactors f ∧ (normalize f).natDegree = f.natDegree := by
  have hassoc : Associated (normalize f) f := normalize_associated f
  have hnf : normalizedFactors (normalize f) = normalizedFactors f := by
    have hgm : (normalize f).Monic := Polynomial.monic_normalize hf
    exact le_antisymm
      ((dvd_iff_normalizedFactors_le_normalizedFactors hgm.ne_zero hf).mp hassoc.dvd)
      ((dvd_iff_normalizedFactors_le_normalizedFactors hf hgm.ne_zero).mp hassoc.symm.dvd)
  have hdeg : (normalize f).natDegree = f.natDegree := by
    obtain ⟨u, hu⟩ := hassoc
    obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hfu : normalize f * C c = f := by simpa [hc] using hu
    conv_rhs => rw [← hfu]
    rw [natDegree_mul_C hcU.ne_zero]
  exact ⟨hnf, hdeg⟩

theorem mem_sqfreeMonicDiv_iff {F : Type*} [Field F] {f d : F[X]} (hf : f ≠ 0) :
    d ∈ squarefreeMonicDivisors f ↔ d.Monic ∧ Squarefree d ∧ d ∣ f := by
  classical
  have hfs_prop : ∀ p ∈ AsymmetricRough.factorSet f, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hf).mp hp; ⟨h.1, h.2.1⟩
  have hnorm_U : ∀ U : Finset F[X], U ⊆ AsymmetricRough.factorSet f →
      normalizedFactors (factorProduct U) = U.val := fun U hU => by
    rw [show factorProduct U = U.val.prod by simp [factorProduct, Finset.prod_val],
      normalizedFactors_prod_eq _ (fun p hp => (hfs_prop p (hU hp)).1)]
    calc U.val.map normalize = U.val.map id :=
          Multiset.map_congr rfl fun p hp => (hfs_prop p (hU hp)).2.normalize_eq_self
      _ = U.val := Multiset.map_id _
  constructor
  · intro hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    have hS' := Finset.mem_powerset.mp hS
    have hSm : ∀ p ∈ S, p.Monic := fun p hp => (hfs_prop p (hS' hp)).2
    have hmon : (factorProduct S).Monic := monic_prod_of_monic S id hSm
    have hsq : Squarefree (factorProduct S) := by
      rw [squarefree_iff_nodup_normalizedFactors hmon.ne_zero, hnorm_U S hS']
      exact S.nodup
    have hdvd : factorProduct S ∣ f := by
      have hd1 : factorProduct S ∣ ∏ p ∈ AsymmetricRough.factorSet f, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hS'
      have hd2 : (∏ p ∈ AsymmetricRough.factorSet f, p) ∣ normalize f := by
        have hsub : AsymmetricRough.factorSet (normalize f) ⊆ AsymmetricRough.factorSet f := by
          intro p hp; show p ∈ (normalizedFactors f).toFinset
          rw [← (nf_and_deg_normalize hf).1]; exact hp
        have hprod := eq_prod_prime_pow_of_subset
          (fun p hp => ⟨(hfs_prop p hp).2, (hfs_prop p hp).1⟩) (Polynomial.monic_normalize hf) hsub
        rw [← hprod]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        have hc : 1 ≤ (normalizedFactors (normalize f)).count p := by
          rw [(nf_and_deg_normalize hf).1]
          exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
        simpa only [pow_one] using pow_dvd_pow p hc
      exact hd1.trans (hd2.trans (normalize_associated f).dvd)
    exact ⟨hmon, hsq, hdvd⟩
  · rintro ⟨hdm, hdsq, hdf⟩
    have hsub : AsymmetricRough.factorSet d ⊆ AsymmetricRough.factorSet f := fun p hp => by
      obtain ⟨hpi, hpm, hpd⟩ := (AsymmetricRough.mem_factorSet hdm.ne_zero).mp hp
      exact (AsymmetricRough.mem_factorSet hf).mpr ⟨hpi, hpm, hpd.trans hdf⟩
    refine Finset.mem_image.mpr ⟨AsymmetricRough.factorSet d, Finset.mem_powerset.mpr hsub, ?_⟩
    exact prod_factorSet_eq hdm hdsq

theorem exists_irred_dvd_of_not_coprime {F : Type*} [Field F] {a b : F[X]}
    (hnot : ¬ IsCoprime a b) (ha : a ≠ 0) :
    ∃ p : F[X], Irreducible p ∧ p ∣ a ∧ p ∣ b := by
  let g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hgu : ¬ IsUnit g := fun hu => hnot (by
    obtain ⟨u, huEq⟩ := hu
    have h1 := EuclideanDomain.gcd_eq_gcd_ab a b
    refine ⟨EuclideanDomain.gcdA a b * ((u⁻¹ : F[X]ˣ) : F[X]),
      EuclideanDomain.gcdB a b * ((u⁻¹ : F[X]ˣ) : F[X]), ?_⟩
    have : g * ((u⁻¹ : F[X]ˣ) : F[X]) = 1 := by rw [← huEq, Units.mul_inv]
    calc _ = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * ((u⁻¹ : F[X]ˣ) : F[X]) := by ring
      _ = g * ((u⁻¹ : F[X]ˣ) : F[X]) := by rw [← h1]
      _ = 1 := this)
  obtain ⟨p, hpi, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hgne
  exact ⟨p, hpi, hpg.trans (EuclideanDomain.gcd_dvd_left a b),
    hpg.trans (EuclideanDomain.gcd_dvd_right a b)⟩

/-! ### 1.1 Discrete Roots-of-Unity Extraction & Subexponential `log`-Power Prefactors -/

/-- Exact discrete Fourier orthogonality on `Fin M`: for `M > 0`, `k < M`, `i < M`,
`(M : ℂ)⁻¹ * ∑ m : Fin M, exp(2πi m (k - i) / M) = if k = i then 1 else 0`. -/
theorem discrete_fourier_orth {M : ℕ} (hM : 0 < M) (k i : ℕ) (hk : k < M) (hi : i < M) :
    ((M : ℂ)⁻¹) * ∑ m : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * ((k : ℂ) - (i : ℂ))) / (M : ℂ)) =
      if k = i then 1 else 0 := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hki : k = i
  · subst hki
    simp [hMne]
  · rw [ite_eq_right hki]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (i : ℂ)) / (M : ℂ))
    have hω_pow : ∀ m : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * ((k : ℂ) - (i : ℂ))) / (M : ℂ)) =
          ω ^ m := fun m => by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hωM : ω ^ M = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hEq : (M : ℂ) * (2 * Real.pi * Complex.I * ((k : ℂ) - (i : ℂ)) / (M : ℂ)) =
          (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hMne]; push_cast; ring
      have hexp1 : Complex.exp ((((k : ℤ) - (i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) - (i : ℤ))
      rw [hEq, hexp1]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hEq : ((k : ℂ) - (i : ℂ)) = (n : ℂ) * (M : ℂ) := by
        have h' : 2 * Real.pi * Complex.I * (((k : ℂ) - (i : ℂ)) / (M : ℂ)) =
            2 * Real.pi * Complex.I * (n : ℂ) := by
          calc
            2 * Real.pi * Complex.I * (((k : ℂ) - (i : ℂ)) / (M : ℂ))
              = 2 * Real.pi * Complex.I * ((k : ℂ) - (i : ℂ)) / (M : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
        have h'' := mul_left_cancel₀ h2piI h'
        exact (div_eq_iff hMne).mp h''
      have hEqZ : (k : ℤ) - (i : ℤ) = n * (M : ℤ) := by
        exact_mod_cast hEq
      have hdvd : (M : ℤ) ∣ (k : ℤ) - (i : ℤ) := ⟨n, by linarith⟩
      have hlt : |(k : ℤ) - (i : ℤ)| < (M : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hnz : (k : ℤ) - (i : ℤ) ≠ 0 := by omega
      have hle : (M : ℤ) ≤ |(k : ℤ) - (i : ℤ)| := by
        refine Int.le_of_dvd (abs_pos.mpr hnz) ?_
        rcases le_or_gt 0 ((k : ℤ) - (i : ℤ)) with h | h
        · simpa [abs_of_nonneg h] using hdvd
        · simpa [abs_of_neg h] using dvd_neg.mpr hdvd
      omega
    have hsum : (∑ m : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * ((k : ℂ) - (i : ℂ))) / (M : ℂ))) =
        ∑ m ∈ range M, ω ^ m := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => hω_pow m.val
    rw [hsum, geom_sum_eq hωne, hωM, sub_self, zero_div, mul_zero]

/-- Exact discrete Fourier orthogonality for signed integer shifts `a : ℤ` with `|a| < M`. -/
theorem discrete_fourier_orth_int {M : ℕ} (hM : 0 < M) (a : ℤ) (ha : |a| < (M : ℤ)) :
    ((M : ℂ)⁻¹) * ∑ m : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * (a : ℂ)) / (M : ℂ)) =
      if a = 0 then 1 else 0 := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases ha0 : a = 0
  · subst ha0; simp [hMne]
  · rw [ite_eq_right ha0]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ))
    have hω_pow : ∀ m : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (a : ℂ)) / (M : ℂ)) = ω ^ m := fun m => by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hωM : ω ^ M = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have hEq : (M : ℂ) * (2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ)) =
          (a : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hMne]
      rw [hEq, Complex.exp_int_mul_two_pi_mul_I]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hEq : (a : ℂ) = (n : ℂ) * (M : ℂ) := by
        have h' : 2 * Real.pi * Complex.I * ((a : ℂ) / (M : ℂ)) =
            2 * Real.pi * Complex.I * (n : ℂ) := by
          calc
            2 * Real.pi * Complex.I * ((a : ℂ) / (M : ℂ))
              = 2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
        exact (div_eq_iff hMne).mp (mul_left_cancel₀ h2piI h')
      have hEqZ : a = n * (M : ℤ) := by exact_mod_cast hEq
      have hdvd : (M : ℤ) ∣ a := ⟨n, by linarith⟩
      have hle : (M : ℤ) ≤ |a| := by
        refine Int.le_of_dvd (abs_pos.mpr ha0) ?_
        rcases le_or_gt 0 a with h | h
        · simpa [abs_of_nonneg h] using hdvd
        · simpa [abs_of_neg h] using dvd_neg.mpr hdvd
      omega
    have hsum : (∑ m : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * (a : ℂ)) / (M : ℂ))) =
        ∑ m ∈ range M, ω ^ m := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => hω_pow m.val
    rw [hsum, geom_sum_eq hωne, hωM, sub_self, zero_div, mul_zero]

/-- Exact finite-sum extraction of `smoothCount D i` for ANY nonzero `D : F[X]`, ANY `i : ℕ`,
and ANY `ρ > 0`, with `M := i * (D.natDegree + 1) + 1`. -/
theorem smoothCount_eq_discrete_fourier {F : Type*} [Field F] [Fintype F]
    {D : F[X]} (hD : D ≠ 0) (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    let M : ℕ := i * (D.natDegree + 1) + 1
    let z (m : Fin M) : ℂ :=
      (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (M : ℂ))
    ((smoothCount (F := F) D i : ℕ) : ℂ) =
      (M : ℂ)⁻¹ * ∑ m : Fin M,
        (z m)⁻¹ ^ i *
          ∏ π ∈ AsymmetricRough.factorSet D, ∑ e ∈ range (i + 1), (z m) ^ (e * π.natDegree) := by
  classical
  dsimp only
  set K : ℕ := i * (D.natDegree + 1) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  let S : Finset F[X] := AsymmetricRough.factorSet D
  have hS : ∀ π ∈ S, π.Monic ∧ Irreducible π := fun π hπ =>
    let h := (AsymmetricRough.mem_factorSet hD).mp hπ; ⟨h.2.1, h.1⟩
  let z (m : Fin K) : ℂ :=
    (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))
  have hexp : ∀ m : Fin K,
      (∏ π ∈ S, ∑ k ∈ range (i + 1), (z m) ^ (k * π.natDegree)) =
        ∑ e : ↥S → Fin (i + 1), (z m) ^ (∑ π : ↥S, (e π).val * π.1.natDegree) := fun m => by
    have h1 : (∏ π ∈ S, ∑ k ∈ range (i + 1), (z m) ^ (k * π.natDegree)) =
        ∏ π : ↥S, ∑ k : Fin (i + 1), (z m) ^ (k.val * π.1.natDegree) := by
      rw [← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun _ _ => (Fin.sum_univ_eq_sum_range _ _).symm
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
  have hdeg_sum_le : ∀ e : ↥S → Fin (i + 1),
      (∑ π : ↥S, (e π).val * π.1.natDegree) < K := fun e => by
    have h1 : (∑ π : ↥S, (e π).val * π.1.natDegree) ≤ ∑ π : ↥S, i * π.1.natDegree :=
      Finset.sum_le_sum fun π _ => Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (e π).2)
    have h2 : (∑ π : ↥S, π.1.natDegree) ≤ D.natDegree := by
      rw [Finset.sum_coe_sort S (fun π => π.natDegree)]
      have hsub : AsymmetricRough.factorSet (normalize D) ⊆ S := by
        intro π hπ; show π ∈ (normalizedFactors D).toFinset
        rw [← (nf_and_deg_normalize hD).1]; exact hπ
      have h3 := natDegree_eq_sum_count_mul_natDegree
        (fun π hπ => hS π hπ) (Polynomial.monic_normalize hD) hsub
      rw [(nf_and_deg_normalize hD).2, (nf_and_deg_normalize hD).1] at h3
      rw [h3]
      refine Finset.sum_le_sum fun π hπ => ?_
      have hc : 1 ≤ (normalizedFactors D).count π :=
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hπ)
      exact Nat.le_mul_of_pos_left _ hc
    have h4 : (∑ π : ↥S, i * π.1.natDegree) = i * ∑ π : ↥S, π.1.natDegree :=
      (Finset.mul_sum _ _ _).symm
    have h5 : i * (∑ π : ↥S, π.1.natDegree) ≤ i * D.natDegree := Nat.mul_le_mul_left i h2
    have h6 : i * D.natDegree ≤ i * (D.natDegree + 1) := Nat.mul_le_mul_left i (Nat.le_succ _)
    omega
  have hi_lt : i < K := by
    have h1 : i ≤ i * (D.natDegree + 1) := Nat.le_mul_of_pos_right i (Nat.succ_pos _)
    omega
  have hRHS :
      (K : ℂ)⁻¹ * ∑ m : Fin K,
          (z m)⁻¹ ^ i * ∏ π ∈ S, ∑ k ∈ range (i + 1), (z m) ^ (k * π.natDegree) =
        ∑ e : ↥S → Fin (i + 1), if (∑ π : ↥S, (e π).val * π.1.natDegree) = i then (1 : ℂ) else 0 := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    set k : ℕ := ∑ π : ↥S, (e π).val * π.1.natDegree
    have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have hterm : ∀ m : Fin K,
        (K : ℂ)⁻¹ * ((z m)⁻¹ ^ i * (z m) ^ k) =
          (ρ : ℂ) ^ ((k : ℤ) - (i : ℤ)) *
            ((K : ℂ)⁻¹ *
              Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * ((k : ℂ) - (i : ℂ))) / (K : ℂ))) := fun m => by
      dsimp only [z]
      rw [inv_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_inv,
        ← Complex.exp_neg]
      have h1 : (ρ : ℂ) ^ i = (ρ : ℂ) ^ (i : ℤ) := (zpow_natCast _ _).symm
      have h2 : (ρ : ℂ) ^ k = (ρ : ℂ) ^ (k : ℤ) := (zpow_natCast _ _).symm
      rw [h1, h2, ← zpow_neg]
      calc
        (K : ℂ)⁻¹ * ((ρ : ℂ) ^ (-(i : ℤ)) *
            Complex.exp (-((i : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ)))) *
            ((ρ : ℂ) ^ (k : ℤ) *
              Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ)))))
          = ((ρ : ℂ) ^ (k : ℤ) * (ρ : ℂ) ^ (-(i : ℤ))) *
              ((K : ℂ)⁻¹ * (Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))) *
               Complex.exp (-((i : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ)))))) := by ring
        _ = (ρ : ℂ) ^ ((k : ℤ) - (i : ℤ)) *
              ((K : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * ((k : ℂ) - (i : ℂ))) / (K : ℂ))) := by
            rw [← zpow_add₀ hρne, ← sub_eq_add_neg, ← Complex.exp_add]
            congr 3; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [discrete_fourier_orth hKpos k i (hdeg_sum_le e) hi_lt]
    by_cases hki : k = i <;> simp [hki]
  rw [hRHS, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  let Eset := (Finset.univ : Finset (↥S → Fin (i + 1))).filter
    (fun e => (∑ π : ↥S, (e π).val * π.1.natDegree) = i)
  let Mset := (Finset.univ : Finset (OddTwin.M F i)).filter (fun s => AsymmetricRough.factorSet s.val ⊆ S)
  have hsm_eq : smoothCount (F := F) D i = Mset.card := by
    unfold smoothCount
    congr 1; ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, S]
    constructor
    · intro h p hp
      have hpi := (AsymmetricRough.mem_factorSet s.2.1.ne_zero).mp hp
      exact (AsymmetricRough.mem_factorSet hD).mpr ⟨hpi.1, hpi.2.1, h.2 p hp⟩
    · intro h
      exact ⟨s.2.1, fun p hp => ((AsymmetricRough.mem_factorSet hD).mp (h hp)).2.2⟩
  rw [hsm_eq]
  change Mset.card = Eset.card
  refine Finset.card_bij
    (fun s hs => fun π : ↥S =>
      ⟨(normalizedFactors s.val).count π.1, by
        have hle : (normalizedFactors s.val).count π.1 * π.1.natDegree ≤ s.val.natDegree := by
          have hEq := natDegree_eq_sum_count_mul_natDegree (fun p hp => hS p hp) s.2.1
            (Finset.mem_filter.mp hs).2
          rw [hEq]
          exact Finset.single_le_sum (f := fun p => (normalizedFactors s.val).count p * p.natDegree)
            (fun _ _ => Nat.zero_le _) π.2
        have hpdeg := (hS π.1 π.2).2.natDegree_pos
        have h1 : (normalizedFactors s.val).count π.1 ≤ (normalizedFactors s.val).count π.1 * π.1.natDegree :=
          Nat.le_mul_of_pos_right _ hpdeg
        rw [s.2.2] at hle; omega⟩)
    ?_ ?_ ?_
  · intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.sum_coe_sort S (fun π => (normalizedFactors s.val).count π * π.natDegree)]
    have hEq := natDegree_eq_sum_count_mul_natDegree (fun p hp => hS p hp) s.2.1
      (Finset.mem_filter.mp hs).2
    exact hEq.symm.trans s.2.2
  · intro s₁ hs₁ s₂ hs₂ hEq
    apply Subtype.ext
    have h1 := eq_prod_prime_pow_of_subset (fun p hp => hS p hp) s₁.2.1 (Finset.mem_filter.mp hs₁).2
    have h2 := eq_prod_prime_pow_of_subset (fun p hp => hS p hp) s₂.2.1 (Finset.mem_filter.mp hs₂).2
    rw [← h1, ← h2]
    refine Finset.prod_congr rfl fun π hπ => ?_
    have := congrArg Fin.val (congrFun hEq ⟨π, hπ⟩)
    simp only at this
    rw [this]
  · intro e he
    let f : F[X] := ∏ π : ↥S, π.1 ^ (e π).val
    let ef : F[X] → ℕ := fun π => if h : π ∈ S then (e ⟨π, h⟩).val else 0
    have hf_eq : f = ∏ π ∈ S, π ^ ef π := by
      dsimp only [f, ef]
      rw [← Finset.prod_coe_sort S (fun π => π ^ (if h : π ∈ S then (e ⟨π, h⟩).val else 0))]
      exact Finset.prod_congr rfl fun π _ => by simp [π.2]
    obtain ⟨hfm, hfc⟩ := normalizedFactors_prod_prime_pow_count (fun p hp => hS p hp) ef
    rw [← hf_eq] at hfm hfc
    have hfdeg : f.natDegree = i := by
      rw [hf_eq, natDegree_prod_of_monic S _ (fun π hπ => (hS π hπ).1.pow _)]
      have hsum_eq : (∑ π ∈ S, (π ^ ef π).natDegree) = ∑ π : ↥S, (e π).val * π.1.natDegree := by
        rw [← Finset.sum_coe_sort S (fun π => (π ^ ef π).natDegree)]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [natDegree_pow]; simp [ef, π.2]
      rw [hsum_eq]
      exact (Finset.mem_filter.mp he).2
    have hfsub : AsymmetricRough.factorSet f ⊆ S := by
      intro π hπ
      have hcpos : 0 < (normalizedFactors f).count π := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hπ)
      rw [hfc π] at hcpos
      by_contra hnot
      simp [hnot] at hcpos
    refine ⟨⟨f, hfm, hfdeg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfsub⟩, ?_⟩
    funext π
    apply Fin.ext
    simp only [hfc π.1, ite_eq_left π.2, ef, dite_eq_left π.2]

/-- Elementary geometric truncation bound: for `‖z‖ ≤ ρ < 1` and `d ≥ 1`,
`‖∑ e ∈ range (i + 1), z ^ (e * d)‖ ≤ 2 / (1 - ρ)`. -/
theorem norm_geom_trunc_le {z : ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hz : ‖z‖ ≤ ρ)
    (i : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ‖∑ e ∈ range (i + 1), z ^ (e * d)‖ ≤ 2 / (1 - ρ) := by
  have hzd : ‖z ^ d‖ ≤ ρ := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz d).trans (pow_le_of_le_one hρ0 hρ1.le (by omega))
  have hne : z ^ d ≠ 1 := fun h => by
    have : ‖z ^ d‖ = 1 := by rw [h, norm_one]
    linarith
  have hrew : (∑ e ∈ range (i + 1), z ^ (e * d)) = ∑ e ∈ range (i + 1), (z ^ d) ^ e :=
    Finset.sum_congr rfl fun e _ => by rw [mul_comm, pow_mul]
  rw [hrew, geom_sum_eq hne, norm_div]
  have hnum : ‖(z ^ d) ^ (i + 1) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    have : ‖z ^ d‖ ^ (i + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hzd.trans hρ1.le)
    linarith
  have hden : 1 - ρ ≤ ‖z ^ d - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z ^ d)
    rw [norm_one, norm_sub_rev] at this
    linarith
  exact div_le_div₀ (by norm_num) hnum (by linarith) hden

/-- Radius parameter `ρ(a) = 1 - 1 / max 2 (log (a + 2))` and circle radius `r₀(a) = 20 * max 2 (log (a + 2))`. -/
def reflRho (a : ℕ) : ℝ := 1 - (max 2 (Real.log ((a : ℝ) + 2)))⁻¹
def reflR0 (a : ℕ) : ℝ := 20 * max 2 (Real.log ((a : ℝ) + 2))

theorem reflRho_bounds (a : ℕ) : (1 / 2 : ℝ) ≤ reflRho a ∧ reflRho a < 1 := by
  have hm : (2 : ℝ) ≤ max 2 (Real.log ((a : ℝ) + 2)) := le_max_left _ _
  have hinv_le : (max 2 (Real.log ((a : ℝ) + 2)))⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hm
  have hinv_pos : 0 < (max 2 (Real.log ((a : ℝ) + 2)))⁻¹ := inv_pos.mpr (by linarith)
  unfold reflRho
  exact ⟨by linarith, by linarith⟩

theorem norm_geom_trunc_reflRho_le {z : ℂ} {a i d : ℕ} (hd : 1 ≤ d) (hz : ‖z‖ ≤ reflRho a) :
    ‖∑ e ∈ range (i + 1), z ^ (e * d)‖ ≤ reflR0 a / 10 := by
  have ⟨hlo, hhi⟩ := reflRho_bounds a
  have h := norm_geom_trunc_le (by linarith) hhi hz i hd
  have h1sub : 1 - reflRho a = (max 2 (Real.log ((a : ℝ) + 2)))⁻¹ := by unfold reflRho; ring
  rw [h1sub, div_inv_eq_mul] at h
  refine h.trans_eq ?_
  unfold reflR0; ring

/-- Subexponential bound `(reflRho a)⁻¹ ^ i ≤ C * q^(ε * a)` for ALL `a, i : ℕ` with `i ≤ a`. -/
theorem reflRho_inv_pow_le {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a i : ℕ, i ≤ a → (reflRho a)⁻¹ ^ i ≤ C * q ^ (ε * (a : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let A : ℕ := Nat.ceil (Real.exp (2 / (ε * Real.log q)))
  refine ⟨(2 : ℝ) ^ A, by positivity, fun a i hia => ?_⟩
  have ⟨hlo, hhi⟩ := reflRho_bounds a
  by_cases ha : a ≤ A
  · have h1 : (reflRho a)⁻¹ ≤ 2 := by
      have : (reflRho a)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlo
      norm_num at this; exact this
    have h2 : (reflRho a)⁻¹ ^ i ≤ (2 : ℝ) ^ A :=
      (pow_le_pow_left₀ (by positivity) h1 i).trans (pow_le_pow_right₀ (by norm_num) (hia.trans ha))
    have h3 : (1 : ℝ) ≤ q ^ (ε * (a : ℝ)) := Real.one_le_rpow hq.le (by positivity)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) A]
  · have hAa : A ≤ a := by omega
    have hexp_le : Real.exp (2 / (ε * Real.log q)) ≤ (a : ℝ) + 2 :=
      (Nat.le_ceil _).trans (by exact_mod_cast (hAa.trans (Nat.le_add_right a 2)))
    have hlog_ge : 2 / (ε * Real.log q) ≤ Real.log ((a : ℝ) + 2) := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h
    have hm_ge : 2 / (ε * Real.log q) ≤ max 2 (Real.log ((a : ℝ) + 2)) :=
      hlog_ge.trans (le_max_right _ _)
    set t : ℝ := (max 2 (Real.log ((a : ℝ) + 2)))⁻¹
    have ht0 : 0 < t := inv_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    have ht_half : t ≤ 1 / 2 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
    have ht_le : 2 * t ≤ ε * Real.log q := by
      have h1 : t ≤ ε * Real.log q / 2 := by
        simpa only [inv_div] using inv_anti₀ (by positivity : 0 < 2 / (ε * Real.log q)) hm_ge
      linarith
    have hinv_exp : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
      have hpos : 0 < 1 - t := by linarith
      rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
      have h1 : 1 - 2 * t ≤ Real.exp (-2 * t) := by linarith [Real.add_one_le_exp (-2 * t)]
      -- Wait: `1 - 2t ≤ 1 - t` is backwards! Use `1 + 2t ≤ exp(2t)` and `(1-t)(1+2t) = 1 + t - 2t² ≥ 1` for `t ≤ 1/2`!
      have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
      have h3 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
      have h4 : 1 ≤ (1 - t) * Real.exp (2 * t) := h2.trans (mul_le_mul_of_nonneg_left h3 hpos.le)
      calc
        Real.exp (-(2 * t)) = (Real.exp (2 * t))⁻¹ := Real.exp_neg (2 * t)
        _ ≤ 1 - t := (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
    have hrho_eq : reflRho a = 1 - t := rfl
    calc
      (reflRho a)⁻¹ ^ i ≤ (Real.exp (2 * t)) ^ i :=
        pow_le_pow_left₀ (by positivity) (hrho_eq ▸ hinv_exp) i
      _ = Real.exp ((i : ℝ) * (2 * t)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((a : ℝ) * (ε * Real.log q)) := by
        refine Real.exp_le_exp.mpr ?_
        have hiaR : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast hia
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
      _ = q ^ (ε * (a : ℝ)) := by rw [Real.rpow_def_of_pos hq0]; ring_nf
      _ ≤ (2 : ℝ) ^ A * q ^ (ε * (a : ℝ)) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hq0.le _) (one_le_pow₀ (by norm_num))

/-- Elementary subexponential bound `(reflR0 a) ^ (factorSet f).card ≤ C * q^(ε * a)` for ALL
`a : ℕ` and ALL nonzero `f : F[X]` with `f.natDegree ≤ a`. -/
theorem reflR0_pow_omega_le {F : Type*} [Field F] [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (f : F[X]), f ≠ 0 → f.natDegree ≤ a →
      (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤
        C * (Fintype.card F : ℝ) ^ (ε * (a : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := by positivity
  -- Use `M_K : (log x)^K / x → 0`, or even simpler: `x^(1/2)`!
  -- Wait: `q^(D-1) ≤ q * r₀^(1/ε₁)`, so `2 * q^(D-1) * log r₀ ≤ 2 * q * r₀^(1/ε₁ + 1) ≤ ε₁ * log q * a`
  -- using `(2 * q / (ε₁ * log q)) * (20 * log(a+2))^m ≤ a`, proved via `log u ≤ u / m`!
  let m : ℕ := Nat.ceil (1 / ε₁) + 1
  have hm_ge : 1 / ε₁ ≤ (m : ℝ) - 1 := by
    have := Nat.le_ceil (1 / ε₁); dsimp only [m]; push_cast; linarith
  have hm_pos : 0 < m := Nat.succ_pos _
  let K : ℝ := 2 * q / (ε₁ * Real.log q) * (40 : ℝ) ^ m * (2 * (m : ℝ)) ^ m
  have hKpos : 0 < K := by positivity
  -- For any `x ≥ 1`, `log x = 2m * log (x^(1/(2m))) ≤ 2m * x^(1/(2m))`, so `(log x)^m ≤ (2m)^m * sqrt x`.
  have hlog_pow_le : ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ m ≤ (2 * (m : ℝ)) ^ m * Real.sqrt x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1 : Real.log (x ^ (2 * (m : ℝ))⁻¹) ≤ x ^ (2 * (m : ℝ))⁻¹ := by
      have hp : 0 < x ^ (2 * (m : ℝ))⁻¹ := Real.rpow_pos_of_pos hx0 _
      linarith [Real.log_le_sub_one_of_pos hp]
    rw [Real.log_rpow hx0] at h1
    have h2 : Real.log x ≤ (2 * (m : ℝ)) * x ^ (2 * (m : ℝ))⁻¹ := by
      have hm2 : 0 < 2 * (m : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left h1 hm2.le
      have hcancel : (2 * (m : ℝ)) * ((2 * (m : ℝ))⁻¹ * Real.log x) = Real.log x := by
        field_simp [hm2.ne']
      linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have h3 : (Real.log x) ^ m ≤ ((2 * (m : ℝ)) * x ^ (2 * (m : ℝ))⁻¹) ^ m :=
      pow_le_pow_left₀ hlog_nn h2 m
    refine h3.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (x ^ (2 * (m : ℝ))⁻¹) m, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    congr 2; have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hmne]
  let A : ℕ := max 4 (Nat.ceil (2 * K ^ 2))
  let CA : ℝ := (reflR0 A) ^ A
  have hr0_ge1 : ∀ a : ℕ, 1 ≤ reflR0 a := fun a => by
    unfold reflR0; linarith [le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2))]
  have hCA_ge1 : 1 ≤ CA := one_le_pow₀ (hr0_ge1 A)
  refine ⟨CA, by linarith, fun a f hf hdeg => ?_⟩
  by_cases ha : a ≤ A
  · have hω : (AsymmetricRough.factorSet f).card ≤ a := by
      calc
        (AsymmetricRough.factorSet f).card
          ≤ ∑ p ∈ AsymmetricRough.factorSet f, p.natDegree := by
            rw [Finset.card_eq_sum_ones]
            exact Finset.sum_le_sum fun p hp => ((AsymmetricRough.mem_factorSet hf).mp hp).1.natDegree_pos
        _ ≤ f.natDegree := by
            have hS : ∀ p ∈ AsymmetricRough.factorSet f, p.Monic ∧ Irreducible p := fun p hp =>
              let h := (AsymmetricRough.mem_factorSet hf).mp hp; ⟨h.2.1, h.1⟩
            have hsub : AsymmetricRough.factorSet (normalize f) ⊆ AsymmetricRough.factorSet f := by
              intro p hp; show p ∈ (normalizedFactors f).toFinset
              rw [← (nf_and_deg_normalize hf).1]; exact hp
            have hEq := natDegree_eq_sum_count_mul_natDegree hS (Polynomial.monic_normalize hf) hsub
            rw [(nf_and_deg_normalize hf).2, (nf_and_deg_normalize hf).1] at hEq
            rw [hEq]
            exact Finset.sum_le_sum fun p hp =>
              Nat.le_mul_of_pos_left _ (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp))
        _ ≤ a := hdeg
    have hr0_mono : reflR0 a ≤ reflR0 A := by
      unfold reflR0
      gcongr
    have hpow : (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤ CA :=
      (pow_le_pow_left₀ (by linarith [hr0_ge1 a]) hr0_mono _).trans
        (pow_le_pow_right₀ (hr0_ge1 A) (hω.trans ha))
    exact hpow.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hq1.le (by positivity)))
  · have hAa : A ≤ a := by omega
    have ha4 : 4 ≤ a := (le_max_left _ _).trans hAa
    have hlog_ge1 : 1 ≤ Real.log ((a : ℝ) + 2) := by
      have he1 : Real.exp 1 ≤ (a : ℝ) + 2 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have haR : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha4
        linarith
      have := Real.log_le_log (Real.exp_pos 1) he1; rwa [Real.log_exp] at this
    set L : ℝ := max 2 (Real.log ((a : ℝ) + 2))
    have hL_le : L ≤ 2 * Real.log ((a : ℝ) + 2) := max_le (by linarith) (by linarith)
    set r0 : ℝ := reflR0 a
    have hr0_eq : r0 = 20 * L := rfl
    have hr0_ge40 : 40 ≤ r0 := by unfold r0 reflR0; linarith [le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2))]
    let D : ℕ := Nat.ceil (Real.log r0 / (ε₁ * Real.log q)) + 1
    have hD_pos : 0 < D := Nat.succ_pos _
    have hr0_le_qD : r0 ≤ q ^ (ε₁ * (D : ℝ)) := by
      have hα : 0 < ε₁ * Real.log q := mul_pos hε₁ hlogq
      have hc : Real.log r0 / (ε₁ * Real.log q) ≤ (D : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have h1 : Real.log r0 ≤ ε₁ * Real.log q * (D : ℝ) := by
        have := (div_le_iff₀ hα).mp hc; linarith
      calc
        r0 = Real.exp (Real.log r0) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (ε₁ * Real.log q * (D : ℝ)) := Real.exp_le_exp.mpr h1
        _ = q ^ (ε₁ * (D : ℝ)) := by rw [Real.rpow_def_of_pos hq0]; congr 1; ring
    let S := AsymmetricRough.factorSet f
    let Ssmall := S.filter fun p => p.natDegree < D
    let Sbig := S.filter fun p => ¬ p.natDegree < D
    have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
      let h := (AsymmetricRough.mem_factorSet hf).mp hp; ⟨h.2.1, h.1⟩
    have hpart : S.card = Ssmall.card + Sbig.card := by
      have := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S (fun p => p.natDegree < D))
      rw [Finset.filter_union_filter_not_eq] at this
      exact this
    have hbig : r0 ^ Sbig.card ≤ q ^ (ε₁ * (a : ℝ)) := by
      calc
        r0 ^ Sbig.card = ∏ _p ∈ Sbig, r0 := by simp
        _ ≤ ∏ p ∈ Sbig, q ^ (ε₁ * (p.natDegree : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun p hp => ?_
            have hpD : D ≤ p.natDegree := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
            exact hr0_le_qD.trans (Real.rpow_le_rpow_of_exponent_le hq1.le
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hpD) hε₁.le))
        _ = q ^ (ε₁ * ((∑ p ∈ Sbig, p.natDegree : ℕ) : ℝ)) := by
            rw [← Real.rpow_sum_of_pos hq0, ← Finset.mul_sum, ← Nat.cast_sum]
        _ ≤ q ^ (ε₁ * (a : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hq1.le (mul_le_mul_of_nonneg_left ?_ hε₁.le)
            have hsum_le : (∑ p ∈ Sbig, p.natDegree) ≤ f.natDegree := by
              have hsub : AsymmetricRough.factorSet (normalize f) ⊆ S := by
                intro p hp; show p ∈ (normalizedFactors f).toFinset
                rw [← (nf_and_deg_normalize hf).1]; exact hp
              have hEq := natDegree_eq_sum_count_mul_natDegree hS (Polynomial.monic_normalize hf) hsub
              rw [(nf_and_deg_normalize hf).2, (nf_and_deg_normalize hf).1] at hEq
              rw [hEq]
              calc
                ∑ p ∈ Sbig, p.natDegree ≤ ∑ p ∈ S, p.natDegree :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                _ ≤ ∑ p ∈ S, (normalizedFactors f).count p * p.natDegree :=
                  Finset.sum_le_sum fun p hp =>
                    Nat.le_mul_of_pos_left _ (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp))
            exact_mod_cast hsum_le.trans hdeg
    have hcard_small : (Ssmall.card : ℝ) ≤ 2 * q ^ (D - 1) := by
      have hsub : Ssmall ⊆ (Finset.Icc 1 (D - 1)).biUnion (fun d => (Finset.univ : Finset (M F d)).image Subtype.val) := by
        intro p hp
        have ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
        have ⟨hpm, hpi⟩ := hS p hpS
        refine Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_Icc.mpr ⟨hpi.natDegree_pos, by omega⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨⟨p, hpm, rfl⟩, Finset.mem_univ _, rfl⟩
      have hnat : Ssmall.card ≤ ∑ d ∈ Finset.Icc 1 (D - 1), (Fintype.card F) ^ d := by
        calc
          Ssmall.card ≤ ((Finset.Icc 1 (D - 1)).biUnion _).card := Finset.card_le_card hsub
          _ ≤ ∑ d ∈ Finset.Icc 1 (D - 1), ((Finset.univ : Finset (M F d)).image Subtype.val).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ d ∈ Finset.Icc 1 (D - 1), (Fintype.card F) ^ d :=
            Finset.sum_le_sum fun d _ => (Finset.card_image_le).trans_eq (by
              rw [Finset.card_univ, card_M])
      have hcast : (Ssmall.card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (D - 1), q ^ d := by
        simpa only [q, Nat.cast_sum, Nat.cast_pow] using (Nat.cast_le (α := ℝ).mpr hnat)
      have hgeom : (∑ d ∈ Finset.Icc 1 (D - 1), q ^ d) ≤ ∑ d ∈ range D, q ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hd).2; omega))
          (fun _ _ _ => by positivity)
      have hgs : (∑ d ∈ range D, q ^ d) = (q ^ D - 1) / (q - 1) := geom_sum_eq hq1.ne' D
      have hq2 : (2 : ℝ) ≤ q := by
        have h2 : 2 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
        exact Nat.cast_le (α := ℝ).mpr h2
      have hlast : (q ^ D - 1) / (q - 1) ≤ 2 * q ^ (D - 1) := by
        rw [div_le_iff₀ (by linarith)]
        have hpow : q ^ D = q * q ^ (D - 1) := by
          conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ']
        have : q ^ D ≤ 2 * (q - 1) * q ^ (D - 1) := by rw [hpow]; nlinarith [pow_nonneg hq0.le (D - 1)]
        linarith
      exact hcast.trans (hgeom.trans (hgs ▸ hlast))
    have hqD_le : q ^ (D - 1) ≤ q * r0 ^ (1 / ε₁) := by
      have hDsub : ((D - 1 : ℕ) : ℝ) < Real.log r0 / (ε₁ * Real.log q) + 1 := by
        have h1 : D - 1 = Nat.ceil (Real.log r0 / (ε₁ * Real.log q)) := rfl
        rw [h1]
        exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) (mul_pos hε₁ hlogq).le)
      calc
        q ^ (D - 1) = q ^ ((D - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ q ^ (Real.log r0 / (ε₁ * Real.log q) + 1) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le hDsub.le
        _ = q * q ^ (Real.log r0 / (ε₁ * Real.log q)) := by rw [Real.rpow_add hq0, Real.rpow_one, mul_comm]
        _ = q * r0 ^ (1 / ε₁) := by
          congr 1
          rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos (by linarith : 0 < r0)]
          congr 1; field_simp [hlogq.ne', hε₁.ne']
    have hsmall : r0 ^ Ssmall.card ≤ q ^ (ε₁ * (a : ℝ)) := by
      have hlog_r0_le : Real.log r0 ≤ r0 := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < r0)]
      have hlog_prod : (Ssmall.card : ℝ) * Real.log r0 ≤ ε₁ * Real.log q * (a : ℝ) := by
        have h1 : (Ssmall.card : ℝ) * Real.log r0 ≤ (2 * q) * (r0 ^ (1 / ε₁) * r0) := by
          calc
            (Ssmall.card : ℝ) * Real.log r0
              ≤ (2 * q ^ (D - 1)) * Real.log r0 := mul_le_mul_of_nonneg_right hcard_small (Real.log_nonneg (by linarith))
            _ ≤ (2 * (q * r0 ^ (1 / ε₁))) * r0 := mul_le_mul (by linarith) hlog_r0_le (Real.log_nonneg (by linarith)) (by positivity)
            _ = (2 * q) * (r0 ^ (1 / ε₁) * r0) := by ring
        have h2 : r0 ^ (1 / ε₁) * r0 ≤ r0 ^ m := by
          rw [← Real.rpow_add_one (by linarith : r0 ≠ 0), ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h3 : r0 ^ m ≤ (40 : ℝ) ^ m * (2 * (m : ℝ)) ^ m * Real.sqrt ((a : ℝ) + 2) := by
          have hr_le : r0 ≤ 40 * Real.log ((a : ℝ) + 2) := by rw [hr0_eq]; linarith
          calc
            r0 ^ m ≤ (40 * Real.log ((a : ℝ) + 2)) ^ m := pow_le_pow_left₀ (by linarith) hr_le m
            _ = (40 : ℝ) ^ m * (Real.log ((a : ℝ) + 2)) ^ m := mul_pow _ _ _
            _ ≤ (40 : ℝ) ^ m * ((2 * (m : ℝ)) ^ m * Real.sqrt ((a : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left (hlog_pow_le ((a : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) a])) (by positivity)
            _ = (40 : ℝ) ^ m * (2 * (m : ℝ)) ^ m * Real.sqrt ((a : ℝ) + 2) := by ring
        have hsqrt_le : K * Real.sqrt ((a : ℝ) + 2) ≤ (a : ℝ) := by
          have ha_ge : 2 * K ^ 2 ≤ (a : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 (Nat.ceil (2 * K ^ 2))).trans hAa)
          have hsq : (K * Real.sqrt ((a : ℝ) + 2)) ^ 2 ≤ (a : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have ha4R : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha4
            nlinarith
          nlinarith [mul_nonneg hKpos.le (Real.sqrt_nonneg ((a : ℝ) + 2)), Nat.cast_nonneg (α := ℝ) a]
        have hα : 0 < ε₁ * Real.log q := mul_pos hε₁ hlogq
        have hdiv_le : (2 * q) * (r0 ^ (1 / ε₁) * r0) ≤ ε₁ * Real.log q * (a : ℝ) := by
          calc
            (2 * q) * (r0 ^ (1 / ε₁) * r0)
              ≤ (2 * q) * r0 ^ m := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ (2 * q) * ((40 : ℝ) ^ m * (2 * (m : ℝ)) ^ m * Real.sqrt ((a : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = (ε₁ * Real.log q) * (K * Real.sqrt ((a : ℝ) + 2)) := by
              dsimp only [K]; field_simp [hα.ne']
            _ ≤ (ε₁ * Real.log q) * (a : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le hα.le
        exact h1.trans hdiv_le
      calc
        r0 ^ Ssmall.card = Real.exp ((Ssmall.card : ℝ) * Real.log r0) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < r0)]; ring_nf
        _ ≤ Real.exp (ε₁ * Real.log q * (a : ℝ)) := Real.exp_le_exp.mpr hlog_prod
        _ = q ^ (ε₁ * (a : ℝ)) := by rw [Real.rpow_def_of_pos hq0]; ring_nf
    rw [hpart, pow_add]
    calc
      r0 ^ Ssmall.card * r0 ^ Sbig.card ≤ q ^ (ε₁ * (a : ℝ)) * q ^ (ε₁ * (a : ℝ)) :=
        mul_le_mul hsmall hbig (by positivity) (by positivity)
      _ = q ^ (ε * (a : ℝ)) := by
        rw [← Real.rpow_add hq0]; congr 1; dsimp only [ε₁]; ring
      _ ≤ CA * q ^ (ε * (a : ℝ)) := le_mul_of_one_le_left (Real.rpow_nonneg hq0.le _) hCA_ge1

/-! ### 1.2 Discrete 6th-Root-of-Unity Independent Probability Decoupling -/

/-- Primitive 6th root of unity `ζ_m = exp(2πi m / 6)`. -/
def sixthRoot (m : Fin 6) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / 6)

theorem norm_sixthRoot (m : Fin 6) : ‖sixthRoot m‖ = 1 := by
  unfold sixthRoot
  have h : 2 * Real.pi * Complex.I * (m.val : ℂ) / 6 = ((2 * Real.pi * m.val / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem sixthRoot_inv_eq_conj (m : Fin 6) : (sixthRoot m)⁻¹ = conj (sixthRoot m) := by
  have h1 : sixthRoot m * conj (sixthRoot m) = 1 := by
    rw [Complex.mul_conj', norm_sixthRoot]; norm_num
  exact eq_inv_of_mul_eq_one_right h1 |>.symm

theorem sum_sixthRoot_pow_int (k : ℤ) :
    (∑ m : Fin 6, (sixthRoot m) ^ k) = if (6 : ℤ) ∣ k then 6 else 0 := by
  by_cases hd : (6 : ℤ) ∣ k
  · rw [ite_eq_left hd]
    obtain ⟨n, rfl⟩ := hd
    have hterm : ∀ m : Fin 6, (sixthRoot m) ^ (6 * n : ℤ) = 1 := fun m => by
      unfold sixthRoot
      rw [← Complex.exp_int_mul]
      have hEq : ((6 * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / 6) =
          ((n * (m.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      have hexp1 := Complex.exp_int_mul_two_pi_mul_I (n * (m.val : ℤ))
      rw [hEq, hexp1]
    simp [hterm]
  · rw [ite_eq_right hd]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 6)
    have hω_pow : ∀ m : Fin 6, (sixthRoot m) ^ k = ω ^ m.val := fun m => by
      unfold sixthRoot; dsimp only [ω]
      rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]; congr 1; ring
    have hω6 : ω ^ 6 = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have hEq : ((6 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / 6) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hEq, Complex.exp_int_mul_two_pi_mul_I]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hEq : (k : ℂ) / 6 = (n : ℂ) := mul_left_cancel₀ h2piI (by
        calc
          2 * Real.pi * Complex.I * ((k : ℂ) / 6)
            = 2 * Real.pi * Complex.I * (k : ℂ) / 6 := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring)
      have hEqZ : k = 6 * n := by
        have : (k : ℂ) = 6 * (n : ℂ) := by
          have := (div_eq_iff (by norm_num : (6 : ℂ) ≠ 0)).mp hEq; linear_combination this
        exact_mod_cast this
      exact hd ⟨n, hEqZ⟩
    have hsum : (∑ m : Fin 6, (sixthRoot m) ^ k) = ∑ m ∈ range 6, ω ^ m := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => hω_pow m
    rw [hsum, geom_sum_eq hωne, hω6, sub_self, zero_div]

/-- Nonnegative probability weights on `Fin 6`: `p(m) = (1 + 2 Re((w/r₀) ζ_m⁻¹)) / 6`. -/
def sixthProb (r₀ : ℝ) (w : ℂ) (m : Fin 6) : ℝ :=
  (1 + 2 * ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹).re) / 6

theorem sixthProb_nonneg {r₀ : ℝ} {w : ℂ} (hr₀ : 0 < r₀) (hw : ‖w‖ ≤ r₀ / 2) (m : Fin 6) :
    0 ≤ sixthProb r₀ w m := by
  unfold sixthProb
  have hnorm : ‖(w / (r₀ : ℂ)) * (sixthRoot m)⁻¹‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀.le, norm_inv,
      norm_sixthRoot, inv_one, mul_one]
    exact (div_le_iff₀ hr₀).mpr (by linarith)
  have hre : -((1 : ℝ) / 2) ≤ ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹).re := by
    have := Complex.abs_re_le_norm ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹)
    rw [abs_le] at this; linarith
  linarith

theorem sum_sixthProb_eq_one (r₀ : ℝ) (w : ℂ) :
    (∑ m : Fin 6, sixthProb r₀ w m) = 1 := by
  have hc : ((∑ m : Fin 6, sixthProb r₀ w m : ℝ) : ℂ) = 1 := by
    push_cast
    unfold sixthProb
    have hre : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + conj z := fun z => by
      exact_mod_cast (Complex.add_conj z).symm
    have hterm : ∀ m : Fin 6,
        (((1 + 2 * ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹).re) / 6 : ℝ) : ℂ) =
          (1 + (w / (r₀ : ℂ)) * (sixthRoot m) ^ (-1 : ℤ) +
            conj (w / (r₀ : ℂ)) * (sixthRoot m) ^ (1 : ℤ)) / 6 := fun m => by
      have hadd := hre ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹)
      have hc : conj ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹) = conj (w / (r₀ : ℂ)) * sixthRoot m := by
        rw [map_mul, sixthRoot_inv_eq_conj m, Complex.conj_conj]
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, hadd, hc,
        zpow_neg_one, zpow_one]
      norm_num; ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_sixthRoot_pow_int (-1), sum_sixthRoot_pow_int 1]
    norm_num
  exact_mod_cast hc

/-- **Exact Moments of the Discrete 6th-Root-of-Unity Distribution**:
For `k ∈ {0, 1, 2, 3, 4}`, `E[(r₀ ζ_m)^k] = 1` (`k=0`), `w` (`k=1`), and `0` (`k=2,3,4`). -/
theorem sixthProb_moment_eq {r₀ : ℝ} (hr₀ : 0 < r₀) (w : ℂ) {k : ℕ} (hk : k ≤ 4) :
    (∑ m : Fin 6, (sixthProb r₀ w m : ℂ) * ((r₀ : ℂ) * sixthRoot m) ^ k) =
      if k = 0 then 1 else if k = 1 then w else 0 := by
  have hr₀ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  have hre : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + conj z := fun z => by
    exact_mod_cast (Complex.add_conj z).symm
  have hterm : ∀ m : Fin 6,
      (sixthProb r₀ w m : ℂ) * ((r₀ : ℂ) * sixthRoot m) ^ k =
        (r₀ : ℂ) ^ k / 6 *
          ((sixthRoot m) ^ (k : ℤ) +
            (w / (r₀ : ℂ)) * (sixthRoot m) ^ ((k : ℤ) - 1) +
            conj (w / (r₀ : ℂ)) * (sixthRoot m) ^ ((k : ℤ) + 1)) := fun m => by
    unfold sixthProb
    have hadd := hre ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹)
    have hc : conj ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹) = conj (w / (r₀ : ℂ)) * sixthRoot m := by
      rw [map_mul, sixthRoot_inv_eq_conj m, Complex.conj_conj]
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, hadd, hc, mul_pow]
    have h1 : (sixthRoot m)⁻¹ * (sixthRoot m) ^ k = (sixthRoot m) ^ ((k : ℤ) - 1) := by
      have hne : sixthRoot m ≠ 0 := Complex.exp_ne_zero _
      rw [← zpow_neg_one, ← zpow_natCast, ← zpow_add₀ hne]; congr 1
    have h2 : sixthRoot m * (sixthRoot m) ^ k = (sixthRoot m) ^ ((k : ℤ) + 1) := by
      have hne : sixthRoot m ≠ 0 := Complex.exp_ne_zero _
      rw [← zpow_natCast (sixthRoot m) k, ← zpow_one_add₀ hne, add_comm]
    have h3 : (sixthRoot m) ^ k = (sixthRoot m) ^ (k : ℤ) := (zpow_natCast _ _).symm
    calc
      (1 + ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹ + conj (w / (r₀ : ℂ)) * sixthRoot m)) / (6 : ℂ) *
          ((r₀ : ℂ) ^ k * (sixthRoot m) ^ k)
        = (r₀ : ℂ) ^ k / 6 *
            ((sixthRoot m) ^ k + (w / (r₀ : ℂ)) * ((sixthRoot m)⁻¹ * (sixthRoot m) ^ k) +
              conj (w / (r₀ : ℂ)) * (sixthRoot m * (sixthRoot m) ^ k)) := by ring
      _ = _ := by rw [h1, h2, h3]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_sixthRoot_pow_int (k : ℤ), sum_sixthRoot_pow_int ((k : ℤ) - 1),
    sum_sixthRoot_pow_int ((k : ℤ) + 1)]
  interval_cases k
  · norm_num [hr₀ne]
  · simp only [Nat.cast_one, sub_self, ite_true]
    norm_num [hr₀ne]; field_simp [hr₀ne]
  · simp only [Nat.cast_ofNat]; norm_num [hr₀ne]
  · simp only [Nat.cast_ofNat]; norm_num [hr₀ne]
  · simp only [Nat.cast_ofNat]; norm_num [hr₀ne]

/-- **Product Decoupling Identity over Any Finite Set `P` of Primes**:
For any four subsets `S₁, S₂, S₃, S₄ ⊆ P`, the independent 6th-root expectation of
`∏_{π ∈ S₁} ξ_π · ∏_{π ∈ S₂} ξ_π · ∏_{π ∈ S₃} ξ_π · ∏_{π ∈ S₄} ξ_π`
equals `∏_{π ∈ S₁ ∪ S₂ ∪ S₃ ∪ S₄} w π` if `S₁, S₂, S₃, S₄` are pairwise disjoint, and `0` otherwise. -/
theorem expect_prod_sixth_four {P : Type*} [Fintype P] [DecidableEq P]
    {r₀ : ℝ} (hr₀ : 0 < r₀) (w : P → ℂ) (S₁ S₂ S₃ S₄ : Finset P) :
    (∑ m : P → Fin 6,
        ((∏ π : P, sixthProb r₀ (w π) (m π) : ℝ) : ℂ) *
          ((∏ π ∈ S₁, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₂, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₃, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₄, ((r₀ : ℂ) * sixthRoot (m π))))) =
      if Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
          Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ then
        ∏ π ∈ S₁ ∪ S₂ ∪ S₃ ∪ S₄, w π
      else 0 := by
  let cnt (π : P) : ℕ :=
    (if π ∈ S₁ then 1 else 0) + (if π ∈ S₂ then 1 else 0) +
    (if π ∈ S₃ then 1 else 0) + (if π ∈ S₄ then 1 else 0)
  have hcnt_le : ∀ π : P, cnt π ≤ 4 := fun π => by
    dsimp only [cnt]; split_ifs <;> omega
  have hrew : ∀ m : P → Fin 6,
      ((∏ π : P, sixthProb r₀ (w π) (m π) : ℝ) : ℂ) *
          ((∏ π ∈ S₁, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₂, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₃, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₄, ((r₀ : ℂ) * sixthRoot (m π)))) =
        ∏ π : P, ((sixthProb r₀ (w π) (m π) : ℂ) * ((r₀ : ℂ) * sixthRoot (m π)) ^ cnt π) := fun m => by
    have hS : ∀ S : Finset P,
        (∏ π ∈ S, ((r₀ : ℂ) * sixthRoot (m π))) =
          ∏ π : P, ((r₀ : ℂ) * sixthRoot (m π)) ^ (if π ∈ S then 1 else 0) := fun S => by
      have hrew_p : (∏ π : P, ((r₀ : ℂ) * sixthRoot (m π)) ^ (if π ∈ S then 1 else 0)) =
          ∏ π ∈ (Finset.univ : Finset P).filter (· ∈ S), ((r₀ : ℂ) * sixthRoot (m π)) := by
        rw [Finset.prod_filter]
        exact Finset.prod_congr rfl fun π _ => by split_ifs <;> simp
      rw [hrew_p]
      congr 1; ext π; simp
    rw [hS S₁, hS S₂, hS S₃, hS S₄, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun π _ => ?_
    dsimp only [cnt]; simp only [pow_add]
  simp_rw [hrew]
  have hps := Fintype.prod_sum (fun (π : P) (m : Fin 6) =>
    (sixthProb r₀ (w π) m : ℂ) * ((r₀ : ℂ) * sixthRoot m) ^ cnt π)
  rw [← hps]
  have hfac : ∀ π : P,
      (∑ m : Fin 6, (sixthProb r₀ (w π) m : ℂ) * ((r₀ : ℂ) * sixthRoot m) ^ cnt π) =
        if cnt π = 0 then 1 else if cnt π = 1 then w π else 0 := fun π =>
    sixthProb_moment_eq hr₀ (w π) (hcnt_le π)
  simp_rw [hfac]
  have hdisj_iff :
      (Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
        Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄) ↔ ∀ π : P, cnt π ≤ 1 := by
    simp only [Finset.disjoint_left, cnt]
    constructor
    · rintro ⟨h12, h13, h14, h23, h24, h34⟩ π
      by_cases p1 : π ∈ S₁ <;> by_cases p2 : π ∈ S₂ <;> by_cases p3 : π ∈ S₃ <;> by_cases p4 : π ∈ S₄ <;>
        simp_all
    · intro hall
      refine ⟨fun π h1 h2 => ?_, fun π h1 h3 => ?_, fun π h1 h4 => ?_,
        fun π h2 h3 => ?_, fun π h2 h4 => ?_, fun π h3 h4 => ?_⟩ <;>
        (have hle := hall π; by_cases p1 : π ∈ S₁ <;> by_cases p2 : π ∈ S₂ <;> by_cases p3 : π ∈ S₃ <;> by_cases p4 : π ∈ S₄ <;> simp_all)
  by_cases hd : Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
      Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄
  · rw [ite_eq_left hd]
    have hall := hdisj_iff.mp hd
    have hprod_eq : (∏ π : P, if cnt π = 0 then (1 : ℂ) else if cnt π = 1 then w π else 0) =
        ∏ π ∈ (Finset.univ : Finset P).filter (fun π => cnt π = 1), w π := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun π _ => ?_
      have hc := hall π
      by_cases h0 : cnt π = 0
      · simp [h0]
      · have h1 : cnt π = 1 := by omega
        simp [h1]
    rw [hprod_eq]
    congr 1; ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hbool : ∀ a b c d : Bool,
        ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) ≤ 1) →
        (((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) = 1) ↔
          (((a = true ∨ b = true) ∨ c = true) ∨ d = true)) := by decide
    have hc := hall π
    have hb := hbool (decide (π ∈ S₁)) (decide (π ∈ S₂)) (decide (π ∈ S₃)) (decide (π ∈ S₄))
      (by simpa only [cnt, decide_eq_true_eq] using hc)
    simpa only [cnt, decide_eq_true_eq] using hb
  · rw [ite_eq_right hd]
    have ⟨π, hπ⟩ : ∃ π : P, 2 ≤ cnt π := by
      by_contra h; push Not at h
      exact hd (hdisj_iff.mpr fun π => Nat.lt_succ_iff.mp (h π))
    exact Finset.prod_eq_zero (Finset.mem_univ π) (by
      have h0 : cnt π ≠ 0 := by omega
      have h1 : cnt π ≠ 1 := by omega
      simp [h0, h1])

/-! ### 1.3 Divisor-Inversion Telescoping, Inclusion–Exclusion, Complement Reversal, and `F₀ Q` Orthogonalization -/

section TelescopingAndOrtho

variable {F : Type*} [Field F]

/-- Monic divisor count `d_k(X)` indexed by `k : ℤ` (`0` for `k < 0`). -/
def dAll [Fintype F] (X : F[X]) (k : ℤ) : ℕ :=
  if _h : 0 ≤ k then ((Finset.univ : Finset (M F k.toNat)).filter (fun g => g.val ∣ X)).card else 0

/-- Coprime monic divisor count `d_k^{(D)}(X)` indexed by `k : ℤ` (`0` for `k < 0`). -/
def dCoprime [Fintype F] (D X : F[X]) (k : ℤ) : ℕ :=
  if _h : 0 ≤ k then
    ((Finset.univ : Finset (M F k.toNat)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card
  else 0

/-- Summed Ramanujan difference `δ_ℓ(X) = q^{-ℓ} * ∑_{Q ∈ M F ℓ} c_Q(X)`. -/
def deltaEll [Fintype F] (X : F[X]) (ℓ : ℕ) : ℂ :=
  ((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
    ∑ Q : M F ℓ, ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ X),
      (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree

/-- **Exact Ramanujan Sum Telescoping over `r ∈ Icc L B`**:
`∑_{r ∈ Icc L B} q^{-r} ∑_{Q ∈ M_r, (Q, D)=1} c_Q(X) = ∑_{i ≤ B} q^{-i} B_i(D) (d_{B-i}^{(D)}(X) - d_{L-i-1}^{(D)}(X))`. -/
theorem sum_ramanujan_coprime_Icc_eq [Fintype F] {D : F[X]} (hD : D ≠ 0) (X : F[X])
    {L B : ℕ} (hLB : L ≤ B) :
    (∑ r ∈ Finset.Icc L B,
        ((Fintype.card F : ℂ) ^ r)⁻¹ *
          ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val D),
            ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ X),
              (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree) =
      ∑ i ∈ range (B + 1),
        ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
          ((dCoprime D X ((B : ℤ) - (i : ℤ)) : ℂ) -
           (dCoprime D X ((L : ℤ) - (i : ℤ) - 1) : ℂ)) := by
  have hqne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Rewrite each `r`-term as `∑_{i ∈ range (B+1)} q^{-i} B_i(D) (d_{r-i}^{(D)}(X) - d_{r-i-1}^{(D)}(X))`.
  have hr_eq : ∀ r ∈ Finset.Icc L B,
      ((Fintype.card F : ℂ) ^ r)⁻¹ *
          ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val D),
            ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ X),
              (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree =
        ∑ i ∈ range (B + 1),
          ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
            ((dCoprime D X ((r : ℤ) - (i : ℤ)) : ℂ) -
             (dCoprime D X ((r : ℤ) - (i : ℤ) - 1) : ℂ)) := by
    intro r hr
    have hrB : r ≤ B := (Finset.mem_Icc.mp hr).2
    rw [sum_M_ramanujan_divisors_coprime_eq_telescoped r hD X, Finset.mul_sum]
    have h1 :
        (∑ d ∈ range (r + 1),
            ((Fintype.card F : ℂ) ^ r)⁻¹ *
              ((Fintype.card F : ℂ) ^ d *
                (((Finset.univ : Finset (M F d)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card : ℂ) *
                radicalSmoothWeight (F := F) (R := ℂ) D (r - d))) =
          (∑ i ∈ range (r + 1),
              ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
                (dCoprime D X ((r : ℤ) - (i : ℤ)) : ℂ)) -
          (∑ i ∈ range (r + 1),
              ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
                (dCoprime D X ((r : ℤ) - (i : ℤ) - 1) : ℂ)) := by
      have hrew1 :
          (∑ d ∈ range (r + 1),
              ((Fintype.card F : ℂ) ^ r)⁻¹ *
                ((Fintype.card F : ℂ) ^ d *
                  (((Finset.univ : Finset (M F d)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card : ℂ) *
                  radicalSmoothWeight (F := F) (R := ℂ) D (r - d))) =
            (∑ d ∈ range (r + 1),
                ((Fintype.card F : ℂ) ^ (r - d))⁻¹ * (smoothCount (F := F) D (r - d) : ℂ) *
                  (dCoprime D X (d : ℤ) : ℂ)) -
            (∑ d ∈ range (r + 1),
                if r - d = 0 then (0 : ℂ) else
                  ((Fintype.card F : ℂ) ^ (r - d - 1))⁻¹ * (smoothCount (F := F) D (r - d - 1) : ℂ) *
                    (dCoprime D X (d : ℤ) : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hdc : dCoprime D X (d : ℤ) =
            ((Finset.univ : Finset (M F d)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card := by
          unfold dCoprime; simp
        rw [hdc]
        unfold radicalSmoothWeight
        have hpow : (Fintype.card F : ℂ) ^ r = (Fintype.card F : ℂ) ^ d * (Fintype.card F : ℂ) ^ (r - d) := by
          rw [← pow_add, Nat.add_sub_of_le hdr]
        by_cases h0 : r - d = 0
        · simp only [h0, ite_true, sub_zero, pow_zero, inv_one, one_mul]
          rw [hpow, h0, pow_zero, mul_one]; field_simp [pow_ne_zero d hqne]
        · rw [ite_eq_right h0, ite_eq_right h0]
          have hpow2 : (Fintype.card F : ℂ) ^ (r - d) =
              (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (r - d - 1) := by
            rw [← pow_succ', show r - d - 1 + 1 = r - d by omega]
          rw [hpow, hpow2]
          field_simp [hqne, pow_ne_zero d hqne, pow_ne_zero (r - d - 1) hqne]
      rw [hrew1]
      congr 1
      · refine Finset.sum_nbij' (fun d => r - d) (fun i => r - i)
          (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
          (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
          (fun d hd => by have := Finset.mem_range.mp hd; omega)
          (fun i hi => by have := Finset.mem_range.mp hi; omega)
          (fun d hd => by
            have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            have hsubZ : (d : ℤ) = (r : ℤ) - ((r - d : ℕ) : ℤ) := by omega
            rw [hsubZ])
      · rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, ite_true, add_zero]
        rw [Finset.sum_range_succ]
        have hlast : dCoprime D X ((r : ℤ) - (r : ℤ) - 1) = 0 := by unfold dCoprime; simp
        rw [hlast, Nat.cast_zero, mul_zero, add_zero]
        cases r with
        | zero => simp
        | succ r' =>
          refine Finset.sum_nbij' (fun d => r' - d) (fun i => r' - i)
            (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
            (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
            (fun d hd => by have := Finset.mem_range.mp hd; omega)
            (fun i hi => by have := Finset.mem_range.mp hi; omega)
            (fun d hd => by
              have hdr : d ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
              have hne : r' + 1 - d ≠ 0 := by omega
              have hsubZ : ((r' + 1 : ℕ) : ℤ) - ((r' - d : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
              rw [ite_eq_right hne, show r' + 1 - d - 1 = r' - d by omega, hsubZ])
    rw [h1, ← Finset.sum_sub_distrib]
    have hsub_eq :
        (∑ i ∈ range (r + 1),
            (((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
                (dCoprime D X ((r : ℤ) - (i : ℤ)) : ℂ) -
              ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
                (dCoprime D X ((r : ℤ) - (i : ℤ) - 1) : ℂ))) =
          ∑ i ∈ range (r + 1),
            ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
              ((dCoprime D X ((r : ℤ) - (i : ℤ)) : ℂ) -
               (dCoprime D X ((r : ℤ) - (i : ℤ) - 1) : ℂ)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub_eq]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrB)) fun i _ hnot => ?_
    have hi_gt : r < i := by have := mt Finset.mem_range.mpr hnot; omega
    have h1' : dCoprime D X ((r : ℤ) - (i : ℤ)) = 0 := by
      unfold dCoprime; rw [dite_eq_right (by omega)]
    have h2' : dCoprime D X ((r : ℤ) - (i : ℤ) - 1) = 0 := by
      unfold dCoprime; rw [dite_eq_right (by omega)]
    simp [h1', h2']
  rw [Finset.sum_congr rfl hr_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  -- Telescope `∑_{r ∈ Icc L B} (f(r) - f(r-1)) = f(B) - f(L-1)`.
  let f : ℤ → ℂ := fun k => (dCoprime D X k : ℂ)
  have htele : ∀ n : ℕ, L ≤ n →
      (∑ r ∈ Finset.Icc L n, (f ((r : ℤ) - (i : ℤ)) - f ((r : ℤ) - (i : ℤ) - 1))) =
        f ((n : ℤ) - (i : ℤ)) - f ((L : ℤ) - (i : ℤ) - 1) := by
    intro n hLn
    induction n, hLn using Nat.le_induction with
    | base => simp
    | succ k hLk ih =>
      rw [show Finset.Icc L (k + 1) = insert (k + 1) (Finset.Icc L k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
      have : ((k + 1 : ℕ) : ℤ) - (i : ℤ) - 1 = (k : ℤ) - (i : ℤ) := by push_cast; ring
      rw [this]; ring
  exact htele B hLB

/-- **Exact Inclusion–Exclusion**: for `D ≠ 0`, `X ≠ 0`, `k : ℤ`,
`dCoprime D X k = ∑_{F ∈ sqfreeMonicDivisors (gcd D X)} μ(F) * dAll (X / F) (k - deg F)`. -/
theorem dCoprime_eq_sum_moebius_dAll [Fintype F] {D X : F[X]} (hD : D ≠ 0) (_hX : X ≠ 0) (k : ℤ) :
    (dCoprime D X k : ℂ) =
      ∑ E ∈ squarefreeMonicDivisors (EuclideanDomain.gcd D X),
        (moebius F E : ℂ) * (dAll (X / E) (k - (E.natDegree : ℤ)) : ℂ) := by
  let G := EuclideanDomain.gcd D X
  have hGne : G ≠ 0 := fun hz => hD (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left D X))
  by_cases hk : 0 ≤ k
  · have hLHS : (dCoprime D X k : ℂ) =
        ∑ g ∈ (Finset.univ : Finset (M F k.toNat)).filter (fun g => g.val ∣ X),
          ∑ E ∈ (squarefreeMonicDivisors G).filter (fun E => E ∣ g.val), (moebius F E : ℂ) := by
      unfold dCoprime
      rw [dite_eq_left hk, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [Finset.sum_filter (s := (Finset.univ : Finset (M F k.toNat)))]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hgX : g.val ∣ X
      · rw [ite_eq_left hgX]
        have hcop_iff : IsCoprime g.val D ↔ IsCoprime g.val G := by
          constructor
          · intro h; obtain ⟨a, b, hab⟩ := h
            obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_left D X
            exact ⟨a, b * c, by rw [hc] at hab; linear_combination hab⟩
          · intro h
            by_contra hnot
            obtain ⟨p, hpi, hpg, hpD⟩ := exists_irred_dvd_of_not_coprime hnot g.2.1.ne_zero
            have hpX : p ∣ X := hpg.trans hgX
            have hpG : p ∣ G := EuclideanDomain.dvd_gcd hpD hpX
            obtain ⟨a, b, hab⟩ := h
            have hpu : IsUnit p := isUnit_of_dvd_one (by
              rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hpg a) (dvd_mul_of_dvd_right hpG b))
            exact hpi.not_isUnit hpu
        have hinc :
            (∑ E ∈ (squarefreeMonicDivisors G).filter (fun E => E ∣ g.val), (moebius F E : ℂ)) =
              if IsCoprime g.val G then (1 : ℂ) else 0 := by
          have h := coprime_indicator_eq_sum_monicDivisors (R := ℂ) (Polynomial.monic_normalize hGne) g.val
          have hcop_n : IsCoprime g.val (normalize G) ↔ IsCoprime g.val G := by
            obtain ⟨u, hu⟩ := normalize_associated G
            constructor
            · rintro ⟨a, b, hab⟩
              exact ⟨a, b * ((u⁻¹ : F[X]ˣ) : F[X]), by
                have h1 : normalize G = G * ((u⁻¹ : F[X]ˣ) : F[X]) := by
                  calc normalize G = normalize G * ((u : F[X]) * ((u⁻¹ : F[X]ˣ) : F[X])) := by
                        rw [Units.mul_inv, mul_one]
                    _ = (normalize G * (u : F[X])) * ((u⁻¹ : F[X]ˣ) : F[X]) := by ring
                    _ = G * ((u⁻¹ : F[X]ˣ) : F[X]) := by rw [hu]
                rw [h1] at hab; linear_combination hab⟩
            · rintro ⟨a, b, hab⟩
              exact ⟨a, b * (u : F[X]), by rw [← hu] at hab; linear_combination hab⟩
          have hEq_set : (squarefreeMonicDivisors G).filter (fun E => E ∣ g.val) =
              (monicDivisors (normalize G)).filter (fun E => Squarefree E ∧ E ∣ g.val) := by
            ext d
            simp only [Finset.mem_filter, mem_monicDivisors_iff (Polynomial.monic_normalize hGne).ne_zero]
            constructor
            · rintro ⟨hd, hdg⟩
              obtain ⟨hdm, hdsq, hdG⟩ := (mem_sqfreeMonicDiv_iff hGne).mp hd
              exact ⟨⟨hdm, (normalize_associated G).dvd_iff_dvd_right.mpr hdG⟩, hdsq, hdg⟩
            · rintro ⟨⟨hdm, hdG⟩, hdsq, hdg⟩
              exact ⟨(mem_sqfreeMonicDiv_iff hGne).mpr
                ⟨hdm, hdsq, (normalize_associated G).dvd_iff_dvd_right.mp hdG⟩, hdg⟩
          rw [hEq_set]
          have hzero :
              (∑ d ∈ (monicDivisors (normalize G)).filter (fun d => d ∣ g.val), (moebius F d : ℂ)) =
                ∑ d ∈ (monicDivisors (normalize G)).filter (fun d => Squarefree d ∧ d ∣ g.val),
                  (moebius F d : ℂ) := by
            symm
            refine Finset.sum_subset (fun d hd => by
              simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.2⟩) fun d hd hnot => ?_
            have hnsq : ¬ Squarefree d := fun hsq => hnot (by
              simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hsq, hd.2⟩)
            have hm0 : moebius F d = 0 := by
              unfold moebius; exact moebius_of_not_squarefree hnsq
            simp [hm0]
          rw [← hzero, Finset.sum_filter, ← h]
          exact ite_congr (propext (by rw [hcop_n, isCoprime_comm])) (fun _ => rfl) (fun _ => rfl)
        rw [hinc]
        by_cases hcp : IsCoprime g.val D
        · simp [hcp, hgX, hcop_iff.mp hcp]
        · simp [hcp, hgX, mt hcop_iff.mpr hcp]
      · rw [ite_eq_right hgX, ite_eq_right (fun h => hgX h.2)]
    rw [hLHS, Finset.sum_filter]
    have hpush : ∀ a : M F k.toNat,
        (if a.val ∣ X then ∑ E ∈ (squarefreeMonicDivisors G).filter (fun E => E ∣ a.val), (moebius F E : ℂ) else 0) =
          ∑ E ∈ squarefreeMonicDivisors G, if a.val ∣ X ∧ E ∣ a.val then (moebius F E : ℂ) else 0 := fun a => by
      rw [Finset.sum_filter]; by_cases h : a.val ∣ X <;> simp [h]
    rw [Finset.sum_congr rfl (fun a _ => hpush a)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E hE => ?_
    obtain ⟨hEm, _, hEG⟩ := (mem_sqfreeMonicDiv_iff hGne).mp hE
    have hEX : E ∣ X := hEG.trans (EuclideanDomain.gcd_dvd_right D X)
    have hrew : (∑ g : M F k.toNat,
        if g.val ∣ X ∧ E ∣ g.val then (moebius F E : ℂ) else 0) =
        (moebius F E : ℂ) *
          (((Finset.univ : Finset (M F k.toNat)).filter (fun g => E ∣ g.val ∧ g.val ∣ X)).card : ℂ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h1 : g.val ∣ X <;> by_cases h2 : E ∣ g.val <;> simp [h1, h2]
    rw [hrew]; congr 1
    by_cases hle : E.natDegree ≤ k.toNat
    · have hksub : 0 ≤ k - (E.natDegree : ℤ) := by omega
      unfold dAll; rw [dite_eq_left hksub]
      have htoNat : (k - (E.natDegree : ℤ)).toNat = k.toNat - E.natDegree := by omega
      rw [htoNat]; congr 1
      refine Finset.card_bij (fun g hg => ⟨g.val / E, by
        have hEg := (Finset.mem_filter.mp hg).2.1
        have hmul := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEg
        have hqm : (g.val / E).Monic := hEm.of_mul_monic_left (hmul.symm ▸ g.2.1)
        refine ⟨hqm, ?_⟩
        have hdeg := congrArg natDegree hmul
        rw [hEm.natDegree_mul hqm, g.2.2] at hdeg; omega⟩)
        ?_ ?_ ?_
      · intro g hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hEg := (Finset.mem_filter.mp hg).2.1
        have hgX := (Finset.mem_filter.mp hg).2.2
        obtain ⟨c, hc⟩ := hgX
        refine ⟨c, ?_⟩
        have h1 := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
        have h2 := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEg
        exact mul_left_cancel₀ hEm.ne_zero (by rw [h1, ← mul_assoc, h2, hc])
      · intro g₁ hg₁ g₂ hg₂ hEq
        apply Subtype.ext
        have h1 := EuclideanDomain.mul_div_cancel' hEm.ne_zero (Finset.mem_filter.mp hg₁).2.1
        have h2 := EuclideanDomain.mul_div_cancel' hEm.ne_zero (Finset.mem_filter.mp hg₂).2.1
        have hval : g₁.val / E = g₂.val / E := congrArg Subtype.val hEq
        rw [← h1, ← h2, hval]
      · intro q hq
        have hmulm : (E * q.val).Monic := hEm.mul q.2.1
        have hmuld : (E * q.val).natDegree = k.toNat := by
          rw [hEm.natDegree_mul q.2.1, q.2.2]; omega
        refine ⟨⟨E * q.val, hmulm, hmuld⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right E q.val, ?_⟩
          have h1 := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
          rw [← h1]
          exact mul_dvd_mul_left E (Finset.mem_filter.mp hq).2
        · apply Subtype.ext
          exact mul_left_cancel₀ hEm.ne_zero
            (EuclideanDomain.mul_div_cancel' hEm.ne_zero (dvd_mul_right E q.val))
    · have hksub : ¬ 0 ≤ k - (E.natDegree : ℤ) := by omega
      unfold dAll; rw [dite_eq_right hksub, Nat.cast_zero]
      have hempty : ((Finset.univ : Finset (M F k.toNat)).filter (fun g => E ∣ g.val ∧ g.val ∣ X)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g _ ⟨hEg, _⟩
        have := natDegree_le_of_dvd hEg g.2.1.ne_zero
        rw [g.2.2] at this; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · unfold dCoprime; rw [dite_eq_right hk, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun E _ => ?_
    unfold dAll; rw [dite_eq_right (by omega), Nat.cast_zero, mul_zero]

/-- **Complementary-Divisor Symmetry**: for ANY nonzero `X : F[X]` and ANY `k : ℤ`,
`dAll X k = dAll X (X.natDegree - k)`. -/
theorem dAll_complement_eq [Fintype F] {X : F[X]} (hX : X ≠ 0) (k : ℤ) :
    dAll X k = dAll X ((X.natDegree : ℤ) - k) := by
  let Xm := normalize X
  have hXmm : Xm.Monic := Polynomial.monic_normalize hX
  have hXmdeg : Xm.natDegree = X.natDegree := (nf_and_deg_normalize hX).2
  have hdvd_iff : ∀ d : F[X], d ∣ X ↔ d ∣ Xm := fun d => (normalize_associated X).dvd_iff_dvd_right.symm
  by_cases h0 : 0 ≤ k
  · by_cases h1 : k ≤ (X.natDegree : ℤ)
    · unfold dAll
      rw [dite_eq_left h0, dite_eq_left (by omega : 0 ≤ (X.natDegree : ℤ) - k)]
      refine Finset.card_bij (fun g hg => ⟨Xm / g.val, by
        have hgXm := (hdvd_iff g.val).mp (Finset.mem_filter.mp hg).2
        have hmul := EuclideanDomain.mul_div_cancel' g.2.1.ne_zero hgXm
        have hqm : (Xm / g.val).Monic := g.2.1.of_mul_monic_left (hmul.symm ▸ hXmm)
        refine ⟨hqm, ?_⟩
        have hdeg := congrArg natDegree hmul
        rw [g.2.1.natDegree_mul hqm, g.2.2, hXmdeg] at hdeg; omega⟩)
        ?_ ?_ ?_
      · intro g hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdvd_iff _).mpr ?_⟩
        have hgXm := (hdvd_iff g.val).mp (Finset.mem_filter.mp hg).2
        exact ⟨g.val, by rw [mul_comm, EuclideanDomain.mul_div_cancel' g.2.1.ne_zero hgXm]⟩
      · intro g₁ hg₁ g₂ hg₂ hEq
        apply Subtype.ext
        have h1' := EuclideanDomain.mul_div_cancel' g₁.2.1.ne_zero ((hdvd_iff g₁.val).mp (Finset.mem_filter.mp hg₁).2)
        have h2' := EuclideanDomain.mul_div_cancel' g₂.2.1.ne_zero ((hdvd_iff g₂.val).mp (Finset.mem_filter.mp hg₂).2)
        have hqne : Xm / g₁.val ≠ 0 := fun hz => hXmm.ne_zero (by rw [← h1', hz, mul_zero])
        have hval := congrArg Subtype.val hEq
        simp only at hval
        exact mul_right_cancel₀ hqne (by
          calc g₁.val * (Xm / g₁.val) = Xm := h1'
            _ = g₂.val * (Xm / g₂.val) := h2'.symm
            _ = g₂.val * (Xm / g₁.val) := by rw [← hval])
      · intro q hq
        have hqXm := (hdvd_iff q.val).mp (Finset.mem_filter.mp hq).2
        have hmul := EuclideanDomain.mul_div_cancel' q.2.1.ne_zero hqXm
        have hgm : (Xm / q.val).Monic := q.2.1.of_mul_monic_left (hmul.symm ▸ hXmm)
        have hgd : (Xm / q.val).natDegree = k.toNat := by
          have hdeg := congrArg natDegree hmul
          rw [q.2.1.natDegree_mul hgm, q.2.2, hXmdeg] at hdeg; omega
        refine ⟨⟨Xm / q.val, hgm, hgd⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdvd_iff _).mpr ⟨q.val, by rw [mul_comm, hmul]⟩⟩
        · apply Subtype.ext
          have hmul2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero ⟨q.val, by rw [mul_comm, hmul]⟩
          exact mul_left_cancel₀ hgm.ne_zero (by rw [hmul2, mul_comm, hmul])
    · unfold dAll
      rw [dite_eq_left h0, dite_eq_right (by omega : ¬ 0 ≤ (X.natDegree : ℤ) - k)]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hgX
      have := natDegree_le_of_dvd hgX hX
      rw [g.2.2] at this; omega
  · unfold dAll
    rw [dite_eq_right h0, dite_eq_left (by omega : 0 ≤ (X.natDegree : ℤ) - k)]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g _ hgX
    have := natDegree_le_of_dvd hgX hX
    rw [g.2.2] at this; omega

/-- **Exact `D = 1` Identity**: `deltaEll X ℓ = dAll X ℓ - dAll X (ℓ - 1)`. -/
theorem deltaEll_eq_dAll_sub [Fintype F] (X : F[X]) (ℓ : ℕ) :
    deltaEll X ℓ = (dAll X (ℓ : ℤ) : ℂ) - (dAll X ((ℓ : ℤ) - 1) : ℂ) := by
  have hqne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold deltaEll
  have hcop : (Finset.univ : Finset (M F ℓ)).filter (fun Q => IsCoprime Q.val (1 : F[X])) = Finset.univ := by
    ext Q; simp [isCoprime_one_right]
  rw [← hcop, sum_M_ramanujan_divisors_coprime_eq_telescoped ℓ (one_ne_zero : (1 : F[X]) ≠ 0) X,
    Finset.mul_sum]
  have hsc : ∀ k : ℕ, smoothCount (F := F) (1 : F[X]) k = if k = 0 then 1 else 0 := fun k => by
    unfold smoothCount
    have hfs1 : AsymmetricRough.factorSet (1 : F[X]) = ∅ := by simp [AsymmetricRough.factorSet]
    cases k with
    | zero =>
      simp only [ite_true]
      have h1 : ((Finset.univ : Finset (M F 0)).filter (fun s => isSmooth (1 : F[X]) s.val)) =
          {⟨1, monic_one, natDegree_one⟩} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => Subtype.ext (eq_one_of_monic_natDegree_zero s.2.1 s.2.2),
          fun h => by subst h; unfold isSmooth; simp [hfs1]⟩
      rw [h1, Finset.card_singleton]
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      have h1 : ((Finset.univ : Finset (M F (k + 1))).filter (fun s => isSmooth (1 : F[X]) s.val)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s _ hsm
        have hsub : AsymmetricRough.factorSet s.val ⊆ ∅ := by
          intro p hp
          have hdvd : p ∣ (1 : F[X]) := hsm.2 p hp
          exact absurd (isUnit_of_dvd_one hdvd) ((AsymmetricRough.mem_factorSet s.2.1.ne_zero).mp hp).1.not_isUnit
        have hs1 : s.val = 1 :=
          (eq_prod_prime_pow_of_subset (S := ∅) (fun _ h => absurd h (Finset.notMem_empty _))
            s.2.1 hsub).symm.trans (by simp)
        have := s.2.2; rw [hs1, natDegree_one] at this; omega
      rw [h1, Finset.card_empty]
  have hrad : ∀ k : ℕ, radicalSmoothWeight (F := F) (R := ℂ) (1 : F[X]) k =
      if k = 0 then 1 else if k = 1 then -(Fintype.card F : ℂ) else 0 := fun k => by
    unfold radicalSmoothWeight
    cases k with
    | zero => simp [hsc]
    | succ k =>
      cases k with
      | zero => simp [hsc]
      | succ k => simp [hsc]
  cases ℓ with
  | zero =>
    have h1 : ((Finset.univ : Finset (M F 0)).filter (fun g => g.val ∣ X)).card = 1 := by
      have hset : ((Finset.univ : Finset (M F 0)).filter (fun g => g.val ∣ X)) = {⟨1, monic_one, natDegree_one⟩} := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => Subtype.ext (eq_one_of_monic_natDegree_zero g.2.1 g.2.2), fun h => by rw [h]; exact one_dvd X⟩
      rw [hset, Finset.card_singleton]
    have hcop1 : ((Finset.univ : Finset (M F 0)).filter (fun g => IsCoprime g.val (1 : F[X]) ∧ g.val ∣ X)).card = 1 := by
      convert h1 using 2; ext g; simp [isCoprime_one_right]
    have hd0 : dAll X ((0 : ℕ) : ℤ) = 1 := by unfold dAll; simp [h1]
    have hdm1 : dAll X (((0 : ℕ) : ℤ) - 1) = 0 := by unfold dAll; simp
    rw [Finset.sum_range_one, pow_zero, inv_one, one_mul, Nat.sub_self, hrad 0, ite_eq_left rfl,
      mul_one, hcop1, Nat.cast_one, hd0, hdm1]; norm_num
  | succ ℓ' =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : (∑ d ∈ range ℓ',
        ((Fintype.card F : ℂ) ^ (ℓ' + 1))⁻¹ *
          ((Fintype.card F : ℂ) ^ d *
            (((Finset.univ : Finset (M F d)).filter (fun g => IsCoprime g.val 1 ∧ g.val ∣ X)).card : ℂ) *
            radicalSmoothWeight (F := F) (R := ℂ) (1 : F[X]) (ℓ' + 1 - d))) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have := Finset.mem_range.mp hd
      rw [hrad]; simp [show ℓ' + 1 - d ≠ 0 by omega, show ℓ' + 1 - d ≠ 1 by omega]
    rw [hzero, zero_add]
    have h1 : ℓ' + 1 - ℓ' = 1 := by omega
    rw [h1, Nat.sub_self, hrad 1, hrad 0]
    simp only [Nat.one_ne_zero, ite_false, ite_true, isCoprime_one_right, true_and]
    have hd1 : dAll X ((ℓ' + 1 : ℕ) : ℤ) = ((Finset.univ : Finset (M F (ℓ' + 1))).filter (fun g => g.val ∣ X)).card := by
      unfold dAll; rw [dite_eq_left (by omega : (0 : ℤ) ≤ ((ℓ' + 1 : ℕ) : ℤ)), Int.toNat_natCast]
    have hd2 : dAll X (((ℓ' + 1 : ℕ) : ℤ) - 1) = ((Finset.univ : Finset (M F ℓ')).filter (fun g => g.val ∣ X)).card := by
      unfold dAll
      have h0 : (0 : ℤ) ≤ ((ℓ' + 1 : ℕ) : ℤ) - 1 := by omega
      rw [dite_eq_left h0, show (((ℓ' + 1 : ℕ) : ℤ) - 1).toNat = ℓ' by omega]
    rw [hd1, hd2, pow_succ]
    field_simp [pow_ne_zero ℓ' hqne, hqne]
    ring

/-- **Signed Telescoping into `δ_ℓ(X)`** valid for ALL `x₀ y₀ : ℤ`! -/
theorem dAll_sub_eq_signed_sum_deltaEll [Fintype F] (X : F[X]) (x₀ y₀ : ℤ) :
    (dAll X (y₀ - 1) : ℂ) - (dAll X (x₀ - 1) : ℂ) =
      if x₀ ≤ y₀ then ∑ ℓ ∈ Finset.Ico x₀.toNat y₀.toNat, deltaEll X ℓ
      else - ∑ ℓ ∈ Finset.Ico y₀.toNat x₀.toNat, deltaEll X ℓ := by
  have hpref : ∀ m : ℕ, (∑ ℓ ∈ range m, deltaEll X ℓ) = (dAll X ((m : ℤ) - 1) : ℂ) := fun m => by
    induction m with
    | zero => unfold dAll; simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, deltaEll_eq_dAll_sub]
      have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hk]; ring
  have hd_toNat : ∀ z : ℤ, dAll X (z - 1) = dAll X ((z.toNat : ℤ) - 1) := fun z => by
    by_cases hz : 0 ≤ z
    · congr 1; omega
    · unfold dAll; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hIco : ∀ a b : ℕ, a ≤ b →
      (∑ ℓ ∈ Finset.Ico a b, deltaEll X ℓ) = (dAll X ((b : ℤ) - 1) : ℂ) - (dAll X ((a : ℤ) - 1) : ℂ) := by
    intro a b hab
    have hsplit : range b = range a ∪ Finset.Ico a b := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (range a) (Finset.Ico a b) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := Finset.mem_range.mp hx1; have := (Finset.mem_Ico.mp hx2).1; omega
    have := Finset.sum_union hdisj (f := deltaEll X)
    rw [← hsplit, hpref b, hpref a] at this
    linear_combination -this
  rw [hd_toNat y₀, hd_toNat x₀]
  by_cases hxy : x₀ ≤ y₀
  · rw [ite_eq_left hxy, hIco x₀.toNat y₀.toNat (Int.toNat_le_toNat hxy)]
  · rw [ite_eq_right hxy, hIco y₀.toNat x₀.toNat (Int.toNat_le_toNat (by omega))]; ring

/-- **Exact Orthogonalization onto `W mod F₀ Q` (`main.tex` line 604)**:
For monic `F₀`, monic `Q`, arbitrary `X₁ : F[X]`, and nontrivial `ψ ≠ 1`:
`1_{F₀ ∣ X₁} * q^{-deg Q} * c_Q(X₁ / F₀) = |F₀ Q|⁻¹ * ∑_{W mod F₀ Q, (W, Q)=1} e_{F₀ Q}(W * X₁)`. -/
theorem ortho_F0_Q [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {F₀ Q : F[X]} (hF₀ : F₀.Monic) (hQ : Q.Monic) (X₁ : F[X]) :
    (if F₀ ∣ X₁ then
      ((Fintype.card F : ℂ) ^ Q.natDegree)⁻¹ *
        ∑ g ∈ (monicDivisors Q).filter (fun g => g ∣ X₁ / F₀),
          (moebius F (Q / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
     else 0) =
      ((Fintype.card F : ℂ) ^ (F₀ * Q).natDegree)⁻¹ *
        ∑ W ∈ (Finset.univ : Finset (V F (F₀ * Q).natDegree)).filter (fun W => IsCoprime W.val Q),
          residueChar F ψ (F₀ * Q) (W.val * X₁) := by
  let L := F₀ * Q
  have hLm : L.Monic := hF₀.mul hQ
  have hLdeg : L.natDegree = F₀.natDegree + Q.natDegree := hF₀.natDegree_mul hQ
  have hqne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Bijection `V F (deg Q) × V F (deg F₀) ≃ V F (deg L)` given by `(w, a) ↦ w + Q * a` (mod `L`? No, reduce `w` mod `Q`!).
  let emb (p : V F Q.natDegree × V F F₀.natDegree) : V F L.natDegree :=
    ⟨p.1.val + Q * p.2.val, Polynomial.mem_degreeLT.mpr (by
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.mem_degreeLT.mp p.1.2).trans_le (by exact_mod_cast (by omega : Q.natDegree ≤ L.natDegree))
      · by_cases ha : p.2.val = 0
        · simp [ha]
        · have halt : p.2.val.natDegree < F₀.natDegree := by
            have := Polynomial.mem_degreeLT.mp p.2.2; rwa [degree_eq_natDegree ha, Nat.cast_lt] at this
          rw [degree_eq_natDegree (mul_ne_zero hQ.ne_zero ha), natDegree_mul hQ.ne_zero ha, Nat.cast_lt]
          omega)⟩
  have hbij : (∑ W ∈ (Finset.univ : Finset (V F L.natDegree)).filter (fun W => IsCoprime W.val Q),
      residueChar F ψ L (W.val * X₁)) =
      ∑ w ∈ (Finset.univ : Finset (V F Q.natDegree)).filter (fun w => IsCoprime w.val Q),
        ∑ a : V F F₀.natDegree, residueChar F ψ L ((w.val + Q * a.val) * X₁) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => emb p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨s, t, hst⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      exact ⟨s, t - s * p.2.val, by dsimp only [emb]; linear_combination hst⟩
    · intro p₁ _ p₂ _ hEq
      have hval : p₁.1.val + Q * p₁.2.val = p₂.1.val + Q * p₂.2.val := congrArg Subtype.val hEq
      have h1 : p₁.1.val = p₂.1.val := by
        have hm1 : p₁.1.val %ₘ Q = p₁.1.val := (modByMonic_eq_self_iff hQ).mpr (by
          rw [degree_eq_natDegree hQ.ne_zero]; exact Polynomial.mem_degreeLT.mp p₁.1.2)
        have hm2 : p₂.1.val %ₘ Q = p₂.1.val := (modByMonic_eq_self_iff hQ).mpr (by
          rw [degree_eq_natDegree hQ.ne_zero]; exact Polynomial.mem_degreeLT.mp p₂.1.2)
        have hq1 : (Q * p₁.2.val) %ₘ Q = 0 := (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q _)
        have hq2 : (Q * p₂.2.val) %ₘ Q = 0 := (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q _)
        have := congrArg (· %ₘ Q) hval
        rw [add_modByMonic, add_modByMonic, hm1, hm2, hq1, hq2, add_zero, add_zero] at this
        exact this
      have h2 : p₁.2.val = p₂.2.val := mul_left_cancel₀ hQ.ne_zero (by linear_combination hval - h1)
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro W hW
      have hw_mem : W.val %ₘ Q ∈ V F Q.natDegree := Polynomial.mem_degreeLT.mpr (by
        have := degree_modByMonic_lt W.val hQ; rwa [degree_eq_natDegree hQ.ne_zero] at this)
      have ha_mem : W.val /ₘ Q ∈ V F F₀.natDegree := Polynomial.mem_degreeLT.mpr (by
        by_cases hq0 : W.val /ₘ Q = 0
        · simp [hq0]
        · have hdiv := (modByMonic_add_div W.val Q).symm
          have hrem_lt : (W.val %ₘ Q).degree < (Q * (W.val /ₘ Q)).degree :=
            (degree_modByMonic_lt W.val hQ).trans_le (by
              rw [degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree (mul_ne_zero hQ.ne_zero hq0),
                natDegree_mul hQ.ne_zero hq0]; exact_mod_cast Nat.le_add_right _ _)
          have hWne : W.val ≠ 0 := fun h0 => hq0 (by rw [h0, zero_divByMonic])
          have hWlt : W.val.natDegree < L.natDegree := by
            have := Polynomial.mem_degreeLT.mp W.2; rwa [degree_eq_natDegree hWne, Nat.cast_lt] at this
          have hdegW : W.val.natDegree = Q.natDegree + (W.val /ₘ Q).natDegree := by
            conv_lhs => rw [hdiv]
            rw [natDegree_add_eq_right_of_degree_lt hrem_lt, natDegree_mul hQ.ne_zero hq0]
          rw [degree_eq_natDegree hq0, Nat.cast_lt]; omega)
      have hcop_w : IsCoprime (W.val %ₘ Q) Q := by
        obtain ⟨s, t, hst⟩ := (Finset.mem_filter.mp hW).2
        have hdiv := (modByMonic_add_div W.val Q).symm
        exact ⟨s, t + s * (W.val /ₘ Q), by rw [hdiv] at hst; linear_combination hst⟩
      refine ⟨(⟨W.val %ₘ Q, hw_mem⟩, ⟨W.val /ₘ Q, ha_mem⟩),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop_w⟩, Finset.mem_univ _⟩,
        Subtype.ext (modByMonic_add_div W.val Q)⟩
  rw [hbij]
  have hrc_cancel : ∀ P : F[X], residueCoeff F (F₀ * Q) (Q * P) = residueCoeff F F₀ P := fun P => by
    by_cases hF0 : F₀.natDegree = 0
    · have hF1 : F₀ = 1 := eq_one_of_monic_natDegree_zero hF₀ hF0
      subst hF1
      unfold residueCoeff
      rw [one_mul, (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q P), coeff_zero,
        modByMonic_one, coeff_zero]
    · have hFpos : 0 < F₀.natDegree := Nat.pos_of_ne_zero hF0
      have h1 := residueCoeff_mul_left hQ hF₀ hFpos P
      rwa [mul_comm Q F₀] at h1
  have hinner : ∀ w : V F Q.natDegree,
      (∑ a : V F F₀.natDegree, residueChar F ψ L ((w.val + Q * a.val) * X₁)) =
        if F₀ ∣ X₁ then
          (Fintype.card F : ℂ) ^ F₀.natDegree * residueChar F ψ Q (w.val * (X₁ / F₀))
        else 0 := fun w => by
    have hsplit : ∀ a : V F F₀.natDegree,
        residueChar F ψ L ((w.val + Q * a.val) * X₁) =
          residueChar F ψ L (w.val * X₁) * residueChar F ψ F₀ (a.val * X₁) := fun a => by
      have hEq : (w.val + Q * a.val) * X₁ = w.val * X₁ + Q * (a.val * X₁) := by ring
      rw [hEq, residueChar_add]
      congr 1
      unfold residueChar
      rw [hrc_cancel]
    simp_rw [hsplit, ← Finset.mul_sum]
    rw [sum_V_residueChar_eq_ite ψ hψ ⟨hF₀, rfl⟩ X₁]
    by_cases hd : F₀ ∣ X₁
    · rw [ite_eq_left hd, ite_eq_left hd]
      have hXeq : X₁ = F₀ * (X₁ / F₀) := (EuclideanDomain.mul_div_cancel' hF₀.ne_zero hd).symm
      have hrcQ : residueChar F ψ L (w.val * X₁) = residueChar F ψ Q (w.val * (X₁ / F₀)) := by
        by_cases hQ0 : Q.natDegree = 0
        · have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQ hQ0
          subst hQ1
          unfold residueChar residueCoeff
          dsimp only [L]
          rw [mul_one, (modByMonic_eq_zero_iff_dvd hF₀).mpr (dvd_mul_of_dvd_right hd w.val),
            coeff_zero, modByMonic_one, coeff_zero]
        · have hQpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQ0
          conv_lhs => rw [hXeq, show w.val * (F₀ * (X₁ / F₀)) = F₀ * (w.val * (X₁ / F₀)) by ring]
          unfold residueChar
          rw [residueCoeff_mul_left hF₀ hQ hQpos]
      rw [hrcQ, mul_comm]
    · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]
  simp_rw [hinner]
  by_cases hd : F₀ ∣ X₁
  · simp only [ite_eq_left hd, ← Finset.mul_sum]
    have hram :
        (∑ w ∈ (Finset.univ : Finset (V F Q.natDegree)).filter (fun w => IsCoprime w.val Q),
            residueChar F ψ Q (w.val * (X₁ / F₀))) =
          ∑ g ∈ (monicDivisors Q).filter (fun g => g ∣ X₁ / F₀),
            (moebius F (Q / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree :=
      ramanujanSum_eq_sum_divisors ψ hψ ⟨Q, hQ, rfl⟩ (X₁ / F₀)
    rw [hram, hLdeg, pow_add]
    field_simp [pow_ne_zero F₀.natDegree hqne, pow_ne_zero Q.natDegree hqne]
  · simp [hd]

end TelescopingAndOrtho

end
end OddTwin.Char3Prop26Final


end
