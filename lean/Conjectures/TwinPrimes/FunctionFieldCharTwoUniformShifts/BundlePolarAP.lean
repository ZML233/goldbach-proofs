import Conjectures.Goldbach.TgfqtShort.Characters
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedBasic

/- PolarAP -/
section
/-
Adapted for the pinned compiler version 4.36 from Zach Conn, char2-chowla-twin-primes db019c0,
lean/New/Cohomology/DirichletAP.lean. Copyright (c) 2026 Zach Conn.
Apache License 2.0. See LICENSE and the notices in SignBStatements.
Changes include splitting modules, adjusting dependencies and resource limits,
and restricting to the lemmas needed here.
-/
/-
For coprime residues we apply the project's characteristic-independent
Stepanov character estimate, together with its exact progression average.
The principal character contributes only the weight of primes in the modulus.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

section
open TgfqtShortProof FqtBezoutUnitsAndProgressionAvgAux

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma polarWeight (f : F[X]) : (vonMangoldt f : ℝ) = Λ f := by
  by_cases h : ∃ P ∈ ChowlaAndTwinPrimeOverFqT.primes F, ∃ i : ℕ, 1 ≤ i ∧ f = P ^ i
  · obtain ⟨P, hP, i, hi, rfl⟩ := h
    rw [vonMangoldt_prime_pow hP hi, lambda_pow hP.1 hP.2 hi]
  · rw [vonMangoldt_eq_zero h, Nat.cast_zero, lambda_eq_zero_of_not_prime_pow]
    rintro ⟨P,hP,hi,u⟩
    exact h ⟨P,⟨hP,hi⟩,u⟩

set_option maxHeartbeats 700000 in
private lemma polarPrincipal {g : F[X]} (hg : g.Monic) {n : ℕ} (hn : 1 ≤ n) :
    psi (1 : MulChar (AdjoinRoot g) ℂ) n =
      (Fintype.card F : ℂ)^n - (missing n g : ℂ) := by
  have hh : (∑ b ∈ reps g, ap n g b) =
      (sel (mon (F := F) n) (fun f => IsCoprime f g)).sum Λ := by
    have hfib : ∀ b ∈ reps g,
        sel (mon (F := F) n) (fun f => g ∣ f - b) =
          (sel (mon (F := F) n) (fun f => IsCoprime f g)).filter (fun f => f % g = b) := by
      intro b hb
      rw [reps, mem_sel] at hb
      ext f
      simp only [mem_sel, Finset.mem_filter]
      constructor
      · rintro ⟨hf, hdvd⟩
        have hmod : f % g = b := (dvd_sub_iff_mod_eq hg hb.1).mp hdvd
        exact ⟨⟨hf, isCoprime_mod_iff.mp (hmod ▸ hb.2)⟩, hmod⟩
      · rintro ⟨⟨hf, _⟩, hmod⟩
        exact ⟨hf, (dvd_sub_iff_mod_eq hg hb.1).mpr hmod⟩
    unfold ap
    rw [Finset.sum_congr rfl (fun b hb => congr_arg (fun s => s.sum Λ) (hfib b hb))]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    rw [Finset.sum_ite_eq]
    have hrep : f % g ∈ reps g := rep_mem hg (mem_sel.mp hf).2
    rw [ite_eq_left hrep]
  rw [(average_exact hn hg).1] at hh
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_natCast (missing n g),
    ← Complex.ofReal_sub, hh, psi, sel, Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : IsCoprime f g
  · rw [MulChar.one_apply (mk_unit_iff.mpr h), mul_one, ite_eq_left h]
  · rw [MulChar.map_nonunit _ (mt mk_unit_iff.mp h), mul_zero, ite_eq_right h, Complex.ofReal_zero]

theorem abs_sum_vonMangoldt_ap_sub_le
    {F : Type} [Field F] [Fintype F]
    {a h : F[X]} (ha : a.Monic) (hsq : Squarefree a) (hcop : IsCoprime a h)
    (n : ℕ) (hn : 1 ≤ n) :
    |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f ↦ a ∣ (f - h)),
        (vonMangoldt f : ℝ)) -
      (Fintype.card F : ℝ) ^ n / (Nat.card (F[X] ⧸ Ideal.span {a})ˣ : ℝ)| ≤
      (a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  let _ := quotientFintype ha
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot a) ℂ)
  let S := MulChar (AdjoinRoot a) ℂ
  let z := Ring.inverse (AdjoinRoot.mk a h)
  have hu : IsUnit z :=
    isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk a h, Ring.inverse_mul_cancel _ (mk_unit_iff.mpr hcop.symm)⟩
  have hcard : Fintype.card S = Nat.card (F[X] ⧸ Ideal.span {a})ˣ := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MulChar.mulEquiv_units (AdjoinRoot a) ℂ).some.toEquiv
  have hsum : (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f ↦ a ∣ (f - h)),
        (vonMangoldt f : ℝ)) = ap n a h := by
    unfold ap
    apply Finset.sum_congr _ (fun f _ => polarWeight f)
    ext f
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_sel, mem_mon_iff]
    rfl
  have hc : 0 < (Fintype.card S : ℝ) := by positivity
  have he : (Fintype.card S : ℂ) *
      ((ap n a h - (Fintype.card F : ℝ)^n / (Fintype.card S : ℝ) : ℝ) : ℂ) =
      ∑ χ : MulChar (AdjoinRoot a) ℂ, (χ z * psi χ n - if χ = 1 then (Fintype.card F : ℂ)^n else 0) := by
    have hnz : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := S)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), fourier_ap hcop.symm,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_natCast, mul_sub, mul_div_cancel₀ _ hnz]
  have hbound (χ : MulChar (AdjoinRoot a) ℂ) :
      ‖χ z * psi χ n - (if χ = 1 then (Fintype.card F : ℂ)^n else 0)‖ ≤
        (a.natDegree : ℝ) * Real.sqrt (Fintype.card F)^n := by
    by_cases hχ : χ = 1
    · rw [ite_eq_left hχ, hχ, MulChar.one_apply hu, one_mul, polarPrincipal ha hn, sub_right_comm,
        sub_self, zero_sub, norm_neg, Complex.norm_natCast]
      have hm : (missing n a : ℝ) ≤ a.natDegree := by exact_mod_cast (average_exact hn ha).2
      exact hm.trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F)))))
    · rw [ite_eq_right hχ, sub_zero, norm_mul, character_unit_norm χ hu, one_mul]
      exact (weil_psi ha hsq hχ hn).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))
  have hp : (Fintype.card F : ℝ)^((n:ℝ)/2) = (Real.sqrt (Fintype.card F))^n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ Fintype.card F)]
    congr 1
    ring
  rw [← hcard, hsum, hp]
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = ‖(Fintype.card S : ℂ) *
          ((ap n a h - (Fintype.card F : ℝ)^n / (Fintype.card S : ℝ) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    _ ≤ ∑ _χ : MulChar (AdjoinRoot a) ℂ,
        (a.natDegree : ℝ) * Real.sqrt (Fintype.card F)^n := by
        rw [he]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => hbound χ)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end
/-- **Non-coprime arithmetic progression bound**: when `a` is monic and `¬ IsCoprime a h`, at most
one prime power `P^m` of degree `n` can satisfy `a ∣ (f - h)`, so
`∑_{f ∈ ℳ_n, a ∣ (f - h)} Λ(f) ≤ min (deg a) n`. -/
theorem sum_vonMangoldt_ap_of_not_isCoprime_le
    {F : Type} [Field F] [Fintype F]
    {a h : F[X]} (ha : a.Monic) (hncop : ¬ IsCoprime a h)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f ↦ a ∣ (f - h)),
        (vonMangoldt f : ℝ)) ≤
      min (a.natDegree : ℝ) (n : ℝ) := by
  let g := EuclideanDomain.gcd a h
  have hg_dvd_a : g ∣ a := EuclideanDomain.gcd_dvd_left a h
  have hg_dvd_h : g ∣ h := EuclideanDomain.gcd_dvd_right a h
  have hg_ne0 : g ≠ 0 := fun h0 => ha.ne_zero (zero_dvd_iff.mp (h0 ▸ hg_dvd_a))
  have hg_nu : ¬ IsUnit g := by
    intro hu
    apply hncop
    have hbez : g = a * EuclideanDomain.gcdA a h + h * EuclideanDomain.gcdB a h :=
      EuclideanDomain.gcd_eq_gcd_ab a h
    obtain ⟨u, hu⟩ := hu
    refine ⟨EuclideanDomain.gcdA a h * (u⁻¹ : F[X]ˣ), EuclideanDomain.gcdB a h * (u⁻¹ : F[X]ˣ), ?_⟩
    have hmul : (a * EuclideanDomain.gcdA a h + h * EuclideanDomain.gcdB a h) * (u⁻¹ : F[X]ˣ) = 1 := by
      rw [← hbez, ← hu, u.mul_inv]
    linear_combination hmul
  obtain ⟨P₀, hP₀_irr, hP₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne0
  let P := normalize P₀
  have hP_monic : P.Monic := Polynomial.monic_normalize hP₀_irr.ne_zero
  have hP_irr : Irreducible P := (normalize_associated P₀).symm.irreducible hP₀_irr
  have hP_dvd_g : P ∣ g := (normalize_associated P₀).dvd.trans hP₀_dvd
  have hP_dvd_a : P ∣ a := hP_dvd_g.trans hg_dvd_a
  have hP_dvd_h : P ∣ h := hP_dvd_g.trans hg_dvd_h
  have hP_deg_pos : 0 < P.natDegree := by
    by_contra h0
    have h0' : P.natDegree = 0 := by omega
    exact hP_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hP_monic h0' ▸ isUnit_one)
  have hP_le_a : P.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hP_dvd_a ha.ne_zero
  -- Every term `f` in the filtered sum with `vonMangoldt f ≠ 0` must equal `P ^ (n / P.natDegree)`.
  let f₀ : F[X] := P ^ (n / P.natDegree)
  have hsingle : ∀ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => a ∣ (f - h)),
      f ≠ f₀ → (vonMangoldt f : ℝ) = 0 := by
    intro f hf hne
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hf
    by_cases hvm : ∃ Q ∈ primes F, ∃ r : ℕ, 1 ≤ r ∧ f = Q ^ r
    · obtain ⟨Q, hQ, r, hr, rfl⟩ := hvm
      have hP_dvd_Qr : P ∣ Q ^ r := by
        have h1 : P ∣ Q ^ r - h := hP_dvd_a.trans hf.2
        have h2 := dvd_add h1 hP_dvd_h
        simpa using h2
      have hP_eq_Q : P = Q :=
        Polynomial.eq_of_monic_of_associated hP_monic hQ.1
          (hP_irr.associated_of_dvd hQ.2 (hP_irr.prime.dvd_of_dvd_pow hP_dvd_Qr))
      have hdeg : r * P.natDegree = n := by
        have := hf.1.2
        rwa [← hP_eq_Q, Polynomial.natDegree_pow] at this
      have hr_eq : r = n / P.natDegree := by
        rw [← hdeg, Nat.mul_div_cancel r hP_deg_pos]
      exact absurd (by rw [← hP_eq_Q, hr_eq]) hne
    · rw [vonMangoldt_eq_zero hvm, Nat.cast_zero]
  by_cases hf₀ : f₀ ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => a ∣ (f - h))
  · rw [Finset.sum_eq_single_of_mem f₀ hf₀ hsingle]
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hf₀
    have hdeg_f₀ : (n / P.natDegree) * P.natDegree = n := by
      have := hf₀.1.2
      rwa [Polynomial.natDegree_pow] at this
    have hr_pos : 1 ≤ n / P.natDegree :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hdeg_f₀; omega
    rw [vonMangoldt_prime_pow ⟨hP_monic, hP_irr⟩ hr_pos]
    have hP_le_n : P.natDegree ≤ n := by
      rw [← hdeg_f₀]
      exact Nat.le_mul_of_pos_left P.natDegree (by omega)
    exact le_min (by exact_mod_cast hP_le_a) (by exact_mod_cast hP_le_n)
  · have hzero : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => a ∣ (f - h)),
        (vonMangoldt f : ℝ) = 0 :=
      Finset.sum_eq_zero fun f hf => hsingle f hf (fun hEq => hf₀ (hEq ▸ hf))
    rw [hzero]
    exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Immediate product-form corollary of `sum_vonMangoldt_ap_of_not_isCoprime_le`:
`∑_{f ∈ ℳ_n, a ∣ (f - h)} Λ(f) ≤ (deg a) * n`. -/
theorem sum_vonMangoldt_ap_of_not_isCoprime_le_mul
    {F : Type} [Field F] [Fintype F]
    {a h : F[X]} (ha : a.Monic) (hncop : ¬ IsCoprime a h)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f ↦ a ∣ (f - h)),
        (vonMangoldt f : ℝ)) ≤
      (a.natDegree : ℝ) * (n : ℝ) := by
  refine (sum_vonMangoldt_ap_of_not_isCoprime_le ha hncop n hn).trans ?_
  calc min (a.natDegree : ℝ) (n : ℝ)
      ≤ (a.natDegree : ℝ) := min_le_left _ _
    _ = (a.natDegree : ℝ) * 1 := (mul_one _).symm
    _ ≤ (a.natDegree : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _)

end ChowlaAndTwinPrimeOverFqT
end
