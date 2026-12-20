import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarCosets
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeBase
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarData
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedDivisor

/- FarParts -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

section PowPartHelpers

variable {F : Type*} [Field F]

set_option maxHeartbeats 4000000 in
/-- Scaling by a nonzero constant does not change `powPart`. -/
lemma powPart_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    powPart (C c * f) = powPart f := by
  by_cases hf : f = 0
  · subst hf; simp
  · unfold powPart
    have hnf : normalizedFactors (C c * f) = normalizedFactors f := by
      rw [normalizedFactors_mul (Polynomial.C_ne_zero.mpr hc) hf,
        normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)), zero_add]
    rw [hnf]

set_option maxHeartbeats 4000000 in
/-- Scaling by a nonzero constant does not change `sqfPart`. -/
lemma sqfPart_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    sqfPart (C c * f) = sqfPart f := by
  by_cases hf : f = 0
  · subst hf; simp
  · unfold sqfPart
    have hnf : normalizedFactors (C c * f) = normalizedFactors f := by
      rw [normalizedFactors_mul (Polynomial.C_ne_zero.mpr hc) hf,
        normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)), zero_add]
    rw [hnf]

set_option maxHeartbeats 4000000 in
/-- For any nonzero `f : F[X]`, `powPart f ∣ f`. -/
lemma powPart_dvd_self {f : F[X]} (hf : f ≠ 0) : powPart f ∣ f := by
  set c := f.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hmon : (C c⁻¹ * f).Monic := by
    rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hf
  have hfac := sqfPart_mul_powPart hmon
  rw [powPart_C_mul (inv_ne_zero hc)] at hfac
  refine ⟨C c * sqfPart (C c⁻¹ * f), ?_⟩
  calc f = C c * (C c⁻¹ * f) := by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    _ = C c * (sqfPart (C c⁻¹ * f) * powPart f) := by rw [hfac]
    _ = powPart f * (C c * sqfPart (C c⁻¹ * f)) := by ring

set_option maxHeartbeats 4000000 in
/-- Every powerful divisor of a nonzero polynomial `f` divides `powPart f`. -/
lemma isPowerful_dvd_powPart {f M : F[X]} (hf : f ≠ 0) (hM : IsPowerful M) (hdvd : M ∣ f) :
    M ∣ powPart f := by
  set c := f.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hmon : (C c⁻¹ * f).Monic := by
    rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hf
  have hfac := sqfPart_mul_powPart hmon
  rw [powPart_C_mul (inv_ne_zero hc), sqfPart_C_mul (inv_ne_zero hc)] at hfac
  have hMdvd_mon : M ∣ sqfPart f * powPart f := by
    rw [hfac]; exact dvd_mul_of_dvd_right hdvd (C c⁻¹)
  have hcop : IsCoprime M (sqfPart f) := by
    by_contra hnot
    set g := EuclideanDomain.gcd M (sqfPart f)
    have hgM : g ∣ M := EuclideanDomain.gcd_dvd_left _ _
    have hgS : g ∣ sqfPart f := EuclideanDomain.gcd_dvd_right _ _
    have hgn : ¬ IsUnit g := by
      intro hu; apply hnot
      obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
      exact ⟨EuclideanDomain.gcdA M (sqfPart f) * u, EuclideanDomain.gcdB M (sqfPart f) * u, by
        linear_combination u * (EuclideanDomain.gcd_eq_gcd_ab M (sqfPart f)).symm + hu'⟩
    have hg0 : g ≠ 0 := fun h0 ↦ hM.1.ne_zero (zero_dvd_iff.mp (h0 ▸ hgM))
    obtain ⟨P, hP_irr, hP_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgn hg0
    set Pn := normalize P
    have hPn : Pn ∈ primes F :=
      ⟨Polynomial.monic_normalize hP_irr.ne_zero, (normalize_associated P).symm.irreducible hP_irr⟩
    have hPnM : Pn ∣ M := (normalize_associated P).dvd.trans (hP_dvd.trans hgM)
    have hPnS : Pn ∣ sqfPart f := (normalize_associated P).dvd.trans (hP_dvd.trans hgS)
    have hPn2_dvd : Pn ^ 2 ∣ sqfPart f * powPart f := (hM.2 Pn hPn hPnM).trans hMdvd_mon
    have hPn_not_pow : ¬ Pn ∣ powPart f := by
      intro hpow
      have hcopSP := isCoprime_sqfPart_powPart f
      exact hPn.2.not_isUnit (hcopSP.isUnit_of_dvd' hPnS hpow)
    have hcop_P2_pow : IsCoprime (Pn ^ 2) (powPart f) := by
      have h1 : IsCoprime Pn (powPart f) := (dvd_or_isCoprime_of_mem_primes hPn (powPart f)).resolve_left hPn_not_pow
      exact h1.pow_left
    have hPn2_S : Pn * Pn ∣ sqfPart f := by
      rw [← pow_two]; exact hcop_P2_pow.dvd_of_dvd_mul_right hPn2_dvd
    exact hPn.2.not_isUnit (sqfPart_squarefree f Pn hPn2_S)
  exact hcop.dvd_of_dvd_mul_left hMdvd_mon

set_option maxHeartbeats 4000000 in
/-- Divisibility monotonicity of `powPart`. -/
lemma powPart_dvd_of_dvd {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hdvd : f ∣ g) :
    powPart f ∣ powPart g :=
  isPowerful_dvd_powPart hg (powPart_isPowerful f) ((powPart_dvd_self hf).trans hdvd)

set_option maxHeartbeats 4000000 in
/-- Degree monotonicity of `powPart`. -/
lemma natDegree_powPart_le_of_dvd {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hdvd : f ∣ g) :
    (powPart f).natDegree ≤ (powPart g).natDegree :=
  Polynomial.natDegree_le_of_dvd (powPart_dvd_of_dvd hf hg hdvd) (powPart_monic g).ne_zero

set_option maxHeartbeats 4000000 in
/-- Multiplicative sub-additivity of `powPart`: `powPart (f * g) ∣ (normalize f) ^ 2 * powPart g`. -/
lemma powPart_mul_dvd_sq_mul {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    powPart (f * g) ∣ normalize f ^ 2 * powPart g := by
  set P := powPart (f * g)
  have hP_pow : IsPowerful P := powPart_isPowerful (f * g)
  have hP_dvd_fg : P ∣ f * g := powPart_dvd_self (mul_ne_zero hf hg)
  set c := g.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  have hg_mon : (C c⁻¹ * g).Monic := by rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hg
  have hg_fac : sqfPart g * powPart g = C c⁻¹ * g := by
    rw [← sqfPart_C_mul (inv_ne_zero hc), ← powPart_C_mul (inv_ne_zero hc)]
    exact sqfPart_mul_powPart hg_mon
  set fn := normalize f
  have hfn_mon : fn.Monic := Polynomial.monic_normalize hf
  have hfn_assoc : Associated fn f := normalize_associated f
  have hP_dvd_prod : P ∣ fn * sqfPart g * powPart g := by
    have h1 : P ∣ fn * (C c⁻¹ * g) := by
      have h2 : Associated (fn * (C c⁻¹ * g)) (f * g) := by
        refine (hfn_assoc.mul_right _).trans ?_
        refine ⟨(Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).unit, ?_⟩
        calc f * (C c⁻¹ * g) * ↑(Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).unit
            = f * ((C c⁻¹ * C c) * g) := by simp; ring
          _ = f * g := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      exact hP_dvd_fg.trans h2.symm.dvd
    rwa [← hg_fac, ← mul_assoc] at h1
  -- Split `u = normalize (gcd P (sqfPart g))`
  set d := EuclideanDomain.gcd P (sqfPart g)
  have hd_ne : d ≠ 0 := fun h0 ↦ hP_pow.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  set u := normalize d
  have hu_mon : u.Monic := Polynomial.monic_normalize hd_ne
  have hu_dvd_P : u ∣ P := (normalize_associated d).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hu_dvd_S : u ∣ sqfPart g := (normalize_associated d).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hu_sqf : Squarefree u := (sqfPart_squarefree g).squarefree_of_dvd hu_dvd_S
  -- Show `u ∣ fn`: every prime dividing `u` divides `fn` (else `Q ^ 2 ∣ g`, impossible since `Q ∣ sqfPart g`)!
  have hu_dvd_fn : u ∣ fn := by
    have hprod : u = ∏ Q ∈ (normalizedFactors u).toFinset, Q := by
      have hnd := (squarefree_iff_nodup_normalizedFactors hu_mon.ne_zero).mp hu_sqf
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
        Multiset.map_id', prod_normalizedFactors_eq hu_mon.ne_zero, hu_mon.normalize_eq_self]
    rw [hprod]
    have hrel : ∀ Q ∈ (normalizedFactors u).toFinset, Q ∣ fn := by
      intro Q hQ
      have hQmem := Multiset.mem_toFinset.mp hQ
      have hQ_irr := irreducible_of_normalized_factor Q hQmem
      have hQ_mon : Q.Monic := by
        rw [← normalize_normalized_factor Q hQmem]; exact Polynomial.monic_normalize hQ_irr.ne_zero
      have hQpr : Q ∈ primes F := ⟨hQ_mon, hQ_irr⟩
      have hQu : Q ∣ u := dvd_of_mem_normalizedFactors hQmem
      have hQP : Q ∣ P := hQu.trans hu_dvd_P
      have hQS : Q ∣ sqfPart g := hQu.trans hu_dvd_S
      have hQ2_dvd : Q ^ 2 ∣ fn * (sqfPart g * powPart g) := by
        rw [← mul_assoc]; exact (hP_pow.2 Q hQpr hQP).trans hP_dvd_prod
      by_contra hnotfn
      have hcop_fn : IsCoprime Q fn := (dvd_or_isCoprime_of_mem_primes hQpr fn).resolve_left hnotfn
      have hQ2_g : Q ^ 2 ∣ sqfPart g * powPart g := hcop_fn.pow_left.dvd_of_dvd_mul_left hQ2_dvd
      have hQ_not_pow : ¬ Q ∣ powPart g := fun hpow ↦
        hQpr.2.not_isUnit ((isCoprime_sqfPart_powPart g).isUnit_of_dvd' hQS hpow)
      have hcop_pow : IsCoprime Q (powPart g) := (dvd_or_isCoprime_of_mem_primes hQpr _).resolve_left hQ_not_pow
      have hQ2_S : Q * Q ∣ sqfPart g := by rw [← pow_two]; exact hcop_pow.pow_left.dvd_of_dvd_mul_right hQ2_g
      exact hQpr.2.not_isUnit (sqfPart_squarefree g Q hQ2_S)
    -- Product of distinct primes dividing `fn` divides `fn`
    have hprod_dvd : ∀ s : Finset F[X], (∀ Q ∈ s, Q ∈ primes F ∧ Q ∣ fn) → (∏ Q ∈ s, Q) ∣ fn := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert Q s hQs ih =>
        intro hs
        have hQ := hs Q (Finset.mem_insert_self _ _)
        have hs' : ∀ R ∈ s, R ∈ primes F ∧ R ∣ fn := fun R hR ↦ hs R (Finset.mem_insert_of_mem hR)
        rw [Finset.prod_insert hQs]
        have hcop_Qs : IsCoprime Q (∏ R ∈ s, R) := IsCoprime.prod_right fun R hR ↦
          isCoprime_of_mem_primes_ne hQ.1 (hs' R hR).1 (fun heq ↦ hQs (heq ▸ hR))
        exact hcop_Qs.mul_dvd hQ.2 (ih hs')
    refine hprod_dvd _ fun Q hQ ↦ ?_
    have hQmem := Multiset.mem_toFinset.mp hQ
    have hQ_irr := irreducible_of_normalized_factor Q hQmem
    have hQ_mon : Q.Monic := by
      rw [← normalize_normalized_factor Q hQmem]; exact Polynomial.monic_normalize hQ_irr.ne_zero
    exact ⟨⟨hQ_mon, hQ_irr⟩, hrel Q hQ⟩
  -- Divide `P` and `sqfPart g` by `u`; then `P / u` is coprime to `sqfPart g / u`, hence divides `fn * powPart g`!
  set P' := P / u
  set S' := sqfPart g / u
  have hP_eq : u * P' = P := EuclideanDomain.mul_div_cancel' hu_mon.ne_zero hu_dvd_P
  have hS_eq : u * S' = sqfPart g := EuclideanDomain.mul_div_cancel' hu_mon.ne_zero hu_dvd_S
  have hcop_P'S' : IsCoprime P' S' := by
    obtain ⟨v, hv⟩ := (normalize_associated d).symm
    refine ⟨EuclideanDomain.gcdA P (sqfPart g) * (v : F[X]),
      EuclideanDomain.gcdB P (sqfPart g) * (v : F[X]), mul_left_cancel₀ hu_mon.ne_zero ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab P (sqfPart g)
    calc u * (EuclideanDomain.gcdA P (sqfPart g) * (v : F[X]) * P' +
          EuclideanDomain.gcdB P (sqfPart g) * (v : F[X]) * S')
        = ((u * P') * EuclideanDomain.gcdA P (sqfPart g) +
            (u * S') * EuclideanDomain.gcdB P (sqfPart g)) * (v : F[X]) := by ring
      _ = (P * EuclideanDomain.gcdA P (sqfPart g) + sqfPart g * EuclideanDomain.gcdB P (sqfPart g)) *
            (v : F[X]) := by rw [hP_eq, hS_eq]
      _ = d * (v : F[X]) := by rw [← hab]
      _ = u := hv
      _ = u * 1 := (mul_one u).symm
  have hP'_dvd : P' ∣ S' * (fn * powPart g) := by
    have h1 : u * P' ∣ u * (S' * (fn * powPart g)) := by
      rw [hP_eq, show u * (S' * (fn * powPart g)) = fn * (u * S') * powPart g by ring, hS_eq]
      exact hP_dvd_prod
    exact (mul_dvd_mul_iff_left hu_mon.ne_zero).mp h1
  have hP'_dvd_fn_pow : P' ∣ fn * powPart g := hcop_P'S'.dvd_of_dvd_mul_left hP'_dvd
  calc P = u * P' := hP_eq.symm
    _ ∣ fn * (fn * powPart g) := mul_dvd_mul hu_dvd_fn hP'_dvd_fn_pow
    _ = fn ^ 2 * powPart g := by ring

set_option maxHeartbeats 4000000 in
/-- Degree sub-additivity of `powPart`: `(powPart (f * g)).natDegree ≤ 2 * f.natDegree + (powPart g).natDegree`. -/
lemma natDegree_powPart_mul_le {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (powPart (f * g)).natDegree ≤ 2 * f.natDegree + (powPart g).natDegree := by
  have hfn_mon : (normalize f).Monic := Polynomial.monic_normalize hf
  have hfn_deg : (normalize f).natDegree = f.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd (normalize_associated f).dvd hf
    have h2 := Polynomial.natDegree_le_of_dvd (normalize_associated f).symm.dvd hfn_mon.ne_zero
    omega
  have hne : normalize f ^ 2 * powPart g ≠ 0 :=
    mul_ne_zero (hfn_mon.pow 2).ne_zero (powPart_monic g).ne_zero
  calc (powPart (f * g)).natDegree
      ≤ (normalize f ^ 2 * powPart g).natDegree :=
        Polynomial.natDegree_le_of_dvd (powPart_mul_dvd_sq_mul hf hg) hne
    _ = (normalize f ^ 2).natDegree + (powPart g).natDegree :=
        Polynomial.natDegree_mul (hfn_mon.pow 2).ne_zero (powPart_monic g).ne_zero
    _ = 2 * f.natDegree + (powPart g).natDegree := by
        rw [hfn_mon.natDegree_pow, hfn_deg]

set_option maxHeartbeats 4000000 in
/-- Field automorphisms preserve `powPart` (commute with `Polynomial.map e.toRingHom`). -/
lemma powPart_map_ringEquiv {f : F[X]} (hf : f ≠ 0) (e : F ≃+* F) :
    powPart (f.map e.toRingHom) = (powPart f).map e.toRingHom := by
  set φ : F[X] ≃+* F[X] := Polynomial.mapEquiv e
  have hφ_app : ∀ p : F[X], φ p = p.map e.toRingHom := fun _ ↦ rfl
  have hφ_mon : ∀ {p : F[X]}, p.Monic → (φ p).Monic := fun hp ↦ hp.map e.toRingHom
  have hφ_irr : ∀ {p : F[X]}, Irreducible p → Irreducible (φ p) := fun hp ↦
    (MulEquiv.irreducible_iff φ.toMulEquiv).mpr hp
  have hφ_pr : ∀ {P : F[X]}, P ∈ primes F → φ P ∈ primes F := fun hP ↦ ⟨hφ_mon hP.1, hφ_irr hP.2⟩
  set c := f.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hf_mon : (C c⁻¹ * f).Monic := by rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hf
  have hfac : C c⁻¹ * f = sqfPart f * powPart f := by
    rw [← sqfPart_C_mul (inv_ne_zero hc), ← powPart_C_mul (inv_ne_zero hc)]
    exact (sqfPart_mul_powPart hf_mon).symm
  have hφ_fac : φ (C c⁻¹ * f) = φ (sqfPart f) * φ (powPart f) := by rw [hfac, map_mul]
  have hS_sqf : Squarefree (φ (sqfPart f)) := by
    intro d hd
    have hd' : φ.symm d * φ.symm d ∣ sqfPart f := by
      obtain ⟨q, hq⟩ := hd
      refine ⟨φ.symm q, ?_⟩
      have := congrArg φ.symm hq
      simpa [map_mul] using this
    have hu := sqfPart_squarefree f (φ.symm d) hd'
    simpa using hu.map φ.toRingHom
  have hP_pow : IsPowerful (φ (powPart f)) := by
    refine ⟨hφ_mon (powPart_monic f), fun Q hQ hQdvd ↦ ?_⟩
    have hQ' : φ.symm Q ∈ primes F :=
      ⟨hQ.1.map e.symm.toRingHom, (MulEquiv.irreducible_iff φ.symm.toMulEquiv).mpr hQ.2⟩
    have hQ'_dvd : φ.symm Q ∣ powPart f := by
      obtain ⟨q, hq⟩ := hQdvd
      refine ⟨φ.symm q, ?_⟩
      have := congrArg φ.symm hq
      simpa [map_mul] using this
    have h2 := (powPart_isPowerful f).2 (φ.symm Q) hQ' hQ'_dvd
    obtain ⟨q, hq⟩ := h2
    refine ⟨φ q, ?_⟩
    have := congrArg φ hq
    simpa [map_mul, map_pow] using this
  have hcop : IsCoprime (φ (sqfPart f)) (φ (powPart f)) := by
    obtain ⟨u, v, huv⟩ := isCoprime_sqfPart_powPart f
    refine ⟨φ u, φ v, ?_⟩
    have := congrArg φ huv
    simpa [map_add, map_mul] using this
  have huniq := (sqfPart_powPart_unique hφ_fac (hφ_mon (sqfPart_monic f)) hS_sqf hP_pow hcop).2
  have hφ_C : φ (C c⁻¹ * f) = C (e c⁻¹) * f.map e.toRingHom := by
    simp [hφ_app, Polynomial.map_mul, Polynomial.map_C]
  have hec_ne : e c⁻¹ ≠ 0 := (map_ne_zero_iff e.toRingHom e.injective).mpr (inv_ne_zero hc)
  rw [hφ_C, powPart_C_mul hec_ne] at huniq
  exact huniq.symm

set_option maxHeartbeats 4000000 in
/-- In characteristic 2 over a finite field, `evenPart (p ^ 2) = p.map (frobeniusEquiv F 2).toRingHom`. -/
lemma evenPart_sq_eq_map_frobenius [Finite F] [CharP F 2] (p : F[X]) :
    evenPart (p ^ 2) = p.map (frobeniusEquiv F 2).toRingHom := by
  ext j
  rw [coeff_evenPart, Polynomial.coeff_map, coeff_sq_even]
  rfl

set_option maxHeartbeats 4000000 in
/-- **Key Sum 3 powerful-part bridge:** if `d = g * M` and `a = g * r` (`g ≠ 0`) and
`Q_u = evenPart (M * r' + M' * r) ≠ 0`, then
`(powPart (C Q_u.leadingCoeff⁻¹ * Q_u)).natDegree ≤ (powPart (wronskianSqrt d a)).natDegree`. -/
lemma natDegree_powPart_Qu_le_wronskianSqrt [Finite F] [CharP F 2]
    {g M r : F[X]} (hg : g ≠ 0)
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0) :
    let Q_u := evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)
    (powPart (C Q_u.leadingCoeff⁻¹ * Q_u)).natDegree ≤
      (powPart (wronskianSqrt (g * M) (g * r))).natDegree := by
  dsimp only
  set Q_u := evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)
  have hc : Q_u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQu_ne
  rw [powPart_C_mul (inv_ne_zero hc)]
  have hQu_eq : Q_u = (wronskianSqrt M r).map (frobeniusEquiv F 2).toRingHom := by
    have h1 : M * Polynomial.derivative r + Polynomial.derivative M * r = (wronskianSqrt M r) ^ 2 :=
      (wronskianSqrt_sq M r).symm
    change evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) = _
    rw [h1, evenPart_sq_eq_map_frobenius]
  have hW_ne : wronskianSqrt M r ≠ 0 := by
    intro h0; apply hQu_ne; rw [hQu_eq, h0, Polynomial.map_zero]
  have hdeg_frob : (powPart Q_u).natDegree = (powPart (wronskianSqrt M r)).natDegree := by
    rw [hQu_eq, powPart_map_ringEquiv hW_ne (frobeniusEquiv F 2),
      Polynomial.natDegree_map_eq_of_injective (show Function.Injective (frobeniusEquiv F 2).toRingHom from
        (frobeniusEquiv F 2).injective)]
  have hW_fac : wronskianSqrt (g * M) (g * r) = g * wronskianSqrt M r := by
    apply poly_sq_injective
    rw [mul_pow, wronskianSqrt_sq, wronskianSqrt_sq, wronskian_eq_derivative_mul,
      wronskian_eq_derivative_mul, show (g * M) * (g * r) = g ^ 2 * (M * r) by ring,
      Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
  rw [hdeg_frob, hW_fac]
  exact natDegree_powPart_le_of_dvd hW_ne (mul_ne_zero hg hW_ne) (dvd_mul_left _ _)

end PowPartHelpers

end ChowlaAndTwinPrimeOverFqT
end

/- FarWeight -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

set_option maxHeartbeats 4000000 in
/-- Averaging the multiplicity of the lifts of a fixed residue removes the
dependence on the degree of the shift. -/
theorem far_gcd_weight {F : Type*} [Field F] [Finite F] {h : F[X]} (hh : h ≠ 0)
    {n : ℕ} {B : Finset F[X]} (hB : ∀ b ∈ B, b ∈ monicOfDegree F n) :
    ∑ b ∈ B, (Nat.card F) ^ (EuclideanDomain.gcd b h).natDegree ≤
      (monicDivisors h).card * Nat.card F ^ n := by
  classical
  have hdiv (b : F[X]) : (normalize (EuclideanDomain.gcd b h)) ∈ monicDivisors h := by
    have hn : EuclideanDomain.gcd b h ≠ 0 :=
      fun he => hh (EuclideanDomain.gcd_eq_zero_iff.mp he).2
    exact (mem_monicDivisors hh).mpr ⟨Polynomial.monic_normalize hn,
      (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right b h)⟩
  have hmul (g : F[X]) (hg : g ∈ monicDivisors h) :
      (B.filter (fun b => g ∣ b)).card * Nat.card F ^ g.natDegree ≤ Nat.card F ^ n := by
    have hgmon := ((mem_monicDivisors hh).mp hg).1
    by_cases hgn : g.natDegree ≤ n
    · have hh' : (B.filter (fun b => g ∣ b)).card ≤
          (monicOfDegree_finite (F := F) (n-g.natDegree)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun b => b / g) ?_ ?_
        · intro b hb
          obtain ⟨hb,hgb⟩ := Finset.mem_filter.mp hb
          have hb' := hB b hb
          exact (monicOfDegree_finite _).mem_toFinset.mpr ⟨monic_div_of_dvd hb'.1 hgmon hgb,
            by rw [natDegree_div_of_dvd hb'.1.ne_zero hgmon.ne_zero hgb, hb'.2]⟩
        · intro b hb c hc hbc
          have hgb := (Finset.mem_filter.mp hb).2
          have hgc := (Finset.mem_filter.mp hc).2
          exact (EuclideanDomain.mul_div_cancel' hgmon.ne_zero hgb).symm.trans
            ((congrArg (g * ·) hbc).trans (EuclideanDomain.mul_div_cancel' hgmon.ne_zero hgc))
      rw [← Set.ncard_coe_finset (monicOfDegree_finite (F := F) (n-g.natDegree)).toFinset, Set.Finite.coe_toFinset, ncard_monicOfDegree] at hh'
      refine (Nat.mul_le_mul_right _ hh').trans ?_
      rw [← pow_add, Nat.sub_add_cancel hgn]
    · have he : B.filter (fun b => g ∣ b) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hb,hd⟩
        have hb' := hB b hb
        exact hgn (hb'.2 ▸ Polynomial.natDegree_le_of_dvd hd hb'.1.ne_zero)
      simp [he]
  calc
    _ ≤ ∑ b ∈ B, ∑ g ∈ monicDivisors h, if g ∣ b then Nat.card F ^ g.natDegree else 0 := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hb := Finset.single_le_sum
        (f := fun g : F[X] => if g ∣ b then Nat.card F ^ g.natDegree else 0)
        (fun _ _ => Nat.zero_le _) (hdiv b)
      rw [ite_eq_left ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left b h)),
          Polynomial.natDegree_normalize] at hb
      exact hb
    _ ≤ ∑ _ ∈ monicDivisors h, Nat.card F ^ n := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun g hg => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      exact hmul g hg
    _ = _ := by simp

end ChowlaAndTwinPrimeOverFqT
end

/- FarExceptional -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

set_option maxHeartbeats 4000000 in
/-- **Symmetry bound on `powPart b` in `sum3Quads`:**
for `4 ≤ |F|` and `d_b + d_d ≤ n`, at most `4 * |F| ^ (n - r₀ / 2)` quadruples in `sum3Quads`
have `(powPart b).natDegree ≥ r₀`. -/
lemma ncard_sum3_powPart_b_ge_le {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hq : 4 ≤ Fintype.card F) {h : F[X]} {n d_b d_d : ℕ} (hsum : d_b + d_d ≤ n) (r₀ : ℕ) :
    (Set.ncard {q ∈ sum3Quads F h n d_b d_d | r₀ ≤ (powPart q.2.1).natDegree} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((n : ℝ) - (r₀ : ℝ) / 2) := by
  let S₁ := {q ∈ sum3Quads F h n d_b d_d | r₀ ≤ (powPart q.2.1).natDegree}
  let S₂ := {q ∈ sum3Quads F h n d_d d_b | r₀ ≤ (powPart q.2.2.2).natDegree}
  have hS₂_fin : S₂.Finite := (sum3Quads_finite h n d_d d_b).subset fun _ hx ↦ hx.1
  have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)) S₁ S₂ := by
    rintro ⟨a, b, c, d⟩ ⟨⟨ha, hb, hc, hd, heq, hcop⟩, hrb⟩
    refine ⟨⟨hc, hd, ha, hb, ?_, hcop.symm⟩, hrb⟩
    calc c * d + h = (a * b + h) + h := by rw [← heq]
      _ = a * b + (h + h) := by ring
      _ = a * b := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)) S₁ := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ heq
    have h1 : c₁ = c₂ := congrArg Prod.fst heq
    have h2 : d₁ = d₂ := congrArg (fun p ↦ p.2.1) heq
    have h3 : a₁ = a₂ := congrArg (fun p ↦ p.2.2.1) heq
    have h4 : b₁ = b₂ := congrArg (fun p ↦ p.2.2.2) heq
    subst h1 h2 h3 h4; rfl
  have hle : (Set.ncard S₁ : ℝ) ≤ (Set.ncard S₂ : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard_of_injOn _ hmaps hinj hS₂_fin
  exact hle.trans (ncard_sum3_powPart_d_ge_le hq (by omega : d_d + d_b ≤ n) r₀)

set_option maxHeartbeats 4000000 in
/-- **`E_Q2` powerful-part measure bound on `wronskianSqrt b c` in `sum3Quads`:**
when `d_b ≤ d_d`, `d_b + d_d ≤ n`, and `4 ≤ r_cut`, the number of quadruples in `sum3Quads`
with `(powPart b).natDegree < r_cut / 4` and `r_cut ≤ (powPart (wronskianSqrt b c)).natDegree`
is at most `10 * ((monicDivisors h).card : ℝ) * q ^ (n - 3 * r_cut / 8)`. -/
lemma ncard_sum3_powPart_Q2_ge_le {a : ℕ} (ha : 19 ≤ a)
    {h : (GaloisField 2 a)[X]} (hh : h ≠ 0)
    {n d_b d_d : ℕ} (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    {r_cut : ℕ} (hr : 4 ≤ r_cut) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
        (powPart q.2.1).natDegree < r_cut / 4 ∧
        r_cut ≤ (powPart (wronskianSqrt q.2.1 q.2.2.1)).natDegree} : ℝ) ≤
      10 * ((monicDivisors h).card : ℝ) * q ^ ((n : ℝ) - 3 * (r_cut : ℝ) / 8) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  have hq4 : 4 ≤ Nat.card F := by
    rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_eq : (Nat.card F : ℝ) = q := by rw [hcard]
  have hqpos : (0 : ℝ) < q := by simp only [q]; positivity
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast (Nat.one_le_pow a 2 (by decide))
  set N : ℕ := n - d_d
  set t : ℕ := r_cut - r_cut / 4
  have ht_pos : 1 ≤ t := by omega
  set S := {q ∈ sum3Quads F h n d_b d_d |
    (powPart q.2.1).natDegree < r_cut / 4 ∧
    r_cut ≤ (powPart (wronskianSqrt q.2.1 q.2.2.1)).natDegree}
  set Bfin := (monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ (powPart b).natDegree < r_cut / 4)
  -- For fixed `b ∈ Bfin`, bound the number of `c ∈ monicOfDegree F N` with `r_cut ≤ (powPart (wronskianSqrt b c)).natDegree`!
  have hC_bound : ∀ b ∈ Bfin,
      (Set.ncard {c ∈ monicOfDegree F N | r_cut ≤ (powPart (wronskianSqrt b c)).natDegree} : ℝ) ≤
        10 * q ^ ((N : ℝ) - (t : ℝ) / 2) := by
    intro b hb_mem
    obtain ⟨hb_m0, hb_pow⟩ := Finset.mem_filter.mp hb_mem
    have hb_m : b ∈ monicOfDegree F d_b := (monicOfDegree_finite _).mem_toFinset.mp hb_m0
    obtain ⟨g_b, b_til, hgb_mon, hbt_mon, hbt_sqf, hb_eq, _, hdeg_sum, hgb_le⟩ :=
      exists_sq_mul_squarefree hb_m.1
    set d_bt := b_til.natDegree
    have hb_deg := hb_m.2
    have hdbt_le : d_bt ≤ N := by omega
    have hbt_mem : b_til ∈ monicOfDegree F d_bt := ⟨hbt_mon, rfl⟩
    set K : ℕ := (N + d_bt) / 2
    have hKN : K ≤ N := by omega
    have hsub_t : {c ∈ monicOfDegree F N | r_cut ≤ (powPart (wronskianSqrt b c)).natDegree} ⊆
        {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} := by
      intro c ⟨hc_m, hrc⟩
      refine ⟨hc_m, ?_⟩
      have hW_eq : wronskianSqrt b c = g_b * wronskianSqrt b_til c := by
        rw [hb_eq]; unfold wronskianSqrt; rw [wronskian_mul_sq, polySqrt_mul_sq _ _ (wronskian_even b_til c)]
      have hWt_ne : wronskianSqrt b_til c ≠ 0 := by
        intro h0
        have hW0 : wronskianSqrt b c = 0 := by rw [hW_eq, h0, mul_zero]
        rw [hW0, powPart_zero, Polynomial.natDegree_one] at hrc; omega
      have hmul_le := natDegree_powPart_mul_le hgb_mon.ne_zero hWt_ne
      rw [← hW_eq] at hmul_le
      omega
    have hfin_t : ({c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree}).Finite :=
      (monicOfDegree_finite N).subset fun _ hx ↦ hx.1
    calc (Set.ncard {c ∈ monicOfDegree F N | r_cut ≤ (powPart (wronskianSqrt b c)).natDegree} : ℝ)
        ≤ (Set.ncard {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub_t hfin_t
      _ ≤ 10 * q ^ ((N : ℝ) - (t : ℝ) / 2) := by
          rcases Nat.even_or_odd (N - d_bt) with heven | hodd
          · -- Even parity: `Q ∈ degreeLT F K`, `Q ≠ 0`, uniform fiber size `q ^ (N - K)`
            let Qset : Set F[X] := {Q : F[X] | Q.degree < (K : ℕ) ∧ t ≤ (powPart Q).natDegree}
            have hQfin : Qset.Finite := (finite_degree_lt (F := F) K).subset fun _ hx ↦ hx.1
            let Qfin : Finset F[X] := hQfin.toFinset
            have hcover : {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} ⊆
                ⋃ Q ∈ (Qfin : Set F[X]), {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q} := by
              intro c ⟨hc_m, htc⟩
              have hQdeg := wronskianSqrt_degree_lt_of_even hbt_mem hc_m hdbt_le heven
              exact Set.mem_iUnion₂.mpr ⟨wronskianSqrt b_til c, hQfin.mem_toFinset.mpr ⟨hQdeg, htc⟩, hc_m, rfl⟩
            have hdiv_eq : (N - d_bt) / 2 = N - K := by obtain ⟨r, hr⟩ := heven; omega
            have hnat : Set.ncard {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} ≤
                Set.ncard Qset * Nat.card F ^ (N - K) := by
              calc Set.ncard _
                  ≤ Set.ncard (⋃ Q ∈ (Qfin : Set F[X]), {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q}) :=
                    Set.ncard_le_ncard hcover (Qfin.finite_toSet.biUnion fun _ _ ↦
                      (monicOfDegree_finite N).subset fun _ hx ↦ hx.1)
                _ ≤ ∑ Q ∈ Qfin, Set.ncard {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q} :=
                    ncard_biUnion_finset_le' Qfin _ fun _ _ ↦ (monicOfDegree_finite N).subset fun _ hx ↦ hx.1
                _ = ∑ _Q ∈ Qfin, Nat.card F ^ (N - K) := by
                    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
                    rw [ncard_fiber_wronskianSqrt_even hbt_mem hbt_sqf hdbt_le heven
                      (hQfin.mem_toFinset.mp hQ).1, hdiv_eq]
                _ = Set.ncard Qset * Nat.card F ^ (N - K) := by
                    rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, hQfin.coe_toFinset]
            have hQ_le : (Set.ncard Qset : ℝ) ≤ 10 * q ^ ((K : ℝ) - (t : ℝ) / 2) := by
              by_cases hK0 : K = 0
              · have hemp : Qset = ∅ := by
                  ext Q; simp only [Qset, hK0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                  intro hdeg htQ
                  have hQ0 : Q = 0 := by
                    by_contra hne
                    rw [Polynomial.degree_eq_natDegree hne] at hdeg
                    exact absurd hdeg (by simp)
                  rw [hQ0, powPart_zero, Polynomial.natDegree_one] at htQ; omega
                rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
              · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
                set Qset' : Set F[X] := {Q : F[X] | Q ≠ 0 ∧ Q.natDegree ≤ K - 1 ∧
                    t ≤ (powPart (C Q.leadingCoeff⁻¹ * Q)).natDegree}
                have hsubQ : Qset ⊆ Qset' := by
                  intro Q ⟨hdeg, htQ⟩
                  have hQne : Q ≠ 0 := by
                    intro h0; rw [h0, powPart_zero, Polynomial.natDegree_one] at htQ; omega
                  have hdeg' : Q.natDegree < K := by rwa [Polynomial.degree_eq_natDegree hQne, Nat.cast_lt] at hdeg
                  refine ⟨hQne, by omega, ?_⟩
                  rwa [powPart_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQne))]
                have hfinQ : Qset'.Finite :=
                  (finite_degree_lt K).subset fun Q ⟨hQne, hle, _⟩ ↦ by
                    change Q.degree < (K : WithBot ℕ)
                    rw [Polynomial.degree_eq_natDegree hQne]; exact_mod_cast (by omega : Q.natDegree < K)
                have h1 : (Set.ncard Qset : ℝ) ≤ (Set.ncard Qset' : ℝ) := by
                  exact_mod_cast Set.ncard_le_ncard hsubQ hfinQ
                have h2 := ncard_poly_powPart_ge_le hq4 (K - 1) t
                rw [hq_eq, Nat.cast_sub hK1, Nat.cast_one, sub_add_cancel] at h2
                exact h1.trans h2
            calc (Set.ncard _ : ℝ)
                ≤ (Set.ncard Qset : ℝ) * q ^ (N - K) := by rw [← hq_eq]; exact_mod_cast hnat
              _ ≤ (10 * q ^ ((K : ℝ) - (t : ℝ) / 2)) * q ^ (N - K) :=
                  mul_le_mul_of_nonneg_right hQ_le (pow_nonneg hqpos.le _)
              _ = 10 * q ^ ((N : ℝ) - (t : ℝ) / 2) := by
                  rw [← Real.rpow_natCast q (N - K), mul_assoc, ← Real.rpow_add hqpos]
                  congr 2; rw [Nat.cast_sub hKN]; ring
          · -- Odd parity: `Q ∈ monicOfDegree F K`, uniform fiber size `q ^ (N - K)`
            have hKeq : (N + d_bt - 1) / 2 = K := by obtain ⟨r, hr⟩ := hodd; omega
            have hdiv_eq : (N - d_bt + 1) / 2 = N - K := by obtain ⟨r, hr⟩ := hodd; omega
            let Qset : Set F[X] := {Q ∈ monicOfDegree F K | t ≤ (powPart Q).natDegree}
            have hQfin : Qset.Finite := (monicOfDegree_finite K).subset fun _ hx ↦ hx.1
            let Qfin : Finset F[X] := hQfin.toFinset
            have hcover : {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} ⊆
                ⋃ Q ∈ (Qfin : Set F[X]), {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q} := by
              intro c ⟨hc_m, htc⟩
              have hQmon := wronskianSqrt_mem_monicOfDegree_of_odd hbt_mem hc_m hdbt_le hodd
              rw [hKeq] at hQmon
              exact Set.mem_iUnion₂.mpr ⟨wronskianSqrt b_til c, hQfin.mem_toFinset.mpr ⟨hQmon, htc⟩, hc_m, rfl⟩
            have hnat : Set.ncard {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} ≤
                Set.ncard Qset * Nat.card F ^ (N - K) := by
              calc Set.ncard _
                  ≤ Set.ncard (⋃ Q ∈ (Qfin : Set F[X]), {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q}) :=
                    Set.ncard_le_ncard hcover (Qfin.finite_toSet.biUnion fun _ _ ↦
                      (monicOfDegree_finite N).subset fun _ hx ↦ hx.1)
                _ ≤ ∑ Q ∈ Qfin, Set.ncard {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q} :=
                    ncard_biUnion_finset_le' Qfin _ fun _ _ ↦ (monicOfDegree_finite N).subset fun _ hx ↦ hx.1
                _ = ∑ _Q ∈ Qfin, Nat.card F ^ (N - K) := by
                    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
                    have hQmon : Q ∈ monicOfDegree F ((N + d_bt - 1) / 2) := by
                      rw [hKeq]; exact (hQfin.mem_toFinset.mp hQ).1
                    rw [ncard_fiber_wronskianSqrt_odd hbt_mem hbt_sqf hdbt_le hodd hQmon, hdiv_eq]
                _ = Set.ncard Qset * Nat.card F ^ (N - K) := by
                    rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, hQfin.coe_toFinset]
            have hQ_le : (Set.ncard Qset : ℝ) ≤ 10 * q ^ ((K : ℝ) - (t : ℝ) / 2) := by
              have h1 := ncard_monic_powPart_ge_le (F := F) hq4 K t
              rw [hq_eq] at h1
              exact h1.trans (by linarith [Real.rpow_nonneg hqpos.le ((K : ℝ) - (t : ℝ) / 2)])
            calc (Set.ncard _ : ℝ)
                ≤ (Set.ncard Qset : ℝ) * q ^ (N - K) := by rw [← hq_eq]; exact_mod_cast hnat
              _ ≤ (10 * q ^ ((K : ℝ) - (t : ℝ) / 2)) * q ^ (N - K) :=
                  mul_le_mul_of_nonneg_right hQ_le (pow_nonneg hqpos.le _)
              _ = 10 * q ^ ((N : ℝ) - (t : ℝ) / 2) := by
                  rw [← Real.rpow_natCast q (N - K), mul_assoc, ← Real.rpow_add hqpos]
                  congr 2; rw [Nat.cast_sub hKN]; ring
  -- For fixed `(b, c)`, count `(a, d)` with `(a, b, c, d) ∈ sum3Quads F h n d_b d_d`: at most `(2 ^ a) ^ (d_d - d_b + (EuclideanDomain.gcd b h).natDegree)`!
  have hAD_bound : ∀ b ∈ monicOfDegree F d_b, ∀ c ∈ monicOfDegree F N,
      Set.ncard {q ∈ sum3Quads F h n d_b d_d | q.2.1 = b ∧ q.2.2.1 = c} ≤
        (2 ^ a) ^ (d_d - d_b + (EuclideanDomain.gcd b h).natDegree) := by
    intro b hb_m c hc_m
    set g_bc := normalize (EuclideanDomain.gcd b c)
    have hgc_ne : EuclideanDomain.gcd b c ≠ 0 :=
      fun h0 ↦ hb_m.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_mon : g_bc.Monic := Polynomial.monic_normalize hgc_ne
    have hg_dvd_b : g_bc ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_dvd_c : g_bc ∣ c := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    by_cases hgh : g_bc ∣ h
    · set b' := b / g_bc
      set c' := c / g_bc
      set h' := h / g_bc
      have hb_eq : g_bc * b' = b := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_b
      have hc_eq : g_bc * c' = c := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_c
      have hh_eq : g_bc * h' = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hgh
      have hb'_mem : b' ∈ monicOfDegree F (d_b - g_bc.natDegree) :=
        ⟨monic_div_of_dvd hb_m.1 hg_mon hg_dvd_b, by
          rw [natDegree_div_of_dvd hb_m.1.ne_zero hg_mon.ne_zero hg_dvd_b, hb_m.2]⟩
      have hcop_cb : IsCoprime c' b' := by
        obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd b c)).symm
        refine ⟨EuclideanDomain.gcdB b c * (u : F[X]), EuclideanDomain.gcdA b c * (u : F[X]),
          mul_left_cancel₀ hg_mon.ne_zero ?_⟩
        have hab := EuclideanDomain.gcd_eq_gcd_ab b c
        calc g_bc * (EuclideanDomain.gcdB b c * (u : F[X]) * c' + EuclideanDomain.gcdA b c * (u : F[X]) * b')
            = ((g_bc * b') * EuclideanDomain.gcdA b c + (g_bc * c') * EuclideanDomain.gcdB b c) * (u : F[X]) := by ring
          _ = (b * EuclideanDomain.gcdA b c + c * EuclideanDomain.gcdB b c) * (u : F[X]) := by rw [hb_eq, hc_eq]
          _ = EuclideanDomain.gcd b c * (u : F[X]) := by rw [← hab]
          _ = g_bc := hu
          _ = g_bc * 1 := (mul_one g_bc).symm
      set Dset := ((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ b' ∣ c' * d + h') : Set F[X])
      have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ q.2.2.2)
          {q ∈ sum3Quads F h n d_b d_d | q.2.1 = b ∧ q.2.2.1 = c} Dset := by
        rintro ⟨a, b₁, c₁, d⟩ ⟨⟨_, _, _, hd, heq, _⟩, hb1, hc1⟩
        dsimp only at hb1 hc1 heq; subst b₁ c₁
        simp only [Dset, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨hd, ⟨a, ?_⟩⟩
        apply mul_left_cancel₀ hg_mon.ne_zero
        calc g_bc * (c' * d + h') = c * d + h := by rw [mul_add, ← mul_assoc, hc_eq, hh_eq]
          _ = a * b := by rw [← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = g_bc * (b' * a) := by rw [← mul_assoc, hb_eq, mul_comm]
      have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ q.2.2.2)
          {q ∈ sum3Quads F h n d_b d_d | q.2.1 = b ∧ q.2.2.1 = c} := by
        rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨hq₁, hb1, hc1⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨hq₂, hb2, hc2⟩ hd_eq
        dsimp only at hb1 hc1 hb2 hc2 hd_eq; subst b₁ c₁ b₂ c₂
        have ha_eq : a₁ = a₂ := by
          apply mul_right_cancel₀ hb_m.1.ne_zero
          have h1 := hq₁.2.2.2.2.1; have h2 := hq₂.2.2.2.2.1
          dsimp only at h1 h2
          rw [hd_eq] at h1
          exact add_right_cancel (h1.trans h2.symm)
        subst ha_eq hd_eq; rfl
      have hle_D := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, sum2_card_Dfin_ge ha0 (by omega : d_b - g_bc.natDegree ≤ d_d) hb'_mem hcop_cb] at hle_D

      have hdg_le : g_bc.natDegree ≤ (EuclideanDomain.gcd b h).natDegree :=
        Polynomial.natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hg_dvd_b hgh)
          (fun he => hh (EuclideanDomain.gcd_eq_zero_iff.mp he).2)
      have hdg_b : g_bc.natDegree ≤ d_b := hb_m.2 ▸ Polynomial.natDegree_le_of_dvd hg_dvd_b hb_m.1.ne_zero
      exact hle_D.trans (Nat.pow_le_pow_right (by positivity) (by omega))
    · have hemp : {q ∈ sum3Quads F h n d_b d_d | q.2.1 = b ∧ q.2.2.1 = c} = ∅ := by
        ext ⟨a, b₁, c₁, d⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, _, _, _, heq, _⟩ hb1 hc1
        dsimp only at hb1 hc1 heq; subst b₁ c₁
        apply hgh
        have h1 : g_bc ∣ c * d - a * b := dvd_sub (dvd_mul_of_dvd_left hg_dvd_c d) (dvd_mul_of_dvd_right hg_dvd_b a)
        have h2 : c * d - a * b = h := by rw [← heq]; ring
        rwa [h2] at h1
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  -- Assemble the triple sum over `b ∈ Bfin` and `c ∈ Cfin b`!
  let Cfin (b : F[X]) := (monicOfDegree_finite (F := F) N).toFinset.filter
    (fun c ↦ r_cut ≤ (powPart (wronskianSqrt b c)).natDegree)
  let BC := Bfin.sigma Cfin
  have hcover : S ⊆ ⋃ p ∈ (BC : Set (Σ _ : F[X], F[X])),
      {q ∈ sum3Quads F h n d_b d_d | q.2.1 = p.1 ∧ q.2.2.1 = p.2} := by
    rintro ⟨a, b, c, d⟩ ⟨hqm, hb_p, hQ2⟩
    refine Set.mem_iUnion₂.mpr ⟨⟨b, c⟩, ?_, hqm, rfl, rfl⟩
    simp only [Finset.mem_coe, BC, Bfin, Cfin, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨hqm.2.1, hb_p⟩, hqm.2.2.1, hQ2⟩
  have hnat : Set.ncard S ≤ ∑ p ∈ BC, (2 ^ a) ^ (d_d - d_b + (EuclideanDomain.gcd p.1 h).natDegree) := by
    calc Set.ncard S
        ≤ Set.ncard (⋃ p ∈ (BC : Set (Σ _ : F[X], F[X])),
            {q ∈ sum3Quads F h n d_b d_d | q.2.1 = p.1 ∧ q.2.2.1 = p.2}) :=
          Set.ncard_le_ncard hcover (BC.finite_toSet.biUnion fun _ _ ↦
            (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1)
      _ ≤ ∑ p ∈ BC, Set.ncard {q ∈ sum3Quads F h n d_b d_d | q.2.1 = p.1 ∧ q.2.2.1 = p.2} :=
          ncard_biUnion_finset_le' BC _ fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
      _ ≤ ∑ p ∈ BC, (2 ^ a) ^ (d_d - d_b + (EuclideanDomain.gcd p.1 h).natDegree) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          simp only [BC, Bfin, Cfin, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset] at hp
          exact hAD_bound p.1 hp.1.1 p.2 hp.2.1
  have ht_ge : (3 / 4 : ℝ) * (r_cut : ℝ) ≤ (t : ℝ) := by
    have h1 : 4 * (r_cut / 4) ≤ r_cut := Nat.mul_div_le r_cut 4
    have h1R : 4 * ((r_cut / 4 : ℕ) : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast h1
    have htR : (t : ℝ) = (r_cut : ℝ) - ((r_cut / 4 : ℕ) : ℝ) := by
      simp only [t]; rw [Nat.cast_sub (by omega)]
    linarith

  have hB_mem (b : F[X]) (hb : b ∈ Bfin) : b ∈ monicOfDegree F d_b :=
    (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_filter.mp hb).1
  have hB_gcd : ∑ b ∈ Bfin, q ^ (EuclideanDomain.gcd b h).natDegree ≤
      ((monicDivisors h).card : ℝ) * q ^ d_b := by
    rw [← hq_eq]
    exact_mod_cast far_gcd_weight hh hB_mem
  have hnatR := Nat.cast_le (α := ℝ) |>.mpr hnat
  rw [Finset.sum_sigma] at hnatR
  simp only [Nat.cast_sum, Finset.sum_const, smul_eq_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, pow_add] at hnatR
  have hNR : (N : ℝ) = (n : ℝ) - (d_d : ℝ) := by simp only [N]; rw [Nat.cast_sub (by omega)]
  have hddR : ((d_d - d_b : ℕ) : ℝ) = (d_d : ℝ) - (d_b : ℝ) := by rw [Nat.cast_sub hbd]
  calc (Set.ncard S : ℝ)
      ≤ ∑ b ∈ Bfin, ((Cfin b).card : ℝ) * (q ^ (d_d - d_b) * q ^ (EuclideanDomain.gcd b h).natDegree) := by
        simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using hnatR
    _ ≤ ∑ b ∈ Bfin, (10 * q ^ ((N : ℝ) - (t : ℝ) / 2) * q ^ (d_d - d_b)) *
            q ^ (EuclideanDomain.gcd b h).natDegree := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [mul_assoc (10 * _)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have heqC : ((Cfin b : Finset F[X]) : Set F[X]) =
            {c ∈ monicOfDegree F N | r_cut ≤ (powPart (wronskianSqrt b c)).natDegree} := by
          ext c; simp [Cfin]
        rw [← Set.ncard_coe_finset, heqC]
        exact hC_bound b hb
    _ ≤ (10 * q ^ ((N : ℝ) - (t : ℝ) / 2) * q ^ (d_d - d_b)) *
        (((monicDivisors h).card : ℝ) * q ^ d_b) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hB_gcd (by positivity)
    _ = 10 * ((monicDivisors h).card : ℝ) * q ^ ((n : ℝ) - (t : ℝ) / 2) := by
        rw [← Real.rpow_natCast q d_b, ← Real.rpow_natCast q (d_d - d_b)]
        have hexp : q ^ ((N : ℝ) - (t : ℝ) / 2) * q ^ ((d_d - d_b : ℕ) : ℝ) * q ^ (d_b : ℝ) =
            q ^ ((n : ℝ) - (t : ℝ) / 2) := by
          rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
          congr 1; linarith only [hNR, hddR]
        rw [← hexp]
        ring
    _ ≤ 10 * ((monicDivisors h).card : ℝ) * q ^ ((n : ℝ) - 3 * (r_cut : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by positivity)
set_option maxHeartbeats 4000000 in
/-- **`E_even_B` measure bound:** when `m = n - d_b - d_d` is even and `r_cut ≤ m / 2`,
the number of quadruples in `sum3Quads` with `oddPart (a /ₘ d)` having degree `< m / 2 - r_cut`
is at most `q ^ (n - r_cut)`. -/
lemma ncard_sum3_even_B_small_le {F : Type*} [Field F] [Finite F] [CharP F 2]
    {h : F[X]} {n d_b d_d r_cut : ℕ} (hsum : d_b + d_d < n)
    (heven : Even (n - d_b - d_d)) (hrc : r_cut ≤ (n - d_b - d_d) / 2) :
    let m := n - d_b - d_d
    Set.ncard {q ∈ sum3Quads F h n d_b d_d |
      (oddPart (q.1 /ₘ q.2.2.2)).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))} ≤
      Nat.card F ^ (n - r_cut) := by
  let : Fintype F := Fintype.ofFinite F
  dsimp only
  set m := n - d_b - d_d
  have hm_pos : 1 ≤ m := by omega
  set S := {q ∈ sum3Quads F h n d_b d_d |
    (oddPart (q.1 /ₘ q.2.2.2)).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))}
  set BD := (monicOfDegree_finite (F := F) d_b).toFinset ×ˢ (monicOfDegree_finite (F := F) d_d).toFinset
  have hcover : S ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])),
      {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2} := by
    rintro ⟨a, b, c, d⟩ ⟨hqm, hdeg⟩
    refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, ⟨hqm, hdeg⟩, rfl, rfl⟩
    simp [BD, hqm.2.1, hqm.2.2.2.1]
  have hfib_le : ∀ bd ∈ BD, Set.ncard {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2} ≤ Nat.card F ^ (m - r_cut) := by
    rintro ⟨b, d⟩ hbd
    have hd_m : d ∈ monicOfDegree F d_d := (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hbd).2
    by_cases hcop : IsCoprime b d
    · set Uset : Set F[X] := {u ∈ monicOfDegree F m | (oddPart u).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))}
      have hUfin : Uset.Finite := (monicOfDegree_finite m).subset fun _ hx ↦ hx.1
      have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ q.1 /ₘ d)
          {q ∈ S | q.2.1 = b ∧ q.2.2.2 = d} Uset := by
        rintro ⟨a, b₁, c, d₁⟩ ⟨⟨⟨ha, _, _, _, _, _⟩, hodd⟩, hb1, hd1⟩
        dsimp only at hb1 hd1 hodd ⊢; subst b₁ d₁
        refine ⟨⟨?_, ?_⟩, hodd⟩
        · have hdiv := Polynomial.modByMonic_add_div a d
          have hrem_lt : (a %ₘ d).degree < a.degree := by
            have h1 := Polynomial.degree_modByMonic_lt a hd_m.1
            rw [Polynomial.degree_eq_natDegree hd_m.1.ne_zero, hd_m.2] at h1
            rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2]
            exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
          have hda_mon : (d * (a /ₘ d)).Monic := by
            have h1 : d * (a /ₘ d) = a - a %ₘ d := eq_sub_of_add_eq' hdiv
            rw [h1]; exact ha.1.sub_of_left hrem_lt
          have hlc := Polynomial.leadingCoeff_mul d (a /ₘ d)
          rw [hd_m.1.leadingCoeff, one_mul] at hlc
          exact hlc.symm.trans hda_mon.leadingCoeff
        · rw [Polynomial.natDegree_divByMonic a hd_m.1, ha.2, hd_m.2]
      have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ q.1 /ₘ d)
          {q ∈ S | q.2.1 = b ∧ q.2.2.2 = d} := by
        rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨hq₁, _⟩, hb1, hd1⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨hq₂, _⟩, hb2, hd2⟩ hu_eq
        dsimp only at hb1 hd1 hb2 hd2 hu_eq; subst b₁ d₁ b₂ d₂
        have hd_dvd_diff : d ∣ a₁ - a₂ := by
          have hd_mul : d ∣ (a₁ - a₂) * b := by
            refine ⟨c₁ - c₂, ?_⟩
            have h1 := hq₁.2.2.2.2.1; have h2 := hq₂.2.2.2.2.1
            dsimp only at h1 h2; linear_combination h1 - h2
          exact hcop.symm.dvd_of_dvd_mul_right hd_mul
        have hrem_eq : a₁ %ₘ d = a₂ %ₘ d := by
          have hdeg : (a₁ %ₘ d - a₂ %ₘ d).degree < d.degree :=
            lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
              (max_lt (Polynomial.degree_modByMonic_lt _ hd_m.1) (Polynomial.degree_modByMonic_lt _ hd_m.1))
          have hdvd_rem : d ∣ a₁ %ₘ d - a₂ %ₘ d := by
            have h1 := Polynomial.modByMonic_add_div a₁ d
            have h2 := Polynomial.modByMonic_add_div a₂ d
            have heq : a₁ %ₘ d - a₂ %ₘ d = (a₁ - a₂) - d * (a₁ /ₘ d - a₂ /ₘ d) := by linear_combination h1 - h2
            rw [heq]; exact dvd_sub hd_dvd_diff (dvd_mul_right d _)
          exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_rem hdeg)
        have ha_eq : a₁ = a₂ := by
          rw [← Polynomial.modByMonic_add_div a₁ d, ← Polynomial.modByMonic_add_div a₂ d, hrem_eq, hu_eq]
        have hc_eq : c₁ = c₂ := by
          apply mul_right_cancel₀ hd_m.1.ne_zero
          have h1 := hq₁.2.2.2.2.1; have h2 := hq₂.2.2.2.2.1
          dsimp only at h1 h2
          rw [ha_eq] at h1; exact h1.symm.trans h2
        subst ha_eq hc_eq; rfl
      -- Count `Uset` directly via `sum_monicOfDegree_eq_triple_sum'`!
      have hU_le : Set.ncard Uset ≤ Nat.card F ^ (m - r_cut) := by
        let ind : F[X] → ℕ := fun u ↦ if (oddPart u).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ)) then 1 else 0
        have hcard_eq : Set.ncard Uset = ∑ u ∈ (monicOfDegree_finite (F := F) m).toFinset, ind u := by
          rw [← hUfin.coe_toFinset, Set.ncard_coe_finset]
          have hfil : hUfin.toFinset = (monicOfDegree_finite (F := F) m).toFinset.filter
              (fun u ↦ (oddPart u).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))) := by
            ext u; simp [Uset]
          rw [hfil, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hcard_eq, sum_monicOfDegree_eq_triple_sum' hm_pos ind]
        have hodd_step : ∀ B a₁ w, ind (fibreRep' m B a₁ + fourPowComp w) =
            if B.degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ)) then 1 else 0 := fun B a₁ w ↦ by
          have hodd4 : oddPart (fourPowComp w) = 0 := by
            ext j; rw [coeff_oddPart, coeff_fourPowComp_of_not_dvd _ (by omega), Polynomial.coeff_zero]
          simp only [ind, oddPart_add, oddPart_fibreRep', hodd4, add_zero]
        simp_rw [hodd_step, Finset.sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hBsub : ((Bset'_finite (F := F) m).toFinset.filter
            (fun B ↦ B.degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ)))).card ≤
            Nat.card F ^ (m / 2 - r_cut) := by
          have hsub : (Bset'_finite (F := F) m).toFinset.filter
              (fun B ↦ B.degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))) ⊆
              (finite_degree_lt (F := F) (m / 2 - r_cut)).toFinset := fun B hB ↦
            (finite_degree_lt _).mem_toFinset.mpr (Finset.mem_filter.mp hB).2
          calc _ ≤ (finite_degree_lt (F := F) (m / 2 - r_cut)).toFinset.card := Finset.card_le_card hsub
            _ = Nat.card F ^ (m / 2 - r_cut) := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
        have hA_card : (A1set'_finite (F := F) m).toFinset.card = Nat.card F ^ ((m + 1) / 4) := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_A1set']
        have hW_card : (Wset'_finite (F := F) m).toFinset.card = Nat.card F ^ ((m + 3) / 4) := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Wset']
        rw [hA_card, hW_card]
        calc _ ≤ Nat.card F ^ (m / 2 - r_cut) * (Nat.card F ^ ((m + 1) / 4) * Nat.card F ^ ((m + 3) / 4)) :=
              Nat.mul_le_mul_right _ hBsub
          _ = Nat.card F ^ (m / 2 - r_cut + ((m + 1) / 4 + (m + 3) / 4)) := by rw [← pow_add, ← pow_add]
          _ = Nat.card F ^ (m - r_cut) := by congr 1; obtain ⟨k, hk⟩ := heven; omega
      exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hUfin).trans hU_le
    · have hemp : {q ∈ S | q.2.1 = b ∧ q.2.2.2 = d} = ∅ := by
        ext ⟨a, b₁, c, d₁⟩
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hqm, _⟩ hb1 hd1
        subst b₁ d₁
        exact hcop hqm.2.2.2.2.2
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  calc Set.ncard S
      ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}) :=
        Set.ncard_le_ncard hcover (BD.finite_toSet.biUnion fun _ _ ↦
          (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1)
    _ ≤ ∑ bd ∈ BD, Set.ncard {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2} :=
        ncard_biUnion_finset_le' BD _ fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
    _ ≤ ∑ _bd ∈ BD, Nat.card F ^ (m - r_cut) := Finset.sum_le_sum hfib_le
    _ = BD.card * Nat.card F ^ (m - r_cut) := by simp
    _ = Nat.card F ^ d_b * Nat.card F ^ d_d * Nat.card F ^ (m - r_cut) := by
        rw [Finset.card_product, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree]
    _ = Nat.card F ^ (n - r_cut) := by rw [← pow_add, ← pow_add]; congr 1; omega

end ChowlaAndTwinPrimeOverFqT
end
