import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarHelpers
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBFibre
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedDivisor
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleNearInner
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleNearRate

/- NearGcd -/
section
/-
Adapted for the pinned compiler version 4.36 from Zach Conn, char2-chowla-twin-primes db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn.
Apache License 2.0. See LICENSE and the notices in SignBStatements.
Changes include splitting modules, adjusting dependencies and resource limits,
and restricting to the lemmas needed here.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

/- Retain each divisor's actual degree. A common divisor is automatically
bounded by both cofactor degrees, even when the shift has degree n - 1. -/
set_option maxHeartbeats 9000000 in
/-- Exact factorization of `rawQuadSum` by `g = normalize (gcd a c) ∈ (monicDivisors h).filter (fun g ↦ Squarefree g ∧ d_b + g.natDegree ≤ n ∧ d_d + g.natDegree ≤ n)`. -/
lemma rawQuadSum_eq_sum_gcd_a'_c' {F : Type*} [Field F] [Finite F] [CharP F 2]
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ} (hh_deg : h.degree < (n : WithBot ℕ))
    (hdb_le : d_b ≤ n) (hdd_le : d_d ≤ n) :
    rawQuadSum F h n d_b d_d =
      ∑ g ∈ (monicDivisors h).filter (fun g ↦ Squarefree g ∧ d_b + g.natDegree ≤ n ∧ d_d + g.natDegree ≤ n),
        ∑ a' ∈ (monicOfDegree_finite (F := F) (n - d_b - g.natDegree)).toFinset.filter
            (fun a' ↦ Squarefree a' ∧ IsCoprime a' g),
          moebius a' *
            ∑ c' ∈ (monicOfDegree_finite (F := F) (n - d_d - g.natDegree)).toFinset.filter
                (fun c' ↦ IsCoprime c' (a' * g)),
              moebius c' *
                (((monicOfDegree_finite (F := F) d_d).toFinset.filter
                    (fun d ↦ a' ∣ c' * d + h / g)).card : ℤ) := by
  let S_sqf := (rawQuads_finite F h n d_b d_d).toFinset.filter (fun q ↦ Squarefree q.1 ∧ Squarefree q.2.2.1)
  have hLHS : rawQuadSum F h n d_b d_d = ∑ q ∈ S_sqf, moebius q.1 * moebius q.2.2.1 := by
    unfold rawQuadSum
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun q ↦ Squarefree q.1 ∧ Squarefree q.2.2.1)]
    have h0 : ∑ q ∈ (rawQuads_finite F h n d_b d_d).toFinset.filter
        (fun q ↦ ¬ (Squarefree q.1 ∧ Squarefree q.2.2.1)), moebius q.1 * moebius q.2.2.1 = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hnot := (Finset.mem_filter.mp hq).2
      by_cases h1 : Squarefree q.1
      · have h2 : ¬ Squarefree q.2.2.1 := fun h2 ↦ hnot ⟨h1, h2⟩
        rw [moebius_of_not_squarefree h2, mul_zero]
      · rw [moebius_of_not_squarefree h1, zero_mul]
    rw [h0, add_zero]
  let Gfin := (monicDivisors h).filter (fun g ↦ Squarefree g ∧ d_b + g.natDegree ≤ n ∧ d_d + g.natDegree ≤ n)
  let Afin (g : F[X]) := (monicOfDegree_finite (F := F) (n - d_b - g.natDegree)).toFinset.filter
    (fun a' ↦ Squarefree a' ∧ IsCoprime a' g)
  let Cfin_all (g a' : F[X]) := (monicOfDegree_finite (F := F) (n - d_d - g.natDegree)).toFinset.filter
    (fun c' ↦ IsCoprime c' (a' * g))
  let Cfin (g a' : F[X]) := (Cfin_all g a').filter Squarefree
  let Dfin (g a' c' : F[X]) := (monicOfDegree_finite (F := F) d_d).toFinset.filter
    (fun d ↦ a' ∣ c' * d + h / g)
  let RHS_idx := ((Gfin.sigma Afin).sigma (fun ga ↦ Cfin ga.1 ga.2)).sigma
    (fun gac ↦ Dfin gac.1.1 gac.1.2 gac.2)
  have hRHS_sqf :
      (∑ g ∈ Gfin, ∑ a' ∈ Afin g, moebius a' * ∑ c' ∈ Cfin_all g a', moebius c' * ((Dfin g a' c').card : ℤ)) =
      ∑ g ∈ Gfin, ∑ a' ∈ Afin g, moebius a' * ∑ c' ∈ Cfin g a', moebius c' * ((Dfin g a' c').card : ℤ) := by
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Cfin_all g a') Squarefree]
    have h0 : ∑ c' ∈ (Cfin_all g a').filter (fun c' ↦ ¬ Squarefree c'),
        moebius c' * ((Dfin g a' c').card : ℤ) = 0 :=
      Finset.sum_eq_zero fun c' hc' ↦ by
        rw [moebius_of_not_squarefree (Finset.mem_filter.mp hc').2, zero_mul]
    rw [h0, add_zero]
  have hRHS :
      (∑ g ∈ Gfin, ∑ a' ∈ Afin g, moebius a' * ∑ c' ∈ Cfin g a', moebius c' * ((Dfin g a' c').card : ℤ)) =
      ∑ y ∈ RHS_idx, moebius y.1.1.2 * moebius y.1.2 := by
    rw [Finset.sum_sigma, Finset.sum_sigma, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((Dfin g a' c').card : ℤ), mul_assoc]
  rw [hLHS, hRHS_sqf, hRHS]
  refine Finset.sum_nbij
    (fun q ↦ let g := normalize (EuclideanDomain.gcd q.1 q.2.2.1)
      ⟨⟨⟨g, q.1 / g⟩, q.2.2.1 / g⟩, q.2.2.2⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hq
    obtain ⟨hqm, ha_sqf, hc_sqf⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, hb, hc, hd, heq⟩ := (rawQuads_finite F h n d_b d_d).mem_toFinset.mp hqm
    set g := normalize (EuclideanDomain.gcd a c)
    have hgc_ne : EuclideanDomain.gcd a c ≠ 0 :=
      fun h0 ↦ ha.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_mon : g.Monic := Polynomial.monic_normalize hgc_ne
    have hg_dvd_a : g ∣ a := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_dvd_c : g ∣ c := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hg_dvd_h : g ∣ h := by
      have h1 : g ∣ c * d - a * b := dvd_sub (dvd_mul_of_dvd_left hg_dvd_c d) (dvd_mul_of_dvd_left hg_dvd_a b)
      have h2 : c * d - a * b = h := by rw [← heq]; ring
      rwa [h2] at h1
    have hg_sqf : Squarefree g := ha_sqf.squarefree_of_dvd hg_dvd_a
    set a' := a / g; set c' := c / g; set h' := h / g
    have ha_eq : g * a' = a := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_a
    have hc_eq : g * c' = c := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_c
    have hh_eq : g * h' = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_h
    have ha'_mon : a'.Monic := monic_div_of_dvd ha.1 hg_mon hg_dvd_a
    have hc'_mon : c'.Monic := monic_div_of_dvd hc.1 hg_mon hg_dvd_c
    have ha'_deg : a'.natDegree = n - d_b - g.natDegree := by
      rw [natDegree_div_of_dvd ha.1.ne_zero hg_mon.ne_zero hg_dvd_a, ha.2]
    have hc'_deg : c'.natDegree = n - d_d - g.natDegree := by
      rw [natDegree_div_of_dvd hc.1.ne_zero hg_mon.ne_zero hg_dvd_c, hc.2]
    have ha'_sqf : Squarefree a' := ha_sqf.squarefree_of_dvd ⟨g, by rw [mul_comm, ha_eq]⟩
    have hc'_sqf : Squarefree c' := hc_sqf.squarefree_of_dvd ⟨g, by rw [mul_comm, hc_eq]⟩
    have hcop_a'g : IsCoprime a' g := by
      have hsq : Squarefree (g * a') := ha_eq.symm ▸ ha_sqf
      set u := EuclideanDomain.gcd a' g
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
        (hsq u (mul_dvd_mul (EuclideanDomain.gcd_dvd_right a' g) (EuclideanDomain.gcd_dvd_left a' g)))
      exact ⟨EuclideanDomain.gcdA a' g * v, EuclideanDomain.gcdB a' g * v, by
        linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab a' g).symm + hv⟩
    have hcop_c'g : IsCoprime c' g := by
      have hsq : Squarefree (g * c') := hc_eq.symm ▸ hc_sqf
      set u := EuclideanDomain.gcd c' g
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
        (hsq u (mul_dvd_mul (EuclideanDomain.gcd_dvd_right c' g) (EuclideanDomain.gcd_dvd_left c' g)))
      exact ⟨EuclideanDomain.gcdA c' g * v, EuclideanDomain.gcdB c' g * v, by
        linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab c' g).symm + hv⟩
    have hcop_c'a' : IsCoprime c' a' := by
      set u := EuclideanDomain.gcd c' a'
      have hgu_dvd : g * u ∣ g :=
        (EuclideanDomain.dvd_gcd (ha_eq ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_right c' a'))
          (hc_eq ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_left c' a'))).trans
          (normalize_associated _).symm.dvd
      obtain ⟨v, hv⟩ := hgu_dvd
      have huv : u * v = 1 := mul_left_cancel₀ hg_mon.ne_zero (by rw [mul_one, ← mul_assoc, ← hv])
      exact ⟨EuclideanDomain.gcdA c' a' * v, EuclideanDomain.gcdB c' a' * v, by
        linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab c' a').symm + huv⟩
    have hdvd_eq : a' ∣ c' * d + h' := by
      refine ⟨b, ?_⟩
      apply mul_left_cancel₀ hg_mon.ne_zero
      have h1 : g * (c' * d + h') = c * d + h := by rw [mul_add, ← mul_assoc, hc_eq, hh_eq]
      have h2 : g * (a' * b) = a * b := by rw [← mul_assoc, ha_eq]
      rw [h1, h2, ← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp only [RHS_idx, Gfin, Afin, Cfin, Cfin_all, Dfin, Finset.mem_sigma, Finset.mem_filter,
      Set.Finite.mem_toFinset]
    have hga : g.natDegree ≤ n - d_b := ha.2 ▸ Polynomial.natDegree_le_of_dvd hg_dvd_a ha.1.ne_zero
    have hgc : g.natDegree ≤ n - d_d := hc.2 ▸ Polynomial.natDegree_le_of_dvd hg_dvd_c hc.1.ne_zero
    exact ⟨⟨⟨⟨(mem_monicDivisors hh).mpr ⟨hg_mon, hg_dvd_h⟩, hg_sqf, by omega, by omega⟩,
      ⟨ha'_mon, ha'_deg⟩, ha'_sqf, hcop_a'g⟩,
      ⟨⟨hc'_mon, hc'_deg⟩, hcop_c'a'.mul_right hcop_c'g⟩, hc'_sqf⟩, hd, hdvd_eq⟩
  · rintro ⟨a₁, b₁, c₁, d₁⟩ h₁ ⟨a₂, b₂, c₂, d₂⟩ h₂ heq
    simp only [Finset.mem_coe, S_sqf, Finset.mem_filter, Set.Finite.mem_toFinset] at h₁ h₂
    set g₁ := normalize (EuclideanDomain.gcd a₁ c₁)
    set g₂ := normalize (EuclideanDomain.gcd a₂ c₂)
    have hg₁_ne : g₁ ≠ 0 := (Polynomial.monic_normalize
      (fun h0 ↦ h₁.1.1.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)).ne_zero
    have hg₂_ne : g₂ ≠ 0 := (Polynomial.monic_normalize
      (fun h0 ↦ h₂.1.1.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)).ne_zero
    have h12_1 : (⟨⟨g₁, a₁ / g₁⟩, c₁ / g₁⟩ : Σ _ : (Σ _ : F[X], F[X]), F[X]) =
        ⟨⟨g₂, a₂ / g₂⟩, c₂ / g₂⟩ := by
      exact (Sigma.mk.inj_iff.mp heq).1
    have hd_eq : d₁ = d₂ := by
      have h := (Sigma.mk.inj_iff.mp heq).2; exact eq_of_heq h
    have hc'_eq : c₁ / g₁ = c₂ / g₂ := by
      have h := (Sigma.mk.inj_iff.mp h12_1).2; exact eq_of_heq h
    have hga_eq : (⟨g₁, a₁ / g₁⟩ : Σ _ : F[X], F[X]) = ⟨g₂, a₂ / g₂⟩ := (Sigma.mk.inj_iff.mp h12_1).1
    have hg_eq : g₁ = g₂ := (Sigma.mk.inj_iff.mp hga_eq).1
    have ha'_eq : a₁ / g₁ = a₂ / g₂ := eq_of_heq (Sigma.mk.inj_iff.mp hga_eq).2
    have ha_eq : a₁ = a₂ := by
      rw [← EuclideanDomain.mul_div_cancel' hg₁_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)),
        ← EuclideanDomain.mul_div_cancel' hg₂_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)),
        ha'_eq, hg_eq]
    have hc_eq : c₁ = c₂ := by
      rw [← EuclideanDomain.mul_div_cancel' hg₁_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)),
        ← EuclideanDomain.mul_div_cancel' hg₂_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)),
        hc'_eq, hg_eq]
    have hb_eq : b₁ = b₂ := by
      apply mul_left_cancel₀ h₁.1.1.1.ne_zero
      have h1 := h₁.1.2.2.2.2; have h2 := h₂.1.2.2.2.2
      dsimp only at h1 h2 ⊢
      rw [ha_eq, hc_eq, hd_eq] at h1
      have : a₂ * b₁ + h = a₂ * b₂ + h := h1.trans h2.symm
      rw [ha_eq]; exact add_right_cancel this
    subst ha_eq hb_eq hc_eq hd_eq; rfl
  · rintro ⟨⟨⟨g, a'⟩, c'⟩, d⟩ hy
    simp only [Finset.mem_coe, RHS_idx, Gfin, Afin, Cfin, Cfin_all, Dfin, Finset.mem_sigma, Finset.mem_filter,
      Set.Finite.mem_toFinset] at hy
    obtain ⟨⟨⟨⟨hg_div, hg_sqf, hg_b, hg_d⟩, ha', ha'_sqf, hcop_a'g⟩, ⟨hc', hcop_c'ag⟩, hc'_sqf⟩, hd, hdvd⟩ := hy
    obtain ⟨hg_mon, hg_dvd_h⟩ := (mem_monicDivisors hh).mp hg_div
    have hg_deg : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_h hh
    have hcop_c'a' : IsCoprime c' a' := (IsCoprime.mul_right_iff.mp hcop_c'ag).1
    have hcop_c'g : IsCoprime c' g := (IsCoprime.mul_right_iff.mp hcop_c'ag).2
    set h' := h / g
    have hh_eq : g * h' = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_h
    have hcd_mem : c' * d ∈ monicOfDegree F (n - g.natDegree) := by
      refine ⟨hc'.1.mul hd.1, ?_⟩
      rw [Polynomial.natDegree_mul hc'.1.ne_zero hd.1.ne_zero, hc'.2, hd.2]; omega
    have hh'_lt : h'.degree < (c' * d).degree := by
      have hdeg_cd : (c' * d).degree = ((n - g.natDegree : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hcd_mem.1.ne_zero, hcd_mem.2]
      rw [hdeg_cd]
      have hh'_ne : h' ≠ 0 := fun h0 ↦ hh (by rw [← hh_eq, h0, mul_zero])
      rw [Polynomial.degree_eq_natDegree hh'_ne, Nat.cast_lt]
      have hh_nat : h.natDegree < n := by rwa [Polynomial.degree_eq_natDegree hh, Nat.cast_lt] at hh_deg
      rw [natDegree_div_of_dvd hh hg_mon.ne_zero hg_dvd_h]; omega
    have hcdh'_mem : c' * d + h' ∈ monicOfDegree F (n - g.natDegree) := by
      refine ⟨hcd_mem.1.add_of_left hh'_lt, ?_⟩
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hh'_lt, hcd_mem.2]
    set b := (c' * d + h') / a'
    have hb_mem : b ∈ monicOfDegree F d_b := by
      refine ⟨monic_div_of_dvd hcdh'_mem.1 ha'.1 hdvd, ?_⟩
      rw [natDegree_div_of_dvd hcdh'_mem.1.ne_zero ha'.1.ne_zero hdvd, hcdh'_mem.2, ha'.2]; omega
    have ha_mem : g * a' ∈ monicOfDegree F (n - d_b) := by
      refine ⟨hg_mon.mul ha'.1, ?_⟩
      rw [Polynomial.natDegree_mul hg_mon.ne_zero ha'.1.ne_zero, ha'.2]; omega
    have hc_mem : g * c' ∈ monicOfDegree F (n - d_d) := by
      refine ⟨hg_mon.mul hc'.1, ?_⟩
      rw [Polynomial.natDegree_mul hg_mon.ne_zero hc'.1.ne_zero, hc'.2]; omega
    have hga'_sqf : Squarefree (g * a') :=
      squarefree_mul_iff.mpr ⟨hcop_a'g.symm.isRelPrime, hg_sqf, ha'_sqf⟩
    have hgc'_sqf : Squarefree (g * c') :=
      squarefree_mul_iff.mpr ⟨hcop_c'g.symm.isRelPrime, hg_sqf, hc'_sqf⟩
    have heq_quad : (g * a') * b + h = (g * c') * d := by
      have ha'b : a' * b = c' * d + h' := EuclideanDomain.mul_div_cancel' ha'.1.ne_zero hdvd
      calc (g * a') * b + h = g * (a' * b) + g * h' := by rw [mul_assoc, hh_eq]
        _ = g * (c' * d + h') + g * h' := by rw [ha'b]
        _ = (g * c') * d + (g * h' + g * h') := by ring
        _ = (g * c') * d := by rw [CharTwo.add_self_eq_zero, add_zero]
    have hgcd_eq : normalize (EuclideanDomain.gcd (g * a') (g * c')) = g := by
      have hgcd_ne : EuclideanDomain.gcd (g * a') (g * c') ≠ 0 :=
        fun h0 ↦ ha_mem.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      refine Polynomial.eq_of_monic_of_associated (Polynomial.monic_normalize hgcd_ne) hg_mon ?_
      refine (normalize_associated _).trans (associated_of_dvd_dvd ?_ ?_)
      · obtain ⟨u, v, huv⟩ := hcop_c'a'
        have hd1 : EuclideanDomain.gcd (g * a') (g * c') ∣ u * (g * c') + v * (g * a') :=
          dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) u)
            (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) v)
        have heq1 : u * (g * c') + v * (g * a') = g * (u * c' + v * a') := by ring
        rwa [heq1, huv, mul_one] at hd1
      · exact EuclideanDomain.dvd_gcd (dvd_mul_right g a') (dvd_mul_right g c')
    refine ⟨(g * a', b, g * c', d), ?_, ?_⟩
    · simp only [Finset.mem_coe, S_sqf, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨ha_mem, hb_mem, hc_mem, hd, heq_quad⟩, hga'_sqf, hgc'_sqf⟩
    · simp only [hgcd_eq, mul_div_cancel_left₀ _ hg_mon.ne_zero]
  · rintro ⟨a, b, c, d⟩ hq
    obtain ⟨hqm, ha_sqf, hc_sqf⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, _, hc, _, _⟩ := (rawQuads_finite F h n d_b d_d).mem_toFinset.mp hqm
    set g := normalize (EuclideanDomain.gcd a c)
    have hgc_ne : EuclideanDomain.gcd a c ≠ 0 :=
      fun h0 ↦ ha.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_mon : g.Monic := Polynomial.monic_normalize hgc_ne
    have hg_dvd_a : g ∣ a := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_dvd_c : g ∣ c := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hg_sqf : Squarefree g := ha_sqf.squarefree_of_dvd hg_dvd_a
    have ha_eq : g * (a / g) = a := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_a
    have hc_eq : g * (c / g) = c := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_c
    have hrel_a : IsRelPrime g (a / g) := (squarefree_mul_iff.mp (ha_eq.symm ▸ ha_sqf)).1
    have hrel_c : IsRelPrime g (c / g) := (squarefree_mul_iff.mp (hc_eq.symm ▸ hc_sqf)).1
    have hmg_sq : moebius g * moebius g = 1 := by
      rcases moebius_eq_one_or_neg_one_of_squarefree hg_mon hg_sqf with h1 | h1 <;> rw [h1] <;> norm_num
    change moebius a * moebius c = moebius (a / g) * moebius (c / g)
    calc moebius a * moebius c
        = moebius (g * (a / g)) * moebius (g * (c / g)) := by rw [ha_eq, hc_eq]
      _ = (moebius g * moebius (a / g)) * (moebius g * moebius (c / g)) := by
          rw [hrel_a.moebius_mul, hrel_c.moebius_mul]
      _ = (moebius g * moebius g) * (moebius (a / g) * moebius (c / g)) := by ring
      _ = moebius (a / g) * moebius (c / g) := by rw [hmg_sq, one_mul]


end ChowlaAndTwinPrimeOverFqT
end

/- NearLarge -/
section
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

/- For fixed c and d, all admissible a are monic divisors of c*d+h/g.
The loss from this divisor bound can be arbitrarily small in the exponent.
It costs no power of q depending on the degree of h. -/

private lemma nearReorder {F : Type} [Field F] (A C D : Finset F[X]) (g u : F[X])
    {T : ℝ} (hA : ∀ a ∈ A, a.Monic)
    (hdiv : ∀ c ∈ C, ∀ d ∈ D, c * d + u ≠ 0 ∧
      ((monicDivisors (c * d + u)).card : ℝ) ≤ T) :
    |∑ a ∈ A, (moebius a : ℝ) *
      ∑ c ∈ C.filter (fun c ↦ IsCoprime c (a*g)), (moebius c : ℝ) *
        ((D.filter (fun d ↦ a ∣ c*d + u)).card : ℝ)| ≤
        (C.card : ℝ) * ((D.card : ℝ) * T) := by
  let w := fun (a c d : F[X]) => if a ∣ c*d + u then (1 : ℝ) else 0
  have hn (a c d) : 0 ≤ w a c d := by unfold w; split <;> norm_num
  have hc (a c) : ((D.filter (fun d ↦ a ∣ c*d + u)).card : ℝ) =
      ∑ d ∈ D, w a c d := by
    rw [show (∑ d ∈ D, w a c d) =
        ∑ _d ∈ D.filter (fun d ↦ a ∣ c*d + u), (1:ℝ) by rw [Finset.sum_filter]]
    simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, w a c d) ?_ ?_
  · refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one a)).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ c ∈ C.filter (fun c ↦ IsCoprime c (a*g)), ∑ d ∈ D, w a c d) ?_ ?_
    · refine Finset.sum_le_sum fun c _ => ?_
      rw [abs_mul, ← hc, abs_of_nonneg (show (0 : ℝ) ≤ (D.filter (fun d ↦ a ∣ c*d + u)).card from Nat.cast_nonneg _)]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_moebius_le_one c)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun c _ _ => Finset.sum_nonneg fun d _ => hn a c d)
  · rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun c hc' => ?_
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hne, hT⟩ := hdiv c hc' d hd
    have hsub : A.filter (fun a ↦ a ∣ c*d + u) ⊆ monicDivisors (c*d+u) := by
      intro a ha
      obtain ⟨ha, h⟩ := Finset.mem_filter.mp ha
      exact (mem_monicDivisors hne).mpr ⟨hA a ha,h⟩
    change (∑ a ∈ A, if a ∣ c*d + u then (1:ℝ) else 0) ≤ T
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hT

set_option maxHeartbeats 800000 in
lemma nearLarge {F : Type} [Field F] [Finite F] {h g : F[X]} (hh : h ≠ 0)
    {n d_b d_d : ℕ} (hh_deg : h.degree < (n : WithBot ℕ))
    (hg : g.Monic) (hgh : g ∣ h) (hdg : d_d + g.natDegree ≤ n)
    (hn : 1000000 ≤ n) (hlarge : n < 4000 * g.natDegree + 10000)
    {q M : ℝ} (hq : (Nat.card F : ℝ) = q) (hM : 0 < M)
    (hτ : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ n →
      ((monicDivisors f).card : ℝ) ≤ M * q^((1/80000:ℝ)*n)) :
    |∑ a' ∈ (monicOfDegree_finite (F := F) (n - d_b - g.natDegree)).toFinset.filter
          (fun a' ↦ Squarefree a' ∧ IsCoprime a' g),
        (moebius a' : ℝ) *
          ∑ c' ∈ (monicOfDegree_finite (F := F) (n - d_d - g.natDegree)).toFinset.filter
              (fun c' ↦ IsCoprime c' (a' * g)),
            (moebius c' : ℝ) *
              (((monicOfDegree_finite (F := F) d_d).toFinset.filter
                  (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)| ≤
        M * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
  let B (m : ℕ) := (monicOfDegree_finite (F := F) m).toFinset
  have hB (m : ℕ) : ((B m).card : ℝ) = q^m := by
    unfold B
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree, Nat.cast_pow, hq]
  have hq1 : 1 < q := by rw [← hq]; exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  have hqp : 0 < q := zero_lt_one.trans hq1
  refine (nearReorder _ _ _ _ _ (T := M * q ^ ((1/80000:ℝ)*n))
    (fun a ha ↦ by rw [Finset.mem_filter, Set.Finite.mem_toFinset] at ha; exact ha.1.1) ?_).trans ?_
  · intro c hc d hd
    rw [Set.Finite.mem_toFinset] at hc hd
    have hgdeg := Polynomial.natDegree_le_of_dvd hgh hh
    have hcd : c * d ∈ monicOfDegree F (n - g.natDegree) := by
      refine ⟨hc.1.mul hd.1, ?_⟩
      rw [Polynomial.natDegree_mul hc.1.ne_zero hd.1.ne_zero, hc.2, hd.2]; omega
    have hne : h / g ≠ 0 := by
      intro heq
      apply hh
      exact (EuclideanDomain.mul_div_cancel' hg.ne_zero hgh).symm.trans (by rw [heq, mul_zero])
    have hlt : (h/g).degree < (c*d).degree := by
      rw [Polynomial.degree_eq_natDegree hcd.1.ne_zero, hcd.2,
        Polynomial.degree_eq_natDegree hne, Nat.cast_lt, natDegree_div_of_dvd hh hg.ne_zero hgh]
      rw [Polynomial.degree_eq_natDegree hh, Nat.cast_lt] at hh_deg
      omega
    have hne' := (hcd.1.add_of_left hlt).ne_zero
    exact ⟨hne', hτ _ hne' (by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hcd.2]; omega)⟩
  · rw [hB, hB, ← mul_assoc, ← pow_add, show n-d_d-g.natDegree+d_d = n-g.natDegree by omega,
      ← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hqp]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) hM.le
    have hx : (n:ℝ) ≤ 5000 * g.natDegree :=
      by exact_mod_cast (by omega : n ≤ 5000 * g.natDegree)
    rw [Nat.cast_sub (by omega : g.natDegree ≤ n)]
    linarith [Nat.cast_nonneg (α := ℝ) n]

end ChowlaAndTwinPrimeOverFqT
end

/- NearSum -/
section
/-
Adapted for the pinned compiler version 4.36 from Zach Conn, char2-chowla-twin-primes db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn.
Apache License 2.0. See LICENSE and the notices in SignBStatements.
Changes include splitting modules, adjusting dependencies and resource limits,
and restricting to the lemmas needed here.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial


/- Divide the gcd sum at the point where the trivial divisor bound
beats the thin-fibre estimate. All constants are chosen before h. -/
set_option maxHeartbeats 7000000 in
lemma sum2_rawQuads_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {h : (GaloisField 2 a)[X]}, h ≠ 0 →
    ∀ {n d_b d_d : ℕ}, h.degree < (n : WithBot ℕ) → 1000000 ≤ n →
    d_d ≤ d_b → d_b < n - 9*n/20 → (969/1000:ℝ)*(n:ℝ) < (d_b:ℝ)+d_d →
    d_b+d_d < n → |(rawQuadSum (GaloisField 2 a) h n d_b d_d : ℝ)| ≤
      B * ((2^a:ℕ):ℝ) ^ ((1 - 1/40000:ℝ) * (n:ℝ)) := by
  let F := GaloisField 2 a
  have ha0 : a ≠ 0 := by omega
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q := by
    simp only [q]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hqcard : (Nat.card F : ℝ) = q := by rw [GaloisField.card 2 a ha0]
  have hqgt : 1 < q := by linarith [show (1 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by norm_num]
  obtain ⟨T,hT,hdiv⟩ := monicDivisors_bound F (by norm_num : (0:ℝ) < 1/80000)
  rw [hqcard] at hdiv
  obtain ⟨P,hP,hpoly⟩ := exists_poly_pow_exp_bound hqgt (by norm_num : (0:ℝ) < 1/80000) 2
  refine ⟨T * (20*q+2+T) * P, by positivity, ?_⟩
  intro h hh n d_b d_d hh_deg hn_ge1 hdd_le_db hdb_lt hsum_gt hsum_lt
  have hhn : h.natDegree < n := by rwa [Polynomial.degree_eq_natDegree hh, Nat.cast_lt] at hh_deg
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [rawQuadSum_eq_sum_gcd_a'_c' hh hh_deg (by omega) (by omega)]
  push_cast
  set Gfin := (monicDivisors h).filter (fun g ↦ Squarefree g ∧ d_b + g.natDegree ≤ n ∧ d_d + g.natDegree ≤ n)
  have hGcard : (Gfin.card : ℝ) ≤ T * q ^ ((1/80000:ℝ)*n) := by
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hdiv n h hh hhn.le)
  have hper_g : ∀ g ∈ Gfin,
      |∑ a' ∈ (monicOfDegree_finite (F := F) (n - d_b - g.natDegree)).toFinset.filter
          (fun a' ↦ Squarefree a' ∧ IsCoprime a' g),
        (moebius a' : ℝ) *
          ∑ c' ∈ (monicOfDegree_finite (F := F) (n - d_d - g.natDegree)).toFinset.filter
              (fun c' ↦ IsCoprime c' (a' * g)),
            (moebius c' : ℝ) *
              (((monicOfDegree_finite (F := F) d_d).toFinset.filter
                  (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)| ≤
      (20 * q * ((n : ℝ) + 1) ^ 2 + 2 + T) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
    intro g hg_mem
    obtain ⟨hg_div, hg_sqf, hgdb, hgdd⟩ := Finset.mem_filter.mp hg_mem
    obtain ⟨hg_mon, hg_dvd_h⟩ := (mem_monicDivisors hh).mp hg_div
    set d_g := g.natDegree
    by_cases hsmall : 4000 * d_g + 10000 ≤ n
    case neg =>
      refine (nearLarge (d_b := d_b) hh hh_deg hg_mon hg_dvd_h hgdd hn_ge1
        (lt_of_not_ge hsmall) hqcard hT (hdiv n)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    set d_a' := n - d_b - d_g
    set d_c' := n - d_d - d_g
    set D_c := (d_c' + 3) / 4
    set D_v := (d_c' + 1) / 4
    have hd_a'_pos : 1 ≤ d_a' := by omega
    have hd_c'_ge : 8 ≤ d_c' := by omega
    have hDc_pos : 1 ≤ D_c := by omega
    -- Verify the pole-to-dimension ratio `((d_c' - 1) / 2 + d_a' + d_g) / D_c ≤ 601 / 100`
    have hratio : (((d_c' - 1) / 2 + d_a' + d_g : ℕ) : ℝ) / ((D_c : ℕ) : ℝ) ≤ 601 / 100 := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < D_c))]
      have hnum : (d_c' - 1) / 2 + d_a' + d_g ≤ d_c' / 2 + d_c' + d_g := by omega
      have hnumR : (((d_c' - 1) / 2 + d_a' + d_g : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (d_c' : ℝ) + (d_g : ℝ) := by
        have h1 : (((d_c' - 1) / 2 + d_a' + d_g : ℕ) : ℝ) ≤ ((d_c' / 2 : ℕ) : ℝ) + (d_c' : ℝ) + (d_g : ℝ) := by
          exact_mod_cast hnum
        have h2 : ((d_c' / 2 : ℕ) : ℝ) ≤ (d_c' : ℝ) / 2 := by
          have := Nat.div_mul_le_self d_c' 2; have : ((d_c' / 2 : ℕ) : ℝ) * 2 ≤ (d_c' : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hDc_lo : (d_c' : ℝ) / 4 ≤ (D_c : ℝ) := by
        have : d_c' ≤ 4 * D_c := by omega
        have : (d_c' : ℝ) ≤ 4 * (D_c : ℝ) := by exact_mod_cast this
        linarith
      have hdg_small : 4000 * (d_g : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4000 * d_g ≤ n)
      have hdc'_lo : (499 / 1000 : ℝ) * (n : ℝ) ≤ (d_c' : ℝ) := by
        have h1 : 2 * d_d < n := by omega
        have h2 : 4000 * d_g + 10000 ≤ n := by omega
        have h1R : 2 * (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.le
        have h2R : 4000 * (d_g : ℝ) + 10000 ≤ (n : ℝ) := by exact_mod_cast h2
        have h3R : (d_c' : ℝ) = (n : ℝ) - (d_d : ℝ) - (d_g : ℝ) := by
          have : d_d + d_g ≤ n := by omega
          simp only [d_c']; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        linarith
      nlinarith only [hnumR, hDc_lo, hdg_small, hdc'_lo]
    set Afin_g := (monicOfDegree_finite (F := F) d_a').toFinset.filter
      (fun a' ↦ Squarefree a' ∧ IsCoprime a' g)
    set InnerRHS : ℝ :=
      (10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
        q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
      2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ))
    have hInner_nonneg : 0 ≤ InnerRHS := by
      have hbpos := (betaTwo_pos (by norm_num : (1 : ℝ) < 601 / 100)).le
      have h1 : 0 ≤ (10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) :=
        mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (pow_nonneg hbpos _))
          (by positivity)) (Real.rpow_nonneg hqpos.le _)
      have h2 : 0 ≤ 2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hqpos.le _)
      linarith
    -- For each `a' ∈ Afin_g`, bound the `c'`-sum by `(if d_d < d_a' then 1 else q^(d_d - d_a')) * InnerRHS`
    have hper_a' : ∀ a' ∈ Afin_g,
        |(moebius a' : ℝ) *
          ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
            (moebius c' : ℝ) *
              (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)| ≤
        (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) * InnerRHS := by
      intro a' ha'_mem
      obtain ⟨ha'_m0, ha'_sqf, hcop_a'g⟩ := Finset.mem_filter.mp ha'_mem
      have ha'_m : a' ∈ monicOfDegree F d_a' := (monicOfDegree_finite _).mem_toFinset.mp ha'_m0
      rw [abs_mul]
      calc |(moebius a' : ℝ)| * |∑ c' ∈ _, _|
          ≤ 1 * |∑ c' ∈ _, _| := mul_le_mul_of_nonneg_right (abs_moebius_le_one a') (abs_nonneg _)
        _ = |∑ c' ∈ _, _| := one_mul _
        _ ≤ (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) * InnerRHS := by
            by_cases hlt : d_d < d_a'
            · simp only [hlt, ↓reduceIte, one_mul]
              -- Exact Fourier expansion (`sum2_card_Dfin_lt`)
              set Rfin := (finite_degree_lt (F := F) (d_a' - d_d)).toFinset
              have hRcard : (Rfin.card : ℝ) = q ^ (d_a' - d_d) := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt, GaloisField.card 2 a ha0]
                simp only [q]; push_cast; rfl
              have hmul_sum : q ^ (d_a' - d_d) *
                  (∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
                    (moebius c' : ℝ) *
                      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)) =
                  ∑ r ∈ Rfin, (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                    ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset,
                      if IsCoprime c' (a' * g) then
                        (moebius c' : ℝ) * (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ)
                      else 0 := by
                rw [Finset.mul_sum]
                have hinner_eq : ∀ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter
                    (fun c' ↦ IsCoprime c' (a' * g)),
                    q ^ (d_a' - d_d) * ((moebius c' : ℝ) *
                      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)) =
                    ∑ r ∈ Rfin, (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                      ((moebius c' : ℝ) * (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ)) := by
                  intro c' hc'
                  have hcop_ca : IsCoprime c' a' := (IsCoprime.mul_right_iff.mp (Finset.mem_filter.mp hc').2).1
                  have hfZ := sum2_card_Dfin_lt ha0 hlt ha'_m hcop_ca (h' := h / g)
                  have hfR : q ^ (d_a' - d_d) *
                      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ) =
                      ∑ r ∈ Rfin, (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                        (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ) := by
                    have hZ' : ((2 ^ a : ℕ) : ℤ) ^ (d_a' - d_d) *
                        (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℤ) =
                        ∑ r ∈ Rfin, psi2 a (resMod a' (r * Polynomial.X ^ d_d)) *
                          psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) := hfZ
                    have := congrArg (Int.cast (R := ℝ)) hZ'
                    push_cast at this
                    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using this
                  calc q ^ (d_a' - d_d) * ((moebius c' : ℝ) *
                        (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ))
                      = (moebius c' : ℝ) * (q ^ (d_a' - d_d) *
                        (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)) := by ring
                    _ = (moebius c' : ℝ) * ∑ r ∈ Rfin,
                          (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                          (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ) := by rw [hfR]
                    _ = ∑ r ∈ Rfin, (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                          ((moebius c' : ℝ) * (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ)) := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
                rw [Finset.sum_congr rfl hinner_eq, Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun c' _ ↦ by split_ifs <;> ring
              have hqpow_pos : (0 : ℝ) < q ^ (d_a' - d_d) := pow_pos hqpos _
              have habs_mul : q ^ (d_a' - d_d) *
                  |∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
                    (moebius c' : ℝ) *
                      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)| ≤
                  q ^ (d_a' - d_d) * InnerRHS := by
                conv_lhs => rw [← abs_of_pos hqpow_pos, ← abs_mul, hmul_sum]
                calc |∑ r ∈ Rfin, _|
                    ≤ ∑ r ∈ Rfin, |(psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) * _| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _r ∈ Rfin, InnerRHS := by
                      refine Finset.sum_le_sum fun r _ ↦ ?_
                      rw [abs_mul, abs_psi2_eq_one, one_mul]
                      exact sum2_inner_bound ha hAS hd_a'_pos hd_c'_ge hratio ha'_m ha'_sqf
                        ⟨hg_mon, rfl⟩ hg_sqf hcop_a'g
                  _ = q ^ (d_a' - d_d) * InnerRHS := by rw [Finset.sum_const, nsmul_eq_mul, hRcard]
              exact le_of_mul_le_mul_left habs_mul hqpow_pos
            · simp only [hlt, ↓reduceIte]
              have hle : d_a' ≤ d_d := Nat.le_of_not_lt hlt
              have hconst : ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
                  (moebius c' : ℝ) *
                    (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ) =
                  q ^ (d_d - d_a') *
                    ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset,
                      if IsCoprime c' (a' * g) then
                        (moebius c' : ℝ) * (psi2 a (resMod a' (0 * (h / g) * polyInvMod a' c')) : ℝ)
                      else 0 := by
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun c' _ ↦ ?_
                split_ifs with hcop
                · have hca : IsCoprime c' a' := (IsCoprime.mul_right_iff.mp hcop).1
                  have hcardD := sum2_card_Dfin_ge ha0 hle ha'_m hca (h' := h / g)
                  have hcardDR : (((monicOfDegree_finite (F := F) d_d).toFinset.filter
                      (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ) = q ^ (d_d - d_a') := by
                    rw [hcardD]; simp only [q]; push_cast; rfl
                  have hpsi0 : (psi2 a (resMod a' (0 * (h / g) * polyInvMod a' c')) : ℝ) = 1 := by
                    rw [zero_mul, zero_mul, resMod_zero, psi2_zero]; norm_num
                  rw [hcardDR, hpsi0, mul_one, mul_comm]
                · ring
              rw [hconst, abs_mul, abs_of_nonneg (pow_nonneg hqpos.le _)]
              exact mul_le_mul_of_nonneg_left
                (sum2_inner_bound ha hAS hd_a'_pos hd_c'_ge hratio ha'_m ha'_sqf
                  ⟨hg_mon, rfl⟩ hg_sqf hcop_a'g)
                (pow_nonneg hqpos.le _)
    -- Sum over `a' ∈ Afin_g` (`Afin_g.card ≤ q^{d_a'}`), obtaining `≤ q^{n - d_b} * InnerRHS`
    have hAcard : (Afin_g.card : ℝ) ≤ q ^ d_a' := by
      have h1 : Afin_g.card ≤ (monicOfDegree_finite (F := F) d_a').toFinset.card := Finset.card_filter_le _ _
      have h2 : (monicOfDegree_finite (F := F) d_a').toFinset.card = (2 ^ a) ^ d_a' := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree, GaloisField.card 2 a ha0]
      rw [h2] at h1
      have h1R : (Afin_g.card : ℝ) ≤ (((2 ^ a) ^ d_a' : ℕ) : ℝ) := by exact_mod_cast h1
      simpa only [q, Nat.cast_pow] using h1R
    have hcoeff_le : (Afin_g.card : ℝ) * (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) ≤ q ^ (n - d_b) := by
      by_cases hlt : d_d < d_a'
      · simp only [hlt, ↓reduceIte, mul_one]
        exact hAcard.trans (pow_le_pow_right₀ hq1 (by omega : d_a' ≤ n - d_b))
      · simp only [hlt, ↓reduceIte]
        calc (Afin_g.card : ℝ) * q ^ (d_d - d_a')
            ≤ q ^ d_a' * q ^ (d_d - d_a') := mul_le_mul_of_nonneg_right hAcard (pow_nonneg hqpos.le _)
          _ = q ^ (d_a' + (d_d - d_a')) := (pow_add q _ _).symm
          _ ≤ q ^ (n - d_b) := pow_le_pow_right₀ hq1 (by omega)
    let term_a' (a' : F[X]) : ℝ :=
      (moebius a' : ℝ) *
        ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
          (moebius c' : ℝ) *
            (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)
    have hg_sum_le : |∑ a' ∈ Afin_g, term_a' a'| ≤ q ^ (n - d_b) * InnerRHS := by
      calc |∑ a' ∈ Afin_g, term_a' a'|
          ≤ ∑ a' ∈ Afin_g, |term_a' a'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a' ∈ Afin_g, (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) * InnerRHS :=
            Finset.sum_le_sum hper_a'
        _ = (Afin_g.card : ℝ) * ((if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) * InnerRHS) := by simp
        _ = ((Afin_g.card : ℝ) * (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a'))) * InnerRHS := by ring
        _ ≤ q ^ (n - d_b) * InnerRHS := mul_le_mul_of_nonneg_right hcoeff_le hInner_nonneg
    refine (hg_sum_le.trans (sum2_rate_algebra hq_ge hn_ge1 hsmall hdd_le_db hsum_gt hsum_lt)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hT.le) (by positivity)
  let term_g (g : F[X]) : ℝ :=
    ∑ a' ∈ (monicOfDegree_finite (F := F) (n - d_b - g.natDegree)).toFinset.filter
        (fun a' ↦ Squarefree a' ∧ IsCoprime a' g),
      (moebius a' : ℝ) *
        ∑ c' ∈ (monicOfDegree_finite (F := F) (n - d_d - g.natDegree)).toFinset.filter
            (fun c' ↦ IsCoprime c' (a' * g)),
          (moebius c' : ℝ) *
            (((monicOfDegree_finite (F := F) d_d).toFinset.filter
                (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)
  calc |∑ g ∈ Gfin, term_g g|
      ≤ ∑ g ∈ Gfin, |term_g g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ Gfin, (20 * q * ((n : ℝ) + 1) ^ 2 + 2 + T) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) :=
        Finset.sum_le_sum hper_g
    _ = (Gfin.card : ℝ) * ((20 * q * ((n : ℝ) + 1) ^ 2 + 2 + T) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ))) := by simp
    _ ≤ (T * q ^ ((1/80000:ℝ)*n)) * (((20*q+2+T) * ((n:ℝ)+1)^2) *
        q ^ ((1-1/20000:ℝ)*(n:ℝ))) := by
      refine mul_le_mul hGcard (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity) (by positivity)
      have hpows : 1 ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
      nlinarith [mul_nonneg hT.le (sub_nonneg.mpr hpows)]
    _ = T * (20*q+2+T) * (((n:ℝ)+1)^2 * q^(-(1/80000:ℝ)*(n:ℝ))) *
        q^((1-1/40000:ℝ)*(n:ℝ)) := by
      have he : q^((1/80000:ℝ)*n) * q^((1-1/20000:ℝ)*(n:ℝ)) =
          q^(-(1/80000:ℝ)*(n:ℝ)) * q^((1-1/40000:ℝ)*(n:ℝ)) := by
        rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        congr 1
        ring
      linear_combination T*(20*q+2+T)*((n:ℝ)+1)^2 * he
    _ ≤ T * (20*q+2+T) * P * q^((1-1/40000:ℝ)*(n:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly n) (by positivity)) (by positivity)

end ChowlaAndTwinPrimeOverFqT
end
