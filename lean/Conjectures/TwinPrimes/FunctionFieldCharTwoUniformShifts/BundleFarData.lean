import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarCosets
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeResidue
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarHelpers

/- FarData -/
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
/-- Exact divisibility equivalence `a' ∣ c' * d + h' ↔ a' ∣ d + (h' * polyInvMod a' c') %ₘ a'`
when `IsCoprime c' a'` in char 2. -/
lemma dvd_mul_add_iff_dvd_add_mod {F : Type*} [Field F] [CharP F 2]
    {a' c' h' d : F[X]} (_ha' : a'.Monic) (hcop : IsCoprime c' a') :
    a' ∣ c' * d + h' ↔ a' ∣ d + (h' * polyInvMod a' c') %ₘ a' := by
  set inv := polyInvMod a' c'
  set d₀ := (h' * inv) %ₘ a'
  have hinv_dvd : a' ∣ c' * inv + 1 := by
    obtain ⟨q, hq⟩ := polyInvMod_spec hcop.symm
    exact ⟨q, by rw [← CharTwo.sub_eq_add]; exact hq⟩
  have hd₀_dvd : a' ∣ d₀ + h' * inv := by
    refine ⟨(h' * inv) /ₘ a', ?_⟩
    have hdiv := Polynomial.modByMonic_add_div (h' * inv) a'
    calc d₀ + h' * inv = d₀ + (d₀ + a' * ((h' * inv) /ₘ a')) := by rw [hdiv]
      _ = (d₀ + d₀) + a' * ((h' * inv) /ₘ a') := by ring
      _ = a' * ((h' * inv) /ₘ a') := by rw [CharTwo.add_self_eq_zero, zero_add]
  constructor
  · intro h
    have h1 : a' ∣ inv * (c' * d + h') := dvd_mul_of_dvd_right h inv
    have h2 : a' ∣ (c' * inv + 1) * d := dvd_mul_of_dvd_left hinv_dvd d
    have h3 : a' ∣ (inv * (c' * d + h') + (c' * inv + 1) * d) + (d₀ + h' * inv) :=
      dvd_add (dvd_add h1 h2) hd₀_dvd
    have heq : (inv * (c' * d + h') + (c' * inv + 1) * d) + (d₀ + h' * inv) = d + d₀ := by
      calc (inv * (c' * d + h') + (c' * inv + 1) * d) + (d₀ + h' * inv)
          = (c' * inv * d + c' * inv * d) + (h' * inv + h' * inv) + (d + d₀) := by ring
        _ = d + d₀ := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
    rwa [heq] at h3
  · intro h
    have h1 : a' ∣ c' * (d + d₀) := dvd_mul_of_dvd_right h c'
    have h2 : a' ∣ c' * (d₀ + h' * inv) := dvd_mul_of_dvd_right hd₀_dvd c'
    have h3 : a' ∣ h' * (c' * inv + 1) := dvd_mul_of_dvd_right hinv_dvd h'
    have h4 : a' ∣ (c' * (d + d₀) + c' * (d₀ + h' * inv)) + h' * (c' * inv + 1) :=
      dvd_add (dvd_add h1 h2) h3
    have heq : (c' * (d + d₀) + c' * (d₀ + h' * inv)) + h' * (c' * inv + 1) = c' * d + h' := by
      calc (c' * (d + d₀) + c' * (d₀ + h' * inv)) + h' * (c' * inv + 1)
          = (c' * d₀ + c' * d₀) + (c' * h' * inv + c' * h' * inv) + (c' * d + h') := by ring
        _ = c' * d + h' := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
    rwa [heq] at h4

set_option maxHeartbeats 4000000 in
/-- Exact lift count for `d ∈ monicOfDegree F d_d` with `a' ∣ c' * d + h'` when `d_a' ≤ d_d`. -/
lemma sum2_card_Dfin_ge {a d_a' d_d : ℕ} (ha0 : a ≠ 0) (hle : d_a' ≤ d_d)
    {a' c' h' : (GaloisField 2 a)[X]}
    (ha' : a' ∈ monicOfDegree (GaloisField 2 a) d_a') (hcop : IsCoprime c' a') :
    let F := GaloisField 2 a
    ((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h')).card =
      (2 ^ a) ^ (d_d - d_a') := by
  let F := GaloisField 2 a
  set d₀ := (h' * polyInvMod a' c') %ₘ a'
  have hd₀_lt : d₀.degree < (d_a' : WithBot ℕ) := by
    have h := Polynomial.degree_modByMonic_lt (h' * polyInvMod a' c') ha'.1
    rwa [Polynomial.degree_eq_natDegree ha'.1.ne_zero, ha'.2] at h
  have hbij : ((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h')).card =
      (monicOfDegree_finite (F := F) (d_d - d_a')).toFinset.card := by
    symm
    refine Finset.card_bij (fun u _ ↦ d₀ + a' * u) ?_ ?_ ?_
    · intro u hu
      have hum : u ∈ monicOfDegree F (d_d - d_a') := (monicOfDegree_finite _).mem_toFinset.mp hu
      have hau : a' * u ∈ monicOfDegree F d_d := by
        refine ⟨ha'.1.mul hum.1, ?_⟩
        rw [Polynomial.natDegree_mul ha'.1.ne_zero hum.1.ne_zero, ha'.2, hum.2]; omega
      have hd₀_lt_au : d₀.degree < (a' * u).degree := by
        rw [Polynomial.degree_eq_natDegree hau.1.ne_zero, hau.2]
        exact lt_of_lt_of_le hd₀_lt (by exact_mod_cast hle)
      have hmem : d₀ + a' * u ∈ monicOfDegree F d_d := by
        refine ⟨hau.1.add_of_right hd₀_lt_au, ?_⟩
        rw [Polynomial.natDegree_add_eq_right_of_degree_lt hd₀_lt_au, hau.2]
      refine Finset.mem_filter.mpr ⟨(monicOfDegree_finite _).mem_toFinset.mpr hmem, ?_⟩
      rw [dvd_mul_add_iff_dvd_add_mod ha'.1 hcop]
      have : (d₀ + a' * u) + d₀ = a' * u := by rw [add_comm d₀, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [this]; exact dvd_mul_right a' u
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel₀ ha'.1.ne_zero (add_left_cancel heq)
    · intro d hd
      obtain ⟨hdm, hdvd⟩ := Finset.mem_filter.mp hd
      have hdm' : d ∈ monicOfDegree F d_d := (monicOfDegree_finite _).mem_toFinset.mp hdm
      rw [dvd_mul_add_iff_dvd_add_mod ha'.1 hcop] at hdvd
      have hd₀_lt_d : d₀.degree < d.degree := by
        rw [Polynomial.degree_eq_natDegree hdm'.1.ne_zero, hdm'.2]
        exact lt_of_lt_of_le hd₀_lt (by exact_mod_cast hle)
      have hsum_mem : d + d₀ ∈ monicOfDegree F d_d := by
        refine ⟨hdm'.1.add_of_left hd₀_lt_d, ?_⟩
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hd₀_lt_d, hdm'.2]
      set u := (d + d₀) / a'
      have hu_mem : u ∈ monicOfDegree F (d_d - d_a') := by
        refine ⟨monic_div_of_dvd hsum_mem.1 ha'.1 hdvd, ?_⟩
        rw [natDegree_div_of_dvd hsum_mem.1.ne_zero ha'.1.ne_zero hdvd, hsum_mem.2, ha'.2]
      refine ⟨u, (monicOfDegree_finite _).mem_toFinset.mpr hu_mem, ?_⟩
      have h1 : a' * u = d + d₀ := EuclideanDomain.mul_div_cancel' ha'.1.ne_zero hdvd
      rw [h1, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  dsimp only
  rw [hbij, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree, GaloisField.card 2 a ha0]

set_option maxHeartbeats 4000000 in
/-- Bundled data for the canonical fixed-`(b, d)` reduction in Sum 3. -/
structure Sum3BDData {F : Type*} [Field F] (h b d : F[X]) (n d_b d_d : ℕ) where
  a₀ : F[X]
  c₀ : F[X]
  g_ad : F[X]
  g_cb : F[X]
  a₀' : F[X]
  d' : F[X]
  c₀' : F[X]
  b' : F[X]
  h' : F[X]
  ha₀_def : a₀ = (h * polyInvMod d b) %ₘ d
  hc₀_def : c₀ = (a₀ * b + h) / d
  ha₀_lt : a₀.degree < (d_d : WithBot ℕ)
  hbase_eq : a₀ * b + h = c₀ * d
  hc₀_lt : c₀.degree < ((n - d_d : ℕ) : WithBot ℕ)
  hgad_mon : g_ad.Monic
  hgcb_mon : g_cb.Monic
  hgg_dvd_h : g_ad * g_cb ∣ h
  ha₀_eq : g_ad * a₀' = a₀
  hd_eq : g_ad * d' = d
  hc₀_eq : g_cb * c₀' = c₀
  hb_eq : g_cb * b' = b
  hh_eq : (g_ad * g_cb) * h' = h
  hd'_mon : d'.Monic
  hb'_mon : b'.Monic
  hcop_a'd' : IsCoprime a₀' d'
  hcop_c'b' : IsCoprime c₀' b'
  heq' : a₀' * b' + h' = c₀' * d'
  ha₀'_lt : a₀'.degree < d'.degree
  hc₀'_lt_m : c₀'.degree < ((b'.natDegree + (n - d_b - d_d) : ℕ) : WithBot ℕ)
  hc₀'_deg_bound : c₀'.natDegree < b'.natDegree ∨ c₀'.natDegree ≤ h.natDegree

set_option maxHeartbeats 4000000 in
/-- Construct `Sum3BDData` for fixed `(b, d)` with `IsCoprime b d`. -/
noncomputable def mkSum3BDData {F : Type*} [Field F] [CharP F 2]
    {h b d : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ}
    (hh_deg : h.degree < (n : WithBot ℕ)) (hsum : d_b + d_d < n)
    (hb : b ∈ monicOfDegree F d_b) (hd : d ∈ monicOfDegree F d_d) (hcop : IsCoprime b d) :
    Sum3BDData h b d n d_b d_d := by
  set a₀ := (h * polyInvMod d b) %ₘ d
  have ha₀_lt : a₀.degree < (d_d : WithBot ℕ) := by
    have h1 := Polynomial.degree_modByMonic_lt (h * polyInvMod d b) hd.1
    rwa [Polynomial.degree_eq_natDegree hd.1.ne_zero, hd.2] at h1
  have hd_dvd : d ∣ a₀ * b + h := by
    rw [mul_comm a₀ b, dvd_mul_add_iff_dvd_add_mod hd.1 hcop, CharTwo.add_self_eq_zero]
    exact dvd_zero d
  set c₀ := (a₀ * b + h) / d
  have hbase_eq : a₀ * b + h = c₀ * d := by
    rw [mul_comm c₀ d]; exact (EuclideanDomain.mul_div_cancel' hd.1.ne_zero hd_dvd).symm
  have hc₀_lt : c₀.degree < ((n - d_d : ℕ) : WithBot ℕ) := by
    by_cases hc0 : c₀ = 0
    · rw [hc0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hcd_lt : (c₀ * d).degree < (n : WithBot ℕ) := by
        rw [← hbase_eq]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ hh_deg)
        have h1 : (a₀ * b).degree < ((d_d + d_b : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2, Nat.cast_add]
          exact WithBot.add_lt_add_right WithBot.coe_ne_bot ha₀_lt
        exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hc0, Polynomial.degree_eq_natDegree hd.1.ne_zero,
        hd.2, ← Nat.cast_add, Nat.cast_lt] at hcd_lt
      rw [Polynomial.degree_eq_natDegree hc0, Nat.cast_lt]; omega
  set g_ad := normalize (EuclideanDomain.gcd a₀ d)
  set g_cb := normalize (EuclideanDomain.gcd c₀ b)
  have hgad_ne : EuclideanDomain.gcd a₀ d ≠ 0 :=
    fun h0 ↦ hd.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hgcb_ne : EuclideanDomain.gcd c₀ b ≠ 0 :=
    fun h0 ↦ hb.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hgad_mon : g_ad.Monic := Polynomial.monic_normalize hgad_ne
  have hgcb_mon : g_cb.Monic := Polynomial.monic_normalize hgcb_ne
  have hgad_a₀ : g_ad ∣ a₀ := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hgad_d : g_ad ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hgcb_c₀ : g_cb ∣ c₀ := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hgcb_b : g_cb ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hgad_h : g_ad ∣ h := by
    have h1 : g_ad ∣ c₀ * d - a₀ * b := dvd_sub (dvd_mul_of_dvd_right hgad_d c₀) (dvd_mul_of_dvd_left hgad_a₀ b)
    have h2 : c₀ * d - a₀ * b = h := by rw [← hbase_eq]; ring
    rwa [h2] at h1
  have hgcb_h : g_cb ∣ h := by
    have h1 : g_cb ∣ c₀ * d - a₀ * b := dvd_sub (dvd_mul_of_dvd_left hgcb_c₀ d) (dvd_mul_of_dvd_right hgcb_b a₀)
    have h2 : c₀ * d - a₀ * b = h := by rw [← hbase_eq]; ring
    rwa [h2] at h1
  have hcop_gg : IsCoprime g_ad g_cb :=
    isCoprime_of_dvd_right' (isCoprime_of_dvd_right' hcop hgad_d).symm hgcb_b
  have hgg_h : g_ad * g_cb ∣ h := hcop_gg.mul_dvd hgad_h hgcb_h
  set a₀' := a₀ / g_ad; set d' := d / g_ad; set c₀' := c₀ / g_cb; set b' := b / g_cb
  set h' := h / (g_ad * g_cb)
  have ha₀_eq : g_ad * a₀' = a₀ := EuclideanDomain.mul_div_cancel' hgad_mon.ne_zero hgad_a₀
  have hd_eq : g_ad * d' = d := EuclideanDomain.mul_div_cancel' hgad_mon.ne_zero hgad_d
  have hc₀_eq : g_cb * c₀' = c₀ := EuclideanDomain.mul_div_cancel' hgcb_mon.ne_zero hgcb_c₀
  have hb_eq : g_cb * b' = b := EuclideanDomain.mul_div_cancel' hgcb_mon.ne_zero hgcb_b
  have hh_eq : (g_ad * g_cb) * h' = h := EuclideanDomain.mul_div_cancel' (hgad_mon.mul hgcb_mon).ne_zero hgg_h
  have hd'_mon : d'.Monic := monic_div_of_dvd hd.1 hgad_mon hgad_d
  have hb'_mon : b'.Monic := monic_div_of_dvd hb.1 hgcb_mon hgcb_b
  have hcop_a'd' : IsCoprime a₀' d' := by
    obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd a₀ d)).symm
    refine ⟨EuclideanDomain.gcdA a₀ d * (u : F[X]), EuclideanDomain.gcdB a₀ d * (u : F[X]),
      mul_left_cancel₀ hgad_mon.ne_zero ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab a₀ d
    calc g_ad * (EuclideanDomain.gcdA a₀ d * (u : F[X]) * a₀' + EuclideanDomain.gcdB a₀ d * (u : F[X]) * d')
        = ((g_ad * a₀') * EuclideanDomain.gcdA a₀ d + (g_ad * d') * EuclideanDomain.gcdB a₀ d) * (u : F[X]) := by ring
      _ = (a₀ * EuclideanDomain.gcdA a₀ d + d * EuclideanDomain.gcdB a₀ d) * (u : F[X]) := by rw [ha₀_eq, hd_eq]
      _ = EuclideanDomain.gcd a₀ d * (u : F[X]) := by rw [← hab]
      _ = g_ad := hu
      _ = g_ad * 1 := (mul_one _).symm
  have hcop_c'b' : IsCoprime c₀' b' := by
    obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd c₀ b)).symm
    refine ⟨EuclideanDomain.gcdA c₀ b * (u : F[X]), EuclideanDomain.gcdB c₀ b * (u : F[X]),
      mul_left_cancel₀ hgcb_mon.ne_zero ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab c₀ b
    calc g_cb * (EuclideanDomain.gcdA c₀ b * (u : F[X]) * c₀' + EuclideanDomain.gcdB c₀ b * (u : F[X]) * b')
        = ((g_cb * c₀') * EuclideanDomain.gcdA c₀ b + (g_cb * b') * EuclideanDomain.gcdB c₀ b) * (u : F[X]) := by ring
      _ = (c₀ * EuclideanDomain.gcdA c₀ b + b * EuclideanDomain.gcdB c₀ b) * (u : F[X]) := by rw [hc₀_eq, hb_eq]
      _ = EuclideanDomain.gcd c₀ b * (u : F[X]) := by rw [← hab]
      _ = g_cb := hu
      _ = g_cb * 1 := (mul_one _).symm
  have heq' : a₀' * b' + h' = c₀' * d' := by
    apply mul_left_cancel₀ (hgad_mon.mul hgcb_mon).ne_zero
    calc (g_ad * g_cb) * (a₀' * b' + h')
        = (g_ad * a₀') * (g_cb * b') + (g_ad * g_cb) * h' := by ring
      _ = a₀ * b + h := by rw [ha₀_eq, hb_eq, hh_eq]
      _ = c₀ * d := hbase_eq
      _ = (g_cb * c₀') * (g_ad * d') := by rw [hc₀_eq, hd_eq]
      _ = (g_ad * g_cb) * (c₀' * d') := by ring
  have ha₀'_lt : a₀'.degree < d'.degree := by
    by_cases ha0' : a₀' = 0
    · rw [ha0', Polynomial.degree_zero, Polynomial.degree_eq_natDegree hd'_mon.ne_zero]
      exact WithBot.bot_lt_coe _
    · have ha0 : a₀ ≠ 0 := by rw [← ha₀_eq]; exact mul_ne_zero hgad_mon.ne_zero ha0'
      rw [Polynomial.degree_eq_natDegree ha0, Nat.cast_lt] at ha₀_lt
      rw [Polynomial.degree_eq_natDegree ha0', Polynomial.degree_eq_natDegree hd'_mon.ne_zero, Nat.cast_lt]
      have h1 : g_ad.natDegree + a₀'.natDegree = a₀.natDegree := by
        rw [← ha₀_eq, Polynomial.natDegree_mul hgad_mon.ne_zero ha0']
      have h2 : g_ad.natDegree + d'.natDegree = d_d := by
        rw [← hd.2, ← hd_eq, Polynomial.natDegree_mul hgad_mon.ne_zero hd'_mon.ne_zero]
      omega
  have hc₀'_lt_m : c₀'.degree < ((b'.natDegree + (n - d_b - d_d) : ℕ) : WithBot ℕ) := by
    by_cases hc0' : c₀' = 0
    · rw [hc0', Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hc0 : c₀ ≠ 0 := by rw [← hc₀_eq]; exact mul_ne_zero hgcb_mon.ne_zero hc0'
      rw [Polynomial.degree_eq_natDegree hc0, Nat.cast_lt] at hc₀_lt
      rw [Polynomial.degree_eq_natDegree hc0', Nat.cast_lt]
      have h1 : g_cb.natDegree + c₀'.natDegree = c₀.natDegree := by
        rw [← hc₀_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hc0']
      have h2 : g_cb.natDegree + b'.natDegree = d_b := by
        rw [← hb.2, ← hb_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hb'_mon.ne_zero]
      omega
  have hc₀'_deg_bound : c₀'.natDegree < b'.natDegree ∨ c₀'.natDegree ≤ h.natDegree := by
    by_cases hc0' : c₀' = 0
    · right; rw [hc0', Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hc0 : c₀ ≠ 0 := by rw [← hc₀_eq]; exact mul_ne_zero hgcb_mon.ne_zero hc0'
      have hcd_le : (c₀ * d).degree ≤ max (a₀ * b).degree h.degree := by
        rw [← hbase_eq]; exact Polynomial.degree_add_le _ _
      have hcd_nat : c₀.natDegree + d_d = (c₀ * d).natDegree := by
        rw [Polynomial.natDegree_mul hc0 hd.1.ne_zero, hd.2]
      have hcd_eq : (c₀ * d).degree = ((c₀.natDegree + d_d : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hc0 hd.1.ne_zero), hcd_nat]
      rw [hcd_eq] at hcd_le
      rcases le_max_iff.mp hcd_le with h1 | h2
      · left
        have hab_lt : (a₀ * b).degree < ((d_d + d_b : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2, Nat.cast_add]
          exact WithBot.add_lt_add_right WithBot.coe_ne_bot ha₀_lt
        have hlt : c₀.natDegree + d_d < d_d + d_b := by exact_mod_cast (lt_of_le_of_lt h1 hab_lt)
        have h3 : g_cb.natDegree + c₀'.natDegree = c₀.natDegree := by
          rw [← hc₀_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hc0']
        have h4 : g_cb.natDegree + b'.natDegree = d_b := by
          rw [← hb.2, ← hb_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hb'_mon.ne_zero]
        omega
      · right
        rw [Polynomial.degree_eq_natDegree hh, Nat.cast_le] at h2
        have h3 : g_cb.natDegree + c₀'.natDegree = c₀.natDegree := by
          rw [← hc₀_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hc0']
        omega
  exact ⟨a₀, c₀, g_ad, g_cb, a₀', d', c₀', b', h', rfl, rfl, ha₀_lt, hbase_eq, hc₀_lt,
    hgad_mon, hgcb_mon, hgg_h, ha₀_eq, hd_eq, hc₀_eq, hb_eq, hh_eq, hd'_mon, hb'_mon,
    hcop_a'd', hcop_c'b', heq', ha₀'_lt, hc₀'_lt_m, hc₀'_deg_bound⟩

end ChowlaAndTwinPrimeOverFqT
end

/- FarNested -/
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
/-- Exact bijection rewriting a filtered sum over `sum3Quads` (for any predicate depending only
on `(b, d, oddPart (a /ₘ d))`) as a nested sum over `(b, d)`, `B`, `a₁`, `w`. -/
lemma sum3_quads_filter_eq_nested_sum {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ}
    (hh_deg : h.degree < (n : WithBot ℕ)) (hsum_lt : d_b + d_d < n)
    (P : F[X] → F[X] → F[X] → Prop) :
    let m := n - d_b - d_d
    let BD_cop := ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
      (monicOfDegree_finite (F := F) d_d).toFinset).filter (fun bd ↦ IsCoprime bd.1 bd.2)
    (∑ q ∈ (sum3Quads_finite (F := F) h n d_b d_d).toFinset.filter
        (fun q ↦ P q.2.1 q.2.2.2 (oddPart (q.1 /ₘ q.2.2.2))),
        (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)) =
      ∑ bd ∈ BD_cop, ∑ B ∈ (Bset'_finite (F := F) m).toFinset.filter (fun B ↦ P bd.1 bd.2 B),
        ∑ a₁ ∈ (A1set'_finite (F := F) m).toFinset, ∑ w ∈ (Wset'_finite (F := F) m).toFinset,
          let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
          let c₀ := (a₀ * bd.1 + h) / bd.2
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + bd.2 * u) : ℝ) * (moebius (c₀ + bd.1 * u) : ℝ) := by
  dsimp only
  set m := n - d_b - d_d
  have hm_ge1 : 1 ≤ m := by omega
  set BD_cop := ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
    (monicOfDegree_finite (F := F) d_d).toFinset).filter (fun bd ↦ IsCoprime bd.1 bd.2)
  set Qfin := (sum3Quads_finite (F := F) h n d_b d_d).toFinset
  set Bfin := (Bset'_finite (F := F) m).toFinset
  set Afin := (A1set'_finite (F := F) m).toFinset
  set Wfin := (Wset'_finite (F := F) m).toFinset
  let GoodIdx := (BD_cop.sigma fun bd ↦ Bfin.filter (fun B ↦ P bd.1 bd.2 B)).sigma
    fun _ ↦ Afin ×ˢ Wfin
  have hRHS_eq :
      (∑ bd ∈ BD_cop, ∑ B ∈ Bfin.filter (fun B ↦ P bd.1 bd.2 B),
        ∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
          let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
          let c₀ := (a₀ * bd.1 + h) / bd.2
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + bd.2 * u) : ℝ) * (moebius (c₀ + bd.1 * u) : ℝ)) =
      ∑ x ∈ GoodIdx,
        let bd := x.1.1; let B := x.1.2; let a₁ := x.2.1; let w := x.2.2
        let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
        let c₀ := (a₀ * bd.1 + h) / bd.2
        let u := fibreRep' m B a₁ + fourPowComp w
        (moebius (a₀ + bd.2 * u) : ℝ) * (moebius (c₀ + bd.1 * u) : ℝ) := by
    simp only [GoodIdx, Finset.sum_sigma, Finset.sum_product]
  rw [hRHS_eq]
  symm
  refine Finset.sum_nbij
    (fun x ↦
      let bd := x.1.1; let B := x.1.2; let a₁ := x.2.1; let w := x.2.2
      let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
      let c₀ := (a₀ * bd.1 + h) / bd.2
      let u := fibreRep' m B a₁ + fourPowComp w
      (a₀ + bd.2 * u, bd.1, c₀ + bd.1 * u, bd.2))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨⟨b, d⟩, B⟩, ⟨a₁, w⟩⟩ hx
    simp only [GoodIdx, BD_cop, Bfin, Afin, Wfin, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_product, Set.Finite.mem_toFinset] at hx
    obtain ⟨⟨⟨⟨hb, hd⟩, hcop⟩, hB, hgood⟩, ha₁, hw⟩ := hx
    set data := mkSum3BDData hh hh_deg hsum_lt hb hd hcop
    set u := fibreRep' m B a₁ + fourPowComp w
    have hu_mem : u ∈ monicOfDegree F m := fibreRep'_add_fourPowComp_mem_monicOfDegree hm_ge1 hB ha₁ hw
    have hdu_mem : d * u ∈ monicOfDegree F (n - d_b) :=
      ⟨hd.1.mul hu_mem.1, by rw [Polynomial.natDegree_mul hd.1.ne_zero hu_mem.1.ne_zero, hd.2, hu_mem.2]; omega⟩
    have ha₀_lt_du : data.a₀.degree < (d * u).degree := by
      rw [Polynomial.degree_eq_natDegree hdu_mem.1.ne_zero, hdu_mem.2]
      exact lt_of_lt_of_le data.ha₀_lt (Nat.cast_le.mpr (by omega))
    have ha_mem : data.a₀ + d * u ∈ monicOfDegree F (n - d_b) :=
      ⟨hdu_mem.1.add_of_right ha₀_lt_du, by rw [Polynomial.natDegree_add_eq_right_of_degree_lt ha₀_lt_du, hdu_mem.2]⟩
    have hbu_mem : b * u ∈ monicOfDegree F (n - d_d) :=
      ⟨hb.1.mul hu_mem.1, by rw [Polynomial.natDegree_mul hb.1.ne_zero hu_mem.1.ne_zero, hb.2, hu_mem.2]; omega⟩
    have hc₀_lt_bu : data.c₀.degree < (b * u).degree := by
      rw [Polynomial.degree_eq_natDegree hbu_mem.1.ne_zero, hbu_mem.2]; exact data.hc₀_lt
    have hc_mem : data.c₀ + b * u ∈ monicOfDegree F (n - d_d) :=
      ⟨hbu_mem.1.add_of_right hc₀_lt_bu, by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hc₀_lt_bu, hbu_mem.2]⟩
    have heq_p : (data.a₀ + d * u) * b + h = (data.c₀ + b * u) * d := by
      calc (data.a₀ + d * u) * b + h = (data.a₀ * b + h) + d * b * u := by ring
        _ = data.c₀ * d + d * b * u := by rw [data.hbase_eq]
        _ = (data.c₀ + b * u) * d := by ring
    have hdiv_u : (data.a₀ + d * u) /ₘ d = u := by
      rw [Polynomial.add_divByMonic, (Polynomial.divByMonic_eq_zero_iff hd.1).mpr
        (by rw [Polynomial.degree_eq_natDegree hd.1.ne_zero, hd.2]; exact data.ha₀_lt),
        zero_add, Polynomial.mul_divByMonic_cancel_left u hd.1]
    have hodd_u : oddPart ((data.a₀ + d * u) /ₘ d) = B := by
      have hodd4 : oddPart (fourPowComp w) = 0 := by
        ext j; rw [coeff_oddPart, coeff_fourPowComp_of_not_dvd _ (by omega), Polynomial.coeff_zero]
      rw [hdiv_u, oddPart_add, oddPart_fibreRep', hodd4, add_zero]
    simp only [Finset.mem_filter, Qfin, Set.Finite.mem_toFinset, ← data.ha₀_def, ← data.hc₀_def]
    exact ⟨⟨ha_mem, hb, hc_mem, hd, heq_p, hcop⟩, by rwa [hodd_u]⟩
  · rintro ⟨⟨⟨b₁, d₁⟩, B₁⟩, ⟨a₁, w₁⟩⟩ h₁ ⟨⟨⟨b₂, d₂⟩, B₂⟩, ⟨a₂, w₂⟩⟩ h₂ heq
    simp only [Finset.mem_coe, GoodIdx, BD_cop, Bfin, Afin, Wfin, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_product, Set.Finite.mem_toFinset] at h₁ h₂
    have hb_eq : b₁ = b₂ := congrArg (fun p ↦ p.2.1) heq
    have hd_eq : d₁ = d₂ := congrArg (fun p ↦ p.2.2.2) heq
    subst hb_eq hd_eq
    have ha_eq : ((h * polyInvMod d₁ b₁) %ₘ d₁) + d₁ * (fibreRep' m B₁ a₁ + fourPowComp w₁) =
        ((h * polyInvMod d₁ b₁) %ₘ d₁) + d₁ * (fibreRep' m B₂ a₂ + fourPowComp w₂) :=
      congrArg Prod.fst heq
    have hu_eq : fibreRep' m B₁ a₁ + fourPowComp w₁ = fibreRep' m B₂ a₂ + fourPowComp w₂ :=
      mul_left_cancel₀ h₁.1.1.1.2.1.ne_zero (add_left_cancel ha_eq)
    have htr : (B₁, a₁, w₁) = (B₂, a₂, w₂) :=
      fibreRep'_add_fourPowComp_injective m (a₁ := (B₁, a₁, w₁)) (a₂ := (B₂, a₂, w₂)) hu_eq
    have hB_eq : B₁ = B₂ := congrArg Prod.fst htr
    have ha1_eq : a₁ = a₂ := congrArg (fun p ↦ p.2.1) htr
    have hw_eq : w₁ = w₂ := congrArg (fun p ↦ p.2.2) htr
    subst hB_eq ha1_eq hw_eq; rfl
  · rintro ⟨a_p, b, c_p, d⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Qfin, Set.Finite.mem_toFinset] at hq
    obtain ⟨⟨ha_m, hb_m, hc_m, hd_m, heq_p, hcop⟩, hgood⟩ := hq
    set data := mkSum3BDData hh hh_deg hsum_lt hb_m hd_m hcop
    set u := a_p /ₘ d
    have ha_rem : a_p %ₘ d = data.a₀ := by
      have hd_dvd : d ∣ a_p - data.a₀ := by
        have hd_mul : d ∣ (a_p - data.a₀) * b := by
          refine ⟨c_p - data.c₀, ?_⟩; linear_combination heq_p - data.hbase_eq
        exact hcop.symm.dvd_of_dvd_mul_right hd_mul
      have hdeg : (a_p %ₘ d - data.a₀).degree < d.degree := by
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (Polynomial.degree_modByMonic_lt _ hd_m.1) ?_)
        rw [Polynomial.degree_eq_natDegree hd_m.1.ne_zero, hd_m.2]; exact data.ha₀_lt
      have hdvd_r : d ∣ a_p %ₘ d - data.a₀ := by
        have hdiv := Polynomial.modByMonic_add_div a_p d
        have heq : a_p %ₘ d - data.a₀ = (a_p - data.a₀) - d * u := by linear_combination hdiv
        rw [heq]; exact dvd_sub hd_dvd (dvd_mul_right d u)
      exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_r hdeg)
    have ha_eq : a_p = data.a₀ + d * u := by rw [← ha_rem, Polynomial.modByMonic_add_div a_p d]
    have hc_eq : c_p = data.c₀ + b * u := by
      apply mul_right_cancel₀ hd_m.1.ne_zero
      calc c_p * d = a_p * b + h := heq_p.symm
        _ = (data.a₀ * b + h) + d * b * u := by rw [ha_eq]; ring
        _ = data.c₀ * d + d * b * u := by rw [data.hbase_eq]
        _ = (data.c₀ + b * u) * d := by ring
    have hu_mem : u ∈ monicOfDegree F m := by
      refine ⟨?_, by rw [Polynomial.natDegree_divByMonic a_p hd_m.1, ha_m.2, hd_m.2]⟩
      have hrem_lt : data.a₀.degree < a_p.degree := by
        rw [Polynomial.degree_eq_natDegree ha_m.1.ne_zero, ha_m.2]
        exact lt_of_lt_of_le data.ha₀_lt (Nat.cast_le.mpr (by omega))
      have hdu_mon : (d * u).Monic := by
        have h1 : d * u = a_p - data.a₀ := eq_sub_of_add_eq' ha_eq.symm
        rw [h1]; exact ha_m.1.sub_of_left hrem_lt
      have hlc := Polynomial.leadingCoeff_mul d u
      rw [hd_m.1.leadingCoeff, one_mul] at hlc
      exact hlc.symm.trans hdu_mon.leadingCoeff
    have hex_tri : ∃ B ∈ Bset' F m, ∃ a₁ ∈ A1set' F m, ∃ w ∈ Wset' F m,
        u = fibreRep' m B a₁ + fourPowComp w := by
      let Φ : F[X] × F[X] × F[X] → F[X] := fun p ↦ fibreRep' m p.1 p.2.1 + fourPowComp p.2.2
      have himg : (Bfin ×ˢ (Afin ×ˢ Wfin)).image Φ = (monicOfDegree_finite (F := F) m).toFinset := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro f hf
          obtain ⟨⟨B, a₁, w⟩, hp, rfl⟩ := Finset.mem_image.mp hf
          simp only [Finset.mem_product, Bfin, Afin, Wfin, Set.Finite.mem_toFinset] at hp
          exact (monicOfDegree_finite _).mem_toFinset.mpr
            (fibreRep'_add_fourPowComp_mem_monicOfDegree hm_ge1 hp.1 hp.2.1 hp.2.2)
        · rw [Finset.card_image_of_injective _ (fibreRep'_add_fourPowComp_injective m),
            Finset.card_product, Finset.card_product,
            ← Set.ncard_coe_finset Bfin, Set.Finite.coe_toFinset,
            ← Set.ncard_coe_finset Afin, Set.Finite.coe_toFinset,
            ← Set.ncard_coe_finset Wfin, Set.Finite.coe_toFinset,
            ← Set.ncard_coe_finset (monicOfDegree_finite m).toFinset, Set.Finite.coe_toFinset,
            ncard_monicOfDegree, ← mul_assoc, ncard_Bset'_mul_A1set'_mul_Wset' hm_ge1]
      have hu_in : u ∈ (Bfin ×ˢ (Afin ×ˢ Wfin)).image Φ :=
        himg.symm ▸ (monicOfDegree_finite _).mem_toFinset.mpr hu_mem
      obtain ⟨⟨B, a₁, w⟩, hp, hpeq⟩ := Finset.mem_image.mp hu_in
      simp only [Finset.mem_product, Bfin, Afin, Wfin, Set.Finite.mem_toFinset] at hp
      exact ⟨B, hp.1, a₁, hp.2.1, w, hp.2.2, hpeq.symm⟩
    obtain ⟨B, hB, a₁, ha₁, w, hw, hu_eq⟩ := hex_tri
    have hB_eq : B = oddPart u := by
      have hodd4 : oddPart (fourPowComp w) = 0 := by
        ext j; rw [coeff_oddPart, coeff_fourPowComp_of_not_dvd _ (by omega), Polynomial.coeff_zero]
      rw [hu_eq, oddPart_add, oddPart_fibreRep', hodd4, add_zero]
    refine ⟨⟨⟨(b, d), B⟩, (a₁, w)⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, GoodIdx, BD_cop, Bfin, Afin, Wfin, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
      exact ⟨⟨⟨⟨hb_m, hd_m⟩, hcop⟩, hB, hB_eq ▸ hgood⟩, ha₁, hw⟩
    · dsimp only
      rw [← data.ha₀_def, ← data.hc₀_def, ← hu_eq, ← ha_eq, ← hc_eq]

set_option maxHeartbeats 4000000 in
/-- Exact reduction of `rawQuadSum` in Region 4C to `sum3Quads` by factoring `g = normalize (gcd b d) ∣ h`. -/
lemma rawQuadSum_eq_sum_gcd_bd {F : Type*} [Field F] [Fintype F]
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ} (hbd : d_b ≤ d_d) (hsum : d_b + d_d < n) :
    rawQuadSum F h n d_b d_d =
      ∑ g ∈ (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b),
        ∑ q ∈ (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset,
          moebius q.1 * moebius q.2.2.1 := by
  let Gfin := (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b)
  let RHS_idx := Gfin.sigma fun g ↦
    (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset
  have hRHS_sig :
      (∑ g ∈ Gfin, ∑ q ∈ (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset,
          moebius q.1 * moebius q.2.2.1) =
      ∑ y ∈ RHS_idx, moebius y.2.1 * moebius y.2.2.2.1 := by
    simp only [RHS_idx, Finset.sum_sigma]
  rw [hRHS_sig]
  unfold rawQuadSum
  refine Finset.sum_nbij
    (fun q ↦ let g := normalize (EuclideanDomain.gcd q.2.1 q.2.2.2)
      ⟨g, (q.1, q.2.1 / g, q.2.2.1, q.2.2.2 / g)⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨a, b, c, d⟩ hq
    obtain ⟨ha, hb, hc, hd, heq⟩ := (rawQuads_finite F h n d_b d_d).mem_toFinset.mp hq
    set g := normalize (EuclideanDomain.gcd b d)
    have hgd_ne : EuclideanDomain.gcd b d ≠ 0 := fun h0 ↦ hb.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_mon : g.Monic := Polynomial.monic_normalize hgd_ne
    have hg_b : g ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_d : g ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hg_h : g ∣ h := by
      have h1 : g ∣ c * d - a * b := dvd_sub (dvd_mul_of_dvd_right hg_d c) (dvd_mul_of_dvd_right hg_b a)
      have h2 : c * d - a * b = h := by rw [← heq]; ring
      rwa [h2] at h1
    have hg_le_b : g.natDegree ≤ d_b := hb.2 ▸ Polynomial.natDegree_le_of_dvd hg_b hb.1.ne_zero
    have hb_eq : g * (b / g) = b := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_b
    have hd_eq : g * (d / g) = d := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_d
    have hh_eq : g * (h / g) = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_h
    have hb'_m : b / g ∈ monicOfDegree F (d_b - g.natDegree) :=
      ⟨monic_div_of_dvd hb.1 hg_mon hg_b, by rw [natDegree_div_of_dvd hb.1.ne_zero hg_mon.ne_zero hg_b, hb.2]⟩
    have hd'_m : d / g ∈ monicOfDegree F (d_d - g.natDegree) :=
      ⟨monic_div_of_dvd hd.1 hg_mon hg_d, by rw [natDegree_div_of_dvd hd.1.ne_zero hg_mon.ne_zero hg_d, hd.2]⟩
    have heq' : a * (b / g) + h / g = c * (d / g) := by
      apply mul_left_cancel₀ hg_mon.ne_zero
      calc g * (a * (b / g) + h / g) = a * (g * (b / g)) + g * (h / g) := by ring
        _ = a * b + h := by rw [hb_eq, hh_eq]
        _ = c * d := heq
        _ = c * (g * (d / g)) := by rw [hd_eq]
        _ = g * (c * (d / g)) := by ring
    have hcop : IsCoprime (b / g) (d / g) := by
      obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd b d)).symm
      refine ⟨EuclideanDomain.gcdA b d * (u : F[X]), EuclideanDomain.gcdB b d * (u : F[X]),
        mul_left_cancel₀ hg_mon.ne_zero ?_⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab b d
      calc g * (EuclideanDomain.gcdA b d * (u : F[X]) * (b / g) + EuclideanDomain.gcdB b d * (u : F[X]) * (d / g))
          = ((g * (b / g)) * EuclideanDomain.gcdA b d + (g * (d / g)) * EuclideanDomain.gcdB b d) * (u : F[X]) := by ring
        _ = (b * EuclideanDomain.gcdA b d + d * EuclideanDomain.gcdB b d) * (u : F[X]) := by rw [hb_eq, hd_eq]
        _ = EuclideanDomain.gcd b d * (u : F[X]) := by rw [← hab]
        _ = g := hu
        _ = g * 1 := (mul_one g).symm
    simp only [RHS_idx, Gfin, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨⟨(mem_monicDivisors hh).mpr ⟨hg_mon, hg_h⟩, hg_le_b⟩,
      ⟨ha.1, by rw [ha.2]; omega⟩, hb'_m, ⟨hc.1, by rw [hc.2]; omega⟩, hd'_m, heq', hcop⟩
  · rintro ⟨a₁, b₁, c₁, d₁⟩ h₁ ⟨a₂, b₂, c₂, d₂⟩ h₂ heq
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at h₁ h₂
    set g₁ := normalize (EuclideanDomain.gcd b₁ d₁)
    set g₂ := normalize (EuclideanDomain.gcd b₂ d₂)
    have hg₁_ne : g₁ ≠ 0 := (Polynomial.monic_normalize
      (fun h0 ↦ h₁.2.1.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)).ne_zero
    have hg₂_ne : g₂ ≠ 0 := (Polynomial.monic_normalize
      (fun h0 ↦ h₂.2.1.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)).ne_zero
    have hg_eq : g₁ = g₂ := (Sigma.mk.inj_iff.mp heq).1
    have hq_eq : (a₁, b₁ / g₁, c₁, d₁ / g₁) = (a₂, b₂ / g₂, c₂, d₂ / g₂) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hq_eq
    have hb'_eq : b₁ / g₁ = b₂ / g₂ := congrArg (fun p ↦ p.2.1) hq_eq
    have hc_eq : c₁ = c₂ := congrArg (fun p ↦ p.2.2.1) hq_eq
    have hd'_eq : d₁ / g₁ = d₂ / g₂ := congrArg (fun p ↦ p.2.2.2) hq_eq
    have hb_eq : b₁ = b₂ := by
      rw [← EuclideanDomain.mul_div_cancel' hg₁_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)),
        ← EuclideanDomain.mul_div_cancel' hg₂_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)),
        hb'_eq, hg_eq]
    have hd_eq : d₁ = d₂ := by
      rw [← EuclideanDomain.mul_div_cancel' hg₁_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)),
        ← EuclideanDomain.mul_div_cancel' hg₂_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)),
        hd'_eq, hg_eq]
    subst ha_eq hb_eq hc_eq hd_eq; rfl
  · rintro ⟨g, ⟨a, b', c, d'⟩⟩ hy
    simp only [Finset.mem_coe, RHS_idx, Gfin, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset] at hy
    obtain ⟨⟨hg_div, hg_le⟩, ha, hb', hc, hd', heq', hcop⟩ := hy
    obtain ⟨hg_mon, hg_h⟩ := (mem_monicDivisors hh).mp hg_div
    have hh_eq : g * (h / g) = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_h
    have hb_m : g * b' ∈ monicOfDegree F d_b :=
      ⟨hg_mon.mul hb'.1, by rw [Polynomial.natDegree_mul hg_mon.ne_zero hb'.1.ne_zero, hb'.2]; omega⟩
    have hd_m : g * d' ∈ monicOfDegree F d_d :=
      ⟨hg_mon.mul hd'.1, by rw [Polynomial.natDegree_mul hg_mon.ne_zero hd'.1.ne_zero, hd'.2]; omega⟩
    have heq_p : a * (g * b') + h = c * (g * d') := by
      calc a * (g * b') + h = g * (a * b' + h / g) := by rw [mul_add, hh_eq]; ring
        _ = g * (c * d') := by rw [heq']
        _ = c * (g * d') := by ring
    have hgcd_eq : normalize (EuclideanDomain.gcd (g * b') (g * d')) = g := by
      have hne : EuclideanDomain.gcd (g * b') (g * d') ≠ 0 :=
        fun h0 ↦ hb_m.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      refine Polynomial.eq_of_monic_of_associated (Polynomial.monic_normalize hne) hg_mon ?_
      refine (normalize_associated _).trans (associated_of_dvd_dvd ?_ ?_)
      · obtain ⟨u, v, huv⟩ := hcop
        have hd1 : EuclideanDomain.gcd (g * b') (g * d') ∣ u * (g * b') + v * (g * d') :=
          dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) u)
            (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) v)
        have heq1 : u * (g * b') + v * (g * d') = g * (u * b' + v * d') := by ring
        rwa [heq1, huv, mul_one] at hd1
      · exact EuclideanDomain.dvd_gcd (dvd_mul_right g b') (dvd_mul_right g d')
    refine ⟨(a, g * b', c, g * d'), ?_, ?_⟩
    · simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨⟨ha.1, by rw [ha.2]; omega⟩, hb_m, ⟨hc.1, by rw [hc.2]; omega⟩, hd_m, heq_p⟩
    · simp only [hgcd_eq, mul_div_cancel_left₀ _ hg_mon.ne_zero]

end ChowlaAndTwinPrimeOverFqT
end
