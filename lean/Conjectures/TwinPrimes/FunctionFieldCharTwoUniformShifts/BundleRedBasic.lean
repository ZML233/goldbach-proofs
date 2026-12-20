import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBStatements

/- RedBasic -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/SymmetricVaughan.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for the pinned compiler and library, with bounds uniform in the shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial



/-! ## §1. Monic divisors and fundamental polynomial arithmetic-function identities -/

section ArithmeticIdentities

variable {F : Type*} [Field F]

/-- The finite set of monic divisors of a nonzero polynomial `f : F[X]` (empty if `f = 0`). -/
noncomputable def monicDivisors (f : F[X]) : Finset F[X] :=
  if f = 0 then ∅ else ((normalizedFactors f).powerset.map Multiset.prod).toFinset

lemma monic_of_mem_normalizedFactors {f p : F[X]} (hp : p ∈ normalizedFactors f) : p.Monic := by
  rw [← normalize_normalized_factor p hp]
  exact Polynomial.monic_normalize (irreducible_of_normalized_factor p hp).ne_zero

lemma mem_primes_of_mem_normalizedFactors {f p : F[X]} (hp : p ∈ normalizedFactors f) :
    p ∈ primes F :=
  ⟨monic_of_mem_normalizedFactors hp, irreducible_of_normalized_factor p hp⟩

lemma mem_monicDivisors {f : F[X]} (hf : f ≠ 0) {d : F[X]} :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  simp only [monicDivisors, hf, ↓reduceIte, Multiset.mem_toFinset, Multiset.mem_map,
    Multiset.mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by simpa using Polynomial.monic_multiset_prod_of_monic s id fun p hp ↦
      monic_of_mem_normalizedFactors (Multiset.mem_of_le hs hp), ?_⟩
    have hdvd : s.prod ∣ (normalizedFactors f).prod := Multiset.prod_dvd_prod_of_le hs
    rw [prod_normalizedFactors_eq hf] at hdvd
    exact hdvd.trans (normalize_associated f).dvd
  · rintro ⟨hd_monic, hd_dvd⟩
    refine ⟨normalizedFactors d, ?_, ?_⟩
    · exact (dvd_iff_normalizedFactors_le_normalizedFactors hd_monic.ne_zero hf).mp hd_dvd
    · rw [prod_normalizedFactors_eq hd_monic.ne_zero, hd_monic.normalize_eq_self]

lemma mem_monicDivisors_of_monic {f : F[X]} (hf : f.Monic) {d : F[X]} :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f :=
  mem_monicDivisors hf.ne_zero

lemma monicDivisors_one : monicDivisors (1 : F[X]) = {1} := by
  ext d
  rw [mem_monicDivisors one_ne_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hd1⟩
    have hdeg : d.natDegree ≤ 0 := by
      simpa using Polynomial.natDegree_le_of_dvd hd1 one_ne_zero
    exact Polynomial.eq_one_of_monic_natDegree_zero hd (Nat.eq_zero_of_le_zero hdeg)
  · rintro rfl
    exact ⟨Polynomial.monic_one, dvd_refl 1⟩

lemma monic_div_of_dvd {f d : F[X]} (hf : f.Monic) (hd : d.Monic) (hdvd : d ∣ f) :
    (f / d).Monic := by
  have hmul : d * (f / d) = f := EuclideanDomain.mul_div_cancel' hd.ne_zero hdvd
  have hlc : d.leadingCoeff * (f / d).leadingCoeff = f.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_mul, hmul]
  rw [hd.leadingCoeff, one_mul, hf.leadingCoeff] at hlc
  exact hlc

lemma natDegree_div_of_dvd {f d : F[X]} (hf : f ≠ 0) (hd : d ≠ 0) (hdvd : d ∣ f) :
    (f / d).natDegree = f.natDegree - d.natDegree := by
  have hmul : d * (f / d) = f := EuclideanDomain.mul_div_cancel' hd hdvd
  have hne : f / d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hf hmul.symm
  have hdeg : d.natDegree + (f / d).natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_mul hd hne, hmul]
  omega

lemma monicDivisors_prime_pow {P : F[X]} (hP : P ∈ primes F) (e : ℕ) :
    monicDivisors (P ^ e) = (Finset.range (e + 1)).image (P ^ ·) := by
  ext d
  rw [mem_monicDivisors (hP.1.pow e).ne_zero, Finset.mem_image]
  constructor
  · rintro ⟨hd_monic, hd_dvd⟩
    obtain ⟨k, hke, hassoc⟩ := (dvd_prime_pow hP.2.prime e).mp hd_dvd
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hke), ?_⟩
    exact Polynomial.eq_of_monic_of_associated (hP.1.pow k) hd_monic hassoc.symm
  · rintro ⟨k, hk, rfl⟩
    exact ⟨hP.1.pow k, pow_dvd_pow P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩

lemma pow_injOn_primes {P : F[X]} (hP : P ∈ primes F) :
    Function.Injective (fun k : ℕ ↦ P ^ k) := by
  intro a b hab
  have hdeg : a * P.natDegree = b * P.natDegree := by
    simpa only [Polynomial.natDegree_pow] using congrArg Polynomial.natDegree hab
  exact Nat.eq_of_mul_eq_mul_right hP.2.natDegree_pos hdeg

lemma isCoprime_iff_isRelPrime_poly {a b : F[X]} : IsCoprime a b ↔ IsRelPrime a b := by
  refine ⟨IsCoprime.isRelPrime, fun h ↦ ?_⟩
  have hg : IsUnit (EuclideanDomain.gcd a b) :=
    h (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
  obtain ⟨u, hu⟩ := hg.exists_left_inv
  refine ⟨u * EuclideanDomain.gcdA a b, u * EuclideanDomain.gcdB a b, ?_⟩
  have hab := EuclideanDomain.gcd_eq_gcd_ab a b
  calc (u * EuclideanDomain.gcdA a b) * a + (u * EuclideanDomain.gcdB a b) * b
      = u * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by ring
    _ = u * EuclideanDomain.gcd a b := by rw [← hab]
    _ = 1 := hu

lemma isRelPrime_div_gcd {d a : F[X]} (ha : a ≠ 0) :
    IsRelPrime (d / normalize (EuclideanDomain.gcd d a))
      (a / normalize (EuclideanDomain.gcd d a)) := by
  set u := normalize (EuclideanDomain.gcd d a)
  have hgne : EuclideanDomain.gcd d a ≠ 0 := fun h0 ↦
    ha (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right d a))
  have hune : u ≠ 0 := by simpa [u] using hgne
  have hu_dvd_d : u ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left d a)
  have hu_dvd_a : u ∣ a := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right d a)
  intro x hxd hxa
  have huxd : u * x ∣ d := by
    rw [← EuclideanDomain.mul_div_cancel' hune hu_dvd_d]
    exact mul_dvd_mul_left u hxd
  have huxa : u * x ∣ a := by
    rw [← EuclideanDomain.mul_div_cancel' hune hu_dvd_a]
    exact mul_dvd_mul_left u hxa
  have hux_dvd_u : u * x ∣ u :=
    (EuclideanDomain.dvd_gcd huxd huxa).trans (normalize_associated _).symm.dvd
  obtain ⟨y, hy⟩ := hux_dvd_u
  have hxy : x * y = 1 := mul_left_cancel₀ hune (by rw [mul_one, ← mul_assoc, ← hy])
  exact isUnit_iff_exists_inv.mpr ⟨y, hxy⟩

lemma sum_monicDivisors_mul_of_isRelPrime {M : Type*} [AddCommMonoid M]
    {a b : F[X]} (ha : a.Monic) (hb : b.Monic) (hab : IsRelPrime a b)
    (g : F[X] → M) :
    ∑ d ∈ monicDivisors (a * b), g d =
      ∑ u ∈ monicDivisors a, ∑ v ∈ monicDivisors b, g (u * v) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun p : F[X] × F[X] ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro ⟨u, v⟩ hp
    rw [Finset.mem_product, mem_monicDivisors ha.ne_zero, mem_monicDivisors hb.ne_zero] at hp
    rw [mem_monicDivisors (ha.mul hb).ne_zero]
    exact ⟨hp.1.1.mul hp.2.1, mul_dvd_mul hp.1.2 hp.2.2⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_product, mem_monicDivisors ha.ne_zero,
      mem_monicDivisors hb.ne_zero] at h₁ h₂
    have hcop1 : IsRelPrime u₁ v₂ := (hab.of_dvd_left h₁.1.2).of_dvd_right h₂.2.2
    have hcop2 : IsRelPrime u₂ v₁ := (hab.of_dvd_left h₂.1.2).of_dvd_right h₁.2.2
    have hdvd1 : u₁ ∣ u₂ := hcop1.dvd_of_dvd_mul_right (hEq ▸ dvd_mul_right u₁ v₁)
    have hdvd2 : u₂ ∣ u₁ := hcop2.dvd_of_dvd_mul_right (hEq.symm ▸ dvd_mul_right u₂ v₂)
    have hu : u₁ = u₂ := Polynomial.eq_of_monic_of_associated h₁.1.1 h₂.1.1
      (associated_of_dvd_dvd hdvd1 hdvd2)
    subst hu
    have hv : v₁ = v₂ := mul_left_cancel₀ h₁.1.1.ne_zero hEq
    exact Prod.ext rfl hv
  · intro d hd
    rw [Finset.mem_coe, mem_monicDivisors (ha.mul hb).ne_zero] at hd
    let u := normalize (EuclideanDomain.gcd d a)
    let v := normalize (EuclideanDomain.gcd d b)
    have hda_ne : EuclideanDomain.gcd d a ≠ 0 := fun h0 ↦
      ha.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right d a))
    have hdb_ne : EuclideanDomain.gcd d b ≠ 0 := fun h0 ↦
      hb.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right d b))
    have hu_monic : u.Monic := Polynomial.monic_normalize hda_ne
    have hv_monic : v.Monic := Polynomial.monic_normalize hdb_ne
    have hu_dvd_d : u ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left d a)
    have hu_dvd_a : u ∣ a := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right d a)
    have hv_dvd_d : v ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left d b)
    have hv_dvd_b : v ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right d b)
    have huv_rel : IsRelPrime u v := (hab.of_dvd_left hu_dvd_a).of_dvd_right hv_dvd_b
    have huv_dvd_d : u * v ∣ d :=
      (isCoprime_iff_isRelPrime_poly.mpr huv_rel).mul_dvd hu_dvd_d hv_dvd_d
    have hd_dvd_uv : d ∣ u * v := by
      have ha_eq : u * (a / u) = a := EuclideanDomain.mul_div_cancel' hu_monic.ne_zero hu_dvd_a
      have hd_eq : u * (d / u) = d := EuclideanDomain.mul_div_cancel' hu_monic.ne_zero hu_dvd_d
      have hdiv_dvd : d / u ∣ (a / u) * b := by
        have h1 : u * (d / u) ∣ u * ((a / u) * b) := by
          rw [hd_eq, ← mul_assoc, ha_eq]
          exact hd.2
        exact (mul_dvd_mul_iff_left hu_monic.ne_zero).mp h1
      have hrel_du : IsRelPrime (d / u) (a / u) := isRelPrime_div_gcd ha.ne_zero
      have hdu_dvd_b : d / u ∣ b := hrel_du.dvd_of_dvd_mul_left hdiv_dvd
      have hdu_dvd_d : d / u ∣ d := ⟨u, by rw [mul_comm, hd_eq]⟩
      have hdu_dvd_v : d / u ∣ v :=
        (EuclideanDomain.dvd_gcd hdu_dvd_d hdu_dvd_b).trans (normalize_associated _).symm.dvd
      rw [← hd_eq]
      exact mul_dvd_mul_left u hdu_dvd_v
    refine ⟨(u, v), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product, mem_monicDivisors ha.ne_zero,
        mem_monicDivisors hb.ne_zero]
      exact ⟨⟨hu_monic, hu_dvd_a⟩, ⟨hv_monic, hv_dvd_b⟩⟩
    · exact Polynomial.eq_of_monic_of_associated (hu_monic.mul hv_monic) hd.1
        (associated_of_dvd_dvd huv_dvd_d hd_dvd_uv)

/-- Every monic polynomial `f ≠ 1` factors as `f = P ^ e * g` with `P ∈ primes F`, `1 ≤ e`,
`g.Monic`, `IsRelPrime (P ^ e) g`, and `g.natDegree < f.natDegree`. -/
lemma exists_prime_pow_mul_of_monic_ne_one {f : F[X]} (hf : f.Monic) (hf1 : f ≠ 1) :
    ∃ P ∈ primes F, ∃ e : ℕ, 1 ≤ e ∧ ∃ g : F[X],
      g.Monic ∧ IsRelPrime (P ^ e) g ∧ f = P ^ e * g ∧ g.natDegree < f.natDegree := by
  have hnf_ne : normalizedFactors f ≠ 0 := by
    intro h0
    have hprod := prod_normalizedFactors_eq hf.ne_zero
    rw [h0, Multiset.prod_zero, hf.normalize_eq_self] at hprod
    exact hf1 hprod.symm
  obtain ⟨P, hPmem⟩ := Multiset.exists_mem_of_ne_zero hnf_ne
  have hP : P ∈ primes F := mem_primes_of_mem_normalizedFactors hPmem
  set e := (normalizedFactors f).count P
  have he : 1 ≤ e := Multiset.count_pos.mpr hPmem
  have hPe_dvd : P ^ e ∣ f := by
    have hle : Multiset.replicate e P ≤ normalizedFactors f :=
      Multiset.le_count_iff_replicate_le.mp le_rfl
    have h1 : (Multiset.replicate e P).prod ∣ (normalizedFactors f).prod :=
      Multiset.prod_dvd_prod_of_le hle
    rw [Multiset.prod_replicate, prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self] at h1
    exact h1
  set g := f / P ^ e
  have hPe_monic : (P ^ e).Monic := hP.1.pow e
  have hg_monic : g.Monic := monic_div_of_dvd hf hPe_monic hPe_dvd
  have hfg : f = P ^ e * g := (EuclideanDomain.mul_div_cancel' hPe_monic.ne_zero hPe_dvd).symm
  have hP_ndvd_g : ¬ P ∣ g := by
    intro hPg
    have hPe1_dvd : P ^ (e + 1) ∣ f := by
      rw [hfg, pow_succ]
      exact mul_dvd_mul_left (P ^ e) hPg
    have hle : normalizedFactors (P ^ (e + 1)) ≤ normalizedFactors f :=
      (dvd_iff_normalizedFactors_le_normalizedFactors
        (hP.1.pow (e + 1)).ne_zero hf.ne_zero).mp hPe1_dvd
    have hcnt : (normalizedFactors (P ^ (e + 1))).count P ≤ e :=
      Multiset.count_le_of_le P hle
    have hnfP : normalizedFactors (P ^ (e + 1)) = Multiset.replicate (e + 1) P := by
      rw [normalizedFactors_pow, normalizedFactors_irreducible hP.2, hP.1.normalize_eq_self]
      simp [Multiset.nsmul_singleton]
    rw [hnfP, Multiset.count_replicate_self] at hcnt
    omega
  have hrel : IsRelPrime (P ^ e) g :=
    (hP.2.isRelPrime_iff_not_dvd.mpr hP_ndvd_g).pow_left
  have hdeg_lt : g.natDegree < f.natDegree := by
    have hdeg : f.natDegree = e * P.natDegree + g.natDegree := by
      rw [hfg, Polynomial.natDegree_mul hPe_monic.ne_zero hg_monic.ne_zero,
        Polynomial.natDegree_pow]
    have hpos : 0 < e * P.natDegree := Nat.mul_pos (by omega) hP.2.natDegree_pos
    omega
  exact ⟨P, hP, e, he, g, hg_monic, hrel, hfg, hdeg_lt⟩

lemma vonMangoldt_one : vonMangoldt (1 : F[X]) = 0 := by
  apply vonMangoldt_eq_zero
  rintro ⟨P, hP, m, hm, h1⟩
  have hdeg := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_one, Polynomial.natDegree_pow] at hdeg
  have hpos : 0 < m * P.natDegree := Nat.mul_pos (by omega) hP.2.natDegree_pos
  omega

/-- `∑_{d ∣ f, d monic} vonMangoldt(d) = deg(f)` for every monic `f : F[X]`. -/
theorem sum_vonMangoldt_monicDivisors {f : F[X]} (hf : f.Monic) :
    ∑ d ∈ monicDivisors f, vonMangoldt d = f.natDegree := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hf1 : f = 1
    · subst hf1
      rw [monicDivisors_one, Finset.sum_singleton, vonMangoldt_one, ← hn, Polynomial.natDegree_one]
    · obtain ⟨P, hP, e, he, g, hg_monic, hrel, rfl, hdeg_lt⟩ :=
        exists_prime_pow_mul_of_monic_ne_one hf hf1
      rw [sum_monicDivisors_mul_of_isRelPrime (hP.1.pow e) hg_monic hrel]
      have hPe_sum : ∑ u ∈ monicDivisors (P ^ e), vonMangoldt u = (P ^ e).natDegree := by
        rw [monicDivisors_prime_pow hP e,
          Finset.sum_image (fun _ _ _ _ h ↦ pow_injOn_primes hP h),
          Finset.sum_range_succ', pow_zero, vonMangoldt_one, add_zero]
        have hterm : ∀ k ∈ Finset.range e, vonMangoldt (P ^ (k + 1)) = P.natDegree :=
          fun k _ ↦ vonMangoldt_prime_pow hP (Nat.succ_le_succ (Nat.zero_le k))
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Polynomial.natDegree_pow]
      have hzero : ∀ u ∈ monicDivisors (P ^ e), ∀ v ∈ monicDivisors g,
          u ≠ 1 → v ≠ 1 → vonMangoldt (u * v) = 0 := by
        intro u hu v hv hu1 hv1
        rw [mem_monicDivisors (hP.1.pow e).ne_zero] at hu
        rw [mem_monicDivisors hg_monic.ne_zero] at hv
        apply vonMangoldt_eq_zero
        rintro ⟨Q, hQ, m, hm, huv⟩
        have hP_dvd_u : P ∣ u := by
          obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow hP.2.prime e).mp hu.2
          have hk0 : k ≠ 0 := by
            intro hk
            subst hk
            rw [pow_zero] at hassoc
            exact hu1 (Polynomial.eq_of_monic_of_associated hu.1 Polynomial.monic_one hassoc)
          exact (dvd_pow_self P hk0).trans hassoc.symm.dvd
        have hPQ : P = Q := by
          have hP_dvd_Qm : P ∣ Q ^ m := hP_dvd_u.trans ((dvd_mul_right u v).trans (dvd_of_eq huv))
          exact Polynomial.eq_of_monic_of_associated hP.1 hQ.1
            (hP.2.associated_of_dvd hQ.2 (hP.2.prime.dvd_of_dvd_pow hP_dvd_Qm))
        subst hPQ
        have hP_dvd_v : P ∣ v := by
          have hv_dvd_Pm : v ∣ P ^ m := (dvd_mul_left v u).trans (dvd_of_eq huv)
          obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow hP.2.prime m).mp hv_dvd_Pm
          have hk0 : k ≠ 0 := by
            intro hk
            subst hk
            rw [pow_zero] at hassoc
            exact hv1 (Polynomial.eq_of_monic_of_associated hv.1 Polynomial.monic_one hassoc)
          exact (dvd_pow_self P hk0).trans hassoc.symm.dvd
        have hP_dvd_Pe : P ∣ P ^ e := dvd_pow_self P (by omega)
        exact hP.2.not_isUnit (hrel hP_dvd_Pe (hP_dvd_v.trans hv.2))
      have h1Pe : (1 : F[X]) ∈ monicDivisors (P ^ e) := by
        rw [mem_monicDivisors (hP.1.pow e).ne_zero]; exact ⟨Polynomial.monic_one, one_dvd _⟩
      have h1g : (1 : F[X]) ∈ monicDivisors g := by
        rw [mem_monicDivisors hg_monic.ne_zero]; exact ⟨Polynomial.monic_one, one_dvd _⟩
      have hsplit : ∑ u ∈ monicDivisors (P ^ e), ∑ v ∈ monicDivisors g, vonMangoldt (u * v) =
          (∑ u ∈ monicDivisors (P ^ e), vonMangoldt u) + (∑ v ∈ monicDivisors g, vonMangoldt v) := by
        rw [← Finset.add_sum_erase _ _ h1Pe]
        simp only [one_mul]
        have hinner : ∀ u ∈ (monicDivisors (P ^ e)).erase 1,
            ∑ v ∈ monicDivisors g, vonMangoldt (u * v) = vonMangoldt u := by
          intro u hu
          rw [← Finset.add_sum_erase _ _ h1g, mul_one]
          have h0 : ∑ v ∈ (monicDivisors g).erase 1, vonMangoldt (u * v) = 0 :=
            Finset.sum_eq_zero fun v hv ↦
              hzero u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
                (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hv)
          rw [h0, add_zero]
        rw [Finset.sum_congr rfl hinner]
        have hPe_eq : ∑ u ∈ monicDivisors (P ^ e), vonMangoldt u =
            ∑ u ∈ (monicDivisors (P ^ e)).erase 1, vonMangoldt u := by
          rw [← Finset.add_sum_erase _ _ h1Pe, vonMangoldt_one, zero_add]
        rw [hPe_eq, add_comm]
      rw [hsplit, hPe_sum, ih g.natDegree (hn ▸ hdeg_lt) hg_monic rfl,
        ← Polynomial.natDegree_mul (hP.1.pow e).ne_zero hg_monic.ne_zero, hn]

/-- `∑_{d ∣ f, d monic} μ(d) = 1` if `f = 1` and `0` otherwise, for every monic `f : F[X]`. -/
theorem sum_moebius_monicDivisors {f : F[X]} (hf : f.Monic) :
    ∑ d ∈ monicDivisors f, moebius d = if f = 1 then 1 else 0 := by
  by_cases hf1 : f = 1
  · subst hf1
    simp [monicDivisors_one]
  · simp only [hf1, ↓reduceIte]
    obtain ⟨P, hP, e, he, g, hg_monic, hrel, rfl, _⟩ :=
      exists_prime_pow_mul_of_monic_ne_one hf hf1
    rw [sum_monicDivisors_mul_of_isRelPrime (hP.1.pow e) hg_monic hrel]
    have hmul : ∀ u ∈ monicDivisors (P ^ e), ∀ v ∈ monicDivisors g,
        moebius (u * v) = moebius u * moebius v := by
      intro u hu v hv
      rw [mem_monicDivisors (hP.1.pow e).ne_zero] at hu
      rw [mem_monicDivisors hg_monic.ne_zero] at hv
      exact ((hrel.of_dvd_left hu.2).of_dvd_right hv.2).moebius_mul
    have hfact : ∑ u ∈ monicDivisors (P ^ e), ∑ v ∈ monicDivisors g, moebius (u * v) =
        (∑ u ∈ monicDivisors (P ^ e), moebius u) * (∑ v ∈ monicDivisors g, moebius v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ hmul u hu v hv
    rw [hfact]
    have hPe_zero : ∑ u ∈ monicDivisors (P ^ e), moebius u = 0 := by
      rw [monicDivisors_prime_pow hP e,
        Finset.sum_image (fun _ _ _ _ h ↦ pow_injOn_primes hP h)]
      obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he
      rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one,
        moebius_one, hP.2.moebius_eq]
      have hrest : ∑ k ∈ Finset.range e', moebius (P ^ (k + 1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ moebius_of_not_squarefree fun hsq ↦ ?_
        have hP2 : P * P ∣ P ^ (k + 1 + 1) := by
          rw [← sq]
          exact pow_dvd_pow P (by omega)
        exact hP.2.not_isUnit (hsq P hP2)
      rw [hrest]
      ring
    rw [hPe_zero, zero_mul]

/-- Möbius inversion for the polynomial von Mangoldt function:
`vonMangoldt(f) = ∑_{a ∣ f, a monic} μ(a) deg(f / a)` for every monic `f : F[X]`. -/
theorem vonMangoldt_eq_sum_moebius_mul_natDegree {f : F[X]} (hf : f.Monic) :
    (vonMangoldt f : ℤ) = ∑ a ∈ monicDivisors f, moebius a * ((f / a).natDegree : ℤ) := by
  have h1 : ∑ a ∈ monicDivisors f, moebius a * ((f / a).natDegree : ℤ) =
      ∑ a ∈ monicDivisors f, ∑ c ∈ monicDivisors (f / a), moebius a * (vonMangoldt c : ℤ) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [mem_monicDivisors hf.ne_zero] at ha
    have hfa : (f / a).Monic := monic_div_of_dvd hf ha.1 ha.2
    rw [← sum_vonMangoldt_monicDivisors hfa, Nat.cast_sum, Finset.mul_sum]
  rw [h1]
  have hswap : ∑ a ∈ monicDivisors f, ∑ c ∈ monicDivisors (f / a), moebius a * (vonMangoldt c : ℤ) =
      ∑ c ∈ monicDivisors f, ∑ a ∈ monicDivisors (f / c), moebius a * (vonMangoldt c : ℤ) := by
    rw [← Finset.sum_sigma (monicDivisors f) (fun a ↦ monicDivisors (f / a))
        (fun p ↦ moebius p.1 * (vonMangoldt p.2 : ℤ)),
      ← Finset.sum_sigma (monicDivisors f) (fun c ↦ monicDivisors (f / c))
        (fun p ↦ moebius p.2 * (vonMangoldt p.1 : ℤ))]
    refine Finset.sum_nbij (fun p : Σ _ : F[X], F[X] ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨a, c⟩ hp
      simp only [Finset.mem_sigma] at hp ⊢
      obtain ⟨ha, hc⟩ := hp
      rw [mem_monicDivisors hf.ne_zero] at ha
      have hfa : (f / a).Monic := monic_div_of_dvd hf ha.1 ha.2
      rw [mem_monicDivisors hfa.ne_zero] at hc
      have hac : a * c ∣ f := by
        rw [← EuclideanDomain.mul_div_cancel' ha.1.ne_zero ha.2]
        exact mul_dvd_mul_left a hc.2
      have hc_dvd_f : c ∣ f := (dvd_mul_left c a).trans hac
      have hfc : (f / c).Monic := monic_div_of_dvd hf hc.1 hc_dvd_f
      refine ⟨(mem_monicDivisors hf.ne_zero).mpr ⟨hc.1, hc_dvd_f⟩,
        (mem_monicDivisors hfc.ne_zero).mpr ⟨ha.1, ?_⟩⟩
      have hmul : c * a ∣ c * (f / c) := by
        rw [mul_comm, EuclideanDomain.mul_div_cancel' hc.1.ne_zero hc_dvd_f]
        exact hac
      exact (mul_dvd_mul_iff_left hc.1.ne_zero).mp hmul
    · intro ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ hEq
      cases hEq
      rfl
    · intro ⟨c, a⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma] at hp
      obtain ⟨hc, ha⟩ := hp
      rw [mem_monicDivisors hf.ne_zero] at hc
      have hfc : (f / c).Monic := monic_div_of_dvd hf hc.1 hc.2
      rw [mem_monicDivisors hfc.ne_zero] at ha
      have hca : c * a ∣ f := by
        rw [← EuclideanDomain.mul_div_cancel' hc.1.ne_zero hc.2]
        exact mul_dvd_mul_left c ha.2
      have ha_dvd_f : a ∣ f := (dvd_mul_left a c).trans hca
      have hfa : (f / a).Monic := monic_div_of_dvd hf ha.1 ha_dvd_f
      refine ⟨⟨a, c⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨(mem_monicDivisors hf.ne_zero).mpr ⟨ha.1, ha_dvd_f⟩,
        (mem_monicDivisors hfa.ne_zero).mpr ⟨hc.1, ?_⟩⟩
      have hmul : a * c ∣ a * (f / a) := by
        rw [mul_comm, EuclideanDomain.mul_div_cancel' ha.1.ne_zero ha_dvd_f]
        exact hca
      exact (mul_dvd_mul_iff_left ha.1.ne_zero).mp hmul
  rw [hswap]
  have h2 : ∑ c ∈ monicDivisors f, ∑ a ∈ monicDivisors (f / c), moebius a * (vonMangoldt c : ℤ) =
      ∑ c ∈ monicDivisors f, if c = f then (vonMangoldt c : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [mem_monicDivisors hf.ne_zero] at hc
    have hfc : (f / c).Monic := monic_div_of_dvd hf hc.1 hc.2
    rw [← Finset.sum_mul, sum_moebius_monicDivisors hfc]
    have hiff : f / c = 1 ↔ c = f := by
      constructor
      · intro h1
        have := EuclideanDomain.mul_div_cancel' hc.1.ne_zero hc.2
        rwa [h1, mul_one] at this
      · rintro rfl
        exact EuclideanDomain.div_self hc.1.ne_zero
    by_cases hcf : c = f
    · subst hcf
      simp [EuclideanDomain.div_self hc.1.ne_zero]
    · have hne : f / c ≠ 1 := mt hiff.mp hcf
      simp [hcf, hne]
  rw [h2, Finset.sum_ite_eq']
  simp [(mem_monicDivisors hf.ne_zero).mpr ⟨hf, dvd_refl f⟩]

end ArithmeticIdentities

section ExactPNT

variable {F : Type*} [Field F] [Finite F]

lemma card_monicOfDegree_toFinset (n : ℕ) :
    (monicOfDegree_finite (F := F) n).toFinset.card = Nat.card F ^ n := by
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Set.ncard_def]
  exact card_monicOfDegree_eq n

/-- Convolution reindexing: summing `Φ a (f / a)` over `f ∈ ℳ_n` and `a ∈ monicDivisors f`
equals summing `Φ a b` over `k ≤ n`, `a ∈ ℳ_k`, `b ∈ ℳ_{n - k}`. -/
lemma sum_monicOfDegree_sum_monicDivisors {M : Type*} [AddCommMonoid M]
    (n : ℕ) (Φ : F[X] → F[X] → M) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      ∑ a ∈ monicDivisors f, Φ a (f / a) =
    ∑ k ∈ Finset.range (n + 1),
      ∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset,
        ∑ b ∈ (monicOfDegree_finite (F := F) (n - k)).toFinset, Φ a b := by
  rw [← Finset.sum_sigma ((monicOfDegree_finite (F := F) n).toFinset)
      (fun f ↦ monicDivisors f) (fun p ↦ Φ p.2 (p.1 / p.2))]
  have hrhs : ∑ k ∈ Finset.range (n + 1),
      ∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset,
        ∑ b ∈ (monicOfDegree_finite (F := F) (n - k)).toFinset, Φ a b =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun k ↦
        (monicOfDegree_finite (F := F) k).toFinset ×ˢ
          (monicOfDegree_finite (F := F) (n - k)).toFinset), Φ p.2.1 p.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product']
  rw [hrhs]
  refine Finset.sum_nbij
    (fun p : Σ _ : F[X], F[X] ↦ (⟨p.2.natDegree, (p.2, p.1 / p.2)⟩ : Σ _ : ℕ, F[X] × F[X]))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨f, a⟩ hp
    simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Finset.mem_range,
      Finset.mem_product] at hp ⊢
    obtain ⟨hf, ha⟩ := hp
    rw [mem_monicDivisors hf.1.ne_zero] at ha
    have hdeg_le : a.natDegree ≤ n := hf.2 ▸ Polynomial.natDegree_le_of_dvd ha.2 hf.1.ne_zero
    refine ⟨Nat.lt_succ_of_le hdeg_le, ⟨ha.1, rfl⟩,
      ⟨monic_div_of_dvd hf.1 ha.1 ha.2, ?_⟩⟩
    rw [natDegree_div_of_dvd hf.1.ne_zero ha.1.ne_zero ha.2, hf.2]
  · intro ⟨f₁, a₁⟩ h₁ ⟨f₂, a₂⟩ h₂ hEq
    simp only [Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset] at h₁ h₂
    have ha₁ := (mem_monicDivisors h₁.1.1.ne_zero).mp h₁.2
    have ha₂ := (mem_monicDivisors h₂.1.1.ne_zero).mp h₂.2
    have hEq2 : (a₁, f₁ / a₁) = (a₂, f₂ / a₂) := by
      simpa using (Sigma.mk.inj_iff.mp hEq).2
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hEq2
    have hdiv_eq : f₁ / a₁ = f₂ / a₂ := congrArg Prod.snd hEq2
    have hf_eq : f₁ = f₂ := by
      rw [← EuclideanDomain.mul_div_cancel' ha₁.1.ne_zero ha₁.2,
        ← EuclideanDomain.mul_div_cancel' ha₂.1.ne_zero ha₂.2, hdiv_eq, ha_eq]
    subst ha_eq hf_eq
    rfl
  · intro ⟨k, ⟨a, b⟩⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Set.Finite.mem_toFinset] at hp
    obtain ⟨hk, ha, hb⟩ := hp
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    have hab_mem : a * b ∈ monicOfDegree F n := by
      refine ⟨ha.1.mul hb.1, ?_⟩
      rw [Polynomial.natDegree_mul ha.1.ne_zero hb.1.ne_zero, ha.2, hb.2]
      omega
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset]
      exact ⟨hab_mem, (mem_monicDivisors hab_mem.1.ne_zero).mpr ⟨ha.1, dvd_mul_right a b⟩⟩
    · have hdiv : a * b / a = b :=
        mul_left_cancel₀ ha.1.ne_zero
          (EuclideanDomain.mul_div_cancel' ha.1.ne_zero (dvd_mul_right a b))
      refine Sigma.ext ha.2 ?_
      dsimp only
      rw [hdiv]

lemma sum_moebius_conv_monicOfDegree (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
        (Nat.card F : ℤ) ^ (n - k) =
    if n = 0 then 1 else 0 := by
  have h1 : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      (if f = 1 then (1 : ℤ) else 0) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
          (Nat.card F : ℤ) ^ (n - k) := by
    have hstep1 : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (if f = 1 then (1 : ℤ) else 0) =
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          ∑ a ∈ monicDivisors f, moebius a := by
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [Set.Finite.mem_toFinset] at hf
      exact (sum_moebius_monicDivisors hf.1).symm
    rw [hstep1, sum_monicOfDegree_sum_monicDivisors n (fun a _ ↦ moebius a)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset, Nat.cast_pow, mul_comm]
  rw [← h1, Finset.sum_ite_eq']
  have hmem : (1 : F[X]) ∈ (monicOfDegree_finite (F := F) n).toFinset ↔ n = 0 := by
    rw [Set.Finite.mem_toFinset]
    simp [monicOfDegree, Polynomial.monic_one, eq_comm]
  by_cases hn : n = 0
  · subst hn
    simp [monicOfDegree, Polynomial.monic_one]
  · simp [hn, mt hmem.mp hn]

/-- Exact Möbius cancellation over `ℳ_n`:
`∑_{f ∈ ℳ_n} μ(f) = 1` for `n = 0`, `-|F|` for `n = 1`, and `0` for `n ≥ 2`. -/
theorem sum_moebius_monicOfDegree (n : ℕ) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, moebius f =
      if n = 0 then 1 else if n = 1 then -(Nat.card F : ℤ) else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hconv := sum_moebius_conv_monicOfDegree (F := F) n
    match n with
    | 0 =>
      simpa using hconv
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hconv
      have h0 : ∑ f ∈ (monicOfDegree_finite (F := F) 0).toFinset, moebius f = 1 := by
        simpa using ih 0 (by omega)
      simp only [Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one, h0, one_mul,
        one_ne_zero, ↓reduceIte] at hconv ⊢
      linarith
    | m + 2 =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hconv
      have hinit : ∑ k ∈ Finset.range (m + 2),
          (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
            (Nat.card F : ℤ) ^ (m + 2 - k) = 0 := by
        have hterm : ∀ k ∈ Finset.range (m + 2),
            (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
              (Nat.card F : ℤ) ^ (m + 2 - k) =
            (if k = 0 then (Nat.card F : ℤ) ^ (m + 2)
             else if k = 1 then -((Nat.card F : ℤ) ^ (m + 2)) else 0) := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [ih k (by omega)]
          split_ifs with h0 h1
          · subst h0; simp
          · subst h1
            have hexp : m + 2 - 1 = m + 1 := by omega
            rw [hexp, neg_mul, ← pow_succ']
          · simp
        rw [Finset.sum_congr rfl hterm]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ k ∈ Finset.range m,
            (if k + 1 + 1 = 0 then (Nat.card F : ℤ) ^ (m + 2)
             else if k + 1 + 1 = 1 then -((Nat.card F : ℤ) ^ (m + 2)) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp
        rw [hrest]
        simp
      rw [hinit, zero_add] at hconv
      simpa using hconv

/-- Exact polynomial Prime Number Theorem:
`∑_{f ∈ ℳ_n} vonMangoldt(f) = |F| ^ n` for every `n ≥ 1`. -/
theorem sum_vonMangoldt_monicOfDegree (n : ℕ) (hn : 1 ≤ n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, (vonMangoldt f : ℤ) = (Nat.card F : ℤ) ^ n := by
  have h1 : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, (vonMangoldt f : ℤ) =
      ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        ∑ a ∈ monicDivisors f, moebius a * ((f / a).natDegree : ℤ) := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [Set.Finite.mem_toFinset] at hf
    exact vonMangoldt_eq_sum_moebius_mul_natDegree hf.1
  rw [h1, sum_monicOfDegree_sum_monicDivisors n (fun a b ↦ moebius a * (b.natDegree : ℤ))]
  have h2 : ∑ k ∈ Finset.range (n + 1),
      ∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset,
        ∑ b ∈ (monicOfDegree_finite (F := F) (n - k)).toFinset,
          moebius a * (b.natDegree : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
          (((n - k : ℕ) : ℤ) * (Nat.card F : ℤ) ^ (n - k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hb : ∀ b ∈ (monicOfDegree_finite (F := F) (n - k)).toFinset,
        moebius a * (b.natDegree : ℤ) = moebius a * ((n - k : ℕ) : ℤ) := by
      intro b hb
      rw [Set.Finite.mem_toFinset] at hb
      rw [hb.2]
    rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
      Nat.cast_pow]
    ring
  rw [h2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range m,
      (∑ a ∈ (monicOfDegree_finite (F := F) (k + 1 + 1)).toFinset, moebius a) *
        (((m + 1 - (k + 1 + 1) : ℕ) : ℤ) * (Nat.card F : ℤ) ^ (m + 1 - (k + 1 + 1))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sum_moebius_monicOfDegree]
    simp
  rw [hrest, zero_add, sum_moebius_monicOfDegree 1, sum_moebius_monicOfDegree 0]
  simp only [Nat.sub_zero, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, one_mul]
  have hpow : (Nat.card F : ℤ) ^ (m + 1) = (Nat.card F : ℤ) * (Nat.card F : ℤ) ^ m := pow_succ' _ _
  rw [hpow]
  push_cast
  ring

end ExactPNT

/-! ## §2. Symmetric Vaughan decomposition at cutoff `L` -/

section SymmetricVaughan

variable {F : Type*} [Field F]

/-- Low-divisor part `vonMangoldt_{≤ L}(f) = ∑_{a ∣ f, deg a ≤ L} μ(a) deg(f / a)` of `vonMangoldt(f)`. -/
noncomputable def vonMangoldtLe (L : ℕ) (f : F[X]) : ℤ :=
  ∑ a ∈ (monicDivisors f).filter (fun a ↦ a.natDegree ≤ L),
    moebius a * ((f / a).natDegree : ℤ)

/-- High-divisor part `vonMangoldt_{> L}(f) = ∑_{a ∣ f, deg a > L} μ(a) deg(f / a)` of `vonMangoldt(f)`. -/
noncomputable def vonMangoldtGt (L : ℕ) (f : F[X]) : ℤ :=
  ∑ a ∈ (monicDivisors f).filter (fun a ↦ L < a.natDegree),
    moebius a * ((f / a).natDegree : ℤ)

/-- For every monic `f : F[X]` and cutoff `L`, `vonMangoldt_{≤ L}(f) + vonMangoldt_{> L}(f) = vonMangoldt(f)`. -/
theorem vonMangoldtLe_add_gt {f : F[X]} (hf : f.Monic) (L : ℕ) :
    vonMangoldtLe L f + vonMangoldtGt L f = (vonMangoldt f : ℤ) := by
  rw [vonMangoldtLe, vonMangoldtGt, vonMangoldt_eq_sum_moebius_mul_natDegree hf]
  have hfilt : (monicDivisors f).filter (fun a ↦ L < a.natDegree) =
      (monicDivisors f).filter (fun a ↦ ¬ a.natDegree ≤ L) := by
    ext a
    simp [not_le]
  rw [hfilt, Finset.sum_filter_add_sum_filter_not]

lemma add_mem_monicOfDegree_aux {n : ℕ} {f h : F[X]} (hf : f ∈ monicOfDegree F n)
    (hh : h.degree < n) : f + h ∈ monicOfDegree F n := by
  have hdegf : f.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hf.1.ne_zero, hf.2]
  have hlt : h.degree < f.degree := by rwa [hdegf]
  refine ⟨hf.1.add_of_left hlt, ?_⟩
  have hdeg_add : (f + h).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hdegf]
  have hne : f + h ≠ 0 := (hf.1.add_of_left hlt).ne_zero
  have hnat : ((f + h).natDegree : WithBot ℕ) = (n : WithBot ℕ) := by
    rw [← Polynomial.degree_eq_natDegree hne, hdeg_add]
  exact WithBot.coe_injective hnat

variable [Finite F]

/-- **4-Term Symmetric Vaughan Identity**: for any `n L : ℕ` and `h : F[X]` with `h.degree < n`,
`∑ vonMangoldt(f) vonMangoldt(f + h) = T₁ + T₂ - T₃ + T₄`. -/
theorem symmetric_vaughan_identity (n L : ℕ) {h : F[X]} (hh : h.degree < n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, (vonMangoldt f : ℤ) * (vonMangoldt (f + h) : ℤ) =
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (vonMangoldt (f + h) : ℤ)) +
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (vonMangoldt f : ℤ) * vonMangoldtLe L (f + h)) -
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * vonMangoldtLe L (f + h)) +
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtGt L f * vonMangoldtGt L (f + h)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [Set.Finite.mem_toFinset] at hf
  have hfh : f + h ∈ monicOfDegree F n := add_mem_monicOfDegree_aux hf hh
  have h1 := (vonMangoldtLe_add_gt hf.1 L).symm
  have h2 := (vonMangoldtLe_add_gt hfh.1 L).symm
  rw [h1, h2]
  ring

/-- Region 4A of `T₄`: pairs `(a, c)` with `L < deg a`, `L < deg c`, and `deg a + deg c ≤ n`. -/
noncomputable def region4ATerm (L n : ℕ) (h : F[X]) : ℤ :=
  ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
    ∑ a ∈ (monicDivisors f).filter (fun a ↦ L < a.natDegree),
      ∑ c ∈ (monicDivisors (f + h)).filter
          (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
        moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ))

/-- Region 4B of `T₄`: pairs `(a, c)` with `L < deg a`, `L < deg c`, and `n < deg a + deg c`. -/
noncomputable def region4BTerm (L n : ℕ) (h : F[X]) : ℤ :=
  ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
    ∑ a ∈ (monicDivisors f).filter (fun a ↦ L < a.natDegree),
      ∑ c ∈ (monicDivisors (f + h)).filter
          (fun c ↦ L < c.natDegree ∧ n < a.natDegree + c.natDegree),
        moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ))

/-- Splitting `T₄ = region4ATerm + region4BTerm`. -/
theorem T4_eq_region4A_add_region4B (n L : ℕ) (h : F[X]) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      vonMangoldtGt L f * vonMangoldtGt L (f + h) =
    region4ATerm (F := F) L n h + region4BTerm (F := F) L n h := by
  rw [region4ATerm, region4BTerm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [vonMangoldtGt, vonMangoldtGt, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  have hA : (monicDivisors (f + h)).filter
      (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n) =
      ((monicDivisors (f + h)).filter (fun c ↦ L < c.natDegree)).filter
        (fun c ↦ a.natDegree + c.natDegree ≤ n) := by
    ext c; simp [and_assoc]
  have hB : (monicDivisors (f + h)).filter
      (fun c ↦ L < c.natDegree ∧ n < a.natDegree + c.natDegree) =
      ((monicDivisors (f + h)).filter (fun c ↦ L < c.natDegree)).filter
        (fun c ↦ ¬ a.natDegree + c.natDegree ≤ n) := by
    ext c; simp [not_le, and_assoc]
  rw [hA, hB, Finset.sum_filter_add_sum_filter_not]

end SymmetricVaughan

/-! ## §3. Polynomial Euler totient and exact CRT counting -/

section TotientAndCRT

variable {F : Type*} [Field F] [Finite F]

/-- Euler's polynomial totient `φ(a) = |(F[X] / (a))ˣ|`. -/
noncomputable def polyTotient (a : F[X]) : ℕ :=
  Nat.card (F[X] ⧸ Ideal.span {a})ˣ

lemma finite_quotient_span {a : F[X]} (ha : a ≠ 0) :
    Finite (F[X] ⧸ Ideal.span {a}) :=
  have : FiniteDimensional F (F[X] ⧸ Ideal.span {a}) := (AdjoinRoot.powerBasis ha).finite
  Module.finite_of_finite F

lemma polyTotient_pos {a : F[X]} (ha : a ≠ 0) : 0 < polyTotient a := by
  have : Finite (F[X] ⧸ Ideal.span {a}) := finite_quotient_span ha
  exact Nat.card_pos

omit [Finite F] in
lemma polyTotient_one : polyTotient (1 : F[X]) = 1 := by
  unfold polyTotient
  have htop : Ideal.span {(1 : F[X])} = ⊤ := Ideal.span_singleton_one
  rw [htop]
  have : Subsingleton (F[X] ⧸ (⊤ : Ideal F[X])) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_unique

lemma polyTotient_prime {P : F[X]} (hP : P ∈ primes F) :
    polyTotient P = Nat.card F ^ P.natDegree - 1 := by
  unfold polyTotient
  have : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP.2
  have : Finite (F[X] ⧸ Ideal.span {P}) := finite_quotient_span hP.1.ne_zero
  let : Field (F[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
  let : Fintype (F[X] ⧸ Ideal.span {P}) := Fintype.ofFinite (F[X] ⧸ Ideal.span {P})
  have hcard_units : Nat.card (F[X] ⧸ Ideal.span {P})ˣ =
      Nat.card (F[X] ⧸ Ideal.span {P}) - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hcard_units]
  have hq : Nat.card (F[X] ⧸ Ideal.span {P}) = (Ideal.span {P}).cardQuot := rfl
  rw [hq, cardQuot_span_eq_pow_natDegree hP.1.ne_zero]

omit [Finite F] in
lemma polyTotient_mul_of_isCoprime {a b : F[X]} (hab : IsCoprime a b) :
    polyTotient (a * b) = polyTotient a * polyTotient b := by
  unfold polyTotient
  have hcop : IsCoprime (Ideal.span {a}) (Ideal.span {b}) := by
    rw [Ideal.isCoprime_iff_exists]
    obtain ⟨s, t, hst⟩ := hab
    exact ⟨s * a, Ideal.mem_span_singleton.mpr (dvd_mul_left a s),
      t * b, Ideal.mem_span_singleton.mpr (dvd_mul_left b t), hst⟩
  have hspan : Ideal.span {a * b} = Ideal.span {a} ⊓ Ideal.span {b} := by
    rw [← Ideal.span_singleton_mul_span_singleton, Ideal.mul_eq_inf_of_isCoprime hcop]
  rw [hspan]
  let e1 : (F[X] ⧸ (Ideal.span {a} ⊓ Ideal.span {b})) ≃+*
      (F[X] ⧸ Ideal.span {a}) × (F[X] ⧸ Ideal.span {b}) :=
    Ideal.quotientInfEquivQuotientProd (Ideal.span {a}) (Ideal.span {b}) hcop
  let e : (F[X] ⧸ (Ideal.span {a} ⊓ Ideal.span {b}))ˣ ≃*
      (F[X] ⧸ Ideal.span {a})ˣ × (F[X] ⧸ Ideal.span {b})ˣ :=
    (Units.mapEquiv e1.toMulEquiv).trans MulEquiv.prodUnits
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]

lemma polyTotient_prod_primes (s : Finset (primes F)) :
    polyTotient (∏ P ∈ s, (P : F[X])) =
      ∏ P ∈ s, (Nat.card F ^ (P : F[X]).natDegree - 1) := by
  induction s using Finset.induction_on with
  | empty => simp [polyTotient_one]
  | insert Q s hQ ih =>
    have hrel : IsRelPrime (Q : F[X]) (∏ P ∈ s, (P : F[X])) := by
      refine Q.2.2.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hQ ?_
      obtain ⟨P, hPs, hQP⟩ := Q.2.2.prime.exists_mem_finset_dvd hdvd
      have hEq : (Q : F[X]) = P :=
        Polynomial.eq_of_monic_of_associated Q.2.1 P.2.1 (Q.2.2.associated_of_dvd P.2.2 hQP)
      rwa [Subtype.ext hEq]
    rw [Finset.prod_insert hQ, Finset.prod_insert hQ,
      polyTotient_mul_of_isCoprime (isCoprime_iff_isRelPrime_poly.mpr hrel),
      polyTotient_prime Q.2, ih]

/-- **Exact CRT counting lemma**: for monic `a, c : F[X]` with `a.natDegree + c.natDegree ≤ n`
and any `h : F[X]`, the number of `f ∈ ℳ_n` with `a ∣ f` and `c ∣ (f + h)` is
`|F| ^ (n - deg a - deg c + deg(gcd(a, c)))` if `gcd(a, c) ∣ h` and `0` otherwise. -/
theorem card_monic_dvd_and_add_dvd {n : ℕ} {a c h : F[X]}
    (ha : a.Monic) (hc : c.Monic) (hdeg : a.natDegree + c.natDegree ≤ n) :
    Set.ncard {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} =
      if EuclideanDomain.gcd a c ∣ h then
        Nat.card F ^ (n - a.natDegree - c.natDegree + (EuclideanDomain.gcd a c).natDegree)
      else 0 := by
  set g₀ := EuclideanDomain.gcd a c
  set g := normalize g₀
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦
    ha.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a c))
  have hg_monic : g.Monic := Polynomial.monic_normalize hg₀_ne
  have hg_assoc : Associated g g₀ := normalize_associated g₀
  have hg_dvd_a : g ∣ a := hg_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left a c)
  have hg_dvd_c : g ∣ c := hg_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right a c)
  have hg_natDeg : g.natDegree = g₀.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd hg_assoc.dvd hg₀_ne)
      (Polynomial.natDegree_le_of_dvd hg_assoc.symm.dvd hg_monic.ne_zero)
  by_cases hgh : g₀ ∣ h
  · simp only [hgh, ↓reduceIte]
    have hg_dvd_h : g ∣ h := hg_assoc.dvd.trans hgh
    set a' := a / g
    set c' := c / g
    set h' := h / g
    have ha'_monic : a'.Monic := monic_div_of_dvd ha hg_monic hg_dvd_a
    have hc'_monic : c'.Monic := monic_div_of_dvd hc hg_monic hg_dvd_c
    have ha_eq : g * a' = a := EuclideanDomain.mul_div_cancel' hg_monic.ne_zero hg_dvd_a
    have hc_eq : g * c' = c := EuclideanDomain.mul_div_cancel' hg_monic.ne_zero hg_dvd_c
    have hh_eq : g * h' = h := EuclideanDomain.mul_div_cancel' hg_monic.ne_zero hg_dvd_h
    have hcop : IsCoprime a' c' :=
      isCoprime_iff_isRelPrime_poly.mpr (isRelPrime_div_gcd hc.ne_zero)
    obtain ⟨s, t, hst⟩ := hcop
    set m := a * c'
    have hm_monic : m.Monic := ha.mul hc'_monic
    have hm_deg : m.natDegree = a.natDegree + c.natDegree - g₀.natDegree := by
      rw [Polynomial.natDegree_mul ha.ne_zero hc'_monic.ne_zero,
        natDegree_div_of_dvd hc.ne_zero hg_monic.ne_zero hg_dvd_c, hg_natDeg]
      have hgc_le : g₀.natDegree ≤ c.natDegree :=
        Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right a c) hc.ne_zero
      omega
    have hm_le_n : m.natDegree ≤ n := by omega
    have hexp_eq : n - m.natDegree = n - a.natDegree - c.natDegree + g₀.natDegree := by
      have hgc_le : g₀.natDegree ≤ c.natDegree :=
        Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right a c) hc.ne_zero
      omega
    set u₀ := (- (s * h')) %ₘ c'
    set r := a * u₀
    have hr_deg_lt : r.degree < m.degree := by
      by_cases hu₀ : u₀ = 0
      · rw [show r = 0 by simp [r, hu₀], Polynomial.degree_zero,
          Polynomial.degree_eq_natDegree hm_monic.ne_zero]
        exact WithBot.bot_lt_coe _
      · have hmod : u₀.degree < c'.degree := Polynomial.degree_modByMonic_lt _ hc'_monic
        rw [Polynomial.degree_mul, Polynomial.degree_mul]
        rw [Polynomial.degree_eq_natDegree ha.ne_zero]
        exact WithBot.add_lt_add_left WithBot.coe_ne_bot hmod
    have hr_lt_n : r.degree < (n : WithBot ℕ) :=
      hr_deg_lt.trans_le (by
        rw [Polynomial.degree_eq_natDegree hm_monic.ne_zero]
        exact_mod_cast hm_le_n)
    have hset_eq : {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} =
        (fun q ↦ r + m * q) '' monicOfDegree F (n - m.natDegree) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hfM, haf, hcfh⟩
        obtain ⟨u, rfl⟩ := haf
        have hc'_dvd : c' ∣ a' * u + h' := by
          have h1 : g * c' ∣ g * (a' * u + h') := by
            rw [hc_eq, mul_add, ← mul_assoc, ha_eq, hh_eq]
            exact hcfh
          exact (mul_dvd_mul_iff_left hg_monic.ne_zero).mp h1
        have hc'_dvd_u : c' ∣ u - u₀ := by
          have h1 : c' ∣ s * (a' * u + h') := dvd_mul_of_dvd_right hc'_dvd s
          have h2 : s * (a' * u + h') = (1 - t * c') * u + s * h' := by
            linear_combination u * hst
          have h3 : c' ∣ u + s * h' := by
            have : u + s * h' = s * (a' * u + h') + c' * (t * u) := by
              rw [h2]; ring
            rw [this]
            exact dvd_add h1 (dvd_mul_right c' _)
          have hmod_eq : u₀ + c' * ((-(s * h')) /ₘ c') = -(s * h') :=
            Polynomial.modByMonic_add_div (-(s * h')) c'
          have h4 : u - u₀ = (u + s * h') + c' * ((-(s * h')) /ₘ c') := by
            linear_combination -hmod_eq
          rw [h4]
          exact dvd_add h3 (dvd_mul_right c' _)
        obtain ⟨q, hq⟩ := hc'_dvd_u
        have hfeq : a * u = r + m * q := by
          have hu : u = u₀ + c' * q := eq_add_of_sub_eq' hq
          rw [hu, mul_add, ← mul_assoc]
        have hmq_eq : m * q = a * u - r := by
          rw [hfeq]; ring
        have hmq_monic : (m * q).Monic := by
          rw [hmq_eq, sub_eq_add_neg]
          have hneg : (-r).degree < (a * u).degree := by
            rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hfM.1.ne_zero, hfM.2]
            exact hr_lt_n
          exact hfM.1.add_of_left hneg
        have hmq_deg : (m * q).natDegree = n := by
          rw [hmq_eq, sub_eq_add_neg]
          have hneg : (-r).degree < (a * u).degree := by
            rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hfM.1.ne_zero, hfM.2]
            exact hr_lt_n
          have hdeg_add : (a * u + -r).degree = (n : WithBot ℕ) := by
            rw [Polynomial.degree_add_eq_left_of_degree_lt hneg,
              Polynomial.degree_eq_natDegree hfM.1.ne_zero, hfM.2]
          exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_add
        have hq_ne : q ≠ 0 := by
          intro hq0
          rw [hq0, mul_zero] at hmq_monic
          exact hmq_monic.ne_zero rfl
        have hq_monic : q.Monic := by
          have hlc := Polynomial.leadingCoeff_mul m q
          rw [hm_monic.leadingCoeff, one_mul, hmq_monic.leadingCoeff] at hlc
          exact hlc.symm
        have hq_deg : q.natDegree = n - m.natDegree := by
          have := Polynomial.natDegree_mul hm_monic.ne_zero hq_ne
          omega
        exact ⟨q, ⟨hq_monic, hq_deg⟩, hfeq.symm⟩
      · rintro ⟨q, hqM, rfl⟩
        have hmq_monic : (m * q).Monic := hm_monic.mul hqM.1
        have hmq_deg : (m * q).natDegree = n := by
          rw [Polynomial.natDegree_mul hm_monic.ne_zero hqM.1.ne_zero, hqM.2]
          omega
        have hr_lt_mq : r.degree < (m * q).degree := by
          rw [Polynomial.degree_eq_natDegree hmq_monic.ne_zero, hmq_deg]
          exact hr_lt_n
        have hrf_monic : (r + m * q).Monic := by
          rw [add_comm]
          exact hmq_monic.add_of_left hr_lt_mq
        have hrf_deg : (r + m * q).natDegree = n := by
          have hdeg_add : (r + m * q).degree = (n : WithBot ℕ) := by
            rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt hr_lt_mq,
              Polynomial.degree_eq_natDegree hmq_monic.ne_zero, hmq_deg]
          exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_add
        refine ⟨⟨hrf_monic, hrf_deg⟩, ?_, ?_⟩
        · exact ⟨u₀ + c' * q, by simp [r, m, mul_add, mul_assoc]⟩
        · have hmod_eq : u₀ + c' * ((-(s * h')) /ₘ c') = -(s * h') :=
            Polynomial.modByMonic_add_div (-(s * h')) c'
          have ha'u0 : c' ∣ a' * u₀ + h' := by
            have : a' * u₀ + h' = c' * (t * h' - a' * ((-(s * h')) /ₘ c')) := by
              linear_combination a' * hmod_eq - h' * hst
            exact ⟨t * h' - a' * ((-(s * h')) /ₘ c'), this⟩
          have hc'_dvd : c' ∣ a' * (u₀ + c' * q) + h' := by
            have : a' * (u₀ + c' * q) + h' = (a' * u₀ + h') + c' * (a' * q) := by ring
            rw [this]
            exact dvd_add ha'u0 (dvd_mul_right c' _)
          have h1 : g * c' ∣ g * (a' * (u₀ + c' * q) + h') := mul_dvd_mul_left g hc'_dvd
          rw [hc_eq] at h1
          have h2 : g * (a' * (u₀ + c' * q) + h') = r + m * q + h := by
            calc g * (a' * (u₀ + c' * q) + h')
                = (g * a') * (u₀ + c' * q) + g * h' := by ring
              _ = a * (u₀ + c' * q) + h := by rw [ha_eq, hh_eq]
              _ = r + m * q + h := by simp [r, m, mul_add, mul_assoc]
          rwa [h2] at h1
    rw [hset_eq, Set.ncard_image_of_injective]
    · rw [← (monicOfDegree_finite (F := F) (n - m.natDegree)).coe_toFinset,
        Set.ncard_coe_finset, card_monicOfDegree_toFinset, hexp_eq]
    · intro q₁ q₂ hEq
      exact mul_left_cancel₀ hm_monic.ne_zero (add_left_cancel hEq)
  · simp only [hgh, ↓reduceIte]
    have hempty : {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ haf hcfh
      have h1 : g₀ ∣ f := (EuclideanDomain.gcd_dvd_left a c).trans haf
      have h2 : g₀ ∣ f + h := (EuclideanDomain.gcd_dvd_right a c).trans hcfh
      have h3 : g₀ ∣ h := by
        have := dvd_sub h2 h1
        simpa using this
      exact hgh h3
    rw [hempty, Set.ncard_empty]

/-- Exact CRT formula for `T₃` when `2 * L ≤ n` and `h.degree < n`. -/
theorem T3_eq_crt_sum {n L : ℕ} {h : F[X]} (hL : 2 * L ≤ n) (hh : h.degree < n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      vonMangoldtLe L f * vonMangoldtLe L (f + h) =
    ∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
      ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
      ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
        if EuclideanDomain.gcd a c ∣ h then
          moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ) *
            (Nat.card F : ℤ) ^ (n - da - dc + (EuclideanDomain.gcd a c).natDegree)
        else 0 := by
  set finM := (monicOfDegree_finite (F := F) n).toFinset
  have h1 : ∑ f ∈ finM, vonMangoldtLe L f * vonMangoldtLe L (f + h) =
      ∑ f ∈ finM,
        ∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
            if a ∣ f ∧ c ∣ (f + h) then
              moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
            else 0 := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfM : f ∈ monicOfDegree F n := (monicOfDegree_finite n).mem_toFinset.mp hf
    have hfhM : f + h ∈ monicOfDegree F n := add_mem_monicOfDegree_aux hfM hh
    have hle_eq : ∀ g ∈ monicOfDegree F n,
        vonMangoldtLe L g =
          ∑ d ∈ Finset.range (L + 1),
            ∑ a ∈ (monicOfDegree_finite (F := F) d).toFinset,
              if a ∣ g then moebius a * ((n - d : ℕ) : ℤ) else 0 := by
      intro g hg
      rw [vonMangoldtLe]
      have hfilt_eq : ∑ d ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) d).toFinset,
            (if a ∣ g then moebius a * ((n - d : ℕ) : ℤ) else 0) =
          ∑ d ∈ Finset.range (L + 1),
            ∑ a ∈ ((monicDivisors g).filter (fun a ↦ a.natDegree ≤ L)).filter
              (fun a ↦ a.natDegree = d),
              moebius a * ((g / a).natDegree : ℤ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        rw [← Finset.sum_filter (s := (monicOfDegree_finite (F := F) d).toFinset)
          (p := fun a ↦ a ∣ g)]
        refine Finset.sum_congr ?_ fun a ha ↦ ?_
        · ext a
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree,
            mem_monicDivisors hg.1.ne_zero]
          constructor
          · rintro ⟨⟨haM, had⟩, hadvd⟩
            exact ⟨⟨⟨haM, hadvd⟩, by omega⟩, had⟩
          · rintro ⟨⟨⟨haM, hadvd⟩, _⟩, had⟩
            exact ⟨⟨haM, had⟩, hadvd⟩
        · rw [Finset.mem_filter, Finset.mem_filter, mem_monicDivisors hg.1.ne_zero] at ha
          rw [natDegree_div_of_dvd hg.1.ne_zero ha.1.1.1.ne_zero ha.1.1.2, hg.2, ha.2]
      rw [hfilt_eq]
      exact (Finset.sum_fiberwise_of_maps_to (g := Polynomial.natDegree)
        (fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)) _).symm
    rw [hle_eq f hfM, hle_eq (f + h) hfhM]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun da _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dc _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases haf : a ∣ f <;> by_cases hcf : c ∣ f + h
    · simp only [haf, hcf, and_self, ↓reduceIte]; ring
    · simp [haf, hcf]
    · simp [haf, hcf]
    · simp [haf, hcf]
  rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun da hda ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dc hdc ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hda hdc
  rw [Set.Finite.mem_toFinset] at ha hc
  have hsum_f : ∑ f ∈ finM,
      (if a ∣ f ∧ c ∣ (f + h) then
        moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
      else 0) =
      moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ) *
        (Set.ncard {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcoe : (↑(finM.filter fun f ↦ a ∣ f ∧ c ∣ (f + h)) : Set F[X]) =
        {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} := by
      ext f
      simp [finM]
    rw [← hcoe, Set.ncard_coe_finset]
  have hdeg_le : a.natDegree + c.natDegree ≤ n := by
    have := ha.2; have := hc.2; omega
  rw [hsum_f, card_monic_dvd_and_add_dvd ha.1 hc.1 hdeg_le, ha.2, hc.2]
  split_ifs <;> simp

/-- Exact CRT formula for Region 4A (`L < deg a`, `L < deg c`, `deg a + deg c ≤ n`)
when `h.degree < n`. -/
theorem region4A_eq_crt_sum {n L : ℕ} {h : F[X]} (hh : h.degree < n) :
    region4ATerm (F := F) L n h =
    ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
      ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
      ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
        if EuclideanDomain.gcd a c ∣ h then
          moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ) *
            (Nat.card F : ℤ) ^ (n - da - dc + (EuclideanDomain.gcd a c).natDegree)
        else 0 := by
  set finM := (monicOfDegree_finite (F := F) n).toFinset
  have h1 : region4ATerm (F := F) L n h =
      ∑ f ∈ finM,
        ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
            if a ∣ f ∧ c ∣ (f + h) then
              moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
            else 0 := by
    rw [region4ATerm]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfM : f ∈ monicOfDegree F n := (monicOfDegree_finite n).mem_toFinset.mp hf
    have hfhM : f + h ∈ monicOfDegree F n := add_mem_monicOfDegree_aux hfM hh
    have hfib_a : ∑ a ∈ (monicDivisors f).filter (fun a ↦ L < a.natDegree),
        ∑ c ∈ (monicDivisors (f + h)).filter
            (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
          moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ)) =
        ∑ da ∈ Finset.Ioc L n,
          ∑ a ∈ ((monicDivisors f).filter (fun a ↦ L < a.natDegree)).filter
            (fun a ↦ a.natDegree = da),
            ∑ c ∈ (monicDivisors (f + h)).filter
                (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
              moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ)) :=
      (Finset.sum_fiberwise_of_maps_to (g := Polynomial.natDegree) (fun a ha ↦ by
        rw [Finset.mem_filter, mem_monicDivisors hfM.1.ne_zero] at ha
        exact Finset.mem_Ioc.mpr ⟨ha.2, hfM.2 ▸ Polynomial.natDegree_le_of_dvd ha.1.2 hfM.1.ne_zero⟩)
        _).symm
    rw [hfib_a]
    refine Finset.sum_congr rfl fun da hda ↦ ?_
    rw [Finset.mem_Ioc] at hda
    have ha_set : ((monicDivisors f).filter (fun a ↦ L < a.natDegree)).filter
        (fun a ↦ a.natDegree = da) =
        (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f) := by
      ext a
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree,
        mem_monicDivisors hfM.1.ne_zero]
      constructor
      · rintro ⟨⟨⟨haM, hadvd⟩, _⟩, had⟩; exact ⟨⟨haM, had⟩, hadvd⟩
      · rintro ⟨⟨haM, had⟩, hadvd⟩; exact ⟨⟨⟨haM, hadvd⟩, by omega⟩, had⟩
    rw [ha_set, Finset.sum_filter]
    have hinner : ∀ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
        (if a ∣ f then
          ∑ c ∈ (monicDivisors (f + h)).filter
              (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
            moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ))
        else 0) =
        ∑ dc ∈ Finset.Ioc L (n - da),
          ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
            if a ∣ f ∧ c ∣ (f + h) then
              moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
            else 0 := by
      intro a ha
      rw [Set.Finite.mem_toFinset] at ha
      have ha_deg : a.natDegree = da := ha.2
      by_cases haf : a ∣ f
      · simp only [haf, ↓reduceIte, true_and]
        have hfib_c : ∑ c ∈ (monicDivisors (f + h)).filter
              (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
            moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ)) =
            ∑ dc ∈ Finset.Ioc L (n - da),
              ∑ c ∈ ((monicDivisors (f + h)).filter
                (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n)).filter
                  (fun c ↦ c.natDegree = dc),
                moebius a * ((f / a).natDegree : ℤ) *
                  (moebius c * (((f + h) / c).natDegree : ℤ)) :=
          (Finset.sum_fiberwise_of_maps_to (g := Polynomial.natDegree) (fun c hc ↦ by
            rw [Finset.mem_filter] at hc
            rw [Finset.mem_Ioc]
            omega) _).symm
        rw [hfib_c]
        refine Finset.sum_congr rfl fun dc hdc ↦ ?_
        rw [Finset.mem_Ioc] at hdc
        have hc_set : ((monicDivisors (f + h)).filter
            (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n)).filter
              (fun c ↦ c.natDegree = dc) =
            (monicOfDegree_finite (F := F) dc).toFinset.filter (fun c ↦ c ∣ (f + h)) := by
          ext c
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree,
            mem_monicDivisors hfhM.1.ne_zero]
          constructor
          · rintro ⟨⟨⟨hcM, hcdvd⟩, _⟩, hcd⟩; exact ⟨⟨hcM, hcd⟩, hcdvd⟩
          · rintro ⟨⟨hcM, hcd⟩, hcdvd⟩; exact ⟨⟨⟨hcM, hcdvd⟩, by omega, by omega⟩, hcd⟩
        rw [hc_set, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Set.Finite.mem_toFinset] at hc
        split_ifs with hcfh
        · rw [natDegree_div_of_dvd hfM.1.ne_zero ha.1.ne_zero haf,
            natDegree_div_of_dvd hfhM.1.ne_zero hc.1.ne_zero hcfh, hfM.2, hfhM.2, ha.2, hc.2]
          ring
        · rfl
      · simp [haf]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun da hda ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dc hdc ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_Ioc] at hda hdc
  rw [Set.Finite.mem_toFinset] at ha hc
  have hsum_f : ∑ f ∈ finM,
      (if a ∣ f ∧ c ∣ (f + h) then
        moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
      else 0) =
      moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ) *
        (Set.ncard {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcoe : (↑(finM.filter fun f ↦ a ∣ f ∧ c ∣ (f + h)) : Set F[X]) =
        {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} := by
      ext f
      simp [finM]
    rw [← hcoe, Set.ncard_coe_finset]
  have hdeg_le : a.natDegree + c.natDegree ≤ n := by
    have := ha.2; have := hc.2; omega
  rw [hsum_f, card_monic_dvd_and_add_dvd ha.1 hc.1 hdeg_le, ha.2, hc.2]
  split_ifs <;> simp

end TotientAndCRT

end ChowlaAndTwinPrimeOverFqT
end
