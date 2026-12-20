import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.SplittingField.Construction
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBBerlekamp
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePolarMDS
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBPowerful
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeFrobenius
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeThreshold
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarHelpers

/- LargeBase -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/LargePrimeMeasure.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split modules, updated for the pinned library, and adapted for nonzero shifts of varying degree.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial

/-! ## §0. Shared polynomial, divisibility, and Ensemble-A counting helpers -/

section Helpers

variable {F : Type*} [Field F]

/-- Every element of `normalizedFactors B` lies in `primes F`. -/
lemma mem_primes_of_mem_nf {B Q : F[X]} (hQ : Q ∈ normalizedFactors B) :
    Q ∈ primes F := by
  refine ⟨?_, irreducible_of_normalized_factor Q hQ⟩
  rw [← normalize_normalized_factor Q hQ]
  exact Polynomial.monic_normalize (irreducible_of_normalized_factor Q hQ).ne_zero

/-- For a monic irreducible `Q ∈ primes F`, `normalizedFactors Q = {Q}`. -/
private lemma nf_of_mem_primes {Q : F[X]} (hQ : Q ∈ primes F) :
    normalizedFactors Q = {Q} := by
  rw [normalizedFactors_irreducible hQ.2, hQ.1.normalize_eq_self]

/-- For `Q ∈ primes F` and nonzero `B`, `Q ^ m ∣ B` iff `m ≤ (normalizedFactors B).count Q`. -/
private lemma pow_dvd_iff_le_count_nf {Q B : F[X]} (hQ : Q ∈ primes F) (hB : B ≠ 0) (m : ℕ) :
    Q ^ m ∣ B ↔ m ≤ (normalizedFactors B).count Q := by
  have hQpow : Q ^ m ≠ 0 := pow_ne_zero m hQ.1.ne_zero
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hQpow hB,
    normalizedFactors_pow, nf_of_mem_primes hQ, Multiset.nsmul_singleton, Multiset.le_iff_count]
  constructor
  · intro h
    simpa [Multiset.count_replicate_self] using h Q
  · intro hm R
    by_cases hRQ : R = Q
    · subst hRQ
      simpa [Multiset.count_replicate_self] using hm
    · simp [Multiset.count_replicate, Ne.symm hRQ]

/-- For `Q ∈ primes F` and nonzero `B`, `Q ∣ B` iff `Q ∈ normalizedFactors B`. -/
lemma dvd_iff_mem_nf_of_mem_primes {Q B : F[X]} (hQ : Q ∈ primes F) (hB : B ≠ 0) :
    Q ∣ B ↔ Q ∈ normalizedFactors B := by
  have h := pow_dvd_iff_le_count_nf hQ hB 1
  rw [pow_one, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Multiset.count_pos] at h
  exact h

/-- `normalizedFactors` of a product of prime powers over `s ⊆ primes F`. -/
private lemma nf_prod_pow_primes {s : Finset F[X]} (hs : ∀ Q ∈ s, Q ∈ primes F) (e : F[X] → ℕ) :
    normalizedFactors (∏ Q ∈ s, Q ^ e Q) = ∑ Q ∈ s, Multiset.replicate (e Q) Q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert Q s hQs ih =>
    have hQ : Q ∈ primes F := hs Q (Finset.mem_insert_self Q s)
    have hs' : ∀ R ∈ s, R ∈ primes F := fun R hR ↦ hs R (Finset.mem_insert_of_mem hR)
    have h1 : Q ^ e Q ≠ 0 := pow_ne_zero _ hQ.1.ne_zero
    have h2 : (∏ R ∈ s, R ^ e R) ≠ 0 :=
      (Polynomial.monic_prod_of_monic s _ fun R hR ↦ (hs' R hR).1.pow _).ne_zero
    rw [Finset.prod_insert hQs, Finset.sum_insert hQs, normalizedFactors_mul h1 h2,
      normalizedFactors_pow, nf_of_mem_primes hQ, Multiset.nsmul_singleton, ih hs']

/-- Multiplicity of `R` in `∏ Q ∈ s, Q ^ e Q` for `s ⊆ primes F`. -/
private lemma count_nf_prod_pow_primes {s : Finset F[X]} (hs : ∀ Q ∈ s, Q ∈ primes F)
    (e : F[X] → ℕ) (R : F[X]) :
    (normalizedFactors (∏ Q ∈ s, Q ^ e Q)).count R = if R ∈ s then e R else 0 := by
  rw [nf_prod_pow_primes hs e]
  induction s using Finset.induction_on with
  | empty => simp
  | insert Q s hQs ih =>
    rw [Finset.sum_insert hQs, Multiset.count_add, ih (fun P hP ↦ hs P (Finset.mem_insert_of_mem hP))]
    by_cases hRQ : R = Q
    · subst hRQ
      simp [hQs, Multiset.count_replicate_self]
    · simp [hRQ, Ne.symm hRQ, Multiset.count_replicate]

/-- Every monic polynomial `M ∈ F[X]` factors as `M = g ^ 2 * M_til` with `g, M_til` monic,
`M_til` squarefree, and `g ^ 2 ∣ powPart M` (so `2 * g.natDegree ≤ (powPart M).natDegree`). -/
theorem exists_sq_mul_squarefree {M : F[X]} (hM : M.Monic) :
    ∃ g M_til : F[X], g.Monic ∧ M_til.Monic ∧ Squarefree M_til ∧
      M = g ^ 2 * M_til ∧ g ^ 2 ∣ powPart M ∧
      2 * g.natDegree + M_til.natDegree = M.natDegree ∧
      2 * g.natDegree ≤ (powPart M).natDegree := by
  let s := (normalizedFactors M).toFinset
  let e : F[X] → ℕ := fun Q ↦ (normalizedFactors M).count Q
  let g : F[X] := ∏ Q ∈ s, Q ^ (e Q / 2)
  let M_til : F[X] := ∏ Q ∈ s, Q ^ (e Q % 2)
  have hs_pr : ∀ Q ∈ s, Q ∈ primes F := fun Q hQ ↦
    mem_primes_of_mem_nf (Multiset.mem_toFinset.mp hQ)
  have hg : g.Monic := Polynomial.monic_prod_of_monic s _ fun Q hQ ↦ (hs_pr Q hQ).1.pow _
  have hMtil : M_til.Monic := Polynomial.monic_prod_of_monic s _ fun Q hQ ↦ (hs_pr Q hQ).1.pow _
  have hMtil_sqf : Squarefree M_til := by
    rw [squarefree_iff_nodup_normalizedFactors hMtil.ne_zero, Multiset.nodup_iff_count_le_one]
    intro R
    rw [count_nf_prod_pow_primes hs_pr (fun Q ↦ e Q % 2) R]
    split_ifs <;> omega
  have hMeq : M = g ^ 2 * M_til := by
    have hprod : M = ∏ Q ∈ s, Q ^ e Q := by
      rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hM.ne_zero, hM.normalize_eq_self]
    rw [hprod]
    simp only [g, M_til, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun Q _ ↦ ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hg2_dvd : g ^ 2 ∣ powPart M := by
    have hpow : powPart M = ∏ Q ∈ s.filter (fun Q ↦ 2 ≤ e Q), Q ^ e Q := rfl
    have hg2 : g ^ 2 = ∏ Q ∈ s.filter (fun Q ↦ 2 ≤ e Q), Q ^ (2 * (e Q / 2)) := by
      have hpow_g : g ^ 2 = ∏ Q ∈ s, Q ^ (2 * (e Q / 2)) := by
        simp only [g, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun Q _ ↦ ?_
        rw [← pow_mul, mul_comm]
      rw [hpow_g]
      symm
      refine Finset.prod_subset (Finset.filter_subset (fun Q ↦ 2 ≤ e Q) s) fun Q hQs hnot ↦ ?_
      have hlt : e Q < 2 := by
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨hQs, Nat.le_of_not_lt hge⟩)
      have hdiv0 : e Q / 2 = 0 := by omega
      simp [hdiv0]
    rw [hpow, hg2]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun Q _ ↦ ?_
    exact pow_dvd_pow Q (by omega)
  have hdeg_sum : 2 * g.natDegree + M_til.natDegree = M.natDegree := by
    have h1 : M.natDegree = (g ^ 2 * M_til).natDegree := congrArg Polynomial.natDegree hMeq
    rw [h1, Polynomial.natDegree_mul (hg.pow 2).ne_zero hMtil.ne_zero, Polynomial.natDegree_pow]
  have hdeg_le : 2 * g.natDegree ≤ (powPart M).natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hg2_dvd (powPart_monic M).ne_zero
    rwa [Polynomial.natDegree_pow] at h1
  exact ⟨g, M_til, hg, hMtil, hMtil_sqf, hMeq, hg2_dvd, hdeg_sum, hdeg_le⟩

/-- In a Euclidean domain, if `g ∣ b * v` with `g, b` nonzero, then `g` splits as `g = g₁ * g₂`
with `g₁, g₂` monic, `g₁ ∣ b`, and `g₂ ∣ v`. -/
lemma exists_monic_mul_dvd_of_dvd_mul {g b v : F[X]} (hg : g.Monic)
    (hdvd : g ∣ b * v) :
    ∃ g₁ g₂ : F[X], g₁.Monic ∧ g₂.Monic ∧ g = g₁ * g₂ ∧ g₁ ∣ b ∧ g₂ ∣ v := by
  set d := EuclideanDomain.gcd g b
  have hd_ne : d ≠ 0 := fun h0 ↦ hg.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  set g₁ := normalize d
  have hg₁_mon : g₁.Monic := Polynomial.monic_normalize hd_ne
  have hg₁_assoc : Associated g₁ d := normalize_associated d
  have hg₁_dvd_g : g₁ ∣ g := hg₁_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left g b)
  have hg₁_dvd_b : g₁ ∣ b := hg₁_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right g b)
  set g₂ := g / g₁
  set b' := b / g₁
  have hg_eq : g = g₁ * g₂ := (EuclideanDomain.mul_div_cancel' hg₁_mon.ne_zero hg₁_dvd_g).symm
  have hb_eq : b = g₁ * b' := (EuclideanDomain.mul_div_cancel' hg₁_mon.ne_zero hg₁_dvd_b).symm
  have hg₂_mon : g₂.Monic := by
    have hlc : g₁.leadingCoeff * g₂.leadingCoeff = g.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, ← hg_eq]
    rw [hg₁_mon.leadingCoeff, one_mul, hg.leadingCoeff] at hlc
    exact hlc
  obtain ⟨u, hu⟩ := hg₁_assoc.symm
  have hcop : IsCoprime g₂ b' := by
    refine ⟨EuclideanDomain.gcdA g b * (u : F[X]), EuclideanDomain.gcdB g b * (u : F[X]),
      mul_left_cancel₀ hg₁_mon.ne_zero ?_⟩
    have hab : d = g * EuclideanDomain.gcdA g b + b * EuclideanDomain.gcdB g b :=
      EuclideanDomain.gcd_eq_gcd_ab g b
    calc g₁ * (EuclideanDomain.gcdA g b * (u : F[X]) * g₂ +
          EuclideanDomain.gcdB g b * (u : F[X]) * b')
        = (g₁ * g₂ * EuclideanDomain.gcdA g b + g₁ * b' * EuclideanDomain.gcdB g b) *
            (u : F[X]) := by ring
      _ = (g * EuclideanDomain.gcdA g b + b * EuclideanDomain.gcdB g b) * (u : F[X]) := by
          rw [← hg_eq, ← hb_eq]
      _ = d * (u : F[X]) := by rw [← hab]
      _ = g₁ := hu
      _ = g₁ * 1 := (mul_one g₁).symm
  have hdvd' : g₁ * g₂ ∣ g₁ * (b' * v) := by
    rw [← hg_eq, ← mul_assoc, ← hb_eq]
    exact hdvd
  have hg₂_dvd_bv : g₂ ∣ b' * v := (mul_dvd_mul_iff_left hg₁_mon.ne_zero).mp hdvd'
  have hg₂_dvd_v : g₂ ∣ v := hcop.dvd_of_dvd_mul_left hg₂_dvd_bv
  exact ⟨g₁, g₂, hg₁_mon, hg₂_mon, hg_eq, hg₁_dvd_b, hg₂_dvd_v⟩

/-- Two coprime polynomials `A, B` obtained by dividing by `gcd`. -/
lemma isCoprime_div_gcd {A B : F[X]} (hA : A ≠ 0) :
    IsCoprime (A / EuclideanDomain.gcd A B) (B / EuclideanDomain.gcd A B) := by
  set g := EuclideanDomain.gcd A B
  have hg : g ≠ 0 := fun h0 ↦ hA (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hAeq : A = g * (A / g) :=
    (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left A B)).symm
  have hBeq : B = g * (B / g) :=
    (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right A B)).symm
  refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, mul_left_cancel₀ hg ?_⟩
  calc g * (EuclideanDomain.gcdA A B * (A / g) + EuclideanDomain.gcdB A B * (B / g))
      = g * (A / g) * EuclideanDomain.gcdA A B + g * (B / g) * EuclideanDomain.gcdB A B := by ring
    _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hAeq, ← hBeq]
    _ = g := (EuclideanDomain.gcd_eq_gcd_ab A B).symm
    _ = g * 1 := (mul_one g).symm

/-- For `P ∈ primes F` and any polynomial `A`, either `P ∣ A` or `IsCoprime P A`. -/
lemma dvd_or_isCoprime_of_mem_primes {P : F[X]} (hP : P ∈ primes F) (A : F[X]) :
    P ∣ A ∨ IsCoprime P A := by
  by_cases hd : P ∣ A
  · exact Or.inl hd
  · right
    set g := EuclideanDomain.gcd P A
    have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P A
    have hgA : g ∣ A := EuclideanDomain.gcd_dvd_right P A
    obtain ⟨c, hc⟩ := hgP
    rcases hP.2.isUnit_or_isUnit hc with hgu | hcu
    · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hgu
      refine ⟨EuclideanDomain.gcdA P A * u, EuclideanDomain.gcdB P A * u, ?_⟩
      have hab : g = P * EuclideanDomain.gcdA P A + A * EuclideanDomain.gcdB P A :=
        EuclideanDomain.gcd_eq_gcd_ab P A
      linear_combination u * hab.symm + hu
    · exfalso
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hcu
      have hPg : P ∣ g := ⟨v, by rw [hc, mul_assoc, hv, mul_one]⟩
      exact hd (hPg.trans hgA)

/-- If `P ∈ primes F` and `P.natDegree > h.natDegree` (`h ≠ 0`), then `IsCoprime P h`. -/
lemma isCoprime_of_mem_primes_natDegree_gt {P h : F[X]} (hP : P ∈ primes F) (hh : h ≠ 0)
    (hgt : h.natDegree < P.natDegree) : IsCoprime P h := by
  rcases dvd_or_isCoprime_of_mem_primes hP h with hd | hcop
  · exfalso
    have hle := Polynomial.natDegree_le_of_dvd hd hh
    omega
  · exact hcop

/-- **Greedy powerful sub-divisor lemma:** if `B` is powerful with `T ≤ B.natDegree` and every
monic irreducible divisor `P ∣ B` has `P.natDegree ≤ L`, then there exists a powerful divisor
`M ∣ B` with `T ≤ M.natDegree ≤ T + 3 * L`. -/
lemma exists_powerful_dvd_of_prime_deg_le {B : F[X]} (hB : IsPowerful B)
    (T L : ℕ) (hTB : T ≤ B.natDegree)
    (hL : ∀ P ∈ primes F, P ∣ B → P.natDegree ≤ L) :
    ∃ M : F[X], IsPowerful M ∧ M ∣ B ∧ T ≤ M.natDegree ∧ M.natDegree ≤ T + 3 * L := by
  -- Every integer `e ≥ 2` is a sum of `2`s and `3`s, so `B` is a product of `P ^ 2` and `P ^ 3`
  -- factors, each powerful of degree `≤ 3 * L`.
  have hlist_pow : ∀ l : List F[X], (∀ f ∈ l, IsPowerful f) → IsPowerful l.prod := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨Polynomial.monic_one, fun Q hQ hd ↦ False.elim (hQ.2.not_isUnit (isUnit_of_dvd_one hd))⟩
    | cons a tl iht =>
      intro hl
      have ha : IsPowerful a := hl a (List.mem_cons_self ..)
      have htl : IsPowerful tl.prod := iht fun g hg ↦ hl g (List.mem_cons_of_mem a hg)
      rw [List.prod_cons]
      refine ⟨ha.1.mul htl.1, fun Q hQ hd ↦ ?_⟩
      rcases hQ.2.prime.dvd_or_dvd hd with h1 | h2
      · exact (ha.2 Q hQ h1).trans (dvd_mul_right _ _)
      · exact (htl.2 Q hQ h2).trans (dvd_mul_left _ _)
  have hstep : ∀ (l : List F[X]),
      (∀ f ∈ l, IsPowerful f ∧ f.natDegree ≤ 3 * L) →
      T ≤ l.prod.natDegree →
      ∃ M : F[X], IsPowerful M ∧ M ∣ l.prod ∧ T ≤ M.natDegree ∧ M.natDegree ≤ T + 3 * L := by
    intro l
    induction l with
    | nil =>
      intro _ hT0
      simp only [List.prod_nil, Polynomial.natDegree_one] at hT0
      refine ⟨1, ⟨Polynomial.monic_one, fun Q hQ hd ↦ False.elim (hQ.2.not_isUnit (isUnit_of_dvd_one hd))⟩,
        dvd_refl 1, by simpa using hT0, by simp⟩
    | cons f rest ih =>
      intro hl hTprod
      have hf : IsPowerful f ∧ f.natDegree ≤ 3 * L := hl f (List.mem_cons_self ..)
      have hrest : ∀ g ∈ rest, IsPowerful g ∧ g.natDegree ≤ 3 * L :=
        fun g hg ↦ hl g (List.mem_cons_of_mem f hg)
      have hrest_pow : IsPowerful rest.prod := hlist_pow rest fun g hg ↦ (hrest g hg).1
      by_cases hTr : T ≤ rest.prod.natDegree
      · obtain ⟨M, hMp, hMd, hMT, hMhi⟩ := ih hrest hTr
        exact ⟨M, hMp, hMd.trans (dvd_mul_left rest.prod f), hMT, hMhi⟩
      · have hdeg_mul : (f * rest.prod).natDegree = f.natDegree + rest.prod.natDegree :=
          Polynomial.natDegree_mul hf.1.1.ne_zero hrest_pow.1.ne_zero
        have hcons_pow : IsPowerful (f * rest.prod) := by
          refine ⟨hf.1.1.mul hrest_pow.1, fun Q hQ hd ↦ ?_⟩
          rcases hQ.2.prime.dvd_or_dvd hd with h1 | h2
          · exact (hf.1.2 Q hQ h1).trans (dvd_mul_right _ _)
          · exact (hrest_pow.2 Q hQ h2).trans (dvd_mul_left _ _)
        refine ⟨f * rest.prod, hcons_pow, dvd_refl _, by simpa using hTprod, ?_⟩
        omega
  -- Express `B` as a list product of `P ^ 2` and `P ^ 3` factors.
  have hpow_list : ∀ (P : F[X]) (e : ℕ), P ∈ primes F → P.natDegree ≤ L → 2 ≤ e →
      ∃ l : List F[X], l.prod = P ^ e ∧ ∀ f ∈ l, IsPowerful f ∧ f.natDegree ≤ 3 * L := by
    intro P e hP hPL he
    have hPpow : ∀ k : ℕ, 2 ≤ k → IsPowerful (P ^ k) := fun k hk ↦ by
      refine ⟨hP.1.pow k, fun Q hQ hd ↦ ?_⟩
      have hQP : Q = P := Polynomial.eq_of_monic_of_associated hQ.1 hP.1
        (hQ.2.associated_of_dvd hP.2 (hQ.2.prime.dvd_of_dvd_pow hd))
      subst hQP
      exact pow_dvd_pow Q hk
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨List.replicate k (P ^ 2), ?_, ?_⟩
      · rw [List.prod_replicate, ← pow_mul]
        congr 1; omega
      · intro f hf
        rcases List.mem_replicate.mp hf with ⟨_, rfl⟩
        exact ⟨hPpow 2 le_rfl, by rw [Polynomial.natDegree_pow]; omega⟩
    · have hk1 : 1 ≤ k := by omega
      refine ⟨(P ^ 3) :: List.replicate (k - 1) (P ^ 2), ?_, ?_⟩
      · rw [List.prod_cons, List.prod_replicate, ← pow_mul, ← pow_add]
        congr 1; omega
      · intro f hf
        rw [List.mem_cons] at hf
        rcases hf with rfl | hrep
        · exact ⟨hPpow 3 (by omega), by rw [Polynomial.natDegree_pow]; omega⟩
        · rcases List.mem_replicate.mp hrep with ⟨_, rfl⟩
          exact ⟨hPpow 2 le_rfl, by rw [Polynomial.natDegree_pow]; omega⟩
  -- Assemble the full list over `s = (normalizedFactors B).toFinset`.
  let s := (normalizedFactors B).toFinset
  have hBeq : B = ∏ P ∈ s, P ^ (normalizedFactors B).count P := by
    rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hB.1.ne_zero, hB.1.normalize_eq_self]
  have hs_all : ∀ P ∈ s, P ∈ primes F ∧ P.natDegree ≤ L ∧ 2 ≤ (normalizedFactors B).count P := by
    intro P hP
    have hPmem : P ∈ normalizedFactors B := Multiset.mem_toFinset.mp hP
    have hPpr : P ∈ primes F := mem_primes_of_mem_nf hPmem
    have hPdvd : P ∣ B := (dvd_iff_mem_nf_of_mem_primes hPpr hB.1.ne_zero).mpr hPmem
    exact ⟨hPpr, hL P hPpr hPdvd,
      (pow_dvd_iff_le_count_nf hPpr hB.1.ne_zero 2).mp (hB.2 P hPpr hPdvd)⟩
  have hex_list : ∀ t : Finset F[X],
      (∀ P ∈ t, P ∈ primes F ∧ P.natDegree ≤ L ∧ 2 ≤ (normalizedFactors B).count P) →
      ∃ l : List F[X], l.prod = ∏ P ∈ t, P ^ (normalizedFactors B).count P ∧
        ∀ f ∈ l, IsPowerful f ∧ f.natDegree ≤ 3 * L := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨[], by simp, by simp⟩
    | insert P t hPt ih =>
      intro ht
      obtain ⟨hPpr, hPL, he⟩ := ht P (Finset.mem_insert_self P t)
      obtain ⟨l₁, hl₁_prod, hl₁⟩ := hpow_list P _ hPpr hPL he
      obtain ⟨l₂, hl₂_prod, hl₂⟩ := ih fun Q hQ ↦ ht Q (Finset.mem_insert_of_mem hQ)
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · rw [List.prod_append, hl₁_prod, hl₂_prod, Finset.prod_insert hPt]
      · intro f hf
        rcases List.mem_append.mp hf with h1 | h2
        · exact hl₁ f h1
        · exact hl₂ f h2
  obtain ⟨l, hl_prod, hl_all⟩ := hex_list s hs_all
  rw [← hBeq] at hl_prod
  rw [← hl_prod] at hTB ⊢
  exact hstep l hl_all hTB

section FiniteHelpers

variable [Finite F]

/-- Over a finite field of characteristic 2, every irreducible polynomial has nonzero derivative. -/
lemma derivative_ne_zero_of_mem_primes [CharP F 2] {P : F[X]} (hP : P ∈ primes F) :
    Polynomial.derivative P ≠ 0 := by
  intro h0
  have hsq : P = (polySqrt P) ^ 2 := eq_sq_of_derivative_eq_zero h0
  rw [pow_two] at hsq
  rcases hP.2.isUnit_or_isUnit hsq with hu | hu
  · have hdeg0 : (polySqrt P).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hP0 : P.natDegree = 0 := by
      rw [hsq, Polynomial.natDegree_mul hu.ne_zero hu.ne_zero, hdeg0]
    exact hP.2.natDegree_pos.ne' hP0
  · have hdeg0 : (polySqrt P).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hP0 : P.natDegree = 0 := by
      rw [hsq, Polynomial.natDegree_mul hu.ne_zero hu.ne_zero, hdeg0]
    exact hP.2.natDegree_pos.ne' hP0

/-- Over a finite field of characteristic 2, a squarefree polynomial is coprime to its derivative. -/
lemma isCoprime_derivative_of_squarefree [CharP F 2] {M : F[X]} (hM : Squarefree M) :
    IsCoprime M (Polynomial.derivative M) := by
  by_contra hnot
  set g := EuclideanDomain.gcd M (Polynomial.derivative M)
  have hg_dvd_M : g ∣ M := EuclideanDomain.gcd_dvd_left M (Polynomial.derivative M)
  have hg_dvd_dM : g ∣ Polynomial.derivative M := EuclideanDomain.gcd_dvd_right M (Polynomial.derivative M)
  have hg_not_unit : ¬ IsUnit g := by
    intro hgu
    apply hnot
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hgu
    refine ⟨EuclideanDomain.gcdA M (Polynomial.derivative M) * u,
      EuclideanDomain.gcdB M (Polynomial.derivative M) * u, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab M (Polynomial.derivative M)
    linear_combination u * hab.symm + hu
  have hg_ne : g ≠ 0 := fun h0 ↦ hM.ne_zero (zero_dvd_iff.mp (h0 ▸ hg_dvd_M))
  obtain ⟨P, hP_irr, hP_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
  set Pn := normalize P
  have hPn : Pn ∈ primes F :=
    ⟨Polynomial.monic_normalize hP_irr.ne_zero, (normalize_associated P).symm.irreducible hP_irr⟩
  have hPn_dvd_M : Pn ∣ M := (normalize_associated P).dvd.trans (hP_dvd_g.trans hg_dvd_M)
  have hPn_dvd_dM : Pn ∣ Polynomial.derivative M :=
    (normalize_associated P).dvd.trans (hP_dvd_g.trans hg_dvd_dM)
  obtain ⟨Q, rfl⟩ := hPn_dvd_M
  rw [Polynomial.derivative_mul] at hPn_dvd_dM
  have hPn_dvd_dPnQ : Pn ∣ Polynomial.derivative Pn * Q := by
    have hsub : Polynomial.derivative Pn * Q =
        (Polynomial.derivative Pn * Q + Pn * Polynomial.derivative Q) - Pn * Polynomial.derivative Q := by
      ring
    rw [hsub]
    exact dvd_sub hPn_dvd_dM (dvd_mul_right Pn _)
  rcases hPn.2.prime.dvd_or_dvd hPn_dvd_dPnQ with h1 | h2
  · have hdne := derivative_ne_zero_of_mem_primes hPn
    have hle := Polynomial.natDegree_le_of_dvd h1 hdne
    have hlt := Polynomial.natDegree_derivative_lt hPn.2.natDegree_pos.ne'
    omega
  · have hsq : Pn * Pn ∣ Pn * Q := mul_dvd_mul_left Pn h2
    exact hPn.2.not_isUnit (hM Pn hsq)

/-- If `a * b + h = c * d`, `P ∈ primes F`, `P ∣ d`, and `P ∣ wronskianSqrt d a`, then
either `P ∣ h` or `P ^ 2 ∣ d`. -/
lemma dvd_h_or_sq_dvd_d_of_dvd_d_and_dvd_wronskianSqrt [CharP F 2]
    {a b c d h P : F[X]} (heq : a * b + h = c * d) (hP : P ∈ primes F)
    (hPd : P ∣ d) (hPQ : P ∣ wronskianSqrt d a) : P ∣ h ∨ P ^ 2 ∣ d := by
  by_cases hP2 : P ^ 2 ∣ d
  · exact Or.inr hP2
  · left
    obtain ⟨d₁, rfl⟩ := hPd
    have hPd₁ : ¬ P ∣ d₁ := fun hd₁ ↦ hP2 (by rw [pow_two]; exact mul_dvd_mul_left P hd₁)
    have hPw : P ∣ wronskian (P * d₁) a := by
      have h1 : P ^ 2 ∣ (wronskianSqrt (P * d₁) a) ^ 2 := pow_dvd_pow_of_dvd hPQ 2
      rw [wronskianSqrt_sq] at h1
      exact (dvd_pow_self P (by decide : 2 ≠ 0)).trans h1
    have hmod : P ∣ Polynomial.derivative P * d₁ * a := by
      have hrew : Polynomial.derivative P * d₁ * a =
          wronskian (P * d₁) a - P * (d₁ * Polynomial.derivative a + Polynomial.derivative d₁ * a) := by
        unfold wronskian
        rw [Polynomial.derivative_mul]
        ring
      rw [hrew]
      exact dvd_sub hPw (dvd_mul_right P _)
    have hP_ndvd_dP : ¬ P ∣ Polynomial.derivative P := by
      intro hdP
      have hle := Polynomial.natDegree_le_of_dvd hdP (derivative_ne_zero_of_mem_primes hP)
      have hlt := Polynomial.natDegree_derivative_lt hP.2.natDegree_pos.ne'
      omega
    have hPa : P ∣ a := by
      rcases hP.2.prime.dvd_or_dvd hmod with h1 | h2
      · rcases hP.2.prime.dvd_or_dvd h1 with h1a | h1b
        · exact False.elim (hP_ndvd_dP h1a)
        · exact False.elim (hPd₁ h1b)
      · exact h2
    have hh : h = c * (P * d₁) - a * b := eq_sub_of_add_eq' heq
    rw [hh]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right P d₁) c) (dvd_mul_of_dvd_left hPa b)

/-- For any `(a, b, c, d)` with `a * b + h = c * d` (`h ≠ 0`, `d.Monic`) and any nonzero
divisor `M ∣ wronskianSqrt d a`, we have `EuclideanDomain.gcd M d ∣ h * powPart d`. -/
lemma gcd_dvd_h_mul_powPart_d [CharP F 2]
    {a b c d h M : F[X]} (hh : h ≠ 0) (hd : d.Monic) (heq : a * b + h = c * d)
    (hMdvd : M ∣ wronskianSqrt d a) :
    EuclideanDomain.gcd M d ∣ h * powPart d := by
  set g := EuclideanDomain.gcd M d
  have hg_ne : g ≠ 0 := fun h0 ↦ hd.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hhp_ne : h * powPart d ≠ 0 := mul_ne_zero hh (powPart_monic d).ne_zero
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hg_ne hhp_ne, Multiset.le_iff_count]
  intro P
  by_cases hPg : (normalizedFactors g).count P = 0
  · rw [hPg]; exact Nat.zero_le _
  · have hPmem : P ∈ normalizedFactors g := Multiset.count_pos.mp (Nat.pos_of_ne_zero hPg)
    have hPpr : P ∈ primes F := mem_primes_of_mem_nf hPmem
    have hPdvd_g : P ∣ g := (dvd_iff_mem_nf_of_mem_primes hPpr hg_ne).mpr hPmem
    have hg_le_d : (normalizedFactors g).count P ≤ (normalizedFactors d).count P := by
      have hgd : g ∣ d := EuclideanDomain.gcd_dvd_right M d
      exact (Multiset.le_iff_count.mp
        ((dvd_iff_normalizedFactors_le_normalizedFactors hg_ne hd.ne_zero).mp hgd)) P
    rw [normalizedFactors_mul hh (powPart_monic d).ne_zero, Multiset.count_add]
    by_cases h2 : 2 ≤ (normalizedFactors d).count P
    · have hcnt_pow : (normalizedFactors (powPart d)).count P = (normalizedFactors d).count P := by
        let s2 := (normalizedFactors d).toFinset.filter (fun R ↦ 2 ≤ (normalizedFactors d).count R)
        have hs2 : ∀ R ∈ s2, R ∈ primes F := fun R hR ↦
          mem_primes_of_mem_nf (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hR).1)
        have hmem_s2 : P ∈ s2 := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), h2⟩
        change (normalizedFactors (∏ R ∈ s2, R ^ (normalizedFactors d).count R)).count P = _
        rw [count_nf_prod_pow_primes hs2 (fun R ↦ (normalizedFactors d).count R) P]
        simp [hmem_s2]
      omega
    · have hPd : P ∣ d := hPdvd_g.trans (EuclideanDomain.gcd_dvd_right M d)
      have hPQ : P ∣ wronskianSqrt d a :=
        hPdvd_g.trans ((EuclideanDomain.gcd_dvd_left M d).trans hMdvd)
      have hP2_not : ¬ P ^ 2 ∣ d := by
        rw [pow_dvd_iff_le_count_nf hPpr hd.ne_zero 2]
        exact h2
      have hPh : P ∣ h :=
        (dvd_h_or_sq_dvd_d_of_dvd_d_and_dvd_wronskianSqrt heq hPpr hPd hPQ).resolve_right hP2_not
      have h1h : 1 ≤ (normalizedFactors h).count P :=
        Multiset.count_pos.mpr ((dvd_iff_mem_nf_of_mem_primes hPpr hh).mp hPh)
      omega

omit [Finite F] in
/-- Cardinality of `{p : F[X] | p.degree < K ∧ D_mod ∣ p}` for nonzero `D_mod` is
`(Nat.card F) ^ (K - D_mod.natDegree)`. -/
lemma ncard_degreeLT_dvd {K : ℕ} {D_mod : F[X]} (hD : D_mod ≠ 0) :
    Set.ncard {p : F[X] | p.degree < (K : ℕ) ∧ D_mod ∣ p} =
      Nat.card F ^ (K - D_mod.natDegree) := by
  set S : Set F[X] := {p : F[X] | p.degree < (K : ℕ) ∧ D_mod ∣ p}
  set T : Set F[X] := {t : F[X] | t.degree < ((K - D_mod.natDegree : ℕ) : WithBot ℕ)}
  have hbij : (fun t : F[X] ↦ D_mod * t) '' T = S := by
    ext p
    simp only [Set.mem_image, T, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, dvd_mul_right D_mod t⟩
      by_cases ht0 : t = 0
      · simp [ht0]
      · rw [Polynomial.degree_eq_natDegree ht0, Nat.cast_lt] at ht
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hD ht0),
          Polynomial.natDegree_mul hD ht0, Nat.cast_lt]
        omega
    · rintro ⟨hp_deg, ⟨t, rfl⟩⟩
      refine ⟨t, ?_, rfl⟩
      by_cases ht0 : t = 0
      · simp [ht0]
      · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hD ht0),
          Polynomial.natDegree_mul hD ht0, Nat.cast_lt] at hp_deg
        rw [Polynomial.degree_eq_natDegree ht0, Nat.cast_lt]
        omega
  rw [← hbij, Set.ncard_image_of_injective T (mul_right_injective₀ hD)]
  exact ncard_degree_lt (F := F) (K - D_mod.natDegree)

/-- Cardinality of `{p : F[X] | p.degree < K ∧ D_mod ∣ p - R₀}` is at most
`(Nat.card F) ^ (K - D_mod.natDegree)`. -/
lemma ncard_degreeLT_dvd_sub_le {K : ℕ} {D_mod : F[X]} (hD : D_mod ≠ 0) (R₀ : F[X]) :
    Set.ncard {p : F[X] | p.degree < (K : ℕ) ∧ D_mod ∣ p - R₀} ≤
      Nat.card F ^ (K - D_mod.natDegree) := by
  set A : Set F[X] := {p : F[X] | p.degree < (K : ℕ) ∧ D_mod ∣ p - R₀}
  by_cases hA : A.Nonempty
  · obtain ⟨p₀, hp₀_deg, hp₀_dvd⟩ := hA
    set B : Set F[X] := {q : F[X] | q.degree < (K : ℕ) ∧ D_mod ∣ q}
    have hBfin : B.Finite := (finite_degree_lt (F := F) K).subset fun _ h ↦ h.1
    have hmaps : Set.MapsTo (fun p ↦ p - p₀) A B := by
      intro p ⟨hp_deg, hp_dvd⟩
      refine ⟨lt_of_le_of_lt (Polynomial.degree_sub_le p p₀) (max_lt hp_deg hp₀_deg), ?_⟩
      change D_mod ∣ p - p₀
      have heq : p - p₀ = (p - R₀) - (p₀ - R₀) := by ring
      rw [heq]
      exact dvd_sub hp_dvd hp₀_dvd
    have hinj : Set.InjOn (fun p ↦ p - p₀) A := fun p₁ _ p₂ _ h ↦ sub_left_inj.mp h
    exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hBfin).trans (le_of_eq (ncard_degreeLT_dvd hD))
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.ncard_empty]
    exact Nat.zero_le _

/-- Cardinality of `{p ∈ monicOfDegree F K | D_mod ∣ p - R₀}` is at most
`(Nat.card F) ^ (K - D_mod.natDegree)`. -/
lemma ncard_monic_dvd_sub_le {K : ℕ} {D_mod : F[X]} (hD : D_mod ≠ 0) (R₀ : F[X]) :
    Set.ncard {p ∈ monicOfDegree F K | D_mod ∣ p - R₀} ≤
      Nat.card F ^ (K - D_mod.natDegree) := by
  let A : Set F[X] := {p ∈ monicOfDegree F K | D_mod ∣ p - R₀}
  let B : Set F[X] := {q : F[X] | q.degree < (K : ℕ) ∧ D_mod ∣ q - (R₀ - Polynomial.X ^ K)}
  have hBfin : B.Finite := (finite_degree_lt (F := F) K).subset fun _ h ↦ h.1
  have hmaps : Set.MapsTo (fun p ↦ p - Polynomial.X ^ K) A B := by
    intro p ⟨hp, hdvd⟩
    refine ⟨?_, ?_⟩
    · have hdeg_p : p.degree = (K : ℕ) := by
        rw [Polynomial.degree_eq_natDegree hp.1.ne_zero, hp.2]
      have hdeg_X : (Polynomial.X ^ K : F[X]).degree = (K : ℕ) := Polynomial.degree_X_pow K
      rw [← hdeg_p]
      exact Polynomial.degree_sub_lt_left (hdeg_p.trans hdeg_X.symm) hp.1.ne_zero
        (by rw [hp.1.leadingCoeff, (Polynomial.monic_X_pow K).leadingCoeff])
    · have heq : (p - Polynomial.X ^ K) - (R₀ - Polynomial.X ^ K) = p - R₀ := by ring
      rw [heq]
      exact hdvd
  have hinj : Set.InjOn (fun p ↦ p - Polynomial.X ^ K) A := fun p₁ _ p₂ _ h ↦ sub_left_inj.mp h
  exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hBfin).trans
    (ncard_degreeLT_dvd_sub_le hD (R₀ - Polynomial.X ^ K))

omit [Finite F] in
/-- Cardinality of `{p ∈ monicOfDegree F K | D_mod ∣ p}` is `0` when `K < D_mod.natDegree`,
and at most `(Nat.card F) ^ (K - D_mod.natDegree)` always. -/
lemma ncard_monic_dvd_eq_zero_of_lt {K : ℕ} {D_mod : F[X]} (hK : K < D_mod.natDegree) :
    Set.ncard {p ∈ monicOfDegree F K | D_mod ∣ p} = 0 := by
  have hempty : {p ∈ monicOfDegree F K | D_mod ∣ p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp.1.ne_zero
    rw [hp.2] at hle
    omega
  rw [hempty, Set.ncard_empty]

lemma ncard_monic_dvd_le {K : ℕ} {D_mod : F[X]} (hD : D_mod ≠ 0) :
    Set.ncard {p ∈ monicOfDegree F K | D_mod ∣ p} ≤ Nat.card F ^ (K - D_mod.natDegree) := by
  have h := ncard_monic_dvd_sub_le (F := F) (K := K) hD 0
  simpa using h

/-- The number of monic primes of degree `ℓ` is at most `(Nat.card F) ^ ℓ`. -/
lemma ncard_primes_of_degree_le (ℓ : ℕ) :
    Set.ncard {P : F[X] | P ∈ primes F ∧ P.natDegree = ℓ} ≤ Nat.card F ^ ℓ := by
  have hsub : {P : F[X] | P ∈ primes F ∧ P.natDegree = ℓ} ⊆ monicOfDegree F ℓ :=
    fun _ hP ↦ ⟨hP.1.1, hP.2⟩
  exact (Set.ncard_le_ncard hsub (monicOfDegree_finite ℓ)).trans
    (le_of_eq (ncard_monicOfDegree (F := F) ℓ))

/-- **Universal Ensemble-A residue-class bound:** for squarefree monic `M ∈ monicOfDegree F dM`
with `dM ≤ N`, nonzero modulus `D_mod`, and any target `R₀ : F[X]`,
`Set.ncard {f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - R₀} ≤ |F| ^ (N - min D_mod.natDegree ((N + dM) / 2))`. -/
theorem ncard_monic_wronskianSqrt_dvd_sub_le [CharP F 2]
    {dM N : ℕ} {M : F[X]} (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M)
    (hN : dM ≤ N) {D_mod : F[X]} (hD : D_mod ≠ 0) (R₀ : F[X]) :
    Set.ncard {f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - R₀} ≤
      Nat.card F ^ (N - min D_mod.natDegree ((N + dM) / 2)) := by
  set K : ℕ := (N + dM) / 2
  have hKN : K ≤ N := by omega
  let S : Set F[X] := {f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - R₀}
  rcases Nat.even_or_odd (N - dM) with heven | hodd
  · -- Even parity: image lies in `degreeLT F K`, uniform fiber size `|F| ^ (N - K)`.
    let Qset : Set F[X] := {Q : F[X] | Q.degree < (K : ℕ) ∧ D_mod ∣ Q - R₀}
    have hQfin : Qset.Finite := (finite_degree_lt (F := F) K).subset fun _ h ↦ h.1
    let Qfin : Finset F[X] := hQfin.toFinset
    have hcover : S ⊆ ⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q} := by
      intro f ⟨hf, hdvd⟩
      have hQdeg := wronskianSqrt_degree_lt_of_even hM hf hN heven
      have hQmem : wronskianSqrt M f ∈ Qfin := hQfin.mem_toFinset.mpr ⟨hQdeg, hdvd⟩
      exact Set.mem_iUnion₂.mpr ⟨wronskianSqrt M f, hQmem, hf, rfl⟩
    have hfib_fin : ∀ Q ∈ Qfin, ({f ∈ monicOfDegree F N | wronskianSqrt M f = Q}).Finite :=
      fun _ _ ↦ (monicOfDegree_finite N).subset fun _ h ↦ h.1
    have hUfin : (⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q}).Finite :=
      Qfin.finite_toSet.biUnion hfib_fin
    have hdiv_eq : (N - dM) / 2 = N - K := by
      obtain ⟨r, hr⟩ := heven
      omega
    calc Set.ncard S
        ≤ Set.ncard (⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q}) :=
          Set.ncard_le_ncard hcover hUfin
      _ ≤ ∑ Q ∈ Qfin, Set.ncard {f ∈ monicOfDegree F N | wronskianSqrt M f = Q} :=
          ncard_biUnion_finset_le' Qfin _ hfib_fin
      _ = ∑ Q ∈ Qfin, Nat.card F ^ (N - K) := by
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_
          have hQdeg : Q.degree < (K : ℕ) := (hQfin.mem_toFinset.mp hQ).1
          rw [ncard_fiber_wronskianSqrt_even hM hM_sqf hN heven hQdeg, hdiv_eq]
      _ = Qfin.card * Nat.card F ^ (N - K) := by simp
      _ = Set.ncard Qset * Nat.card F ^ (N - K) := by rw [← Set.ncard_coe_finset, hQfin.coe_toFinset]
      _ ≤ Nat.card F ^ (K - D_mod.natDegree) * Nat.card F ^ (N - K) :=
          Nat.mul_le_mul_right _ (ncard_degreeLT_dvd_sub_le hD R₀)
      _ = Nat.card F ^ ((K - D_mod.natDegree) + (N - K)) := (pow_add _ _ _).symm
      _ = Nat.card F ^ (N - min D_mod.natDegree K) := by congr 1; omega
  · -- Odd parity: image lies in `monicOfDegree F K`, uniform fiber size `|F| ^ (N - K)`.
    have hKeq : (N + dM - 1) / 2 = K := by
      obtain ⟨r, hr⟩ := hodd
      omega
    have hdiv_eq : (N - dM + 1) / 2 = N - K := by
      obtain ⟨r, hr⟩ := hodd
      omega
    let Qset : Set F[X] := {Q ∈ monicOfDegree F K | D_mod ∣ Q - R₀}
    have hQfin : Qset.Finite := (monicOfDegree_finite K).subset fun _ h ↦ h.1
    let Qfin : Finset F[X] := hQfin.toFinset
    have hcover : S ⊆ ⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q} := by
      intro f ⟨hf, hdvd⟩
      have hQmon := wronskianSqrt_mem_monicOfDegree_of_odd hM hf hN hodd
      rw [hKeq] at hQmon
      have hQmem : wronskianSqrt M f ∈ Qfin := hQfin.mem_toFinset.mpr ⟨hQmon, hdvd⟩
      exact Set.mem_iUnion₂.mpr ⟨wronskianSqrt M f, hQmem, hf, rfl⟩
    have hfib_fin : ∀ Q ∈ Qfin, ({f ∈ monicOfDegree F N | wronskianSqrt M f = Q}).Finite :=
      fun _ _ ↦ (monicOfDegree_finite N).subset fun _ h ↦ h.1
    have hUfin : (⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q}).Finite :=
      Qfin.finite_toSet.biUnion hfib_fin
    calc Set.ncard S
        ≤ Set.ncard (⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q}) :=
          Set.ncard_le_ncard hcover hUfin
      _ ≤ ∑ Q ∈ Qfin, Set.ncard {f ∈ monicOfDegree F N | wronskianSqrt M f = Q} :=
          ncard_biUnion_finset_le' Qfin _ hfib_fin
      _ = ∑ Q ∈ Qfin, Nat.card F ^ (N - K) := by
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_
          have hQmon : Q ∈ monicOfDegree F ((N + dM - 1) / 2) := by
            rw [hKeq]
            exact (hQfin.mem_toFinset.mp hQ).1
          rw [ncard_fiber_wronskianSqrt_odd hM hM_sqf hN hodd hQmon, hdiv_eq]
      _ = Qfin.card * Nat.card F ^ (N - K) := by simp
      _ = Set.ncard Qset * Nat.card F ^ (N - K) := by rw [← Set.ncard_coe_finset, hQfin.coe_toFinset]
      _ ≤ Nat.card F ^ (K - D_mod.natDegree) * Nat.card F ^ (N - K) :=
          Nat.mul_le_mul_right _ (ncard_monic_dvd_sub_le hD R₀)
      _ = Nat.card F ^ ((K - D_mod.natDegree) + (N - K)) := (pow_add _ _ _).symm
      _ = Nat.card F ^ (N - min D_mod.natDegree K) := by congr 1; omega

/-- Nonzero-`Q` divisibility corollary of `ncard_monic_wronskianSqrt_dvd_sub_le`:
for squarefree monic `M ∈ monicOfDegree F dM` (`dM ≤ N`) and nonzero `D_mod`,
if `wronskianSqrt M f ≠ 0` and `D_mod ∣ wronskianSqrt M f`, then `D_mod.natDegree ≤ (N + dM) / 2`,
and the number of such `f ∈ monicOfDegree F N` is at most `(Nat.card F) ^ (N - D_mod.natDegree)`
(and `0` when `(N + dM) / 2 < D_mod.natDegree`). -/
theorem ncard_monic_wronskianSqrt_dvd_ne_zero_le [CharP F 2]
    {dM N : ℕ} {M : F[X]} (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M)
    (hN : dM ≤ N) {D_mod : F[X]} (hD : D_mod ≠ 0) :
    Set.ncard {f ∈ monicOfDegree F N | wronskianSqrt M f ≠ 0 ∧ D_mod ∣ wronskianSqrt M f} ≤
      if (N + dM) / 2 < D_mod.natDegree then 0 else Nat.card F ^ (N - D_mod.natDegree) := by
  split_ifs with hgt
  · have hempty : {f ∈ monicOfDegree F N | wronskianSqrt M f ≠ 0 ∧ D_mod ∣ wronskianSqrt M f} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hf hne hdvd
      have hle_deg : (wronskianSqrt M f).natDegree ≤ (N + dM) / 2 := by
        rcases Nat.even_or_odd (N - dM) with heven | hodd
        · have hlt := wronskianSqrt_degree_lt_of_even hM hf hN heven
          rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hlt
          omega
        · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hM hf hN hodd
          rw [hmon.2]
          omega
      have hle_D := Polynomial.natDegree_le_of_dvd hdvd hne
      omega
    rw [hempty, Set.ncard_empty]
  · have hle : D_mod.natDegree ≤ (N + dM) / 2 := Nat.le_of_not_lt hgt
    have hsub : {f ∈ monicOfDegree F N | wronskianSqrt M f ≠ 0 ∧ D_mod ∣ wronskianSqrt M f} ⊆
        {f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - 0} :=
      fun _ hf ↦ ⟨hf.1, by simpa using hf.2.2⟩
    have hfin : ({f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - 0}).Finite :=
      (monicOfDegree_finite N).subset fun _ h ↦ h.1
    have hbound := ncard_monic_wronskianSqrt_dvd_sub_le hM hM_sqf hN hD 0
    rw [min_eq_left hle] at hbound
    exact (Set.ncard_le_ncard hsub hfin).trans hbound

end FiniteHelpers

end Helpers

/-! ## §1. Sum 2 exact `r`-summation powerful-part measure (`η₂ = 0`) -/

section Sum2Measure

variable {F : Type*} [Field F] [Fintype F]

/-- **Sum 2 odd `d_c` powerful-part measure:**
for `4 ≤ |F|` and any `K_c, r : ℕ`,
`#{Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} ≤ 4 * |F| ^ (K_c - r / 2)`. -/
theorem ncard_sum2_odd_powPart_eq_le (hq : 4 ≤ Fintype.card F) (K_c r : ℕ) :
    (Set.ncard {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((K_c : ℝ) - (r : ℝ) / 2) := by
  have hq' : 4 ≤ Nat.card F := by rwa [Nat.card_eq_fintype_card]
  have hsub : {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} ⊆
      {Q : F[X] | Q ∈ monicOfDegree F K_c ∧ r ≤ (powPart Q).natDegree} :=
    fun _ hQ ↦ ⟨hQ.1, hQ.2.ge⟩
  have hfin : ({Q : F[X] | Q ∈ monicOfDegree F K_c ∧ r ≤ (powPart Q).natDegree}).Finite :=
    (monicOfDegree_finite K_c).subset fun _ h ↦ h.1
  have hle : (Set.ncard {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} : ℝ) ≤
      (Set.ncard {Q : F[X] | Q ∈ monicOfDegree F K_c ∧ r ≤ (powPart Q).natDegree} : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hbound := ncard_monic_powPart_ge_le (F := F) hq' K_c r
  rw [Nat.card_eq_fintype_card] at hbound
  exact hle.trans hbound

/-- **Sum 2 even `d_c` Route (a) powerful-part measure:**
for `4 ≤ |F|` and any `K_c, r : ℕ`,
`#{Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r} ≤ 4 * |F| ^ (K_c - r / 2)`. -/
theorem ncard_sum2_even_routeA_powPart_eq_le (hq : 4 ≤ Fintype.card F) (K_c r : ℕ) :
    (Set.ncard {Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((K_c : ℝ) - (r : ℝ) / 2) := by
  have hsub : {Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r} ⊆
      {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} :=
    fun _ hQ ↦ ⟨hQ.1, hQ.2.2⟩
  have hfin : ({Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r}).Finite :=
    (monicOfDegree_finite K_c).subset fun _ h ↦ h.1
  have hle : (Set.ncard {Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r} : ℝ) ≤
      (Set.ncard {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  exact hle.trans (ncard_sum2_odd_powPart_eq_le hq K_c r)

/-- Explicit `(c₀ : Fˣ, Q₁ ∈ monicOfDegree F (K_c - 1))` parametrization of Route (a):
for `K_c ≥ 1`, `(c₀, Q₁) ↦ C c₀ + X * Q₁` embeds into `{Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0}`,
yielding the exact same powerful-part bound. -/
theorem ncard_sum2_even_routeA_pairs_powPart_eq_le (hq : 4 ≤ Fintype.card F)
    {K_c : ℕ} (hK : 1 ≤ K_c) (r : ℕ) :
    (Set.ncard {p : Fˣ × F[X] | p.2 ∈ monicOfDegree F (K_c - 1) ∧
        (powPart (Polynomial.C (p.1 : F) + Polynomial.X * p.2)).natDegree = r} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((K_c : ℝ) - (r : ℝ) / 2) := by
  let A : Set (Fˣ × F[X]) :=
    {p | p.2 ∈ monicOfDegree F (K_c - 1) ∧
      (powPart (Polynomial.C (p.1 : F) + Polynomial.X * p.2)).natDegree = r}
  let B : Set F[X] := {Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r}
  let φ : Fˣ × F[X] → F[X] := fun p ↦ Polynomial.C (p.1 : F) + Polynomial.X * p.2
  have hBfin : B.Finite := (monicOfDegree_finite K_c).subset fun _ h ↦ h.1
  have hmaps : Set.MapsTo φ A B := by
    rintro ⟨c₀, Q₁⟩ ⟨hQ₁, hr⟩
    have hXQ_mon : (Polynomial.X * Q₁).Monic := Polynomial.monic_X.mul hQ₁.1
    have hXQ_deg : (Polynomial.X * Q₁).natDegree = K_c := by
      rw [Polynomial.natDegree_X_mul hQ₁.1.ne_zero, hQ₁.2]
      omega
    have hC_lt : (Polynomial.C (c₀ : F)).degree < (Polynomial.X * Q₁).degree := by
      rw [Polynomial.degree_eq_natDegree hXQ_mon.ne_zero, hXQ_deg,
        Polynomial.degree_C c₀.ne_zero]
      exact WithBot.coe_lt_coe.mpr (show 0 < K_c by omega)
    have hmon : (Polynomial.C (c₀ : F) + Polynomial.X * Q₁).Monic := by
      rw [add_comm]
      exact hXQ_mon.add_of_left hC_lt
    have hdeg : (Polynomial.C (c₀ : F) + Polynomial.X * Q₁).natDegree = K_c := by
      have h1 : (Polynomial.C (c₀ : F) + Polynomial.X * Q₁).degree = (K_c : WithBot ℕ) := by
        rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt hC_lt,
          Polynomial.degree_eq_natDegree hXQ_mon.ne_zero, hXQ_deg]
      have h2 : ((Polynomial.C (c₀ : F) + Polynomial.X * Q₁).natDegree : WithBot ℕ) = K_c := by
        rwa [← Polynomial.degree_eq_natDegree hmon.ne_zero]
      exact WithBot.coe_injective h2
    refine ⟨⟨hmon, hdeg⟩, ?_, hr⟩
    simp [φ]
  have hinj : Set.InjOn φ A := by
    rintro ⟨c₁, Q₁⟩ _ ⟨c₂, Q₂⟩ _ h
    have hc : (c₁ : F) = (c₂ : F) := by
      have hev := congrArg (Polynomial.eval 0) h
      simpa [φ] using hev
    have hc_eq : c₁ = c₂ := Units.ext hc
    subst hc_eq
    have hmul : Polynomial.X * Q₁ = Polynomial.X * Q₂ := add_left_cancel h
    have hQ : Q₁ = Q₂ := mul_left_cancel₀ Polynomial.X_ne_zero hmul
    subst hQ
    rfl
  have hle : (Set.ncard A : ℝ) ≤ (Set.ncard B : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard_of_injOn φ hmaps hinj hBfin
  exact hle.trans (ncard_sum2_even_routeA_powPart_eq_le hq K_c r)

end Sum2Measure

/-! ## §2. Sum 3 quadruples, core counting definitions, and base estimates -/

section Sum3Base

/-- The set of coprime Sum 3 quadruples `(a, b, c, d)` with `a * b + h = c * d`, `IsCoprime b d`,
`a ∈ M_{n - d_b}`, `b ∈ M_{d_b}`, `c ∈ M_{n - d_d}`, `d ∈ M_{d_d}`. -/
def sum3Quads (F : Type*) [Field F] (h : F[X]) (n d_b d_d : ℕ) :
    Set (F[X] × F[X] × F[X] × F[X]) :=
  {q | q.1 ∈ monicOfDegree F (n - d_b) ∧ q.2.1 ∈ monicOfDegree F d_b ∧
       q.2.2.1 ∈ monicOfDegree F (n - d_d) ∧ q.2.2.2 ∈ monicOfDegree F d_d ∧
       q.1 * q.2.1 + h = q.2.2.1 * q.2.2.2 ∧ IsCoprime q.2.1 q.2.2.2}

variable {F : Type*} [Field F] [Fintype F]

lemma sum3Quads_finite (h : F[X]) (n d_b d_d : ℕ) : (sum3Quads F h n d_b d_d).Finite := by
  have hsub : sum3Quads F h n d_b d_d ⊆
      monicOfDegree F (n - d_b) ×ˢ monicOfDegree F d_b ×ˢ
        monicOfDegree F (n - d_d) ×ˢ monicOfDegree F d_d := by
    rintro ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd, _, _⟩
    exact ⟨ha, hb, hc, hd⟩
  exact ((monicOfDegree_finite _).prod ((monicOfDegree_finite _).prod
    ((monicOfDegree_finite _).prod (monicOfDegree_finite _)))).subset hsub

/-- Count of Sum 3 quadruples with `P ^ 2 ∣ wronskianSqrt d a`. -/
noncomputable def N_P2 [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) (P : F[X]) : ℕ :=
  Set.ncard {q ∈ sum3Quads F h n d_b d_d | P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}

/-- Core coprime count of Sum 3 quadruples with `IsCoprime P (b * d)` and `P ^ 2 ∣ wronskianSqrt d a`. -/
noncomputable def N_P2_coprime [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) (P : F[X]) : ℕ :=
  Set.ncard {q ∈ sum3Quads F h n d_b d_d |
    IsCoprime P (q.2.1 * q.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}

/-- Nonzero-`Q₁` core coprime count of Sum 3 quadruples with `IsCoprime P (b * d)`,
`wronskianSqrt d a ≠ 0`, and `P ^ 2 ∣ wronskianSqrt d a`. -/
noncomputable def N_P2_coprime_ne_zero [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) (P : F[X]) : ℕ :=
  Set.ncard {q ∈ sum3Quads F h n d_b d_d |
    IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}

/-- Finite set of monic primes `P ∈ primes F` of degree `ℓ` coprime to `h`. -/
noncomputable def primesOfDegCoprime (F : Type*) [Field F] [Fintype F] (h : F[X]) (ℓ : ℕ) :
    Finset F[X] :=
  ((monicOfDegree_finite (F := F) ℓ).subset fun _ hP ↦ ⟨hP.1.1, hP.2.1⟩ :
    ({P : F[X] | P ∈ primes F ∧ P.natDegree = ℓ ∧ IsCoprime P h}).Finite).toFinset

lemma mem_primesOfDegCoprime {h : F[X]} {ℓ : ℕ} {P : F[X]} :
    P ∈ primesOfDegCoprime F h ℓ ↔ P ∈ primes F ∧ P.natDegree = ℓ ∧ IsCoprime P h := by
  simp only [primesOfDegCoprime, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

lemma card_primesOfDegCoprime_le (h : F[X]) (ℓ : ℕ) :
    (primesOfDegCoprime F h ℓ).card ≤ Fintype.card F ^ ℓ := by
  have hsub : (primesOfDegCoprime F h ℓ : Set F[X]) ⊆ monicOfDegree F ℓ := by
    intro P hP
    rw [Finset.mem_coe, mem_primesOfDegCoprime] at hP
    exact ⟨hP.1.1, hP.2.1⟩
  have h1 := Set.ncard_le_ncard hsub (monicOfDegree_finite ℓ)
  rw [Set.ncard_coe_finset, ncard_monicOfDegree, Nat.card_eq_fintype_card] at h1
  exact h1

/-- Sum of `N_P2_coprime P` over all monic primes `P` of degree `ℓ` coprime to `h`. -/
noncomputable def sumN_P2 [CharP F 2] (h : F[X]) (n d_b d_d ℓ : ℕ) : ℝ :=
  ∑ P ∈ primesOfDegCoprime F h ℓ, (N_P2_coprime h n d_b d_d P : ℝ)

/-- Sum of `N_P2_coprime_ne_zero P` over all monic primes `P` of degree `ℓ` coprime to `h`. -/
noncomputable def sumN_P2_ne_zero [CharP F 2] (h : F[X]) (n d_b d_d ℓ : ℕ) : ℝ :=
  ∑ P ∈ primesOfDegCoprime F h ℓ, (N_P2_coprime_ne_zero h n d_b d_d P : ℝ)

/-- For fixed `(b, d)` with `b ∈ M_{d_b}`, `d ∈ M_{d_d}`, `IsCoprime b d`, and `d_b + d_d < n`,
there are at most `|F| ^ (n - d_b - d_d)` pairs `(a, c)` with `(a, b, c, d) ∈ sum3Quads`. -/
lemma ncard_sum3_fixed_bd_le {h : F[X]} {n d_b d_d : ℕ}
    {b d : F[X]} (hd : d ∈ monicOfDegree F d_d)
    (hcop : IsCoprime b d) :
    Set.ncard {ac : F[X] × F[X] | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d} ≤
      Fintype.card F ^ (n - d_b - d_d) := by
  set S : Set (F[X] × F[X]) := {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d}
  by_cases hS : S.Nonempty
  · obtain ⟨⟨a₀, c₀⟩, ha₀, _, hc₀, _, heq₀, _⟩ := hS
    let T : Set F[X] := {u : F[X] | u.degree < ((n - d_b - d_d : ℕ) : WithBot ℕ)}
    let φ : F[X] × F[X] → F[X] := fun ac ↦ (ac.1 - a₀) / d
    have hd_dvd : ∀ ac ∈ S, d ∣ ac.1 - a₀ := by
      rintro ⟨a, c⟩ ⟨_, _, _, _, heq, _⟩
      have hmul : (a - a₀) * b = (c - c₀) * d := by linear_combination heq - heq₀
      have hdb : d ∣ (a - a₀) * b := ⟨c - c₀, by rw [hmul, mul_comm]⟩
      exact hcop.symm.dvd_of_dvd_mul_right hdb
    have hmaps : Set.MapsTo φ S T := by
      rintro ⟨a, c⟩ hac
      have hmul : d * φ (a, c) = a - a₀ :=
        EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a, c) hac)
      by_cases hu0 : φ (a, c) = 0
      · simp [T, hu0]
      · have hdeg_sub : (a - a₀).degree < ((n - d_b : ℕ) : WithBot ℕ) := by
          have ha := hac.1
          have hdeg_a : a.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2]
          have hdeg_a0 : a₀.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree ha₀.1.ne_zero, ha₀.2]
          rw [← hdeg_a]
          exact Polynomial.degree_sub_lt_left (hdeg_a.trans hdeg_a0.symm) ha.1.ne_zero
            (by rw [ha.1.leadingCoeff, ha₀.1.leadingCoeff])
        have hne_sub : a - a₀ ≠ 0 := by
          rw [← hmul]; exact mul_ne_zero hd.1.ne_zero hu0
        rw [Polynomial.degree_eq_natDegree hne_sub, Nat.cast_lt, ← hmul,
          Polynomial.natDegree_mul hd.1.ne_zero hu0, hd.2] at hdeg_sub
        rw [Set.mem_ofPred_eq, Polynomial.degree_eq_natDegree hu0, Nat.cast_lt]
        omega
    have hinj : Set.InjOn φ S := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ hφ
      have ha1 : a₁ - a₀ = d * φ (a₁, c₁) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd _ h₁)).symm
      have ha2 : a₂ - a₀ = d * φ (a₂, c₂) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd _ h₂)).symm
      have haeq : a₁ = a₂ := sub_left_inj.mp (by rw [ha1, ha2, hφ])
      subst haeq
      have hceq : c₁ = c₂ := mul_right_cancel₀ hd.1.ne_zero (by
        have e1 := h₁.2.2.2.2.1
        have e2 := h₂.2.2.2.2.1
        rw [← e1, ← e2])
      subst hceq
      rfl
    have hTfin : T.Finite := finite_degree_lt (F := F) (n - d_b - d_d)
    calc Set.ncard S
        ≤ Set.ncard T := Set.ncard_le_ncard_of_injOn φ hmaps hinj hTfin
      _ = Nat.card F ^ (n - d_b - d_d) := ncard_degree_lt (F := F) (n - d_b - d_d)
      _ = Fintype.card F ^ (n - d_b - d_d) := by rw [Nat.card_eq_fintype_card]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

/-- Total size of `sum3Quads F h n d_b d_d` is at most `|F| ^ n` whenever `d_b + d_d ≤ n`. -/
lemma ncard_sum3Quads_le {h : F[X]} {n d_b d_d : ℕ} (hsum : d_b + d_d ≤ n) :
    Set.ncard (sum3Quads F h n d_b d_d) ≤ Fintype.card F ^ n := by
  let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
  let Dfin : Finset F[X] := (monicOfDegree_finite (F := F) d_d).toFinset
  let BD : Finset (F[X] × F[X]) := Bfin ×ˢ Dfin
  let fiber : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bd ↦
    {q ∈ sum3Quads F h n d_b d_d | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}
  have hcover : sum3Quads F h n d_b d_d ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd := by
    rintro ⟨a, b, c, d⟩ hq
    refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, hq, rfl, rfl⟩
    simp [BD, Bfin, Dfin, hq.2.1, hq.2.2.2.1]
  have hff : ∀ bd ∈ BD, (fiber bd).Finite :=
    fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1
  have hUfin : (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd).Finite :=
    BD.finite_toSet.biUnion hff
  calc Set.ncard (sum3Quads F h n d_b d_d)
      ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd) := Set.ncard_le_ncard hcover hUfin
    _ ≤ ∑ bd ∈ BD, Set.ncard (fiber bd) := ncard_biUnion_finset_le' BD fiber hff
    _ ≤ ∑ _bd ∈ BD, Fintype.card F ^ (n - d_b - d_d) := by
        refine Finset.sum_le_sum fun ⟨b, d⟩ hbd ↦ ?_
        by_cases hcop : IsCoprime b d
        · have hb : b ∈ monicOfDegree F d_b := by
            simpa [BD, Bfin, Dfin] using (Finset.mem_product.mp hbd).1
          have hd : d ∈ monicOfDegree F d_d := by
            simpa [BD, Bfin, Dfin] using (Finset.mem_product.mp hbd).2
          let S' : Set (F[X] × F[X]) := {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d}
          have hS'fin : S'.Finite :=
            ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
              fun ac hac ↦ ⟨hac.1, hac.2.2.1⟩
          have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
              (fiber (b, d)) S' := by
            rintro ⟨a, b', c, d'⟩ ⟨hq, rfl, rfl⟩
            exact hq
          have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
              (fiber (b, d)) := by
            rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, rfl, rfl⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, rfl, rfl⟩ h
            cases h
            rfl
          exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans
            (ncard_sum3_fixed_bd_le hd hcop)
        · have hempty : fiber (b, d) = ∅ := by
            ext ⟨a, b', c, d'⟩
            simp only [fiber, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            rintro hq rfl rfl
            exact hcop hq.2.2.2.2.2
          rw [hempty, Set.ncard_empty]
          exact Nat.zero_le _
    _ = BD.card * Fintype.card F ^ (n - d_b - d_d) := by simp
    _ = Fintype.card F ^ d_b * Fintype.card F ^ d_d * Fintype.card F ^ (n - d_b - d_d) := by
        rw [Finset.card_product]
        have hB : Bfin.card = Fintype.card F ^ d_b := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
            Nat.card_eq_fintype_card]
        have hD : Dfin.card = Fintype.card F ^ d_d := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
            Nat.card_eq_fintype_card]
        rw [hB, hD]
    _ = Fintype.card F ^ n := by
        rw [← pow_add, ← pow_add]
        congr 1; omega

/-- **Powerful-part decay on `d` in `sum3Quads`:**
for `4 ≤ |F|` and `d_b + d_d ≤ n`, the number of quadruples `q ∈ sum3Quads F h n d_b d_d`
with `(powPart q.2.2.2).natDegree ≥ r₀` is at most `4 * |F| ^ (n - r₀ / 2)`. -/
theorem ncard_sum3_powPart_d_ge_le (hq : 4 ≤ Fintype.card F)
    {h : F[X]} {n d_b d_d : ℕ} (hsum : d_b + d_d ≤ n) (r₀ : ℕ) :
    (Set.ncard {q ∈ sum3Quads F h n d_b d_d | r₀ ≤ (powPart q.2.2.2).natDegree} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((n : ℝ) - (r₀ : ℝ) / 2) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have : (4 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
    linarith
  let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
  let Dset : Set F[X] := {d : F[X] | d ∈ monicOfDegree F d_d ∧ r₀ ≤ (powPart d).natDegree}
  have hDfin : Dset.Finite := (monicOfDegree_finite d_d).subset fun _ h ↦ h.1
  let Dfin : Finset F[X] := hDfin.toFinset
  let BD : Finset (F[X] × F[X]) := Bfin ×ˢ Dfin
  let S := {q ∈ sum3Quads F h n d_b d_d | r₀ ≤ (powPart q.2.2.2).natDegree}
  let fiber : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bd ↦
    {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}
  have hcover : S ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd := by
    rintro ⟨a, b, c, d⟩ ⟨hqm, hr₀⟩
    refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, ⟨hqm, hr₀⟩, rfl, rfl⟩
    simp [BD, Bfin, Dfin, Dset, hqm.2.1, hqm.2.2.2.1, hr₀]
  have hff : ∀ bd ∈ BD, (fiber bd).Finite :=
    fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1.1
  have hUfin : (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd).Finite :=
    BD.finite_toSet.biUnion hff
  have hnat : Set.ncard S ≤ Fintype.card F ^ d_b * Set.ncard Dset * Fintype.card F ^ (n - d_b - d_d) := by
    calc Set.ncard S
        ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd) := Set.ncard_le_ncard hcover hUfin
      _ ≤ ∑ bd ∈ BD, Set.ncard (fiber bd) := ncard_biUnion_finset_le' BD fiber hff
      _ ≤ ∑ _bd ∈ BD, Fintype.card F ^ (n - d_b - d_d) := by
          refine Finset.sum_le_sum fun ⟨b, d⟩ hbd ↦ ?_
          by_cases hcop : IsCoprime b d
          · have hb : b ∈ monicOfDegree F d_b := by
              simpa [BD, Bfin, Dfin] using (Finset.mem_product.mp hbd).1
            have hd : d ∈ monicOfDegree F d_d := by
              have := (Finset.mem_product.mp hbd).2
              exact (hDfin.mem_toFinset.mp this).1
            let S' : Set (F[X] × F[X]) := {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d}
            have hS'fin : S'.Finite :=
              ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                fun ac hac ↦ ⟨hac.1, hac.2.2.1⟩
            have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                (fiber (b, d)) S' := by
              rintro ⟨a, b', c, d'⟩ ⟨⟨hqm, _⟩, rfl, rfl⟩
              exact hqm
            have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                (fiber (b, d)) := by
              rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, rfl, rfl⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, rfl, rfl⟩ h
              cases h; rfl
            exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans
              (ncard_sum3_fixed_bd_le hd hcop)
          · have hempty : fiber (b, d) = ∅ := by
              ext ⟨a, b', c, d'⟩
              simp only [fiber, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              rintro ⟨hqm, _⟩ rfl rfl
              exact hcop hqm.2.2.2.2.2
            rw [hempty, Set.ncard_empty]
            exact Nat.zero_le _
      _ = BD.card * Fintype.card F ^ (n - d_b - d_d) := by simp
      _ = Fintype.card F ^ d_b * Set.ncard Dset * Fintype.card F ^ (n - d_b - d_d) := by
          rw [Finset.card_product]
          have hB : Bfin.card = Fintype.card F ^ d_b := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
              Nat.card_eq_fintype_card]
          have hD : Dfin.card = Set.ncard Dset := by
            rw [← Set.ncard_coe_finset, hDfin.coe_toFinset]
          rw [hB, hD]
  have hreal : (Set.ncard S : ℝ) ≤
      (Fintype.card F : ℝ) ^ d_b * (Set.ncard Dset : ℝ) *
        (Fintype.card F : ℝ) ^ (n - d_b - d_d) := by
    exact_mod_cast hnat
  have hDbound : (Set.ncard Dset : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((d_d : ℝ) - (r₀ : ℝ) / 2) := by
    have hq' : 4 ≤ Nat.card F := by rwa [Nat.card_eq_fintype_card]
    have hb := ncard_monic_powPart_ge_le (F := F) hq' d_d r₀
    rwa [Nat.card_eq_fintype_card] at hb
  set q : ℝ := (Fintype.card F : ℝ)
  calc (Set.ncard S : ℝ)
      ≤ q ^ d_b * (Set.ncard Dset : ℝ) * q ^ (n - d_b - d_d) := hreal
    _ ≤ q ^ d_b * (4 * q ^ ((d_d : ℝ) - (r₀ : ℝ) / 2)) * q ^ (n - d_b - d_d) := by
        gcongr
    _ = 4 * (q ^ (d_b : ℝ) * q ^ ((d_d : ℝ) - (r₀ : ℝ) / 2) * q ^ ((n - d_b - d_d : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]; ring
    _ = 4 * q ^ ((d_b : ℝ) + ((d_d : ℝ) - (r₀ : ℝ) / 2) + ((n - d_b - d_d : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
    _ = 4 * q ^ ((n : ℝ) - (r₀ : ℝ) / 2) := by
        congr 2
        have hcast : ((n - d_b - d_d : ℕ) : ℝ) = (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [hcast]
        ring

/-- **Unified Bound I fixed-`(b, d)` core lemma:**
in characteristic 2, for fixed `(b, d)` with `b ∈ M_{d_b}`, `d ∈ M_{d_d}`, `IsCoprime b d`, and
any nonzero modulus `M : F[X]`, letting `M' := M / EuclideanDomain.gcd M d` and `m := n - d_b - d_d`,
the number of `(a, c)` with `(a, b, c, d) ∈ sum3Quads F h n d_b d_d` and `M ∣ wronskianSqrt d a`
is at most `|F| ^ (m - min M'.natDegree (m / 2))`. -/
lemma ncard_sum3_dvd_Q1_fixed_bd_le [CharP F 2]
    {h : F[X]} {n d_b d_d : ℕ}
    {b d M : F[X]} (hd : d ∈ monicOfDegree F d_d)
    (hcop : IsCoprime b d) (hM : M ≠ 0) :
    Set.ncard {ac : F[X] × F[X] |
        (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧ M ∣ wronskianSqrt d ac.1} ≤
      Fintype.card F ^ ((n - d_b - d_d) -
        min (M / EuclideanDomain.gcd M d).natDegree ((n - d_b - d_d) / 2)) := by
  set m : ℕ := n - d_b - d_d
  set g : F[X] := EuclideanDomain.gcd M d
  set M' : F[X] := M / g
  set d' : F[X] := d / g
  have hg_ne : g ≠ 0 := fun h0 ↦ hM (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hM_eq : M = g * M' := (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_left M d)).symm
  have hd_eq : d = g * d' := (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_right M d)).symm
  have hM'_ne : M' ≠ 0 := fun h0 ↦ hM (by rw [hM_eq, h0, mul_zero])
  have hcop' : IsCoprime M' d' := isCoprime_div_gcd hM
  set S : Set (F[X] × F[X]) :=
    {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧ M ∣ wronskianSqrt d ac.1}
  by_cases hS : S.Nonempty
  · obtain ⟨⟨a₀, c₀⟩, ⟨ha₀, _, hc₀, _, heq₀, _⟩, hM₀⟩ := hS
    let Eset : Set F[X] := {p : F[X] | p.degree < (((m + 1) / 2 : ℕ) : WithBot ℕ)}
    let Oset : Set F[X] := {w : F[X] | w.degree < ((m / 2 : ℕ) : WithBot ℕ) ∧ M' ∣ w}
    let φ : F[X] × F[X] → F[X] × F[X] := fun ac ↦
      (evenPart ((ac.1 - a₀) / d), polySqrt (Polynomial.derivative ((ac.1 - a₀) / d)))
    have hd_dvd : ∀ ac ∈ S, d ∣ ac.1 - a₀ := by
      rintro ⟨a, c⟩ ⟨⟨_, _, _, _, heq, _⟩, _⟩
      have hmul : (a - a₀) * b = (c - c₀) * d := by linear_combination heq - heq₀
      exact hcop.symm.dvd_of_dvd_mul_right ⟨c - c₀, by rw [hmul, mul_comm]⟩
    have hpolySqrt_deriv : ∀ u : F[X],
        polySqrt (Polynomial.derivative u) =
          (oddPart u).map (frobeniusEquiv F 2).symm.toRingHom := by
      intro u
      ext j
      rw [coeff_polySqrt, Polynomial.coeff_derivative, Polynomial.coeff_map, coeff_oddPart]
      have hcast : (((2 * j : ℕ) : F) + 1) = 1 := by
        push_cast
        rw [CharTwo.two_eq_zero, zero_mul, zero_add]
      rw [hcast, mul_one]
      rfl
    have hmaps : Set.MapsTo φ S (Eset ×ˢ Oset) := by
      rintro ⟨a, c⟩ hac
      set u : F[X] := (a - a₀) / d
      have hu_mul : a - a₀ = d * u :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a, c) hac)).symm
      have hu_deg : u.degree < (m : WithBot ℕ) := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · have ha := hac.1.1
          have hdeg_a : a.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2]
          have hdeg_a0 : a₀.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree ha₀.1.ne_zero, ha₀.2]
          have hdeg_sub : (a - a₀).degree < ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [← hdeg_a]
            exact Polynomial.degree_sub_lt_left (hdeg_a.trans hdeg_a0.symm) ha.1.ne_zero
              (by rw [ha.1.leadingCoeff, ha₀.1.leadingCoeff])
          have hne_sub : a - a₀ ≠ 0 := by rw [hu_mul]; exact mul_ne_zero hd.1.ne_zero hu0
          rw [Polynomial.degree_eq_natDegree hne_sub, Nat.cast_lt, hu_mul,
            Polynomial.natDegree_mul hd.1.ne_zero hu0, hd.2] at hdeg_sub
          rw [Polynomial.degree_eq_natDegree hu0, Nat.cast_lt]
          omega
      have hu_coeff : ∀ k : ℕ, m ≤ k → u.coeff k = 0 := by
        intro k hk
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hu_deg (WithBot.coe_le_coe.mpr hk))
      refine ⟨?_, ?_, ?_⟩
      · change (evenPart u).degree < (((m + 1) / 2 : ℕ) : WithBot ℕ)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        rw [coeff_evenPart]
        exact hu_coeff (2 * j) (by omega)
      · change (polySqrt (Polynomial.derivative u)).degree < ((m / 2 : ℕ) : WithBot ℕ)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        rw [hpolySqrt_deriv, Polynomial.coeff_map, coeff_oddPart, hu_coeff (2 * j + 1) (by omega),
          map_zero]
      · -- Show `M' ∣ polySqrt (derivative u)`.
        have hw_sub : wronskianSqrt d (a - a₀) = d * polySqrt (Polynomial.derivative u) := by
          refine poly_sq_injective ?_
          rw [wronskianSqrt_sq, mul_pow, polySqrt_derivative_sq, wronskian_eq_derivative_mul,
            hu_mul, ← mul_assoc, ← pow_two, Polynomial.derivative_mul, derivative_sq_eq_zero,
            zero_mul, zero_add]
        have hM_dvd : M ∣ d * polySqrt (Polynomial.derivative u) := by
          rw [← hw_sub, CharTwo.sub_eq_add, wronskianSqrt_add]
          exact dvd_add hac.2 hM₀
        have hM'_dvd : M' ∣ d' * polySqrt (Polynomial.derivative u) := by
          rw [hM_eq, hd_eq, mul_assoc] at hM_dvd
          exact (mul_dvd_mul_iff_left hg_ne).mp hM_dvd
        exact hcop'.dvd_of_dvd_mul_left hM'_dvd
    have hinj : Set.InjOn φ S := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ hφ
      have hev : evenPart ((a₁ - a₀) / d) = evenPart ((a₂ - a₀) / d) := congrArg Prod.fst hφ
      have hsq : polySqrt (Polynomial.derivative ((a₁ - a₀) / d)) =
          polySqrt (Polynomial.derivative ((a₂ - a₀) / d)) := congrArg Prod.snd hφ
      rw [hpolySqrt_deriv, hpolySqrt_deriv] at hsq
      have hodd : oddPart ((a₁ - a₀) / d) = oddPart ((a₂ - a₀) / d) :=
        Polynomial.map_injective _ (frobeniusEquiv F 2).symm.injective hsq
      have hu_eq : (a₁ - a₀) / d = (a₂ - a₀) / d :=
        evenPart_oddPart_injective (Prod.ext hev hodd)
      have ha1 : a₁ - a₀ = d * ((a₁ - a₀) / d) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd _ h₁)).symm
      have ha2 : a₂ - a₀ = d * ((a₂ - a₀) / d) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd _ h₂)).symm
      have haeq : a₁ = a₂ := sub_left_inj.mp (by rw [ha1, ha2, hu_eq])
      subst haeq
      have hceq : c₁ = c₂ := mul_right_cancel₀ hd.1.ne_zero (by
        rw [← h₁.1.2.2.2.2.1, ← h₂.1.2.2.2.2.1])
      subst hceq
      rfl
    have hO_fin : Oset.Finite := (finite_degree_lt (F := F) (m / 2)).subset fun _ h ↦ h.1
    have hEO_fin : (Eset ×ˢ Oset).Finite := (finite_degree_lt (F := F) ((m + 1) / 2)).prod hO_fin
    calc Set.ncard S
        ≤ Set.ncard (Eset ×ˢ Oset) := Set.ncard_le_ncard_of_injOn φ hmaps hinj hEO_fin
      _ = Set.ncard Eset * Set.ncard Oset := Set.ncard_prod
      _ = Nat.card F ^ ((m + 1) / 2) * Nat.card F ^ (m / 2 - M'.natDegree) := by
          rw [ncard_degree_lt (F := F) ((m + 1) / 2), ncard_degreeLT_dvd hM'_ne]
      _ = Fintype.card F ^ (((m + 1) / 2) + (m / 2 - M'.natDegree)) := by
          rw [Nat.card_eq_fintype_card, ← pow_add]
      _ = Fintype.card F ^ (m - min M'.natDegree (m / 2)) := by
          congr 1; omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

/-- **Large-prime `P ∣ b` bound:**
summing over monic primes `P` of degree `ℓ` (`IsCoprime P h`) and `q ∈ sum3Quads` with
`P ∣ b`, `IsCoprime P d`, and `P ^ 2 ∣ wronskianSqrt d a`, the total count is at most
`|F| ^ (n - min (2 * ℓ) ((n - d_b - d_d) / 2))` (or `0` when `d_b < ℓ`). -/
theorem ncard_sum3_P_dvd_b_le [CharP F 2]
    {h : F[X]} {n d_b d_d ℓ : ℕ} (hsum : d_b + d_d ≤ n) :
    ∑ P ∈ primesOfDegCoprime F h ℓ,
      Set.ncard {q ∈ sum3Quads F h n d_b d_d |
        P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ≤
      Fintype.card F ^ (n - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
  by_cases hlb : d_b < ℓ
  · have hzero : ∀ P ∈ primesOfDegCoprime F h ℓ,
        Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} = 0 := by
      intro P hP
      have hdegP : P.natDegree = ℓ := (mem_primesOfDegCoprime.mp hP).2.1
      have hempty : {q ∈ sum3Quads F h n d_b d_d |
          P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} = ∅ := by
        ext ⟨a, b, c, d⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hq hPb _ _
        have hle := Polynomial.natDegree_le_of_dvd hPb hq.2.1.1.ne_zero
        rw [hdegP, hq.2.1.2] at hle
        omega
      rw [hempty, Set.ncard_empty]
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le _
  · push Not at hlb
    have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
        Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ≤
          Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
      intro P hP
      obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      let Bset : Set F[X] := {b ∈ monicOfDegree F d_b | P ∣ b}
      have hBfin : Bset.Finite := (monicOfDegree_finite d_b).subset fun _ h ↦ h.1
      let Bfin : Finset F[X] := hBfin.toFinset
      let Dfin : Finset F[X] := (monicOfDegree_finite (F := F) d_d).toFinset
      let BD : Finset (F[X] × F[X]) := Bfin ×ˢ Dfin
      let S := {q ∈ sum3Quads F h n d_b d_d |
        P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
      let fiber : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bd ↦
        {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}
      have hcover : S ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd := by
        rintro ⟨a, b, c, d⟩ ⟨hq, hPb, hPd, hP2⟩
        refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, ⟨hq, hPb, hPd, hP2⟩, rfl, rfl⟩
        exact Finset.mem_product.mpr ⟨hBfin.mem_toFinset.mpr ⟨hq.2.1, hPb⟩,
          (monicOfDegree_finite d_d).mem_toFinset.mpr hq.2.2.2.1⟩
      have hff : ∀ bd ∈ BD, (fiber bd).Finite :=
        fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1.1
      have hUfin : (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd).Finite :=
        BD.finite_toSet.biUnion hff
      calc Set.ncard S
          ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd) := Set.ncard_le_ncard hcover hUfin
        _ ≤ ∑ bd ∈ BD, Set.ncard (fiber bd) := ncard_biUnion_finset_le' BD fiber hff
        _ ≤ ∑ _bd ∈ BD, Fintype.card F ^ ((n - d_b - d_d) - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
            refine Finset.sum_le_sum fun ⟨b, d⟩ hbd ↦ ?_
            by_cases hcond : IsCoprime b d ∧ IsCoprime P d
            · have hb : b ∈ monicOfDegree F d_b :=
                (hBfin.mem_toFinset.mp (Finset.mem_product.mp hbd).1).1
              have hd : d ∈ monicOfDegree F d_d :=
                (monicOfDegree_finite d_d).mem_toFinset.mp (Finset.mem_product.mp hbd).2
              let S' : Set (F[X] × F[X]) :=
                {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧ P ^ 2 ∣ wronskianSqrt d ac.1}
              have hS'fin : S'.Finite :=
                ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                  fun ac hac ↦ ⟨hac.1.1, hac.1.2.2.1⟩
              have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                  (fiber (b, d)) S' := by
                rintro ⟨a, b', c, d'⟩ ⟨⟨hq, _, _, hP2⟩, rfl, rfl⟩
                exact ⟨hq, hP2⟩
              have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                  (fiber (b, d)) := by
                rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, rfl, rfl⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, rfl, rfl⟩ h
                cases h; rfl
              have hcopP2 : IsCoprime (P ^ 2) d := hcond.2.pow_left
              have hg_unit : IsUnit (EuclideanDomain.gcd (P ^ 2) d) :=
                hcopP2.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _)
                  (EuclideanDomain.gcd_dvd_right _ _)
              have hdeg_div : (P ^ 2 / EuclideanDomain.gcd (P ^ 2) d).natDegree = 2 * ℓ := by
                have hP2_ne : P ^ 2 ≠ 0 := (hPpr.1.pow 2).ne_zero
                have hmul := EuclideanDomain.mul_div_cancel' hg_unit.ne_zero
                  (EuclideanDomain.gcd_dvd_left (P ^ 2) d)
                have hq_ne : P ^ 2 / EuclideanDomain.gcd (P ^ 2) d ≠ 0 := fun h0 ↦
                  hP2_ne (by rw [← hmul, h0, mul_zero])
                have hdeg_mul := Polynomial.natDegree_mul hg_unit.ne_zero hq_ne
                rw [hmul, Polynomial.natDegree_eq_zero_of_isUnit hg_unit, zero_add,
                  Polynomial.natDegree_pow, hPdeg] at hdeg_mul
                exact hdeg_mul.symm
              have hbound := ncard_sum3_dvd_Q1_fixed_bd_le (h := h) (n := n) (d_b := d_b) hd hcond.1 (hPpr.1.pow 2).ne_zero
              rw [hdeg_div] at hbound
              exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans hbound
            · have hempty : fiber (b, d) = ∅ := by
                ext ⟨a, b', c, d'⟩
                simp only [fiber, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                rintro ⟨hq, _, hPd, _⟩ rfl rfl
                exact hcond ⟨hq.2.2.2.2.2, hPd⟩
              rw [hempty, Set.ncard_empty]
              exact Nat.zero_le _
        _ = BD.card * Fintype.card F ^ ((n - d_b - d_d) - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
            simp
        _ ≤ Fintype.card F ^ (d_b - ℓ) * Fintype.card F ^ d_d *
              Fintype.card F ^ ((n - d_b - d_d) - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
            rw [Finset.card_product]
            have hB : Bfin.card ≤ Fintype.card F ^ (d_b - ℓ) := by
              rw [← Set.ncard_coe_finset, hBfin.coe_toFinset, ← Nat.card_eq_fintype_card, ← hPdeg]
              exact ncard_monic_dvd_le hPpr.1.ne_zero
            have hD : Dfin.card = Fintype.card F ^ d_d := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            rw [hD]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB)
        _ = Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
            rw [← pow_add, ← pow_add]
            congr 1; omega
    calc ∑ P ∈ primesOfDegCoprime F h ℓ,
            Set.ncard {q ∈ sum3Quads F h n d_b d_d |
              P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
        ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ,
            Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) :=
          Finset.sum_le_sum hperP
      _ = (primesOfDegCoprime F h ℓ).card *
            Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by simp
      _ ≤ Fintype.card F ^ ℓ *
            Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) :=
          Nat.mul_le_mul_right _ (card_primesOfDegCoprime_le h ℓ)
      _ = Fintype.card F ^ (n - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
          rw [← pow_add]
          congr 1; omega

end Sum3Base

end ChowlaAndTwinPrimeOverFqT
end
